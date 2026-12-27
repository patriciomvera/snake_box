import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822284257551779889168) (lf 57349) (lf 57349)) (node (lf 98967590576260) (lf 139652339056726) (lf 98967590576260) (lf 98967590576260)) (node (lf 11806492703664705568816) (lf 135249326424076) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15638257831)) (node (node (lf 110511187370117) (lf 94568469331996) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 698140415546802196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 135251071254566) (lf 128106595131529) (lf 128106595131529)) (lf 13798700558169410289718)) (node (node (lf 26939175837705) (lf 7084369473998944649260) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 1062939682415673380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 9003074085033454960744) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195157)) (node (node (lf 87421443301511) (lf 117659824472116) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 1153059508886437992) (lf 516157) (lf 516157)) (lf 1826911) (lf 3228003))) (node (node (node (lf 4630585349) (lf 6346382606463792283672) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 792718755695558664) (lf 7046750245) (lf 7046750245)) (node (lf 11953940561512800755716) (lf 96766553096206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1925227)) (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221927) (lf 1130537656821645332) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611405) (lf 134153572876356) (lf 15906611405) (lf 15906611405)) (lf 8658002029)) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1130538757541249062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798001593970114710) (lf 3195173)) (node (node (lf 7896026205551422750854) (lf 7896161326730020814902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 82472499068936) (lf 2056371) (lf 2056371)) (lf 17114587295) (lf 3277173))) (node (node (node (lf 13221798021) (lf 7379508360984463310872) (lf 13221798021) (lf 13221798021)) (node (lf 7046897673) (lf 1130538755527983112) (lf 7046897673) (lf 7046897673)) (node (lf 1026937276964839556) (lf 107762072190996) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130307430383788)) (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 1130538756467507222) (lf 3288719405) (lf 3288719405)) (node (lf 14966907023) (lf 140753863966836) (lf 14966907023) (lf 14966907023)) (lf 8658083905)) (node (node (lf 99516071190675) (lf 100067235512366) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 1044936279022436408) (lf 135802102669479) (lf 135802102669479)) (lf 1810643) (lf 3350935)) (node (node (lf 101165338640532) (lf 116561118134336) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 9445471630853560107016) (lf 12953559221) (lf 12953559221)) (lf 7315726437) (lf 3383707))) (node (node (node (lf 10134610055) (lf 116558433779736) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 1098963530625744908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 6789194535126662774806) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275)) (node (node (lf 9731956871) (lf 112160789856286) (lf 9731956871) (lf 9731956871)) (node (lf 864788446912544912) (lf 16846258284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 8560118003799113007142) (lf 14430134419) (lf 14430134419)) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 9371909855430677545006) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543159) (lf 1130537660042870852) (lf 4362543159) (lf 4362543159)) (lf 6510321741) (lf 3260743)) (node (node (lf 990895282651873420) (lf 139651399532616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 9076689871766028861448) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 7822194185559232315408)))) (node (node (node (node (lf 1161938600137375748) (lf 7822320286348798918672) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1368103) (lf 698134917183275016) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8707610877302113878028) (lf 141300197744817) (lf 141300197744817)) (lf 16577781959)) (node (node (lf 900799099506311300) (lf 95667980976156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 747682760227078164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 127555160834096) (lf 15772262603) (lf 15772262603)) (lf 140204310323383)) (node (node (lf 79724190736521) (lf 100067101294636) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 792724804284579878) (lf 99517816152213) (lf 99517816152213)) (lf 7986667543) (lf 3375389)) (node (node (lf 118207768879239) (lf 139650057355316) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 1108016360619688046) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8523604055) (lf 3178861))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (node (lf 3825524745) (lf 882790748243132424) (lf 3825524745) (lf 3825524745)) (node (lf 125907840344261) (lf 130851414065166) (lf 125907840344261) (lf 125907840344261)) (lf 16040943787)) (node (node (lf 81000834017446539126980612) (lf 9371846795140289593372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 747682760361295894) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 129755660517446) (lf 130305886822541) (lf 130305886822541)) (lf 70927023792239)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1130504673351368752) (lf 65424767508519) (lf 65424767508519)) (lf 6510272537) (lf 3375405)) (node (node (lf 1677910025) (lf 117659958689846) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150015983770) (lf 101164197019656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17248821471) (lf 3277175))) (node (node (node (lf 1543577607) (lf 7527136356769936703512) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 10403020812) (lf 15772000427) (lf 15772000427)) (node (lf 1468229558448218118) (lf 140747421515796) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 17114718443)) (node (node (lf 7526974222789667537028) (lf 95668115193886) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 11141341222) (lf 3288719377) (lf 3288719377)) (node (lf 1843405) (lf 9445480653445977653284) (lf 1843405) (lf 1843405)) (lf 17249059040)) (node (node (lf 117110136283283) (lf 7822284274044454305838) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1130534360702631992) (lf 135802505322663) (lf 135802505322663)) (lf 1827027) (lf 3506497)) (node (node (lf 237595) (lf 123158187999296) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 8707610875103090622472) (lf 12685058205) (lf 12685058205)) (lf 7852630117) (lf 3539327))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577771) (lf 10403037198) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028805) (lf 101166076067876) (lf 7047028805) (lf 7047028805)) (lf 2007157)) (node (node (lf 96217938911371) (lf 9371900839435329765406) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 16510050422) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 9076626843361478115376) (lf 5704818709) (lf 5704818709)) (lf 3178761)) (node (node (lf 7822230220957885309060) (lf 139649654702126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 1130531063107223622) (lf 35737953542169) (lf 35737953542169)) (lf 761941) (lf 3178841)) (node (node (lf 10551960982613777399830) (lf 117661435084876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 9003074032256896827400) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 9371720687753653223440)))) (node (node (node (node (lf 1138823) (lf 112159850332176) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 1130484879457419272) (lf 100067236438150) (lf 100067236438150)) (node (lf 9445602264933595545776) (lf 7305793435686459179020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7047258185)) (node (node (lf 1138699) (lf 98966515908636) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1130504671472320532) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 135251742343216) (lf 1679437) (lf 1679437)) (lf 1144050111280365750)) (node (node (lf 11879456911) (lf 7896071249239915102252) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 1130511269750145062) (lf 134702591025317) (lf 134702591025317)) (lf 135804116164759) (lf 3522845)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8707493781512778776584) (lf 1548443) (lf 1548443)) (lf 1843423) (lf 3342701))) (node (node (node (lf 10000343173) (lf 86871619387416) (lf 10000343173) (lf 10000343173)) (node (lf 3288637449) (lf 1044920334828765192) (lf 3288637449) (lf 3288637449)) (node (lf 125908377247941) (lf 6494001589552452780046) (lf 125908377247941) (lf 125908377247941)) (lf 7315497005)) (node (node (lf 112710479093899) (lf 9371864809538799108124) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384938639) (lf 1130504671606538262) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663119) (lf 134155988795496) (lf 1663119) (lf 1663119)) (lf 141304358953151)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1044931880975925296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5704851481) (lf 3506479)) (node (node (lf 3825410069) (lf 139650191573046) (lf 3825410069) (lf 3825410069)) (node (lf 4362575901) (lf 129751499767816) (lf 4362575901) (lf 4362575901)) (lf 1594336947366314084) (lf 3375485))) (node (node (node (lf 2617368583) (lf 109961363914776) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 792718755963994124) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8707908119275567382548) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 12349300792) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843345) (lf 9445561718239270469668) (lf 1843345) (lf 1843345)) (lf 141304291655872)) (node (node (lf 99516071190661) (lf 109962840309806) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 891820488761327684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728715) (lf 3195205)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 7305703361494888349704) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 9371630615761105649680))) (node (node (node (lf 1677860873) (lf 139648178307096) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577765) (lf 1130504671069667342) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 134151425392676) (lf 13490512069) (lf 13490512069)) (lf 134705544077493)) (node (node (lf 10671480967) (lf 139648580960286) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 747687708499165220) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 8560181059691454447664) (lf 117112149942421) (lf 117112149942421)) (lf 3178765)) (node (node (lf 30238650327059) (lf 7896071253637961613364) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 1130538759688732742) (lf 101717107974297) (lf 101717107974297)) (lf 761885) (lf 3318163)) (node (node (lf 999903581552459926) (lf 139651667968076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 7305586270103599759372) (lf 12819226783) (lf 12819226783)) (lf 7986864231) (lf 9371729694952907980816)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 738675560167014408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620096901296) (lf 8707908114877520871436) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 128108541542600)) (node (node (lf 11476787339) (lf 9371765730346996776988) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1044920335634071572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 135252279214136) (lf 112713566560397) (lf 112713566560397)) (lf 9372058511608756486326)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 1130531060959739942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917328870719638) (lf 3473695)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 6493893499862860808200) (lf 1564827) (lf 1564827)) (lf 17114587351) (lf 3285391))) (node (node (node (lf 11074117765) (lf 7895981166252251250712) (lf 11074117765) (lf 11074117765)) (node (lf 7046733833) (lf 1130534357481406472) (lf 7046733833) (lf 7046733833)) (node (lf 1026937276964864197) (lf 8707908115977032499214) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 130307833233612)) (node (node (lf 95118293082253) (lf 9371900838335818137628) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651726) (lf 1130534358420930582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958031) (lf 140753327095916) (lf 1958031) (lf 1958031)) (lf 9445881521099197104318)) (node (node (lf 83418980840614172431630340) (lf 139649520484396) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 1153018272033013808) (lf 101717107957911) (lf 101717107957911)) (lf 778333) (lf 3359035)) (node (node (lf 101715094462601) (lf 112163071557696) (lf 101715094462601) (lf 101715094462601)) (node (lf 499765) (lf 6125057697579801018376) (lf 499765) (lf 499765)) (lf 1925351) (lf 3473789))) (node (node (node (lf 9597689991) (lf 112160387203096) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 1130512367516958732) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 127553416003606) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1990771)) (node (node (lf 96216999387275) (lf 109961766567966) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751783057) (lf 16845946950) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150867) (lf 6789194543922755797030) (lf 14430150867) (lf 14430150867)) (lf 3219847)) (node (node (lf 117108525670533) (lf 116559910174766) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1130533261996294212) (lf 1515577) (lf 1515577)) (lf 1663131) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 117661166649416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 7305739390291907379208) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 9371657637358869921808))) (node (node (node (lf 84122371432583) (lf 7084324429206577840156) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460010125) (lf 1044920335231418382) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 101166210285606) (lf 13490512009) (lf 13490512009)) (lf 1103514964915290292)) (node (node (lf 1187857) (lf 95669054717996) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 882795697320525860) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 8707908145663846449220) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375377)) (node (node (lf 84023517546408279848181766) (lf 109963242962996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864792845495992472) (lf 1130534363923857512) (lf 864792845495992472) (lf 864792845495992472)) (lf 14832804045) (lf 3514795)) (node (node (lf 3557138469) (lf 139652204838996) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568176) (lf 107761535320076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6912794663) (lf 7084369458605781860368))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (node (lf 125356406571173) (lf 1835104) (lf 125356406571173) (lf 125356406571173)) (node (lf 11806492703664571351088) (lf 140746884644876) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16577847527)) (node (node (lf 110511187435657) (lf 9371720694350722990108) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 1130485979774369812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012041) (lf 140748629475366) (lf 15638012041) (lf 15638012041)) (lf 140204310421719)) (node (node (lf 1225005488064806924) (lf 7822239236948668891180) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593337380) (lf 1071946881670430756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1761367) (lf 3277077)) (node (node (lf 100615985504407) (lf 117659824472116) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 1130537662727225452) (lf 499755) (lf 499755)) (lf 6510338135) (lf 3178857))) (node (node (node (lf 1409392645) (lf 7379400274593406222360) (lf 1409392645) (lf 1409392645)) (node (lf 3825606695) (lf 1130500272620437512) (lf 3825606695) (lf 3825606695)) (node (lf 11953940565910847266820) (lf 101164599672846) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449976939)) (node (node (lf 42333143965709) (lf 9371810766343270563868) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155279) (lf 1107970730417373204) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738445) (lf 135253084520516) (lf 14832738445) (lf 14832738445)) (lf 1711438234930348092)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1153012774474874918) (lf 1499191) (lf 1499191)) (lf 6510272597) (lf 3309861)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 90169080578056) (lf 1400987) (lf 1400987)) (lf 1843297) (lf 3309941))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 1153059502443986952) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 127553281785876) (lf 1630279) (lf 1630279)) (lf 1957999)) (node (node (lf 112711552835717) (lf 94568603549726) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 1153059503383511062) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 8560036937906308562980) (lf 16040648847) (lf 16040648847)) (lf 70927023611969)) (node (node (lf 117108257235091) (lf 100067235512366) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 1130531062167699512) (lf 135802102669463) (lf 135802102669463)) (lf 1810635) (lf 3375425)) (node (node (lf 828746454143238280) (lf 9371900858127027437632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 6494001586253917896712) (lf 12953559213) (lf 12953559213)) (lf 7852597349) (lf 3408255))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 1107970729880502284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028807) (lf 9076590800270807924758) (lf 7047028807) (lf 7047028807)) (lf 16577880243)) (node (node (lf 96217938927759) (lf 7896161313535881281566) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995960976) (lf 15973179502) (lf 105564995960976) (lf 105564995960976)) (node (lf 1089988771796639890) (lf 9445561719338782097446) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 123156980039726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 1107993270875504708) (lf 35737953558553) (lf 35737953558553)) (lf 794717) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 116561923440716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 8707908112678497615880) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 7895981161854204739600)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 1130480481410842632) (lf 3691372583) (lf 3691372583)) (node (lf 141300197728441) (lf 8560081960708442816524) (lf 141300197728441) (lf 141300197728441)) (lf 16577781927)) (node (node (lf 900803497552822404) (lf 95667980976156) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 1130494775867523092) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 129754184122416) (lf 13758980235) (lf 13758980235)) (lf 140204310192311)) (node (node (lf 9731956877) (lf 9371765739143089799212) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 828753601303609382) (lf 134702322573461) (lf 134702322573461)) (lf 65426780905495) (lf 3391773)) (node (node (lf 118209782161559) (lf 7822284278442500816950) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1130538762373087342) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 3195245))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (node (lf 7046897703) (lf 1130511267736879112) (lf 7046897703) (lf 7046897703)) (node (lf 125908377215173) (lf 134149948997646) (lf 125908377215173) (lf 125908377215173)) (lf 9224444023324234301610)) (node (node (lf 86321394720907) (lf 7822338307344378200092) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 1130494776001740822) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 135253218738246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14093889002893308837950)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1130511270421233712) (lf 65424767508503) (lf 65424767508503)) (lf 5839069209) (lf 3391789)) (node (node (lf 3825410071) (lf 9371909859828724056118) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 107761266884616) (lf 1548349) (lf 1548349)) (lf 17248821469) (lf 3449251))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 738675560435449868) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 9002758786880050085908) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 140203773485231)) (node (node (lf 7527046280383705464964) (lf 9371729702649489375262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 16845684774) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679505) (lf 9002803831672416895012) (lf 1679505) (lf 1679505)) (lf 17249059008)) (node (node (lf 86321931657349) (lf 7896071250339426730030) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 1130537659237564472) (lf 135801968320663) (lf 135801968320663)) (lf 1827019) (lf 3522881)) (node (node (lf 253979) (lf 1572928) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 9002758780282980319240) (lf 12684992669) (lf 12684992669)) (lf 7315693637) (lf 6641512492847125954576))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 738675560569667598) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899512329) (lf 107763145932836) (lf 4899512329) (lf 4899512329)) (lf 7852433461)) (node (node (lf 10671480971) (lf 117658348077086) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 16846340214) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 9445561724836340236336) (lf 7852433429) (lf 7852433429)) (lf 3211529)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1130533262130511942) (lf 3825639449) (lf 3825639449)) (lf 6241820701) (lf 3211609)) (node (node (lf 10551960982613777399822) (lf 9371909871923351961676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 9445831918823750402056) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 7084333429808762830864)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 698140414741495816) (lf 126456052433063) (lf 126456052433063)) (node (lf 1153027620231151800) (lf 8560172032700990390284) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1621353597059760200)) (node (node (lf 1006739467) (lf 7822239228152575868956) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 882790749048438804) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 140749300564016) (lf 59928551661581) (lf 59928551661581)) (lf 1144050111280234678)) (node (node (lf 97316510998665) (lf 105564659515436) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 891803996086911014) (lf 134702591025301) (lf 134702591025301)) (lf 135804653068487) (lf 3359007)) (node (node (lf 118209782210711) (lf 9371810780636921724982) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 9002641686692668473352) (lf 2056381) (lf 2056381)) (lf 17114603743) (lf 3162479))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (node (lf 7046832165) (lf 1130531058946473992) (lf 7046832165) (lf 7046832165)) (node (lf 117111747289221) (lf 8560036925811680657422) (lf 117111747289221) (lf 117111747289221)) (lf 13429720636300764741676)) (node (node (lf 112711552835723) (lf 7896161312436369653788) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 882790749182656534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827015) (lf 135255500439656) (lf 1827015) (lf 1827015)) (lf 9445881521099734106334)) (node (node (lf 46732801155093) (lf 9371909854331165917228) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 1130531061630828592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510157849) (lf 3424565)) (node (node (lf 3825410057) (lf 109964048269376) (lf 3825410057) (lf 3825410057)) (node (lf 532541) (lf 134149546344456) (lf 532541) (lf 532541)) (lf 1892581) (lf 3391869))) (node (node (node (lf 4764852231) (lf 109961363914776) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 828747552983023628) (lf 26941055131661) (lf 26941055131661)) (node (lf 118210990497927) (lf 9003056024455457079316) (lf 118210990497927) (lf 118210990497927)) (lf 16040911023)) (node (node (lf 25840603766799) (lf 105563719991326) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 16845832248) (lf 4362477585) (lf 4362477585)) (node (lf 15101173961) (lf 8707908128071660404772) (lf 15101173961) (lf 15101173961)) (lf 17248813248)) (node (node (lf 117108257235077) (lf 7822338317239982850094) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 1130512371275055172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056403) (lf 3227973)) (node (node (lf 1269899) (lf 7896161336625625464904) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 8560081958509419560968) (lf 4362592287) (lf 4362592287)) (lf 16443580645) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 86871887822876) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511117) (lf 882790748645785614) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 135250937036836) (lf 128106595147973) (lf 128106595147973)) (lf 134706416615636)) (node (node (lf 11745222791) (lf 139648580960286) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177462849682) (lf 792723704772952100) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134705007206597) (lf 9445795912016963928112) (lf 134705007206597) (lf 134705007206597)) (lf 3244301)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 1153059506604736582) (lf 106115288719513) (lf 106115288719513)) (lf 15101305045) (lf 3375457)) (node (node (lf 999903581552459918) (lf 117661971955796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 9076473701182937939980) (lf 17114325167) (lf 17114325167)) (lf 7449927751) (lf 7084360451406527102992)))) (node (node (node (node (lf 872488965) (lf 1179664) (lf 872488965) (lf 872488965)) (node (lf 3288653861) (lf 1130493675550572552) (lf 3288653861) (lf 3288653861)) (node (lf 1613893) (lf 9003056020057410568204) (lf 1613893) (lf 1613893)) (lf 128108541542600)) (node (node (lf 13624270987) (lf 7822284264148849655836) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 1130531059751780372) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738501) (lf 140749837434936) (lf 14832738501) (lf 14832738501)) (lf 2089211)) (node (node (lf 792713258540826760) (lf 109962706092076) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424759956) (lf 1071947981182058534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553951382) (lf 3490079)) (node (node (lf 7896026205551489900690) (lf 7822338321638029361206) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 8559928836122088685576) (lf 2056383) (lf 2056383)) (lf 14967038111) (lf 3482023))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (node (lf 3825606665) (lf 1098963530357309448) (lf 3825606665) (lf 3825606665)) (node (lf 954875284611965060) (lf 82473304375316) (lf 954875284611965060) (lf 954875284611965060)) (lf 130307833233580)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715618958) (lf 1098963531296833558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681671) (lf 135255903092846) (lf 16040681671) (lf 16040681671)) (lf 9408965512754617893054)) (node (node (lf 83418980840616371454885892) (lf 98967723868206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091751) (lf 882806692436803640) (lf 105015777091751) (lf 105015777091751)) (lf 778315) (lf 3391803)) (node (node (lf 101715094446217) (lf 112163071557696) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 8560027915313891016712) (lf 4094009373) (lf 4094009373)) (lf 1990887) (lf 3506557))) (node (node (node (lf 10134560903) (lf 9371864807339775852568) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651620) (lf 1044920335097200652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 135249997512726) (lf 1646665) (lf 1646665)) (lf 7986913395)) (node (node (lf 9731956875) (lf 109961766567966) (lf 9731956875) (lf 9731956875)) (node (lf 106114751766673) (lf 15570526312) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309199059) (lf 9002803832771928522790) (lf 16309199059) (lf 16309199059)) (lf 3227907)) (node (node (lf 117110136348821) (lf 116559910174766) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 1071964473856475204) (lf 35737953558581) (lf 35737953558581)) (lf 9224371956932425629850) (lf 3162439)) (node (node (lf 846763051944411276) (lf 123158724870216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 8560117987306438590472) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 6420241635954756255760))) (node (node (node (lf 110510650499207) (lf 7527046286976412385308) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 1130531059349127182) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 127554489745446) (lf 128106595147913) (lf 128106595147913)) (lf 134705476960436)) (node (node (lf 9346855575561) (lf 7084360466799689891884) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 891802896575283236) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 9003074065242245660740) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3408145)) (node (node (lf 87421443301523) (lf 9371846808334429126708) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717040857240) (lf 1130537662458789992) (lf 101717040857240) (lf 101717040857240)) (lf 14832803997) (lf 3539297)) (node (node (lf 10773348927599370608644) (lf 139652204838996) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 96718788228421268288241712) (lf 127552744914956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040927463) (lf 7822239221555506102288))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 139653010145376) (lf 125355869642884) (lf 125355869642884)) (node (lf 106115691389105) (lf 6493992581253686394892) (lf 106115691389105) (lf 106115691389105)) (lf 16040911047)) (node (node (lf 684626317392527492) (lf 7084333436405832597532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486540) (lf 10403086356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 101166881374256) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140204310421687)) (node (node (lf 1225005488064806920) (lf 7896026213243641315372) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93091568025198314593337364) (lf 1107975678689460260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7986667591) (lf 3162391)) (node (node (lf 118208171548823) (lf 1474612) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 1099009161364930670) (lf 516147) (lf 516147)) (lf 8523620447) (lf 3211625))) (node (node (node (lf 2483134469) (lf 7526974227183351070744) (lf 2483134469) (lf 2483134469)) (node (lf 3288653833) (lf 828747552714588168) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565911115702276) (lf 107761669537806) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040960235)) (node (node (lf 42334217707533) (lf 7822320292945868685340) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458762415) (lf 10403102742) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480269) (lf 140750642741316) (lf 15906480269) (lf 15906480269)) (lf 1711438234393477180)) (node (node (lf 14161191059) (lf 9371864818334892130348) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 1153059504457252902) (lf 65424767508531) (lf 65424767508531)) (lf 5839167561) (lf 3326245)) (node (node (lf 13745439023113) (lf 9371900852629469298742) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 91268592222216) (lf 2056363) (lf 2056363)) (lf 8657838175) (lf 3211639))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1130481581190922252) (lf 11745468587) (lf 11745468587)) (node (lf 1468229559387750471) (lf 134150351650836) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1648378493627318318)) (node (node (lf 112711552966797) (lf 7822203200455068467230) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365777) (lf 11007123492) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 8707610890496253411364) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8657838145)) (node (node (lf 99516339626131) (lf 9371765740242601426990) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1130533261190987832) (lf 135801968418983) (lf 135801968418983)) (lf 2056413) (lf 3408193)) (node (node (lf 101165338640520) (lf 117660629778496) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559197) (lf 6789149491433807593480) (lf 12953559197) (lf 12953559197)) (lf 7047258181) (lf 3441023))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 698139315632504846) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528713) (lf 91270471270436) (lf 4899528713) (lf 4899528713)) (lf 16309182643)) (node (node (lf 10671497359) (lf 116558836432926) (lf 10671497359) (lf 10671497359)) (node (lf 105564995944592) (lf 16846274670) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 8707908129171172032550) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 7822230218758660702340) (lf 1425454) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 1130538759554515012) (lf 3825655833) (lf 3825655833)) (lf 6510321693) (lf 3342663)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9076842994153359736840) (lf 12953575599) (lf 12953575599)) (lf 9003074085041038983332) (lf 94567664025616)))) (node (node (node (node (lf 1138821) (lf 7822338300747308433424) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 698136016694919176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197695665) (lf 9076590794773249785868) (lf 141300197695665) (lf 141300197695665)) (lf 15503777959)) (node (node (lf 900803498022609030) (lf 9371729701549977747484) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349391) (lf 792718756500865044) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925323) (lf 130853695766576) (lf 1925323) (lf 1925323)) (lf 135805189939383)) (node (node (lf 97316511015049) (lf 7527136367765052981292) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916265447589) (lf 1130504672680280102) (lf 103916265447589) (lf 103916265447589)) (lf 135804116164807) (lf 3440925)) (node (node (lf 118208171532435) (lf 7896071254737473241142) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1130538762775740532) (lf 1548467) (lf 1548467)) (lf 8523603999) (lf 3244397))) (node (node (node (lf 4630814725) (lf 9371648634557661675544) (lf 4630814725) (lf 4630814725)) (node (lf 7046750217) (lf 891797947497889800) (lf 7046750217) (lf 7046750217)) (node (lf 117111478853765) (lf 135249460641806) (lf 117111478853765) (lf 117111478853765)) (lf 1941613)) (node (node (lf 95117487743115) (lf 7896125283639350624284) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 792718756635082774) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663175) (lf 140750776959046) (lf 1663175) (lf 1663175)) (lf 14093889002892771967038)) (node (node (lf 1220629) (lf 9371900847131911159852) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 891809493645049904) (lf 65424633159703) (lf 65424633159703)) (lf 6510256201) (lf 3457325)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 108860778528776) (lf 4362575925) (lf 4362575925)) (lf 140752589668572) (lf 3187075))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 747682759690207244) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387742214) (lf 9002803822876323872788) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040943791)) (node (node (lf 7527046286980976582794) (lf 98966650126366) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 11812429872) (lf 4362477613) (lf 4362477613)) (node (lf 1843401) (lf 9445525689442251440164) (lf 1843401) (lf 1843401)) (lf 141304291655872)) (node (node (lf 99516339658901) (lf 105564793733166) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 1130538758749208632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056415) (lf 3547567)) (node (node (lf 1286299) (lf 139650862661696) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 9445480638052814864392) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 6715299469142098378768))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 792718756098211854) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 127554355527716) (lf 57729259970569) (lf 57729259970569)) (lf 13724904574675183108148)) (node (node (lf 11745222795) (lf 123155906297886) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 17181139072) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 7305793455477668479024) (lf 64327135043605) (lf 64327135043605)) (lf 3260681)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543129) (lf 1130534361642156102) (lf 4362543129) (lf 4362543129)) (lf 761933) (lf 3277145)) (node (node (lf 855771350710796430) (lf 1671244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 78074720927756) (lf 12819292319) (lf 12819292319)) (lf 7047274567) (lf 7822203192758487072784)))) (node (node (node (node (lf 1204363) (lf 9371900831738748370960) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 10402988040) (lf 126455515504774) (lf 126455515504774)) (node (lf 1153027620231151792) (lf 8560181039900245147660) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108541542600)) (node (node (lf 9597722763) (lf 7896026204447548293148) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 1130511268542185492) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153036) (lf 127555697705016) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1112522164304265398)) (node (node (lf 9731940489) (lf 105564659515436) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 1130512369261789222) (lf 134702322458773) (lf 134702322458773)) (lf 135804116066455) (lf 3408159)) (node (node (lf 118209782145159) (lf 7822320307239519846454) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 78074452492296) (lf 1564851) (lf 1564851)) (lf 15101321375) (lf 3211631))) (node (node (node (lf 13221568645) (lf 6641602569237720039448) (lf 13221568645) (lf 13221568645)) (node (lf 3825508361) (lf 1130533257969762312) (lf 3825508361) (lf 3825508361)) (node (lf 125907840311429) (lf 8560081961807954444302) (lf 125907840311429) (lf 125907840311429)) (lf 130307900154029)) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651750) (lf 1130511268676403222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958087) (lf 140753058660456) (lf 1958087) (lf 1958087)) (lf 9445881521099734106302)) (node (node (lf 46732801187861) (lf 1409068) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1130537658700693552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1549285556453179416) (lf 3359031)) (node (node (lf 84122774184073) (lf 7822338327135587500096) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 135249057988616) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3416479))) (node (node (node (lf 4764917767) (lf 7822338305145354944536) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 1130504670935449612) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 107762206408726) (lf 15503909063) (lf 15503909063)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 105563719991326) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783085) (lf 13154607172) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758963857) (lf 9445777891021384646692) (lf 13758963857) (lf 13758963857)) (lf 3187075)) (node (node (lf 117110136316053) (lf 112161863598126) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 1044942876092203076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728667) (lf 3260741)) (node (node (lf 10478164998020038606868) (lf 116561655005256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 9002803816279254106120) (lf 8523358271) (lf 8523358271)) (lf 15638241477) (lf 85771570872336))) (node (node (node (lf 4899086345) (lf 86871887822876) (lf 4899086345) (lf 4899086345)) (node (lf 130304812916909) (lf 1130511268139532302) (lf 130304812916909) (lf 130304812916909)) (node (lf 110514274869385) (lf 140748495257636) (lf 110514274869385) (lf 110514274869385)) (lf 134706416615604)) (node (node (lf 11745353871) (lf 7084333445201925619756) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 828752501791981604) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9445831940813982957616) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 84023517546408279848181778) (lf 7822320306140008218676) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 106115288703129) (lf 1130533264412213352) (lf 106115288703129) (lf 106115288703129)) (lf 15101305037) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 9371909876321398472788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 90169349013516) (lf 17114325151) (lf 17114325151)) (lf 7986798663) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (node (lf 3825524773) (lf 747682759421771784) (lf 3825524773) (lf 3825524773)) (node (lf 46734412161093) (lf 81373390077966) (lf 46734412161093) (lf 46734412161093)) (lf 15638249672)) (node (node (lf 7453250302387237781643) (lf 7896071240443822080028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1071941933398343700) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906480325) (lf 108864805060676) (lf 15906480325) (lf 15906480325)) (lf 2056435)) (node (node (lf 1204243) (lf 7822338316140471222316) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1130537658029604902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108003719927611542) (lf 3522847)) (node (node (lf 7896026202252887867526) (lf 7896125297933001785398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 81372987424776) (lf 1466539) (lf 1466539)) (lf 2089183) (lf 3178869))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (node (lf 7046897713) (lf 1130537656016338952) (lf 7046897713) (lf 7046897713)) (node (lf 1026932878649892996) (lf 96766955749396) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1067481769849749676)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 1130537656955863062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 140753461313646) (lf 13624729743) (lf 13624729743)) (lf 2105473)) (node (node (lf 83418980840616371656237060) (lf 7084369475098456277038) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015777091735) (lf 1130511270958104632) (lf 105015777091735) (lf 105015777091735)) (lf 778267) (lf 3440955)) (node (node (lf 828746454143238280) (lf 9371864829330008408128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 8707601867903835865096) (lf 499757) (lf 499757)) (lf 1990891) (lf 3539325))) (node (node (node (lf 11208302727) (lf 7896161310237346398232) (lf 11208302727) (lf 11208302727)) (node (lf 90673421184014633310388236) (lf 1130531059214909452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528773) (lf 140747555733526) (lf 4899528773) (lf 4899528773)) (lf 16577896691)) (node (node (lf 87420906365063) (lf 7822338308443889827870) (lf 87420906365063) (lf 87420906365063)) (node (lf 864788446912544912) (lf 16846225512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9076590809066900946982) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 117110136283269) (lf 9371900848231422787630) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 1130534361507938372) (lf 3825655861) (lf 3825655861)) (lf 1810525) (lf 3211591)) (node (node (lf 990878240020267148) (lf 1638472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 9445561702846107680776) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 7084324422609508073488))) (node (node (node (lf 110511187370119) (lf 7895981168451274506268) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 1098963530759962638) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 130853024677926) (lf 15638012101) (lf 15638012101)) (lf 2023543)) (node (node (lf 26939175854093) (lf 7822230229749414133804) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 1130512369127571492) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 9445831951809099235396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3457297)) (node (node (lf 100615582834835) (lf 112162266251316) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897432) (lf 1108013062084804712) (lf 105565532897432) (lf 105565532897432)) (lf 14832738461) (lf 3162467)) (node (node (lf 99517413499013) (lf 1753174) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 129751768203276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577798375) (lf 100065222246416))))) (node (node (node (node (node (lf 155659) (lf 9371810759746200797200) (lf 155659) (lf 155659)) (node (lf 125356406513796) (lf 2080894) (lf 125356406513796) (lf 125356406513796)) (node (lf 141300197744825) (lf 6494001588452941152268) (lf 141300197744825) (lf 141300197744825)) (lf 16040911015)) (node (node (lf 7379382255801213173892) (lf 7895990175650529263644) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 738675560972320788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 107763951239216) (lf 1679563) (lf 1679563)) (lf 140204310323415)) (node (node (lf 1225005488064790536) (lf 100067101294636) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 101716973740197) (lf 1153011674963247140) (lf 101716973740197) (lf 101716973740197)) (lf 5839052823) (lf 3277079)) (node (node (lf 100615582834823) (lf 139650057355316) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 1130537662861443182) (lf 516139) (lf 516139)) (lf 6510338079) (lf 3309929))) (node (node (node (lf 4630618117) (lf 7895909108658213191704) (lf 4630618117) (lf 4630618117)) (node (lf 7046832167) (lf 1130504670667014152) (lf 7046832167) (lf 7046832167)) (node (lf 117111747322053) (lf 127552879132686) (lf 117111747322053) (lf 117111747322053)) (lf 15906726091)) (node (node (lf 42334217805837) (lf 109961632350236) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 738675561106538518) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 127556637229126) (lf 121509793800333) (lf 121509793800333)) (lf 2089087)) (node (node (lf 12013723795) (lf 7896161321232462676012) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 828759098861748272) (lf 31339772698647) (lf 31339772698647)) (lf 6510272585) (lf 3326247)) (node (node (lf 1677910037) (lf 117659958689846) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 96766150443016) (lf 2056347) (lf 2056347)) (lf 1585337444088922204) (lf 3252619))) (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 698139315498287116) (lf 11611234443) (lf 11611234443)) (node (lf 1468220762355195910) (lf 135249863294996) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 13503584176538450182190)) (node (node (lf 6346382602072256233604) (lf 95668115193886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 16845668388) (lf 4362477615) (lf 4362477615)) (node (lf 1679561) (lf 9002758795676143108132) (lf 1679561) (lf 1679561)) (lf 141304358772929)) (node (node (lf 117108525670547) (lf 7379562416274619760686) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 1071957876786708536) (lf 135801968418967) (lf 135801968418967)) (lf 1810587) (lf 3473729)) (node (node (lf 101165338624136) (lf 117660629778496) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058221) (lf 8560036922513145774088) (lf 12685058221) (lf 12685058221)) (lf 7047258149) (lf 3506559))) (node (node (node (lf 11208417415) (lf 9371909843336049639448) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 1130485979371716622) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 96768029491236) (lf 57729259986953) (lf 57729259986953)) (lf 9224480056519836713138)) (node (node (lf 11745239183) (lf 116558836432926) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 16375832692) (lf 3691421747) (lf 3691421747)) (node (lf 7852433477) (lf 9445777892120896274470) (lf 7852433477) (lf 7852433477)) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 139649654702126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 1044943975603830854) (lf 4362543157) (lf 4362543157)) (lf 6241820749) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 9371900864724097204300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 9445777875628221857800) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 94567664025616)))) (node (node (node (node (lf 1204357) (lf 112159850332176) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 698139315229851656) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 7305739392490930634764) (lf 869299194305118384) (lf 869299194305118384)) (lf 1908841)) (node (node (lf 900803498022609028) (lf 7379508363183486566428) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026184060971) (lf 828747553519894548) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663115) (lf 134152230699056) (lf 1663115) (lf 1663115)) (lf 1144050111280365782)) (node (node (lf 9731956873) (lf 7822284272944942678060) (lf 9731956873) (lf 9731956873)) (node (lf 101716973625493) (lf 882796796832153638) (lf 101716973625493) (lf 101716973625493)) (lf 118211661586583) (lf 3490077)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 76974940848136) (lf 1548459) (lf 1548459)) (lf 15101321431) (lf 3309933))) (node (node (node (lf 9463472261) (lf 6641539518842936737816) (lf 9463472261) (lf 9463472261)) (node (lf 3825606693) (lf 1130512367248523272) (lf 3825606693) (lf 3825606693)) (node (lf 125907571875973) (lf 140747018862606) (lf 125907571875973) (lf 125907571875973)) (lf 7315742797)) (node (node (lf 95118293049483) (lf 112160655638556) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458746023) (lf 1130500273559961622) (lf 131404458746023) (lf 131404458746023)) (node (lf 1958091) (lf 129757942218856) (lf 1958091) (lf 1958091)) (lf 141304358953199)) (node (node (lf 29139004497941) (lf 117659287601196) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 1130512369932877872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510256153) (lf 3457327)) (node (node (lf 1677893641) (lf 1490998) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 127552476479496) (lf 4362575917) (lf 4362575917)) (lf 942183) (lf 3219847))) (node (node (node (lf 1543626759) (lf 7822320290746845429784) (lf 1543626759) (lf 1543626759)) (node (lf 1053937981860438154) (lf 1130494775330652172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430052551) (lf 9002893894868871446548) (lf 14430052551) (lf 14430052551)) (lf 17114718439)) (node (node (lf 7527046286980976582788) (lf 98966650126366) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 16845766704) (lf 3288702993) (lf 3288702993)) (node (lf 1646737) (lf 8560118002699601379364) (lf 1646737) (lf 1646737)) (lf 141304291655872)) (node (node (lf 117108525703317) (lf 105564793733166) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 1153059505665212472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826971) (lf 3178821)) (node (node (lf 1302683) (lf 7822338331533634011208) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 7231916385199915925512) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 828747553117241358) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028745) (lf 129753378816036) (lf 7047028745) (lf 7047028745)) (lf 134706483601589)) (node (node (lf 96217938911367) (lf 1294366) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 17181925504) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 8560172052492199690288) (lf 134704470319301) (lf 134704470319301)) (lf 3326217)) (node (node (lf 47830836387863) (lf 7527136372163099492404) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 1130537660177088582) (lf 106115288719541) (lf 106115288719541)) (lf 6241755165) (lf 3293529)) (node (node (lf 999886538786652302) (lf 139651667968076) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 81373255860236) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 95667175669776)))) (node (node (node (node (lf 80273610948740) (lf 117657408552976) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 16845438984) (lf 126456052375686) (lf 126456052375686)) (node (lf 1153027620231119024) (lf 9076689873965052117004) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15638249700)) (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1130512368053829652) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 134152767569976) (lf 13758980293) (lf 13758980293)) (lf 1144050110474928310)) (node (node (lf 11879456909) (lf 7896107278036934131756) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1044926383417786406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951430) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 7896107283534492270646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 6124958618387998687240) (lf 1564843) (lf 1564843)) (lf 1827031) (lf 3244399))) (node (node (node (lf 10000375941) (lf 7822194189957278826520) (lf 10000375941) (lf 10000375941)) (node (lf 7046897701) (lf 1071941932593037320) (lf 7046897701) (lf 7046897701)) (node (lf 125908377182341) (lf 7305739393590442262542) (lf 125908377182341) (lf 125908377182341)) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781442908838841073806) (lf 1044920335768289302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1630351) (lf 135255768875116) (lf 1630351) (lf 1630351)) (lf 9445881521099733975230)) (node (node (lf 83418980840616371656237074) (lf 139649520484396) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 1130538758212337712) (lf 101717107957927) (lf 101717107957927)) (lf 1549291054011318296) (lf 3424567)) (node (node (lf 101715094462613) (lf 7896125303430559924288) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 140746616209416) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3441021))) (node (node (node (lf 4765048839) (lf 112160387203096) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 882790748511567884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 108861718052886) (lf 14430036103) (lf 14430036103)) (lf 1144045712696983726)) (node (node (lf 87420906365067) (lf 7822320294045380313118) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526737) (lf 13288824902) (lf 97318524526737) (lf 97318524526737)) (node (lf 123158994157712) (lf 9003074047650059616292) (lf 123158994157712) (lf 123158994157712)) (lf 3195139)) (node (node (lf 99516339626117) (lf 7896161322331974303790) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1130531062973005892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056395) (lf 3293509)) (node (node (lf 10478164998020038606860) (lf 9371900862525073948744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 9445525674049088651272) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 86871082516496))) (node (node (node (lf 79791760533807327459983364) (lf 6420241642551826022428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 1130512367651176462) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 96768163708966) (lf 15638012103) (lf 15638012103)) (lf 134706416484532)) (node (node (lf 6420178585566483398790) (lf 7822203208151649861676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 1130504672546062372) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 9445777902016500924472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 7896107282434980642868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897460) (lf 1071984265065775208) (lf 105565532897460) (lf 105565532897460)) (lf 15101304989) (lf 3490145)) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 96766418878476) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 98965710602256)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1130494775062216712) (lf 2617548809) (lf 2617548809)) (node (lf 11953940565911115726917) (lf 91268994875406) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15638233288)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 1098963531162615828) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 127556503011396) (lf 13758931085) (lf 13758931085)) (lf 2056427)) (node (node (lf 1543675923) (lf 7896125292435443646508) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1107976778201088038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553853078) (lf 3178789)) (node (node (lf 7896026205551489900678) (lf 112162400469046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 8707529810309797806088) (lf 1466523) (lf 1466523)) (lf 1826975) (lf 3195253))) (node (node (node (lf 13221666949) (lf 95667712540696) (lf 13221666949) (lf 13221666949)) (node (lf 7046832137) (lf 1107970729612066824) (lf 7046832137) (lf 7046832137)) (node (lf 1026937276696404100) (lf 101165002326036) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 130307833036972)) (node (node (lf 95118293049477) (lf 1277980) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1107970730551590934) (lf 1450033) (lf 1450033)) (node (lf 16040681615) (lf 135256305746036) (lf 16040681615) (lf 16040681615)) (lf 8658083937)) (node (node (lf 86321931657363) (lf 7822239238048180518958) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 1130512370469748792) (lf 101717107859607) (lf 101717107859607)) (lf 1827037) (lf 3506491)) (node (node (lf 84122707067016) (lf 7896161332227578953792) (lf 84122707067016) (lf 84122707067016)) (node (lf 499741) (lf 9002749773083725561864) (lf 499741) (lf 499741)) (lf 133056612319460) (lf 3359103))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 1062934733606715404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 6494001593950499291158) (lf 57729259987013) (lf 57729259987013)) (lf 16443662515)) (node (node (lf 96216999387271) (lf 112160789856286) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318457409680) (lf 15838961772) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309215443) (lf 9445525690541763067942) (lf 16309215443) (lf 16309215443)) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 117659421818926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1098986071620747332) (lf 31339772813337) (lf 31339772813337)) (lf 6510321749) (lf 3227975)) (node (node (lf 990895282651873428) (lf 139651399532616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 8707745983091911983112) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 7527046280379342618640))) (node (node (node (lf 84122371432581) (lf 94568469331996) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 1152999578522574862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490495625) (lf 134151559610406) (lf 13490495625) (lf 13490495625)) (lf 69826975031351)) (node (node (lf 26939175854089) (lf 98967589650476) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 1044925283906158628) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 9076843028238220197958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490065)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 1130538761970434152) (lf 105565532881048) (lf 105565532881048)) (lf 1008927826794610844) (lf 3195235)) (node (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 134149814779916) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15638257863) (lf 100065222246416))))))
set_option maxRecDepth 524288 in
private def p24462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x396631186329caf0a7c6d244a7895210f224cc4a70932156a6ecc50d0ab51c1e38387991bb139562f986449ca717cc2244e518132093a727c1b706f539360268e4086930d141a483a88eff11cc30c433d867a0ea23abc7af0efe16c2287c50f0ead1d463a880769c97189431e4e498682085a723c0210845377637f87148ea337743a84e45804238d2721c6011b5939062fa8505089538fe1fa85a103e109ce1398267075138f66b9875c9c731d8c71c86128dab1b543a74df78c061abc6fb8e3b8b7a195a71cc7710f0d38de6e887829c6b173427384229bb31d84223451f88ea376228ec51d0a92147a719c4d90a3538c627484229c5f18241aac05f08b10d4e1a9839506a938b601781091bf538ae2e9861a9c5319cc17686408def1e9c37b4e27801e002c0cb4e2580160662190c7990e0d0c76190838d0639388e0e5858507c21aac68f81e89c43165c22785169ae301ac6b84e1f829e15ec27d4d7b87e635ea70ec47d187f175430a48fb87660ef447d419f836606bc61f419b833e004c0cd4e1b9c36387463682351929387611c824118d1386e5d78ba9046e2e8a70cccc118ea0bfc624467b8072080233bc84306da25ca320c67b0b6e19da31fc6410b6a18fa70bc56d014a3704318825f1c2b1ee4396c79b0e59384e121829889e313c42ad4e118c4a195a707c095018d383632e86749c1719742ef86749c1303ac00b4e0787d60d32702c5b31c0716d432b4e018daa1e0a6ffc09501ed37f62cb855a9bf702540654df58d361b3234bc66305e51a4e34985bb0d2d351e0e78d470ab5051e0a38df49bf3182c10c47378f561cda6fbc6030d5e1a426fac57b080137ce1408289048e03220f9c3f103e507860e681e09be302540644def8eba1e7e3d7879e9bdb091c00b4deb87ca103a36ac6d50eb611226f4c5f90891379e02b844a8f431e643d04de585d20ea26f1c6070b7d3786303805d0429377e02c8dca9bbb1ebc3754ddb8eb61eb43744dd9806a10fa6ebc5bf0d3a19842ad4dd58bf6185a391c72303f5374e1e883fa9ba31eb43ad4dcf9b9e374463d821b18d93746119822718c9373e6338c89044231da6e6c5fb0c29372e122809901ed37260c2859b03e9033e2d083f50d710336066800d019d34be1f68d2e9b8f1a6c2cc868b0d6d37160e583d902da07a26e1c3d11b3d37061de86310d4936fe1d985630b0636f62d383ff0e931ddc3bc874883e3073c0f84dbb8b261a6c3638a0587d21ae24e4c9c90d8228120b4c1c909d607520b1c163001e05a220cc033082f17841888206811f10641c58416811b023c005808c9b73016c04646d9807e10ea36bc0090db21b5a288c5110ab536de2d386ad1b6b1efc3b94d5585aa35526d9c3f30d7536c62ea84389b5f175c30c46ed8eda1bb26d6c33f042d36ae01e8da984e2177410244f389de13cc2ad4da78c02085a6d2c60104290a9e04c82a701ed368e2ff84589b430ba41a74d9f87660ffa6cecd0b115e029444046bb8d361aea6cdc041002d358626c855a8f471104263843e8f2715e42ad4001800a00046b047018f5e1c0236fc7ad0f25143e36f87a2896712b4259850f0ab536662f180410879365e3b887569ac304e46b085348e431ebc3904d6b8a0614d2392c4e9109d1b8e3718724813b074c04e429b853a0a6c1d4476d8f321db2389cd6b0e251c7625b84b505711b9e38e85a70dce1dea6c4cd890e25365632182b89b271dcc2d34d918d360864303860b0d75363e30582169b1b04840cb4d138aee344a6c5c3cb03bd36263e087729b0f05640a380169b0b050c0a980169b0716f433a4d81848a0ae20efc57b03bd35fe2bc84f89afb35b42d341f38b3e073c07a81f29ad307346b44d7b8d36167432a86b89af3183410c4753878a1052379c7530f4e1bca6b3c1cd1acd35de3aa87038f321c0a3c6c7a70f1935d632e86729ac335843804d738f5e1d426b8c60d042d35be37f87748e571ed43954d6d8f661dd26b5c7c10f6135a62be8d67878a0782391c7570ee21c8a6b2c3c31a99358e29a87511ac31ebc3b54d158afa345235ac69b0d69357e3a887af0f09251e1ea83df128d1ede39987ab0f6d357612282b48c3f16cc348461d8c3a16cc30f4d5b9a1e1eea6acc09f0c5a35326abc6030d2135561e1840e9aa70dd468c4d5186ae353e1ce82bc9a9b09141424d4b831606fa69ac3cf1a69352669d83fc8e171d1437fc7b50e151b963a481030dca1bfa6a3c12903e1351606181fd050d350e096866909f535061748d3f848a0f1c1d44d3d839215c40ea4d3b8f661d1269cc3c9029a100269bc1e103ba0f240b24d3585ce0cc2699c5710d4534c60aa81c69a5f073c0c181f09a5b1f241fd874b8dce1d2a3bec6d50efa16c2397c79b0e5d34ae1f983e50d9534a609080169a4f073c0f94d2589b213ea3d9c7b50f65348e3a18d218f821c4a68fc7c70e371de438d47bf8f821efa68ec09f0509346e1c6834e9a330f042074d178f7e1f043a14d15839a0314689c3cb03c134461e883b103920b0c1ff80a10e92075c687c6e50e1d34360e480a103ae040c37dc70b0f6a1bea685cd0b1246028c3f34d0b8142029c40841df839a053c0ef4d098b7a16e40e781f1030a100e0c18694880307340ef438188060e042004d07839215941d881d49a0b072c2c383d303d1340e31583a30ab5) (q (ReplayFast.packedGroup 6 0xc127b6c3e90d8e10527b5c15b08013da616c8f6787ca10527b2c5771d553d8e33f86aa9ec3163c2d64567876a159c053813503b11cf62f08202892b1ee439e84949ebf02e40f04f5d84fe092431c4f5b807e385a7acc5bd0c7134661f1836f1a313d5e01e82009eab05ac33e83509ea7175c1014f518aee359a7a7c203040216cc00582149e9b15dc0f04f4b87c60dcc2094f49814a034c1628f4783d6040e0818f458dfa1c627a1c5d71e8300cc1024e9d88f63a723bfc5d50efd34a60308d288247048c179421980c6086279fc5d70c2d108e27684229a07018c6814f3d806e36fc0b34f3b803a11ac718443f8bc610fa793c03d1e4d3ce62cd8d269e6f178c0208ef89e6b085438782169b5b019c6d64f33807a178418a82069e6300ec21d4f2f8bc6010422046298c52093a790c29f1e413cb6090830f02c910fe020843e9e5711c474a4f298baa11f474a4f1780823bea74ac03b1d2913062ea8f16897b12f42604f278bae3c961878206891312243154f2385d20d42790c11105bd3c7e22d861c9d6f3adc3744f1d80ce3bea78dcf191d1216cc1038205060e099414d83a90676084278cc26d061a080278bc47308793c5630682149e2709941d442a3854610141714f11803603ec787c0471ca6376c03b4279861a09e2786c05d01153c2e1e481da9e1317841034f0785d20fac1a84f058a7e146a30dc5ff0c353c0e0bf812a9e03016c0dc808a9dff00cc02e8efa9dfb175c1024dfd89b237f213cc27904013bee30085d71df3085c10a82070e1e081277bc5e3040d3bd61e1840f1de70e5c1424ef1806a11fc0444eef8bc60812776c26f04093bae0d38ee98896141c3ad46d7823e024c01186d69dcf016c0dc80848daf1b5c2254ee580660802771c02b023e00247384ee18dc21d942264edf80ba021276ec0350902022276dc14d079215f42004ed98da61b2420386ba9daf205c40c82b18a46204a10cc2b10c0e0862681c2b11a05112e02a844a9dab196c71a86810e761d52769c373081d3b460298e53052a399a767c60b04293b362948816849b09342df4ecb8f0a184a71ece3d1ca53b262dc86389abf357c3094ec787ce1052379c5cb0126009c12c80a90de61082762c86d1d8714a44fe47b587ce1ed2760c5fb0edd3afe1f783a89d7b10341724ebb8bb61102189c31309ed3ae62b984f89d6f37446f44eb58b42349a211c5cd08453ace1c583568db71b6c06a4eb1806a3abe2ea843c9d5b17f430d4eab878a1002754c3e703d93a9e1f681ec9d4b0bac0954ea380ba0222750c57d03b91b6e37b86da8dab17b436a4e9f80ba343274ec05f1b453a6e245809c9d332bec57e855a9aa30fac6a84e9791a20d744674e5f8b3e07ba70bc5db087936fe05580169a6f16546934d358aee0772686c2a11a07181c10a47c18b3e0fd469340098e0600220cec199033a0fb43dac59f1a4d1eae30684588f53176431c479b834e397a0b4c56502d11e663628dbe8f03073469b47798776343227ac60309e91dde1de8e168ee31a7c681476f8ba2185a0eac1c903a907ae0e581ea83af07240eb41d9839207623a6c35b1a6907a60e581e883cf072c0f3473f88d21cfa388c74d0e211d063bc87768dc31d0437046ef8e821bba3b3c7710edd1d8e3b887628e7b1e6c3b346fd8f361bf2399c7ab0e651b763da86dc8e6b1f0439a473b8f321ea22d8c7810b610e2639e83888dbb1cec1c440098dba002236dc6db00111b8637080089ccb07347324e5380a6394a726c4651c9937a602b8de89b93073c6e44d5587ca3552502c69b140936be3008dae854f018c1534d13839a344a095c1d10255199e34e86668d671a6c35946b78d361ada35cc69b0d71076e0e681da83bb07340ee41e3839a078a315c69f0c5507be0e781ee83eb073c0fa41ed839e07b2699c3bf1a65363e0338d8e9cef167473b45158c121452721c0671c85395e0318e569b8f0fbc6e340cf8d36033a6bcc06b1af13a5624f843c9d230e741cb834e9d0f136428b4db9821a36e26f0c17b002d035e06b80169a83017414f82148513123c2ad428385060e3c144473f80563a1a253c5db094d1c3e1f58d40855f1c3c1c487790e7d0aa602e8de10c0e0aa41578e909d27017472447278e821c9a734c5411cd13a4610b8337866e0ea2741c6031d0538062f68e009b1f0d2c6c746d78dae1d72747c28b01a93a361a08e8b8c16084a744c217042a0cdc14d4e878b8a38c2742c70b07f113d671d868e89e313d42784e838d5e1a3a740c5ed089139fe07680168897141c2254e7d868235c273dc33f1ae1025e04b855a9c93182c7244e798c4e156a73bc6551b6539ce08f81a702ed37660dd8e728a27144c6ec44c18982156a28ac0690a2a11626dbc57909f5001e00380d48f5f16146db47a58be2188c34087570f491e2e3d7878a8f5b121c2ad47a78b9a13b433646f58f5a1bd23cbc7a70f2d39d612c85cb09263962739c03101151ce63e08739071139c608f81a709d200ac09c4e6f835e13ac29a4e6d9cce394a3b4c0770dde1d043b284468eb71d6c3d687690a6939ae0da808a8a0300c404244fd89fa15042804e698a7e145a733c0d50dee1d7a732c57b03b9398e2e98e618bfa185a61fc601090230fa72fc02b09d2047c21181770e9e1c163d687049cbb154428b44a78076129a72dc28b0c89) (ReplayFast.packedGroup 6 0x74c3c787df0fc6366c13f87908fc712d443d846d08ce1f8a43dca2d08be28a23efc78f08de1f7c43d8acc8fbf1e3c56683a303a20e640e98d9b0fbe28a422f8a2d096e0ae41138f1514391e462ed879091fb024c07e8ed08f1f2b340e881d30f1e1f7c5148d9b10f708cc50c47e3896a2d423efc23f15991e4624e8e4a8f1f2b3411f823d0b8a282451280270466089c50c8a1d0f1e1cfc71a8a0f1e6628ea3c7ce49147e17ac6af47718c4a378a189c1d1039a151c2aa81610626057a379c04d009601245968b091cf62ab2285c24104722c9c7928af28837127421e4255959a2b7c1c883a3050a3fd420d850b142a095401a8ad50a8e156401a84ab04b22c02276cad708be2b6a12aca09006a00cc0188255149608cc52d84ed0bf6120c71544ed948e292c52b83910a8e0e7c2aa8a61063e13fc276450b9492106c7fa850b0de61dc411f84b914f11dc611f877116aa01043c4c23115fd1dc608084610be11bce25a823f16cd142e118850a8dc717ec70e450b8a1601bc7fc841b0bae3752285c23b083617ec12c8f3f0a1517c624986f28a170e441d182850a9e155457a8e431c922a9c582851b0a1224c220dc39107460a142ac854f0732151c1cf85550ee2246415a841b046208fc11d86e30a162c0c5bb85f1168d1b8e1cf85551496296c52985f18bae180472486e28a17151c2ac8ff50a9e15543b883a30732246415a841b046208fc11d85f109560ae400c8391050a04042858789092629323c4c25901ce1f7a285c50b16aa172c73a849308c219663c78d970841142e2f982590c4618042858af51676175c2e58e750b7e1e2432c877c8a1718041cf85551c86392428585d70dc716fc7f786668a17153c22185550a422be45538b050926142c48f45f1873e15540208aff0f222bd220dc3a30732246415a85470a9e15642aa87711fea0e7c2f886e30836297c119822f146228943c8c6010baa39242df866708fa38aa371c5f1141224645718623051628a473a87890dbe39547ff45f187460e6448c82b901ce3fd401982550a8e156401a84ab07220e8c142839912320ad457181cd0a9e15542f88a5f14ae08cc1178b5516763a4c7218b631566146c284887d123e028c3f145f187460e6448c8ff5006609542a38559006a12ac0188623056a0a2c00c8391050a153c2aa85f1149639d43c486df0c8a17cc38e8e988be30e442a3839f0aaa08cc11785f10926296c52384830c0238ac53084fb063e13b627682ff11f917c62e58623039a21ec31987890f1e1e4436f8d970dc6191421281fb0bce17c409a8217151e0d045514fff87460e6438e8a2c9fef00cc5624a5f94be010401a8a1894bf28a40198af8949b12dc5a8491994be28547fb8a4d14be040412a839107460a143f2811b099e12dc56b846512313fde52f8a4d149608c45044a5f94be29227f9c1d3039e3fda52fc5470ab23fd401a84ab07220e8c1428a4d04aa00d452f8b0115f1297e01a8233043624842498b551b4a2c3a526c5470ab2074c0e88d9b09563fd4019839107460a1452f8a09044a293410a8601047e296a52fc25914be2c06249892094bf28a41128b0f042a180411f8b5484ab09547f98a5e84ab095412c8b009ffb074c0e784cb01ed3fee1e983fc9ff33fe410d823114393fe6578822514313fde08780f69feb07440e980169fe7095c5254ff18a0a1d6c7204f378c1a01ac79b4fef8622080a7f6c0a703ad3fae296880a9fd3176c2ec84f69fcf1b142b18d490d493f960c68191002d3f8e12582b89fc30fb42cd819303e13f7e2b28fce9fbb0fb40c181ec9fb7166c0c281ee9fb3166c0c281f0870715947e782639ade169a12ec263070609727ebc7bf1a420f847d981eb0c8603442624fd58cfa05ac7114fcf877602840eb4cd3875e0b0c7e74cc5977a334c1168cc49fa7165c22b84c48577195415bc2bb072e0ada7e8c14f1cc93df61e48f7c9f9f090c12f4fb58d163ed27e6c97906b626627e5c14f09f13f260c481c49f8f15dc69c4fc59a2e1aaa7e1c3e90d8e3eea7e0c243058a1dda7dfc4e102553ef601880889f770f041ba84129f73018c1084fb78a2a1eac1a74fb583160d427d9c3e10b1a1ab27d8c5930b590c0e39983029f5f16645024fad891e02727d3c3e505b2103a7bec14d03b538ee0968f7c9b2b0f947d347318b7638ea394c66302450bee0688d9484b71ce4394825a85330bec14c471b8b3a281217dc71b0e61076617d81d89f5715cc7b04fa9817635a27d3c2d91aa537062b68dc0860b19ac18240db891e036a703c20f1c0d3e961ea86aa9f470d9c6e94ed387c63b4a7cec3b90cd61a8a7c2c3cb0172076c09f814b1ebe150c03c80171bda3e14086809c816f02dc7ce4fa1848a0b5c073865507e60ae27cfc6010c293e76056801681b7036c04e4f9b9a761a927ccc5771ee93e562bb8f949f2f05ac0df4f959a26100401b80af027e005a182c3b9060a1a8a7c9c7370e2d3e462ef843c9f1f181c1094f8d80c60ae27c5c4dd02553e1605c81db050a09fc0a58f849f130a147c3c27f1f0b17741034f83877e15c431686a49f03053418d4f6787860b547b34f7f89b214627bec66906353dee05c81da9ef3018c00b4f7788ae062428e4f598b6e3d627bac5910b593dce2ca8d2e9ee30f843558d1f03d53dbe33f89fc8f6f04bc0ea43058f6e))) (q (ReplayFast.packedGroup 6 0x1554730851b06ae28fc196850913510026022800902e236ac57841718ba207442a78555039e39840db81710626002c0cc8f9f0a2d0026004817188fa1872024c0411b51002602285470aaa13e451480090ba2185c2dd8672801300240228a0f005628742e88a3b0b9a38d43a787550f42398451f85f70cb61e9c3be82ff0c422bd450c4009808a116c22e861b1459001e56f804503a2073c3a8800703ee17746d48271007a3fbc005801904060bd40048e5514be28c45078a3b0b8a11a471884e90eaa1c0c3b687a11ce21e9c509865b147e0d0c0cb81a1034635aa004cadf000e1774138820305ea1d447f78da9008200f400c800b007207dc022854f0aaa294c00f8e490a3600240bb804914f2299453e8a7308de05c47224177956e2acc5408abf02ee2aea024c0490a122df45b18aa30b8a3cec0b8cd771ce101260b88aa30092298a0b8c04709fa073c13e8a99153e2a4c523846f0bd639142738ed501261d6447181710dc109f60248a5b14c2295c0bbc46f1c8a044632d850e809306a402380fb01263b8c5aa8b5f08de39bc37680768013006452f8a0f1412284c5068e71023e024c0278008800f001c57d401f80c60442003c04515f22894003800b00c629ac00f80f901f609f452d401f8ea2011457c8a53154e2894003806b16ce141c2328aff003e06a40248768800f1d440228af914a62a9c5128aff003e06a4024854f0aaa39245be851b094a001c374807708b611943d58b66800f14240d480491ba21bd43828e4d16ce360c6b8828b053e0c8c535800702ed12960228af9144a073407c8a9d14d603ec52d8277094a0332529c1d10a9e15540e780671b1e0cfc73d8517034104460888a9c944b08e45624751808a1d445128aa9162d28965128acd14611d460228ad71b5209c401e8039001600640208d0d1e4228540228ad714de2c2c02387511682296c5aa846b0366024c07d80771e1e1ba45b386f51d1e360a3a8c04708de09045478a53167606bc39f80fb0ea12b5e56b8a31143a08ac5124b0b968e09045bb4a6f94f209045374af195e2286450e821d144909f60e681d304f92c0e58d821f16052c1e583821f16452be65878af91461143e28787a694d729e411c8a6a954f2adc11c8aa695f7011450a4af584e218ea56bcad715f52bc657a823504522bc257acb0b043e2bd258bcb4104722bd2554c24115512c3e5878b17043e2bfa587c22d04722bc257dcb41045a2c2a57cca1d0442286256bc24104522c5a566c23704822862554ca31046a2bfa552c18b03812a760e981cf053e03da42ec1b5010909f613b80c680f7177413e8204808b21740228a89159101160228ad10446087403d491f923e08dc1158af0923f2bd41108b0a90bb01145688adb046e08f403dcac514da2b32022c54f0aaa01140d181bb0372217403d8e49153a146c5448aa90f5613b45528ad7150a2b545748055123d2aa60e881d30102005a544c5d1149901ee03d8a878906187242ec05900ba017c42e807b960201ec5368ac490bb153c2ac8a86808b15642a7804510ba2be402c805d00be016c5548aad044e2a2257cc85d04aa00bc7fa4a89956e2a1e76084c490bb29b402281d1039e2a9402d8199032e0d0c19f8ac510ba01ea536c0331b51217630e854f0aaa11ec28b461b8ba2186a022ca6d011a0114018803508f2153c2aa816b0a32151c27c885d15ad29b6022800b005e046412a407b9592088456d4045808a045408c825500f6017430e8b0090bb2a1442e8ad4808b106c0b5854f0a8e1554046808508b6120c23c804500b2017428c831309f22a2454385dd1b52081413e8a6d16aa2a6442e8b6694db17bc1138a6d14a22cb436b8a8c950f15542a384f90a9e05ac28c8a8715f221745b3822115f52be657c822116a92a1e54c8221150d2a262aa854709f2153c0b5851916262c3c544885d8a0e13a40d3885ca00337342624fff87460e440e681d30192033401c82809ffb11842244ff7822a00bc0444ff383a2074c03580169f3f17fc30b4f3f80ce0cfc1084f15861e13ea768c58d03d53956564822d15b5392e40c881f0d862012715c571077e1a9259ccb39044a2c8a6cdcd2307f9365e59884671659360e0358f149a171d141fc4b519a161f52580cacd15b6089c5644a6994d22c2411f8b1694d308941168b30949308ec585478f801204e230cc255159a292407e810114d2016450a44ed89da2d442318b548837176c01a847f083509563c78ff504aa2b341198ff684ab2b6c3c782550ab20e8c2a783990ba2120c30c85fb0c0217fc15a8ff309892b8e01881c0953b07440e98035002d28de5ad87e3168e108c7f78b848fc72c0c5a38f2715391e4611d8b408f1f1e3c56d8791159a09541d183910ba21f8c13f8ae30c2e28dc0e981d11b360e8c1cc86010bfe17f47fa8a1d056a00f41498a0f147e28b4514854f0a8e155428b84f909d214144ab4ae384aa17445668225159229363008616923f13a47f847e38f2209543f184c70ba20e8c1cc891f1f3e0ad2525c3910732103a48fc79104aa1f8c26385d11ffa186c2ac854f0989246616187e490f7360c31d47e38c7e09523efc1d3039e133c07b479184aa1e443ef85d11c9617ec26386148fbf1e3c56d47918f1e2b6c12a8391074609fc2fd85dd0c4a185426386388f1f09541d181d10722) (q (ReplayFast.packedGroup 6 0x338c5e68235199136b62cf81f11b5a349a747c23718c908561a8860b042a018c0f64e858c061cc43484e7f805e09fa738c3e9082539be0338d0c9cdb01846e54e6180ba085a72ac0110191392e27586a286630fc469f416d82da0cc2579c57b15e538ee7468e3a9c8b3a2c71dcd790422019c28e4e35978208845f34e31879e0d8c1fe4e1f8da6326a59dc5a107ea2cea704c39d063d37e61d986a29beb1a2c35d4de19bea2bba6e1c6d1193536d62cb87aa95330f1c54c83169b670dc45524dad82f630c26d5c0cf0b420fd425c8d269b2f2d6c19a4d9187620cd209ec05900c206fa09bc18908a61472001c13d000604da68fcd1f03d136065048f5503d135de2a08551095535ae37f82d10e8a0ffa17dcfb305f63b426a4c1850f4118ae32a862a9637163458d4d3783023782669c05901112a3e0a08151002d03160628a8e986b02fc00b4c3382820544618c0f11c112e6e0e381c100b602225ccc4d91c3d03ce1ee81ea81df03cc73f40e981de03a25cbc1fd02a20c7255bc0d307ba2ada5c4c20b18f12e166ad8d3296fb07f46f84b7780ce08525b3c5a11a5d2d8e339831a96bf05140ab801696b71c2c1ff4b5583061e825a3cd2307fd2d0618e8a4909f92cee6c880631d6903a607480169673050400b450f8a1e108a596c319063600f4102462b87e62bd412280f50f42363c15e448d891a18aa547c57d03c51a263448a8e8cc30ad459682b88a1b1a6c6d9855b0c1219842868694849b09341d44b3180723bf2596c063042d2c9e38583808eef0b443bb4b2387e6360258fc2ed07512c6e06981ea962f16dc2d986949627019c6c84b0f878e0c1c7894b0b80761102584c6610b7d2c1e02e8210960b1af46bd4b0385c2324a57fc2e519252bee21384fc95f30c1c1d44af58b420fd435d4af382b6078a328c6510b7d2b161658dc2951f1a142df4a0d8af62832244c631151d09261248488957f0f3c6a44abb8e960ff255bc58b03d52ace1718c92955b03446934777876637043bb87bd070e1d2c1ff4aa98e5a334a553c16b03812a8e01c8eec94af0f2452b4a9f82e6162c0f44a9d8ae23f3a54cc39d050d2a4e1418287048a0b8a547c0a504bd2a361e4840095130f747a44a3f8f123e1209cca3b147d00a601481388bef11bc2fb427d88d609f2540c3b31fcd29f60298e6c8a3f17a428f49198596246253cc04d1ff929ce1f78fb494df13647e545f181fa17c2535c58d1ee129961e48f808f6f0edc3db4a63805638c2514c3bb145128262c68a0891c70f6c4714621877e18822f5c05f0bd529862b48f9c8eff17fc3bf4a5f88d63912211c02b0845296e1e58f5e94af15ec7b54279807209e2529c3e71a6d19162f982950c461912528c3c503bd1e862cf87a0949301047774a4789023ac23d5c06b0f5528fe2d080cf0db634bc3018694946f0f8469087bf146d28ee1f38fd8946f163450481e90cfa05ac28d4a2d8ac2169a514c56f1fd928962b78e851fd928662ca85ac942715bc1fe870b1fd9283e6cc84a704fd283620081e1012a361a0acc15903c528261f086aa93530efc2b886ff0f66075471d8d3291c716247b147e38ad63f3a3d3c58d1a421efc0f4832b0d550cd62b783348f430fc407a81f48f23182428684588f1f0f2c7ca478981723df23b7c6d31af51da60b68d048ea31b4c067419383263a9a392c1eb1e8a0412382c3c903bd1bd604980230f1d1bce2c5816f03d11bb62cf86e981ca349a370cdb50d551b6e2d083f50d6d1aa63a485a68ccf060c1f6834c8c7b0ad415c80951ef118862b881d68c37018c6fc43858afa078219ac0a303ad0cce19a8385066504e627582ff027117de2e28d5f1c8917ae23c8ff68b9b177413d82048a3f1704309450b9d3a165c23d85d50a3e3ac4252c57909b21eb2224c579090e37f21abc357089208fc1168c30889330d41128c3286af2e5c5cc8227173506660e881d303310c4e27389d484fb06bc39241998072005a0bbc5c508410446238801b893a3662003cadf000e044457d8a6902ee01ec12a806b02222bec0bb807b04aa29a4031801a82ef05dc598823915e505de11f878880372bec2ac854f098a1894088839f0aaa29a430381771b5a066411f823116ce29e455b8aff009a03fc2ee807b04aa296c005801b0126378c103830f06222a64333811f1d1a0a2c36d4199822205dc6cb8aad165a2cc437982390bda2bcc22485dd00f61d9412a861914a21bbc005801b00ee142c0d28a8c82ef05dc120823f164d05de3c88b30822304443b786010bf617440228a15033216e40bb861d0a9e3b64269863882ef011450a876f0c020e642fd85b907222ce420a83990a9e1aec0bb807b0c32174430e863909a613547254199833229245844199844a08a4593407b807201ea0bbc045151200220b8c3a307323a347c68e4880331c746c140099ff22c24579821f1441001e56f80450ab2153c1cc85470aaa001c2e880091512044400c86430d7605c457886170bfe145c0fb8b0703320e642a786430d762c7c0bb8b1283ef10343654199843e3a6458281778a0a1aa450041718ba209c43b785b90c7a131c30e41118ba2398200ccec1151200242e88b1b16062e2410f82291b5209c40248b470fc600641018b5b1fde0bd42358b85022228da004c5d1149a01140048a13143a17442a78399073e) (ReplayFast.packedGroup 6 0x245451488a0967300dc59c50a58dfe28a2851c5db08712c2e2ed8b0aa14300c459c808aa11f423c46a4ebf81fe03f45c74d8980be33860198088999f36240f44cc38066334a57cc30d15f12eee34d82e91d7d2ee65dd824104562ee25ddcbbb1986087411a8bb89987338410f8bda9777333c66182291775421e8438865213f148c4305089a112271a84ec14102a203ba704c5d70ba637cc1418281006e382284dc52f0a66275263ec1850a311f7626c8dfd095a14623edc7db0fb90a4614a829118f942663a085a6a12f3fac40948f58b463b5a3f5c5870b4d1f763ee88f5059e1faa3edc2d30fb5401e1d990071bf14256419852f11cd23ae475852311cd0e1605d8384a127161c1e9908aa123270429689b2a11f0d84468508d909a14bc4e0508b8dce07aa844c523138140462a884c496c7219429388528cbb0c6c32e901116c5421e294852f13e51f6e16382cd0fb54216165908385a223e23eec2c905821f7217dc7bf1a42091416b83eb05f542060728fdaa0ff004c0058166a0fb03947ee470b94521c2c809507b87da1bb283cc0e50f8141de16d8752a0eb0f8c20a4e8d826a0c042b54e039baa17ec7014e4f9c9e413a374c59f07ce1ba2359ce8d1f1e1aca839c2e720a141c633d8f5703b505b61ec816ca0df178433a4a6f8af629ba836c57b03c141ae1e28e70a017417c8055069817e419e0a581daa0cb0de464d434786860de2093c347024d393e36d83c5135a0fd42d081f106861f0406781cd0d36049c1d4809904e6393c0ed4c2197ee2e9c07d8c20a0c706e40f8503d87d240f2830c0330109417e00a801301ed2c26584855aa0bb167425a8a0485e70bcc1d44127824e1a5a82dc211160e019c0de50538afa052c8294d2d9a5a238a6e9cd3b1ba541660c48059038903161e580c482b315ec1e580bf02b1415e069872496370f7c58d4b8986ba2e22819c3eb206541562cb8a36a0a703040ee4fed87661a926ebc57b1bf91c5e6188fed002d18263048dd682db1c5c39b816ca0a3090c1da86dca09f0f14763416d85ce0d7c0b6502d8b2e40b2826c0bf03c51aee2ee86388d130fbc2ce86890c921aea32fc65f0ce9412e1eb82e7055d1a262ce85bf0d12193c35d46658cca1384179504988f2021a823c015001e0322822c0150191365e69087bf05f505e63648f6682eb0ec46cb400582f200140ba50438ad6356c5304abb85fa2aea820c4b903d940fe01780c88caf16cc32b503d87861052372c68b1ced0e26372838086070c0c1c4503b8cba1a426fac3ef1be917fe2ff85be85fb0efc17e42ab89ba136c179409985560262707c0371c1d21ee2ec887aa06b09fc2ee9034a07309146a68281007240de2eb8206a06b00cc10350339a421efc6c0839d05f540c60c58d3d8b2e38ca17ec6ff0f6634f417e8d328ad70edc2b5813503a940be2b8813506093c261e783fc9ab30efc2b886ff0f66356217dc3e105f52a7e1ec8a9e9def16cc33a4d598c42356435247339d163e3c35d470d80823bda180c70d0e660c0266fc00f0026021264ac0391e11194666f8c948c97192c328502d898a113c26b425f875e097a815c62709890c6618d803d063140a6008800b0195409e2c683e103d11e9e1f087a6a04b00bc7514ed187c23b42811c43302ba35fa27fc5790956154427f50218ca600cc18b4fef9fde0af25e6c22b17991e8651e86a1146903d62d080f50f42195473b901f9e42131c28a42b78c86034415b45bd8b7a16e434a501d89b2406e2138d7ea033182c34a4f9384963eb270ac5990d750cbe7c9832e8ca70c5c808820484c33854130463b8bba18ea326c64d0ca616fa80bc4d90af2109c27b4d61842e019c1594b1f8d3a2c7a10bc21705712e8e2bc8d608c532ebc5d282211745026604c8628a02b13842ad5013875e0ffa6c0c58d07c2360212ecdc11c2a09726c0cd210f7e3602808c3170bc20c6a807c67d0a410976052863104b9299653283951f750a663218298a01b0f5436083fea01701840cb500980b20212803cd3b07fd40161f38d26a00718243484bc78b3e34ba5e2c60b0d212e165c28a9c97732f145dc8237178d3ff62a9854509f13a9e7538ba918f208b464a46fb8df6041a7fccdff001637c272acf63005e39527f7cd7109893fb60c08e5e99bf088463c42178ca6085c1594ccd830e381a5ebcbd719be087c6664f85878e0c1c7c24e7f878e07f473f49ad87ce104a1b2c36513593f9e303865690d717f443586908a97152c7e5c0af01393ed66188e5e9f3f0efc69e448d891a16fa7cec6c9011d3e5632a82bc8cc3195473b860b0cc13e36174834c97870b241058bc29f0b09ac1d44f8183e201846934f79878e055c05f81da9ee31ec43df88e2991b31dc610829719193dae34d86c89ec700bc0424f5f986207b27aacf45144e08f45194f498a7e150c2624f4594462ca41208b329e43121c2624f1380b6065a787cdd50c2e17f435d4eef805e021a71ace351799290e5a78b810482290a776c7c311c53b6602c8ed901091ad630b8dd50bfa1ad2771c05901123b6600680f69dab389c02d808489c7138c2ad4eb58c861c6a68fc58b07c2238c0b98d1e9d633ac411a822918c93ac65d2821d17453a9e753822b04522eba753cc7b04822e92592ca4304522c92435c5b70c2d0d961b2886a842b060c10a86669d33)))) (q (q (ReplayFast.packedGroup 6 0x1a6c1508fe69e4b28d431d8a229e3f00f47924f1589921b2272cc65b0ef92e365a2824114692de608c808c94f308b458e4a778aa6151427b854d088619f428b8b2b0c122cd23c6c5d70a8a154c30b85fd0b6213dc3c68b65171a139c4fb478d8a9a110c2a985fd0a2e14144fe47278aa6151427b854d0886145c5c18b590c1232da308ca5f0e9e374453c4111874a0e4c088460989ce181628289f28b631a747998ffd0ce5014634f863880933c7c56e804900a22b642338a1680a301240198051206e1c342d8910516d1044608a81190509014602880590a9a012434f85570d3a16c43028b690bae04442df460580a2012402e8b15045618122d8c4630b611816024845b0a8a154c8829109087e106478a45b195ba014402c804908b6155c2a685d7200104462fd84c480a3116c0198089074a155c0288ff7021e0272028c03308b6022c0d1808900920e941c9839b0742154c00b811d02323fdc087811105ea428409581b902fa408410b828520b6106c2d88b1514b229dc5a98a9700a2446a2d8c45d16222cac1118b3c8093116c02485b11b12046422d8727009216c4019805f011636241d2855707360e842a985eb096a043c15c809d1b06005c08890a1028204ac71781b9099636648834111874a0e4c10082070bba0a12024c727223211bc5ab85e30e1a3afc58c860500922dd408885c90f1a2dea302d11922222922088c46f22321c9c5ab91010c0a2de42a685450d3e155c1d385e30c122dfc75f8b190bce116c21f870d02222dd4311878d0c222dea3c6c31104522d0a308c4e505ea196c336877d0f3916c688c8a330c221c9c51585e31d7e287c8808605147215342a2869f0aae0e9c3048a410bce116c02091191466044472c8a350f1a188c2d8865b147a105c1158a269cb344043028a391b32124452482510222396451a5121816e036a393c46922390836393820ca23f0e942ab83931b1217ac0458119013a0a1400b81410401447688c8adc94f70bd404581a3074a155c087811514f6297404e8051002e428408e8a9b223713a437a51198bae17fa75fc69f0d3a3afa88bca3d09ee0c4a88ac69d0d36182c3474f2d807a3cb2889ca350eae18bc20f50038d3a1a6c8014e478b8a11b4723506f8d3a0c4483751118bc644447958a5ca2230e941c9809f02220a127e6cfcd136517fe34f869d0bfd3806233804b1c011086249842095c32b8431dc69f04e218ea2c4c6c10b11443e2eb869f0d3a16fa886c39b0d36103c365510b8a321a4a884c463167d441e1d2839b056a0e841a78b6516222cf45958b5d06520a4c4a1510588c611a45a95103967e015c58651018d3e1a742f185bea1ff106c65b50fd88362d1287dc5c50b862d8287cc43f09a63cba670c05d19c143de2ef8d24a1eb1b0c7d2480f8c62203a340c3c503b517d628285f50d0143ce2eb8271040543c6187867a98cb18a411c822d18c93a663d58e75895a37f264ac3d30b0e36f20b4c7450dfe1ecc0b48d328b2b16541f381f08f27121c3c944258b9e10923cfc31119291dae77485070b5e14d4336879f0ed539ae02d80311cd52f0674c8229043a2f02598c26f1661379e2fc8de68cb3124c01386591ce943be6348c79043e2ea2876c02d03f53f165ad8d068b130f542c48fc51e05426684c8fa4a1d71b0c4c349e3925218c44f150e987ba034c2c38724a1cf163c7bf50e5a0fe3ef2414c8571076029c414486990be21a429688509fd7334c2624fe98b0a3faa391c57909ed109639184249a4b15cc6924e799fd218e434f8e788f6f3e7c6ee81e88de71edc6ee86f2a1c70fa436450e18aca1f5286fc3b703a929961ba8a64a04b044c81250dd878a26b250cc5731431436e2e98a4c9f2703b47c94fd78746001c3168391050916362c68fd68daf014c36b4fb780d23eda86cc3db1279435e2c288f2a1ab0f541e883cf1289434e41e8529126143461de86a2a19f0eec0eb4885918628a443a4141828222126adc5850b0e1f6268ecd5b1b8126a64d48621073a3472079c0d301e540462cb85188a93152480850cd85d20682865c06908b1031e008800b018d333e66785a69d7f18342df4c218b0e098a5f6c7750b4d2e566108ebf172a04045f64b0ba0520782254c8710a662782246c4a916150bb61ce82ed091943266c785169c6f147c71b8a78a18f16146de50c5876236f2861c5b308b1426684c87c69fd71b842d34e5d9cba13127aac015001e032a5bec3c705022df41424f4587aa1eba6f5cf551e89194e0318fea85d70f046f54149801e0bac0a4865295e70f2457950b3a166202a860cba7191208b463b4a138776284a7aacf55047608fc5a150bf8b0a169a85ec3b103ad42ee2b0855f136940362b0855f12a53c0e1d9900c910b13847814877910a21e41658876910b0b4416288849fd73ee47678f22901b15842af880c9f1b062c7c649bd9b3210e436c85df063920267f590b31011228e33f89c6900f228c4de80a3100d1fa63f487f10586201a85cc5650ac2157c4554a2587760b345124a019402148c4fd44e385d60e8417684e2a16f0ecc7fd50b58b0e1b9c0f350b38a661f3a858c5dd1e813c0e1758f02a15f0f4c1ff4b6396c614a429989d88ca3194463450ad949213e418a84f6a157003400580f69d9b3b343e750a98b3a2bd41fa851503e1429e3ba86ff1376) (q (ReplayFast.packedGroup 6 0x39046f7866c80a33c7c6db401984fa012400c862d00a210842fa8b6916ae28cc2e585b10bd6297420f45f58bae446451784831e86373408885f516d91086028801904fa01242108b5316d2172c2eb85f71e4e41bc54b8b6f08461d3c30b85e70bf617f45b68b710c4639622fbc27d167e17dc8874605967e17de300822916291086028911c83ef1a6c0fb405180a210822f0c05b10b9108613e8ad9083f12d457240518c1e10842fb86051bd6108430280510bee17a400c841f0bc235cc3178241167a2d2c39f8f33152118be00c842100a218142f485f7083e17846b9824114be2cf22f0c5e90c461e5411682410c762c3220fc0190b8201247658a2b0032170402485450aa635cc0138a0b04de2a8c2f08a3d09ce13dc20f460580a217dc2f480190c46170402486050f0a1e0c6b986df159e41bc31d8633145628f40138423141618bc508463b9cb6360a319d06f1ae600642e08049045a2c4458e80270846293c545862f84de43c2308c65b0ead181600c85c1214117de00c85c104fa01242a285530b622d4c597851f0f0a35cc013873f14b22a5c1378f330cf642b45b784e7083f107c31889288beb00cc32185570a9a3faa2d8c5af159d108600c862d00a21084019805f08f236240878111223e430c1024421884208fc515442180a200642e0862d00921964210823f14161e7c51e85e90092139c7238a41044e39f450f4421857e183c6f5405184fa2b6200cc27d009200645a98b6b0bba18ec597805116d216c45178033040e0bd411e8b3f08320c3c5b78421152d16c60288b690c7608fc59740518c762cbc2ee8051150e28bc1128b15098e36ba00cd11900322d5c5ba85dd0c763afc5998b19044a28cc019805f08f2362453d820680332b8400c45af88f204646c44019874a0e6c00c8acf044e2b2a287c62f0ef910862e284230a1e35cc2d78eca86271a7c35d4027804e108213ec78d0886012434e85b1090a17d45ab8a33009a0c4c2f08f331ffa2a6c33c827d035e13a418881c31fe22d0c5bf82291b1e2c62189c78d0bea2d5c2d88443090a01242a2855309ee0c4c5bd45f58bda16c402485f5145608b411f8b1116563f9c31d8b5d16b2147c3c18dd11c9a112c5b28d8f156917d62fa85ed0f1a110c2d884850d3a17dc30285e11e660c447fe86788c0b1e342d88443090a17b42fa85f70b8a01242a2855309ee18142ee863b1e3e184451e8a111abe108a308c23f06262cd2302c5530a8a13dc3c685b1088612140248605062628f411f8b348c0b17b42d886051706184451a46058aa6151427b878d0b62110c24286330c0a29e451e46338aa6151427b878d088612140248fe70c660c4c51e46338aa6151427b85ed0092181471b8b868c0b012418945f79bd6289c31d8b8d0c0a17dc5a546058092155c2a285e11e662a8c7fe8a910956181452a45f58f1a110c2d884850092155c2a28359048208f46f58a2b1e4a18ec2fa85e11e662a8c7fe8a110956282c302c4e90926273a2faca2b088612142a28553222d16c62d885f4800306c428280011fe117d63c68add0aa6151427b803300920e941cd85ed21f617d45b0860508962af431989831dce2c7408c8227166918ce2fa80490bda154c2a284f721f62d84302844b157a00cc5a5822b047a2c7459a8d8f0c76046474f8b831dbe18cc5c3460580921d743b18d730f0e298c5508605169608ac11e8b1d166a18ec74f8b830a3e2e1a302cf1f061e44142ee81111ead17d62a9854509ee110c2a687270bea18140b585070a321e2c02485ed08961d8c3c38553088615340b585190d3a0e6c34d83a1069a1a64301873b0456089c5a48b290a3e18ec5a2473b961a2c4427391108c0b1c9c2a9854509ee181436acacb04562b4a304caab04562ac2302c033009218143048aab00ae089c5578119220a2a0c36a873e8c1300cc02d81b91dce133c0454605956a2c44773822702322caa2fac7270aa6151427b85f50c0a139c2758ab5152a40040dc8f2c8c0b1c9c2fa854d0886154c28b854509ee00cc304860515822c84773822702322cda304c54d0886154c28b854509ee18244f9822b0a0a2c822fac5530bda151427b804908961d8439d85f509ce29122facb651622196c19685f48e4f43ec2f685530a8a13dc0248ab90e4e112c3b0873b148a139c2758b65152a196c2fa83230656398459e85b31e3d2916283854d0886154c28b89f28e4f153422185530a8a13dc87d8ab90a2e00cc1d2839b0e4e260c56085050f15260e02e8ee7067e043c08c8217160d1e2e4f9866b09ce13ac4c1830f15291c9e2a684430aa6151427b90fb1572145c0248609047a299c31d8e9f148a1c9c3b187870a3e1e2a304c54d0886154c28b8b4d0c122cf2533ca77166d29162a684430aa6145c2a284f7006618ec08c8e9f0e4e3b7c319878b971618245ae4633a1f600cc02483930742147c72986230f0a1e2c53381b50636081c10085b304a209bc6a08633148a124c53a4a6787360e841a88a67053e2c1a55cc5ed00923a4c3058d8f1c72112c558823d155e3a7c6a08ab91ca6299a71cc5ed009238e2888c1ab1dd12d3e5a786a11689441e30583410d214416019830f0376337c0b250a18092184a723c5c50cb6184c3c28d731c8e444a2d8c5e10b61297632c8a5ca0b704646705001962208ac59e4fe78d3e) (ReplayFast.packedGroup 6 0x295254dcd211a092a5e37f87b31f3e350c3514a958aee3ec2548c64f0c9216fa19fc33f160d09ee135827b07510cae195832719b90ca6631832918bd0966040807d002d02a612c80a894f3025401b8d2894eb349c27fc38b03c10c7618e8a4909fd29c61688b271f9d1bd67cf86f50c41289e2c78e868543181c150833704251a3e34a8bbb0d1d043e0878cd2943700f477d46d5806a10ea1d2cecf06a208420fbc1f713b9095e2d186c883ef2bbc0fb8a790daa095c0008463152e11bc12b8001152a08dc50d425780020e941cd8af72212289c2348a91167a2ca453a84b5096e1c7487e8257169229c414a88f8952f08dc57e4a9587264434548c7ab1ae22de408c818b15c63a8a36aca7903ee1b52513c46f144d2a2e1ad8f089507153434d85532006442a53ec69d0a8a154c33a86410bbe13e253dc6411c1613e24bdc2d7011117fe2ea85fe915322a44bd904313ad07de53c81f7000208cc56341f7959e07dc5774a798c3a2b7253bd0510e8929d600083a5072609fc25387a294cf04547774a638b661a3a52ec1251a8e0e2c2004a598762159461081d689ef136427b4a55958a348c58d4a4f87d23852522c39d071e0c5a521c09314f9290605a8dbe8ee317743b841998332095251ec00f1c490ce60e38339037d28e68608a39175e089463d4a39847e089c5d24a3386ce0b341c04a2f86e23c1a515c3ed03060dc47914a1f81c63f72508c24505ae0ae2505c3ad1415184669087bf1a0a184487a4a0b86d20ff219dc3b106750a46068829093e70f9416a8d5c93c3320465d829718590a461488c8c93b738d410f823919cd18be3178c7493b306e428e49cf878a3b4a32cc5cb0cb11e8e1d287a2932f0dcc6aa49838d863d12432c3db0f5d21761e883fe90a70f0c7b647a380020a023d0c20d0ec91e7e3648f688f3b0eec12c81d68f2b0f14207416f82de31723c6c565076232523c5c563076632523bec6c51bf11de685287748ecf15943bc46f387ba1bca3abc36f08251cee1ee90568e4f000477c46bb8d9232e234fc3f51fb11a662308bae8cf7332c6638225177d19e669d8a608cdb166c63e46578106071a31dc3b31c6118ce174836f07c60d32317cbb7043e320a308c16b0c1719f428e46099d6243ba302c7750f6629822fdc58521e917de16a8d648beb163c28c45e787ce3ce22e0c37505d5109629f8400805b00b421245b18b0e0f64667450f9a3a28a2210c3711f19107e1e0841486770f541fe433786760cda1d0c1151ec50c6e02e8dd8804f172c01343138626315c2848caa8627141c2828c5a84fb09f462084e7188909f627584e9194106ce27c8f9109f5044624085d51b99012631286570c71006602080011fe63cda000c019083e11c4088827d0636006438681b31e6644042f1804100921e8c17a84e5048208ac5088a2f143e00043058a40822309f400c870d03660c445248041009215341cd83a108fe106c0888cc319c23624044843f00b63dfc1a6860903ea27644cc817311b509f6189801914920104024854d0d3609f423f841b02224474044843f00b6276c4f08f7f1ed61afc4ec8b730a0e2b0a13ec31b00321c340d983112202178c210850f22323afc13e8a328a1f28bc3028b6888430064210843f08fa2b72210c31b00321c340d98f3322020bd402484e50a1e11f454d8a3300021082287c31b0626006488080490d36276c4f086bf1ed62e043008b248637006438681b306223ccc88080491522143c513831b035e2d0c88c85fd0c0211f43028b4d220610fc2728ff08a1f006438681b3062244042f38a490082012423f841b022202346c48089087e068c59f805b09ca3ba4558431b80321c340d983110bc6289c18d8b3f1d7e143a18dc1b31e66006438683111522289c0d785e300921a7c34e804d06362d347268ff10ec613943c38f2f045a12745868b8d1bc6147c5a4431b8366006438683110b624402189c0190e1a06cc1888f332202012487c84e50992366423f847d08e20c4c2e08a91168a2d0c5138b3f035e01347f8831b1699170627285a305ea17041208a11145e28d40d880010a6e29043b386030f0e147c51c45c1953628cc5b481b1009a3fc4210cb7f0c1609f61148b18836700640d985e31e3e15142a984fb00821e8a0d9c019036601042f187a283670064880870d05ea0124272842108fe11f423881b3144e2d0c5a58b3f0b86013413e8b4d0b63182c287c22d16190c6e301860b16922c34700851e83670064210847d08fe44040d9860b15ba09041158a1e83670064210847108fa11fc386839307420c6c0aa81b30a1e37aa0d9c54d0aa6145c5198b6916fe06cc28288648a1f0afc00c8421084e11c423f84e5048215342a98517003244042f3870d05ea3c9451e8a41145e170432d85050cda27a4287879c88430064386839307420c6c0aa85e3149201241d2869b1b32006c74a828516f216c421085f504821e8478a8a428beb2d2c34d8f15169d16c600c870d07260e8418d81551492006c1d285e31d2a0a145bc84e52202179c02491190bf617f42d88a27167e2d145a48b4d0c4639343ae8b4b0b9218422d8c3a1073617f4300834f0b6215342a98517143e290451783290a0a265a2d8c6010bfa1814114804d164206cc7f8442187260e8418d8155168628cc0d98852883f01244ee427d8cb6))) (q (ReplayFast.packedGroup 6 0xa8e0b08bb515d22bac2858475008232ca0b0c01902c232cc1518c731e4e3264574803f0852316c5a38416885300640b08cb3054631cc7938c9915d205ac1148c811436018c260441784523202151c1611966087c1518c8082c310a400c8161008208b46408417195617b422d85e308e23c7c7978067193213948888c5a82c30584214c23918e5058624d849f008210a4213822d190201bc00c803f08e23c7c0098067038a1e040b0447188e208fc6484471803200fc57482410472326459e8c72882f11c40204051891e13c2020c019008232640288c73047208845da831b190101462f18f1e8083006401f8241046e08ac5da8c7319022d3c2f1843f02aa081a00ec5ed008232aa00cc01d19662ba40288bb5003232ac20b8c73169608b46404417803a32cc02880a984722ed2020c5ef0bd2320465d806b1a1900660288bb5003a32cc00c82411931006600e8cb30bda311c0288bb508de00646488ae9047231cc0208417197e13ac775822d18b632040338b3c80a3014463980a91956007465984730032324411b8c990b861d8c3c3822119023a7c65d851f21fd170e00e8cb30bda00d42258c5b08fe3c02054c019192200d423a80a888e700d400c8c91003a32cc22d8463195602a602f81190111014600c8c91003a32cc02884630125014600c8c9100a2024e2d78caa80a3007465985ed0bc600646488aa3180200d4623847f0232043c0448c2d00b61b5c62d4019812611fc00e8cb3012602a463985e3087e366400c80510c0d00660548c73087e13942398cab003a32cc2318019185a024c02c85e3008213bc65f85c30c8a3c04103808b18b60bd40d1876a8c8b32cc303c23d1931024e0498bb488e72da400cc01918e602a600e8233196500662f18041003a32cc5748093176a02a402e80190e4e32ac3038053197611cc22d8e8111fa1d7c600879700f6191465b44739b32132c67040a9803a32cc1138c808127007411f8cb2803b2ba4575877f19220074655850b176a2dc45758ae90a162ed40358473015100763bf8c91003a30b46238f2908fa30040118093148e36645da80a9846231ca049cf291802024c07e847d0baa124424e8cb701521bc436f8dcd0c8a32ea3bfc01d185a17546238ae915d61dfc5da850b006a12046e68cab1976014c2f98f290232300404480230126016c62d8313023e3b823bfc01d188e06bc61685d51e5211f46e6877f180232ec65584651e211306037877f00da0a8e3008e1c803b311c260800b00c20164032806318b62ed46558c81034a00745b58c73044a324477e903716ba11941518ddb1bcd13065758ae916da31cc2398cab169232040208c4716de2ed400e81af08ca2dcc6488efd206e3adc151c04b15d208a403b8c9901f20a8c5874473808211cc6d184c1089210fa5b9cb6d18e62dbc5da8ae916922dc61128c8096df0104240810e96db2dac6408e57192211f41188bb5006a043a5b5c21b1922043410f8bb4821b01640868edc96d312dc6164b6584822ed23c1c47f067f116c6518479195617b408c8b6119023a7c65d833f193208dc6398a6d196e147c3c287831ae6374439f844b188e178462d433f9d3e32ec2f68b650062311c39f874f1ba2112c7298c5b185a0a7c19f4b659dbe3b9c0d181bb18b63ba42748c4696c317b4110822b18e632640198a6d08323b9c65b8cbf18b6139c2258ee90eba069c6b98c47004e0c3c600826f1dc92d76030806506252d5e26d8792893307342cc84d9093229ba5a9c3730d2513fe0f781ed0a7e13fa5a7c0331e19014620c80508ee30fac1c682ef05e202dc3b84b4d87621d0c3a28d210dfe34140d381d484f7000413d4b4b80023cda50dc00114350cc60e783309513161c5444b4980023c5a5a3c0011e392d160008efa8bc300c42f04ac38b362b0a27bc57309ed173e2e790ec8ba7174c7064b4380023bfa3d1c3930f45092631a82488cc30fcc33044e3873e138a59fc0011f0912261de8488961f00045874b3d80023c6a57cc00115f12cde1ac8bb8966b166456086b69667136455840c5829e0312597c38b0dd92cae1f983a896533b4414a8fb285230a446468c290526307a48fc91f15b5040e0518102964f0ec47e24b25875e2b72590c3d516412c8e3ba8a2c866b0edc19a4b218d86431a081cabd01a6040a58ec1b90a351df62068c828e5b161c6e246ad8ac61df21fcc2c307f10ade76882b71f650cb62c286ac8657158c80343298e5a0cac1948c6086570cb41958cd88e5b33a41958c628acf1efc39c828f0d590abe15785668cf711fc27e43878cf60e1c66d821f17a90fee6258c4d044e314a1c3c23104362f2a12fc7b90f7a1cb43a5825f070e0fea314cc650c5231ec10f8c6c963712cc72e4b19896a147258ac6dd1a152c4607d8bb6961b02bc61a480f901e1f9257ecd7113e52bde008800b01912b966cd81e895c70ba47034ae187a20b0c3854add87a60b2c5a380f295b3190c3d74ad381ca397a567c3f101c607b2565c6311571294e1e285771e9a294c2004ac78b3e2b166938f8114192b0e270818d0a352b0634386830b7d294e2ca8a7914a52af62c380f295730ecc7cd83fe956b0ec40508d6b219d2ac62279010856709141594771848a284416b82b3856635343b8827e955f12d428b4aab8b261b1c1f486b6954319545914a558d82) (q (ReplayFast.packedGroup 6 0x121c2be8c31046a0e6c1c981f11a52100211ac1cd14ba156a119c2cb1b79086e2b090be84270ebc590415f802e057c0b280af20d9083668a84d684130f2c0f042038ad20d740eec2e7060904ce1ca8d4e8263158c2d3405780ae1e846f4412f826204bc4118135109d04be0978133114904c64478841026225d20d6c625205506960848f6282ef076c0ee838b02c314fc0f84117875a2c82089ccc50226339410f8be2822708e41108bc882230f241c2410d86ce289205dc0bb0afa167c0728a7481b32f046718cd1043e2f72054cc75196a08846414093843a339a045ccf719c60884668407b93b638d4664822d19a901de362878a80d7161c56e404d82d6403a023c7c1008312e43a8403d8ac61b1455c402b985e2c446014029949200f427e402789e210dc7fa401d9ae2432200cc019194600a465984690039008621281f0803b008465b8027003a2ed2013c02b190200a46598ae915d608fc1208239192232640238c72803b00740148cb30032009c6398233067e3242013c021196e00ac640805d003a009c65d802919662ba45758a6d00f6177401990b11922300410387270b9a09ac11e860d193232ac59f833711fa2c1c1568c2c805700a4659822d0442089c5da8c7314da3242013c0291966009c648802b190208b41108bb514da31ca015c027192200a46598ae915d600ac0238e9f015231ca013c02919662ba4575823f044e08cc11e8bb5190231cc64c80330b9a0aa2010c029196600646518021192208fc1138233047a2ed46408c731932009c60085f10cb230b46818cba804f106465f805d003a2ba45758279055232ec01384791955009e0148cb30bd2006465183a1034606e42738ee918b5008600e8019005232cc0108c81045a009a010c01d003200a4659802118e608e4013c33f1769008600e802b0032328c0148cb30b8a2ba40108d0d197617a459e80391802357c013402b805232cc64c878316c900860148cb30032328c5748aeb0022002c031805d00d630b45da8cab0482326478c802104de099460082a10056009a010cf190402081418385b30b6a0a6c109824f066d007600c8ca3005232cc2e28ae915d601045da8021047e09041168239192232646408c73003a011c65b86130f0a35cc0bb80270922300401c826f022e40a459e40478bba09c46d48203001a002c18683071d120a6c2dc824f066e084200ec029003a32ca020c041190200a4659804d18e608dc64c831b188e08cc6488e9f1976011c65585ed0032328c39f874f1ba2112c7298c5b185a06e46dc404d808e0104640802919660064019905b192208f464c84191e020c6c18984fd04fa14744e94047808e3244026804119021eac2818db500ba00646518029196617146b88d830646022c044818b206228bc0738c5b0a3630b402784e10f36005c6238f3d1f2501360148cb3006608cc6394047808232043d585030c1a36d402e8019194600a465985c5204a35046b88d83185a0c8c7c98047188e01340198c73046e326473d8c5b009e1e6a026c05d1e1a005c0c5804b85de3efa023c0311cd6005c092851a808300a4659804118e6089c64880930032328c0208c73005232cc1138c9114da32dc0238c01004e1d3c6e88033045632647808c5b0bde112a023c0291966089c6488019194617ac0898b61195501060148221196500ae71e8cba805300a45438bb480530064651846b005200ac648402980522dc2015c0291902010464c802b1e4e087c639402b8052320400c8ca3008e32dc2e58c471e761d3c6e8804b043e31cc5988c01004206bc3ac86ef00ee03ec0158c2c808f010464c80291902012c00c8ca30042087c1128c7319223c9c03d90f304e2311c60082f5062213a40d78cbf09fa108c3aa87590e061bbc0018077014203e441b837505c901060148416805712dc6f48caa80532a1c5da802b18e600a411a8c98805300ac63980d9150e2ed40208c471c86043486d8c5b0eaa32fc08f8703005100ae0158a87176a2ba40238c91020203fc6008c2d0072018c5a2404780562a1c5da8e57166230b407d8c00805703645438bb50032328c0208c4700560134616804702221d64377846b00ed0446543810d1769013606c8a87176a00646518041188e00ac25b8cab08c2013403b86eb1ae6108c86d8cbe81b32a1c5da8041188e06b40d28c991c86316a020c0410c0204445da861d08ee0c4c7218b7701b23262088c0410a06120c74e8e6b062501060208111176a120c18d41118032328c7218c5b021a1d543b690db197e11ac0d484e70a69043600c8ca321b6297c65f40418c3a010423b8caa81b32ba45758235047631cc648803d1dfa40dc14e83091a7d01060208bb5009a116c64c80191946111c3ae8d7314be08d465f8f3318e5010602e80311b4a0a2c0208e6b0242178422d847b002e03e406c8cab012230b40298e67088d010602e8da50c0239841f58f0706a2120c018805d0c0239841778017073a36945748b4318e600646518ea3011603643b8804119563a748188f3d01b50106221845d0a3a25dc0fc8916803305845da80411966006461f8c80803300640208cb302c22ed424082a31956082402b85f91cd6316c189821b1922043408889e116f206ec2268c990eca0c9c106421b80320104659821b18e63c9c1118c98808305845da847f0081) (ReplayFast.packedGroup 6 0x79a4bbc8130cd61fda09ec13d00ca0f2c50689a6843f113c09ec1911a2a04f410f909714de0564220cf911731079e0c89096827b03441e5813d043e079c537857b029e05645cc81e31c1602bc3ce851c83cf34540c881e70b3619b469781851352137426f84e10a3a02bc34882590881079e6ad87d712ee19f428e816b03ce1e8640987150f661e824d4c66d0a8208224bbca6b103d087e0c883cb061e087c0308a0c843f1364808413d8b461b340c88977015e02fc10f89a902821e7409e44418b6617f422084849353295c4d3c191061d25de7be8af3061f25d4409421f96be01640318bb7190608a464d830f043e31d231ac6370c6a16fa46ec8dd002d25d629787ce92df40dc38684848dd71bac151491787aa23f61ef90d8897b30c427084bd202123a62d184d68e4710c439148dd9bda3a6a452c54301391e1680887850a9121262a4901084670eb411947a5875a2a2a3cec1890f391e1632189828f07165c2c285a31e8a424c2d387730c86034451b855120591dc6848844f0ed5198658681e2843721c429789fa83cb062428c805f037d0646503819104361e0c0f285631ef21dc20f2cd15079607942ae855f0ac2082420080af13ca13643c28d8683cb0f2c3d281650b2e079451b86608f07086c0c8878314ae42323c1c3cb0f061e9626c857b028e0564200815f0f0b115c2cb90111faa145a3c1cd1502ca212482a877284371e0c2b18191043613743b8c1e50cc2165c2c38a370c22150427084570f091dae2cb81e5202215442c686618ee608f210dcd150796077c85d821b1da2409c068816b07c24244227901115b215220b2c3cb0a8213841048401017e059232dc05f209117263df8a090d5a3fb485b865b0b921e9c3d2421b8e2a34843d98773043626d4530896e8323064447981910ed6198452b90948cc3235468a83d511c219844198a0b119d064604b88a50ed61dc40c88fe106f2168c3668c9b10860d8c4b64771914a3f843b585a305ea0de417a86cd0c82326c66083690ee1229645280978796051c0ac8c31012d22963b5908c911f0ecc5904849843626d4297884890c3157c2b088dc8ed734543b588d511e623842b090bf0ef61d2c1698f028c0b18142d3484f9f1e3a2c52748418cd6233a411c54108011e8653087f68f3b05fc00b479b8d7e23ca3c9c25909091e1e00b82591f911e1600b80af04111e0e26e8d3902823df42a080af002e06242da477f8d7e20723bcc6bf10dd1dc63358860812f056404b419188f63de47da8c3103223f946f68624893b11ec24e476b89ba1d223b2c065002d1d267ec83951fb60614075871706a23efa333c5870dce2af2329c37f1b010cc66018277192508ee1d8823a83070ba41b883311fba060c1f686530ccd19863a4821a8a9727fc7b789a68693091433041ed87660bf47fd40e98692198c80c402187e209141e584dd004207b40748d370a96349a010c17b027e00823b1c3b703ad1d6602d81a08e9f00d40e347278c5a35da322c3d50c8913761e5906888671a6c2d0879309ba2d5c1fa84328e0702bc2a087171a6e04aa2e0c2d50b81198632a866113e51bc62b185a71ada37022f7c6ff135108d62cf90530afa08d472f85ef14e91bbe6ee8fde8dd709045e645d78c12175c753426d84ca09b41d445d78bae3c3a36fc14d03811b5e0a580bf0d011a9e06180ee8d1f01cc3924489858a090c24446599e621b6469a464587a22582312c48f1f95184e1d9856305962c82109c2d10425181e58f868e80d70ecc03542f194b21e3407e90928567353413f82b305e209ea038c0d307ba01c416487248c033ee410880671d5117c63638a9482c33de469c8f7d029a15040578d3702c20e54095871682db05b46e245ef816234da100c3d11b7900a6100873d005117b62b887090f621e7471545e98ee628b22f1c7791459177652090668b9b0fbc345849a8b97112426381f68b8b177c21c45c38c922cd2239c4d920a910ce2188433152211cc7af901f15e90c6e1e8831a886f15e421b449b8b3a126a260c3e70b3613042f341f58b363f940fa40c18162030400b45b588ae404229ac16b1efd14863a4863a8a3f2cbc0ef42798cd60d6c13c413d812a06fc09e802f002d142e0a681411efa29040c4839b80f206fa04bc59b09b215ec0e681ef1a4e29d47f2839b012d08d6075823489ff0f2c7bd44bb8d1612ec6fa44c194f207c225dc4bb0a4112767bc8c3089371b4c35b44819b820b0c6e9447b89c206340a28ea488f305f40c38a4088ef13fc06bc0dd01ad11d61f38dac83db0fc407481ec88e71e4c26e8c3088e3361c7324461878a0f9c562444d8d860ff2225c7c1098642a2221c58f1c6510de2438dfd09b2074c0e884290312115c7bf44299b0a005c21984f8884b1424504442383ee156a20cc43d09ed105e0b58ad2867f1a9c191833e87431a4c00c435f887610e400590c286a304fc38b433f8d2619fc00c432785d20dc4539431b859605d2188c083037d0c3626f8a9086131b1c2d643078b363dfa182c9c90d8a2724156c6bf13990aa61ea8243075e2c52151ccf717ce08a467342a19a421efc594429d84360a6e6b7833484f30ecc55f8df884d709ac1af836312e509ae421835b1099093e24e90a2847f16142c388e8847b169c2c2858711e508ee5ad81d680d71b1403542358b3e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c44443ef80da0fbc21a84c7217110d621a84c707dd10d603684350b4e161c43a443580da169c2c288c1085701b431581c287df01b41a5c8a70a5a22da191c24915810c86165885c8637159417842798b0a4262135c5b11325088e07687d683db1dd43bd874b03d906562c285a711fa1b82002c503000a139426c815f032a068c111845b089e2ac40c58cad0eb6049a111c1950b2e07dc21b88e8841b00d470b41c39036272c4f688bf063625920cac4d90b46182c5778aed02b211244748057889e32b422d83231c422ac41a1834b1936320c2fc80570516088c5594127888e37a42228053190617cc6178219197903162d181f715da112426b400580da168c0628005032a057c09384c7030a070c03d4127a1c21f5c2c381270b4d06560029096824f1dd437f88130faa15ac3fb4117a0861f4a076c5870b4e16c43b98a9b0ff100de01b80ed08be1a62076cca708da2eb201bcc9d193e119c5d54005800a131c002815f0c8201b408b8cc103ea09e465680ed0b2e1464270851d0ac6031401b8167024e06fc62481c100b213ac3c283771b8e27ea01bc6411982137c2b18037041a329431a845d09ce1a1c346823d07662654454819111ad045e076859704f2146426f85550aa6150428e8005032a12f42638116832b165c3e08f210326355a08bc0c51a9203b42cb82790a32137c28e867d00da00142b181950d0e09ac84887a1212214b44bf811713f509e6002815f0c8203b4062806d089e115422b832104f2049e0b3812719a606fa13cc44f03ee115c243859700aa128c13c4321998200dc65284e7064216dc30a8cb508d22752190c0c3180618d425b8c2f096a03ec1248bb70b7e2a1c01985e484d709ac3d0909084d722a413589470f9242443a58d9e841b030c01b8d76832b18d406181951aee12e41064279980609e425b8c2e84f303f407d8c93176e25ec171426b915216144a386aa832b35240ca8dc8841b092421a85be832b0e2c1cb82e3050903b6002815f0ac603140c5817f031206143208cc103ea06543ce812701da11320cac6411982030c60184c702d604bc7e68c9b037206dc5db8c4901f613ac85a88d680ab074480a4037806a00fc0df4005818a068c0368503217223a422d844f02be0654191818b1b8e2ac42708cad18ba015400284470ed61d841908e731892059c01b808118062edc40380fb2125070e2cb8d2e800b001402a8706832b057c47480c500da070c55884e106ee065203dcab109be15542a98541089e14741048bc51aae1a442a485fd097a03ac040807a8413033c1fa9040838742e40b5818506ee326c84781c31af616c44d887831321070e2268440832b07140e0808102cd01ee2cb842b1e5e01ea0afc5a30da504be29689a30b62239a062c12f098e01b40af8fe1018a42e410d908d0f064252015caf700c2016c015412f80da03140b185a30d9e3124097852d0a66217a0afc0c50b4605661bc826b1b85049e46e80b3002d03162d1865e80db0f2c093806d09b215ec0ac80c5029e079c0f180af012f1e74558406d812e01b41f7868b0b46126a0a3c69b048a2caa05fc3cb002e2c340af406d812e049c34f80bf041a113c0a3814d1a2a20340ca8ab10a82198403e81c30b32168c369876f0d6601b406884b90d720f3422987d6832b02fc04b81270d3e3454406816b0fae16c43ff415f8296078a0a3c0bf0ac61ffc402881304f21fda093c0970976073434d859909b215ec2ad8159017e0f2c52b814708020824305815f08ae0654135837921663dfc710812700b6019c3588273175231e41128c848f270fd424d420d8b46083225dc0bf061d114e2c3908a8857146426b84e10f2506560ca8599097502fe04b8599079602fc2bd8159134e0314537814f1732079c21581e3015e1e747198f7f1c1a114c33049a7812e02fc2d18a570cbf1b4c305cdc70cbe09ae305826b132125b641f852f12b51f3603588e68f4f210447345df8596231a05fc0bf0b46025c3b7869f0ac611042d1876f0da6113617182d31925110646a85870b4e1dcc6908abd129d02fe04b85a30da6371c84685df017e4254035876f089902fe04b85a30da6371c84685df0c160fd406786db0d0618ac54887a1089a0f4401e862d08f607fc05f84408bbf423404b85a30da6371c3d390950b0e158c2d3876f0ef61d2c2ef47a7a11a025c2d186d31b8e18ac3d0837d05c633aa3d0c2cb12c9182e135860a8cbf371c83246118da63302305c84706d225b22efc3810596250c31d883e889b250c1b1883e83eb25cc33589c0817f02bc05f8c3103e911061e58a9283230f543b9877b0f4e1d2c226413d86c21f32032c51d043e01945868208812f345404b813d02b206440f3c44114dd064604b8191216504f60f38097827a0f2c305857b02b2025c537814f1732177c0f180af0f3a1844705865f026e3efc586461182b20f2c2bd814f03c602bc3ce8b9902821984337825908a604dc03691070385025e30581590af606441e580971ab6295c0a3840102be114c40287d70f9e1fdc1e98a0b0e86184440f4097812e182e09e8191061e3f6c3eb881f13521e84227881f0c16269a3d0c81f02d61e8481349a9889e04f40c8830f1fb6269c33e81371cd219824d3c7d70ac6388c0b5876a8cc30f2c0a681410cc1087e2a08f04827b0f2c09e81df043e) (q (ReplayFast.packedGroup 6 0x120c0408259043a37b41378fac82c736140e340c38b46165c0b184b9018605947dc40c382c612e42cb85a3018605966fa86c88187123400183c30b46030c12b837b0006101c0b184b1097201142638597091a1af42d1816503e22ccc26f845082cb293c1e1900b031a12740fe82f11b9e088c0ae823e82c7168c364848d00060f0c1f4840f008a131c2f386bd031e34643458e2109b205940b1864100aa0ab20c7c4c70d7a10bc1bd816b1daa2e540cb8a5709be063c84a448d8b46000c204840d008a165c24684b90d92293c6fa861b0bae016424190610439123612b80450b2e000c204840d0a2239142468df48a23165c2eb8483043a418402d8435085d13ee22785411e9237dc71044e18592259226fc5390ac2157c806886100e2215225ec56312b2199c47244bb831610d2251c3d908a512864a1866711a11156333883288a34254333896c861b11442fe851c849316646fa40559e5e088c75d8df2808b168c36480550972165c0018183008a37d430e81c39c8a28e2097c03306ea276410380b38b6e187a02ac0030786011402a808d1da6165c2d184d7090e02cc2628df713b2030e871840e8167135c24385970d7a07dc2f584551b1212d430c828304921b2431b84a11612293a02ac0450d7a07dc5ca859700060f0c2d1861d09ae121c06180b30946015400b84571472391403383e30a3a0d0420740458006011409781839dc628ec046412f8b461b2400180450972165c30e840d149e37d430d8ea6808b168c36484bb0b46000c26b84870b2e1af40fb812f0c6e128402281830ab60c34527412f8006168c26b85970d7a07dc25d808d086e401468a861d0812103415f8093038643940e08aa5162604bc32841c38b2e070c79086af0a3a178402d8ff71531070e02f81c2825f158c046806f21ca0704552816b1d2e04bc2c3873b12a1070e7de81c28977168c36480030b46135c204840d0b2e175c6c18e451e421236737843488bf137c348408789b211342238086889b00d401884f8888f016c02f8f7e887f165c21b44358b2e37d43458b18885f113c28e8ab11bee15220c7c6670b62250a025c18f009500ae015895a866330ac64780ff17650c8e53d84fa832f389c57b819685e3166c0e7869b15ea15fc28842ada172425413e866712b106362cb81f1031a30c204ed09b01390a961cb841485471afc4ef428b875201b434b851a832f41140cb42859ff242ac7c4421d8ca208741158e8e843b31b410e8c7a846f08ac641409384ca09bc6c4843f006635dc74d879d2021022e0458093045608dc664426b85461bac5ee822d19c508fe73184fc8127024c66a4091811a08fc0488778847f1df465a822d176d08f616a824507863e1c2fb419f833e2e740d88ba88463179c0014223807610bc07641ad8b663b220cac55500d904f62618afc81db3d74141409d8b4621a2048c52f0a661afc4eb407ba022115c6f6406d8aa619941d44057802e2c3404e4053848e1892015c23f0b4e1dcc6908abd11c9005636289ca800b1b14156400393961b140018803000a00ac0af800509b2000c2b1805311a623a42c385a700ae2ac43b9816b1a4216c455e80151af624f2029c59b0006057c002856309b207cc7f088e9089e145c33e8dab032a2732002c00300f6001402985a300da07cc6f0815f15da1c3c6bd8003217208f43b98d2111aa00540b587711399014e00188050006014c03dc4c72121014e0af88e900da42e400180050b46423403d8440802b409c135400382be00540018053098e0052029caef15da112484b40158b4601b40028003002a057c474813d051609142278cad0a06116c5778aed0e1e049c3af86f700a61d743908d7b03e6165c870809109b23dfc710816b0cfa03b209ec5030006057c474845b000a00545778aed0e1e113c65681270ebe1e5c6bd8245051601b487083c7057e04f40a082230cfa06b465e85f3046232e413b827106623e4c5218259185e0a7c31742318c4609e432341ad9aae0a9458f40d5878e3512048c2450122165c57783c705ea15fc06a81ff0c72189c17881ac81ab094463a827f0b9e12346524091992607f473f8c7504622eda029c3c705020a145be81fd019230bc048805301a90bc602a80ee8387115c1784015802a168c6f081c30006165c191436d82aa4072191c437062b131c84b4015800a000c0e180150b460c54368401589220bd412890b3061e25d480b8427002a407218ac00302be371c09e4223889e438428e816b030a062c11140ed84f203b43ec413d86fa326c1b6813c85e302246c4802f1531060e3578322827719c4391411d89b2145c0348e328007060c001802b8b461b4c011caef15da112200ac315194a00b463a40038b4601b40c181c303e6378400286d315da1c3c2d186d311d2116c2b184d909ca0bd4281844f156232b4093875d0e0200540d18155189210d400140158056389c0cb8d8d002a047462480c91806008c09d82f10146237a0e1c06d038510ae2d1876e830710ac0c184458aca10d617888ee885707cc2158fe121aa060c1d884350f420ffa21ac18313ee0ec40b4442b8b46011a0c1c06d03060fbe263834a830701b40c183ef0ee6348421590b911821e0c43a442b8b461dbc4458abd10e9060e2d1806d03e610d421586d1156501ee22781850cda01ec2a98182886b) (ReplayFast.packedGroup 6 0xd5a024c4870b2e21b40398a2314422e8c84d402b8056131c012402b80060afc0248a3b00e200ac15188ef12ca01d4874402b804a121c2cb800300f6060c0158e9f1b061312015c02b000601ec0c18597009200940fb84370c3a01140458271012500ae001807b004a0124022859703ee10dc2b1807114760dd40dd864118923304275802a80f7000c0228049078601ec0428f4b1c89021630e826a80f718741b98cb5176e3914116877c80e3009402485970d3610dc4fb80658a5a2772029c03713b90126022804900a601c4062822280a7000c02283c307ce104c0018025011a01242f38073039e014c50b844880a7000c30e804501223f847dc4049811a165c001861d008a0f0c1f48dc70d720ab4427841306f607fc3144025812e014c227807b008a000c012808f078610541f18e3b07ce0e5c0248faf06ea0a140328a39025e373a029c07b008a000c012808f078610541f18e3b010a01247d78183078610541f1805280f7165c0428003004a01141e1841507ce01247d7809701ee113c7a484c51092123c0c4817f017e01ea07bc097008a000c012808f078610541f18e3b010a0e5c0248faf00a606e44248d890bd609fa04bc0850006009402283c3082a0f9c0248faf00e102160018045004a023c0428375009232f464983c3082a0f8c1f383cd072e38ec6418293012e034414281df201a114c4644097985e03f407f8c03176e17ac0dc8848810b01140128c9300060f0c20a83e307ce023c0248e3b1906021476c8225176d021661780fd01fe300c5db85eb1daa2122029c2a300ea1afc029407b8f362594164810280a725a45e189b0805b14cc4a8402580060afc02283c300f6034404b806f030601640128a3b1bbe03dc0e9848300a63d2c2098fb9079a00b42d2872511dd00b665a82371935009604b8a87000601ec04b8059010a42ac1f38045078601240c1906108263f841bd82f50b2e07c40b5803500620694227806f01a21c6c15f8251004a041437c873505ea0d643bc82310a5e136433d8517207619f42dc87a9005a2fd46358c6f092627b2016c02d04420ccc4d7402d97f6327c65784930059009665a8c750b8e009204bc07b00060afc04b8a3b2156049c72b815d0c12071c81b814d032d057602280030786025c7a580490e3628ec093861d00f60afc0cb80659476417c0ae8065061a117c558415d80c206dc6ff8680824f01ec00180971476417c8558045057e0f0c7a58fb90c523a9c000826506ea101410381970b6e0734179409780f6000c02480450e36025c72b8127215601c45768bb7190608a43178c9b04ca40dc2028af8824f000c04b861d089e01ec72b8049008a1c6c2cb83c307ce3f840c6841306f607f4317847d046213640ae823f0a2d025e15f8097032e01ec001804507860f9c7f0818d08263ee41bd81fd0c51025e03d80030092011438d83c3039a025c0388aef176e32d411682411906326c7dc82a7066d025e86e8fe1093a0dea03dc0030092011438d85970b4640b42a8807b0c3a113c80885170bfa185c2db86910316064c0c7407b8092168c816848f0aa201ec09384d70102025a093c07b000601242d1902d0aa201142cb83c3011a337c22790110a2e179c78983e30686104a03dc07b0006049c02485a3205a150c02283c31e960784722826f0c5105962ec831e80e721b4036c07313b9012625c804880a70dcc1ba8405037201b2024c04900060114029903d1c05012600183c3008a014c024816503870f8c1b9841082cb07ec0248053008a000c3988d57038612d44ec808e8093014c022800307860124047907506f605947608e091ba9059602481651caa12d402980450006023c1bd82a5006607fc77382ad1d0a1472152c053008a000c1e182a504fd05960298045000605940e1c05303850ab61f485c28463099c3bc4165878641d2024c1fb00a6030c02482310f461de40b282678a5e27da118c00300a6011482781fb018601243d184af1bae088e2b1845083f7014c022903d0005014e029807b800607ec09340538006014c7028dd50e62165c093804507861b5c0ef8f4b0ce639146ab8a65040e18a410e81bb10462c72029c5970006049c03d80450d360fa46e386b70c921a0c5608053044501b60368ab080a70f0c0e686d703be0ea47dd80530f3a01b4091864115621a0430e843b04de09dc2f2407b8006049c133807b0447000c0fdca3b057e065e477810393da259408188be80f7091c36b86811ace1e7409f854100f501c6038879a824f08c40c7402584a2140c6018c7511d2009422d844f03f632b438f8dd1024d063e47780718b0e21b4038896482cb12bc6eb4045808a095a061c0070c3201563168ffe808b000c02282d50dca0d22022c5a30d92000c1e180c302ca3b4c7228a3b00aa417c85584b901a2011422786bd0d360fa45278d530d2e063c558855500da377c4b78b330ac619041c384a109461e9a0c7c1891cda1f7c1d441658006030c51d805520be12e402283c30b4610342048f6b20b21f7c6e583a90d92102420685970976293c72286870d2e175c241821d04e207fc17640558b461b2402280c300060f0c0b28ed309f610bc2638a3b0d7a0fa42078d53036e10040c780550c8209f425e418f89b20c8c710416584ae000c204840d008a165c06184bb1c8a10bc0c4817f0bae))) (q (ReplayFast.packedGroup 6 0x22820adc6e9139904663a185ed202500b64f68005805a07cc002404d8b4605e2002c005106600b40268b05000a04642b085870b4e1dd43d98003047d0466002804d005a2c142c381191f4200b2026c04d000a1de2026c00510de00140ad800510de168c002815f0ac2161c2d3804d0ee5057e438815f0ee600b43ba87b307ca0b646cb8245047d056e2b0850307c2161c2d387730ef61d2c3ba87b30f5e172442641198de220f2002c0050d7a00b46bd811882b31afc49b4119800a012e35f8a06800b046412480050006012c46141198232012e025802d0ac2161c2d386e50509012e025815f02b1012e02588ee823300143eb404b800a281c0258772809b1efc6908ed11f660344321804d095a40b2025c11911d100f61f58de4800b168c01e81830462161c51680050b0e0a12002c15f005a00f4002804b0b0e0f4c3b98d2103d603440ad877b0e961dd43d985a30da6371c148816d057e3c0a0adc3eb039a0f2c12280b905ae0acc508404b800a00f42d186d31b8e057c3b989cd0b461b4c846802d1a42409c0b587bf1f66190c504867d1da203446a8820f07d6012c0ad82a6809715ec0258a4103c62bcc1c686528357370447f416d8f7e282433e8fb30c863484813816b1da2034415b83eb2066083c6cb8fe306fe0e3c5af804b1482087c0f1402b876200ac0e18ffb0e1206ac54d402b9a0e0ec40e181b11ff5001601e802d00561af46bd8004805700f4015822902da08c62678230845300ac01682ad0dca08a40ac42ad805a1b9401683eb005600f42d186d102be0a9c17487730c7e32e415683591b0218c449b42ad8ef61d2c1568631216e21e2156c77b0e961dd437f83bf14523fec489402b807a00b415682b91f420b5c01582ba85db0df48478c9a85771dd40acd0d7145900ae2d18159005621ca15cc587050a057a156c02d007a168c6f085cd0da22bb438782a682db161c2b085a70b0e1dcc0b68d2111421da444b42a786fe326c1b586768523370449c42858ee634846e289ae82db1dcc3ba8d210dfe3714514890882bf161c51640f78a1e24d2073c36f02bd00f601683e5007a1af435f8f690782281c47785991b8e1adc33e816c807b00b401e8fa105b20f940738e770caa0aec15c838f1f4e3a4c08d809f01ee24d201ec02d0b461b247b3863f197218c449a402d92ca27b401e802d05220a1440d86bd000624d454488ef054e0ab4157c2df209d0ab635e8dc7151223bc59d80030c7e029406688970c62082c60442a7951223bc16283e90b322ab43b34285850a281a152c16b0f6d0a4e37488ee852321b4147c533050105b62c389af02da2612142c6bf00590a0626789dc84f30f7c8394271814a028c44042518b0a0e0a016c9ed04a200b4124c0a501ef158407b402d84a200b4001824900790946128802d000623e2128c03d005a09447e080031269097e41e852f12550946001825104931bc42c08587061e1f5c230824884a3000c3f342498fce08de28787d48233113c026402d899e00f401686e90ac2027411b8599140a371c12884b50a6900b62b0803d0b461b2404e802d0c3a0924427811902d61ba412841198b3238cc7bf86af096e0a4420681191d4d092626c85990d162abc124425184a214cc41985b1108d094646d85b1133108fe6e0883a805b00b441f42378dd212a404e85850b4e1dcc239823191b214cc418404d8f7e34842cb858d204e28242a8804c84531dd437f888480af37b402b422585aa0d22111c00f0bb9081e0a5835083ff1b1419541fb8d3612620e1c565169906960e68dd6832f073c219419386ea1b7a0c7c503067d063634e8b56830700545014169800627f20afc2d505d5030e07c80c282bb165c58d41578b2e1f7209ec3af04bd04be1e98ae4824f0efc0b4410587a20f541e988ca82070f441e988c680ab0f441ea87f0807b00544b28563139600f402a85850b4e1dcc47782a100e90156503856300aa040c2c385a70ee6348443687690b461b4c6e389ae820700f4477409387a2024a07fc74b012101562d185cd01fe158c02a40ff807a2352015c3c706fa00aa02ac5870b4e1dcc690884d1b8a264201ec015007a03fc02a87ee807b272c1e880ff0006015448c880f007903fe4e580e5032603fc2b19079107e259c4a085850d5218ea07fc0e50326272c83c80ff0ac6040a07fd07901ca064c4e5856301fd040e50385850b4e14844d740ff87660f442d186cf10de21142c2898304f201d42d3828f052a1dcc3bd8a7f0e961ce419283fc81ef1bc46e086310a761252062c28d0e7102fe161883a812f14bc45b408584860212049c2c30c6200f2048c3d10586404a045c3b3090101ee2cd847b00f602d405580d71fca07ba03dc59b08f601ec23b8fe501ae01c2042c3bb03920b9c157407b8792055c0ed40758ac6223a02ac00300aa01d403d40558006015403dc2e102be00546494075929a0b1448940719a4e0e5c4528a7480ab2464841404987ca0b5412285b5202204f410b4045800e01547eb402b8f663e0c2f740038006206a012cd99141e0a02001c003008a3d9c01284c7004a000c0388183005601141e1861d12ca0b2402481c31f7228e2038c025098e000c038808d147601bc4b288ef059243a2039c579086213e2038c02b008a009400183c312ca0b2430e80491476070c4778e4501a6) (q (ReplayFast.packedGroup 6 0xa02128c04711dd09264fe850b047f132c016411193fa000c08840838cae020c09682a5038908c617483c9029a3df423c8356842b161c1c1411f83d6013e027811f03a907f61b8818b0d1a0d4c306851c82c305cc2d841118b461f6c1f84047808e259206ac95f0d2600644b4867f128502fe2dd8ef6808f261405f83f50dda011a04cc7c10b420fd472880991a122bd2023c215017e1a7c118804707ea1f046a98b6716760dd40b083c70b42168c23a8c3303fa2e5c124831701aa19c478781fd043903562d08e29162e176457a80d5097e0442023c047139508c605f821507ea08c416f8d52846302fc10a804704621f6c3e080d1047d08c62d1869f114216841fa83c91a5e08c211fc8050ece2452111c77d18ed085643680bf1d8606c434d81cf0892099a108c6211c56027c3934181858a24d2088c57f09c50376294884c817f011c05f81110dd203744e6417b938e149c4d940dd81ba42040bd4111817e011c0c0811083c3063c3ff4111900a273408885a307be07840018215060a084210ac67d145605e2108c5651fd107862d18305022216141c189148223060408841c38a4622da0c0c3e704ae3eea088c5a3060a22844e68161029a2a3429f8d2f0b461b34088817b8d2605e400c41119efa3b6c814814d151a14fc6978fdb0e9238b401c82dd0fb608445eb40bf808e02fc0c086e902f606c408888a08303011c05f89cb030221b20d5c1ab005906060d885a30d92060445f41ab8afa3aac26081e08303345415741458f661bfc1df86211f3e1a9404f812d0c5a0c7205fc0bf008e05140d8817b8dd221320a2c4cb017f012c14280bf025727f42948527098e214205fc1cf0b96281c001825f04a201ee2638808808f01ec49d804720f2011c05f807b21d604ac44880e581ca167c3768ad3071605ec0c08a41044601c438b412b930e41f484083b113020cdc4b5405789fe296c26e813f0a86015a05fc07b017e06c4421407b80f6011c05f812b035603744af8943031e41e44b4412b825600b206ec3ed05d20dc410a407b808e41e403d40b7a10227f203dc3f70b460c1403d804701ba281c05b82bf00e9037606e80bf036221c206ec047017e06c4016858520f6215c42281c310c502fe265804680f70fdc2d18305008e01ec05f8d391efa02d405580dc817f011c05f807a825704ac0a8812b030a01fc0df40bfa10241f426580bf1272161449789070386248205fc4cb0ac60ecc1618b21017e024c45840bf95c227c203dc04707ee168c05f807b0792295c1c2823f0c86039483d8ad30d9e30bc14b8c831af2019c7a48144847f06c411f88390a4620da11fc1b107a202443a187bf065a0ae442d40bf808e02fc26581b1104a0ae441040bf899615941d983d107ee06c405f83ff0e8a1bfc41490bc808f011c4b241ab836220fa023c6c5008e1fdc11f804707f20fdc47d83210e8a1ecc0d5897d046a210c29984c712f10fe602383f711f60c843a286ff11fe2a74448423b8faa2d4411d881086c324a445a838713f10c1e495852d123508c624d86d30b7a08c2023c047103506962c183b321c236f2023c3f70b46011c0d2818305960fdc2d1816107e106961fb85a30306069411fc16903ff0f44165879883b3159486241a585960f4402381a50f3227f20d2c2cb07a207fc33483b307fe1d1437f83f7030a184c0d285a303b21b4c10441d993f623043f18938834b06141fb85a302aa13646db830703b21f042618750808f011c1fb85a30306069411f42018abe36f20d2c02d090e131c0fb81a50139011e1fb85a304020d8402388c087e31b4c581436186c227f41f7c52910550d8636185a307ee37840e7802d08920fba100c3f70b460d840b481830b060ec42b282cb04010d861fb85a30306159468890d3005a073c2e5825e866f0b1c1b08336870f159436183d51569070e0e188e284c3205447187fa83b30b2c1e883b306421d1437f872b03b2220c0ba892483b33f7c24488b0814f15c41da80a704c237043d887bb0e72343c0ec437f8af210a2130c631014e09846e0437d878a41c2197c2e704162a7c0b9832e86df0e34759436b801e002c0d041a9987606a45ce41f1807e10f20f7c2db1da504ae7ed814101ad037669b85410a7e07c40f7839501ba035c59c812a86af40840de43518e2a0bdc82842ef85de050c7c5433f84f21f0a129c2530e7102de19f807f016d08c60e787c107ea1b6c0678e510461038e16b824501c5015e05c80d708ee060402b434981c2005a19fc6ed15a60e5c0bd8181224234da19bc3d51a5902de56980e502f6060405b811a847715bc11d4333859a1c2a071ca1f07e2038a123c713153d036e12380da865719fc42343238c62370455487b8817f02fc425431f877e2a5a0a2c3c9151a051452081e0856734843a1836105650ae62b682b8861b0f441ad82e714ee0aca154c2c306b60b9c15442f3991211a464342f186fe00f41be42bb89d230f20b2c0ed073a059208fc11f0de90ae616183d115950ade1e0875685670ebc1e883f8855b35ec4b242a78d7e2302148c52902d10a160168ec484930994522423f94ae421a073c70f15da039c36942318c06181a114c24b0079083e48580911289070e0e187c683c719fc3fe41c38e8228b20d8c02d1d8505e6451899081c7038c6b08ace82db1ba44e3415f8dd2) (ReplayFast.packedGroup 6 0x70c45e40a9847624c2039c0bd14ae027406c80bd02b205341e480a900e6168c84b880511ea02041ba83e51a723b6c34081930196104c2a0853f1c5a0074125823e817b027405e815500e602a44028375168219a40f981710fae161c870816e82e302a43f340bd8152036404e9097046e23d2054c14114ae02740a0815500e602f4054858713960dd45a086690ac605be6be90d0817b02740a0815500e603640b8891507820dd41f280bd02922d048108669073a0e7c2b1829902de27f426c85cb0b2e03342238f93002e11342a18fef01a2128c484416f910224241238d32828301cc06c81f3013a168c0d283c9029a05640a0837507ca34e476d86810326408420985410a7e38b4120816e828302748448563212226440a0808104b210ac227859701de123c4e684c50c862192120c01d073a08fe7ca86c8834b0364054823f013a161c1208141034a0e0c1a5424193fa148c4fb423f813a08ec4fe8237060d08ee291892a817b027406c85a3017a3dac57742378282069612c8f93098e03320cdc43f13f905c60f988c282b305341e482e906e2408205ec37507820ba40b89020815307cc477407383e601cc3eb83b30fce158c1668c9480e701cc169807680e70fdc0f98073013a3b6c120407387ee036404e85a3033608fc1e981a5028208dc0aa84d9017a05642bc836d00e642b4044818903ca017c02e81c10b3227643668ead015102f61e980bd047508de1e9858721c20ecc3ea87e7212e08dc12c8811059a0ffc3a187451a421bfc0f590bd01a2027c14b41a593fa02f40d2423f833607cc3eb419b83360b4c3c542058a4e229c26388ae83370fdc0f9809d0ac608141fb88751186066c1c3908f064e23ca102c09d11d60554102887511860d645c2812f8cd22d0206cc09d01b20dc41ba835903e608fc0a68d391db606fc2ae816b048204bc2d88990825f161c097424191c2235446187770fad08fe11f809d01b20dd41ac85a304822014073842b0d9a2bfa120c5630b0e1aa485b423f813a03641ba835903e6081643a8565033504be1d9812e833721d43eb88d502e729c446140bd85a602f20a8c173025d04ee01d8f9081b3168c10286c9013a071c0a681511a6207141028bb71936036409d8241033504ee1f5818b056e04ea114ca0111d6148c68f89a282e30ba46668171151d081604e81c702a234c40e283f308560f0410286551cee42746c782bd073a092c3ce8b171aea2cb2102c09d05d2333434d8171151e197473b419b854e32d20b8c1d3045105be7be8edb1eaa40a40d0413b93fa168c50090890386148c1ea85651dae2ad449540e7859e0b4c48a40bd859a1f9a04ec86d0047008c00a809c8047027435e802305ea3d9c079409d80460bd4079809d0d36168c07382f501e602742d1876f0046027417a822501e5027601183c705ea03cc122823f0b461b247b38171013a05a40018de102de2bb401e409d82e2168c17a80f3004606c43648f67078e091416b80bd1fae09fc000803d05e2027452b8c9b027600ac1b18896827706c409d88a0813b02740d841718b46008c0d886c905220bd4079823f00463d9c1e3824505ae02f47eb827f000200f4176413b8af214cc294856313fa1364263831f13321c54396402380460a12095c5870de1008e17a80f300461af46bd804a813b135404e40238996008c17a80f302560fcc1578a570b46066c26c859902b204ec36982051e1e05c4206824d011a386a126c3c109b204ec0ac859907e61a6c18290170cde192c5278687049a3fd45688adb088e2b320b8c2f501e6168c09582af14ae066c0b886d2833727f476690d30b0614a41c1882a82e30bac1f985cb0caa39dc1d18171056904ae12b8023855e008c095416f833605bc13542b387ca107a153c0671b4d09ae281869300320cac43840d984d63bf406c42a3877615940ea42998ce219bc3264097812e20aa14bc24b1d3508fe17a81f301e5056626c90228263160c09840f78d3616743d640f3800a02d6294886c80f70acc54f400593fa044403d8491000a02d435e8fbb07d2012a05ac96504a2044403d8491000a0dd42d180f3016a0b7400140b5892200141ba8159016a03da0acc4910c7e158433385a3101e1aea079c96500f6158412886670b0e0444248800507d203cc0ac8d5305b603de07b88be82b3000c5918491101e1ecc71587d281e7044403d8491000a0b0c1ba80b5078208fa03dc07b04a204444b282970d7a03cc7dd83e909960562079c0f30532056635f89ee81e7000c2c38edb05321dfc07981590e2a1bfc7ef82a6852f0a5c0dec4cb13d902d60a0814d1efa02ac05a8a410f3a01e40de429784a20a5c4b285630cce204214bc96504a201ec14b85630cce0c5211fc3e905be103a03dc251047e044403d8964824f0b14709407b8616000c01683dd0b0e01ec3bc877f01a6056416282a280f70c2c01685a3024e158c333807a8547131c34782a280f701ec016430b805a0a642b184c70cce42ca182d01d0616405a14cc00307ba161c35e881b126a3ebc07980d304860b1414c42dd85b63e72093c6c90045024636283b10b0e0f4404881190e8a049c69086ff023e3412161c78902d10abe263809c854b05546d94249954e3412088c01512ca09440888249139622fc1ee8587058e076214bc36d03ee10fa140c9f70a5a)))) (q (q (ReplayFast.packedGroup 6 0xa6c2d3407380e62f1c4d74073831e281a02ad0790072420428f84cb00aa01cc0f9804720f626744d58905112a257c0e483df010901ce02a81f300e601fc045808320f6011c37480791201020e26580550105022e83d86e9132501fe03981f30b060154265807f07aa020c19981d9058e23e203fc96913e20ae449c40798392245c042893c80e701e402ac4cb0072420428f807303e6011c03f8055039224cc4f5809112c101fe43e88ad110e1ba403f889c810b090c0534083a0f6267a03cc0390a3e41ec44b405582da420402a893080e701cc03c83db11c61f0c04181c903e6011c17383b70dba1ba44a782431229020e03980390a3e057a03cc15b00e701cc33f88e30f8a1cdc0f98047082e1d32039c3cf0996013c03989f11312020c49c40738072147c46040558aca161404285a68073015401c869f046a01cc03c89fd0b0607cc4f280bd01523f0447a407f86b6022a039c0390d3e01ca01cc079007201fc409809313ca3f044954093807207cc03f80791026024c2c280bd91ee1bc44a94093925a279c7e0895c8073015402785a303e6011c29189fd1476061432086cd0e92052c0bb80391c3101fe11a805480f3039402ac05500fe01e451d89c080f301e402a881313fa22dc4958583070501fe0f9805500f2204c49588b70aca34444ad407b96aa268a02ac05503e6410c023405580e628ec450807900e628ec02a81f3008e1f5443b85a30b9a024c33c838080e7148c4fe405580aa01cc2b2807b147607cc03f80bd0b0a0d841c1890e817b02f44e1407b80e6015403d8a010b0a032c1c1892681972f1c065818f1205032e7ef87090f7e238c4d1407b83e6011c03981c900aa01e43f6881700f61f8205ec92d1a22257203fc05500f2204a039c8b700ab157c03f8055017a161403982630ad502f629189fd1476273202ac07f0abe01e40f980470ad61bfc3ba90bf008e15ac37f8745026a0ec402a832112d101561fb80550fd22c9a042c3d5076207243b987750ef61efc37f874b0bf6075c19d9013064a094a03fc07f017a28ec450407f8b3e34bc0f9804700fe14f42c2888311320c34446407f83e6011c03f83ad07ee01e43e98877040101fe1e883d5111901e683c907b010a07cc03f86e92102072402384cb00f227d44d0892712ae0aa44df40798392032c03c89c28197032c06b8903127e2b844cd40d791c6345c3d2408583e6011c03f88b920f6224c04290811165021647187c90e961e9404240cb925a26944f383cf01070d6c509407f83e6011c065856b076e1c2437f87bf0e8a132c0418523008e01fc322836707f901fe7ec83cd030a3f6c7f080470f4a0ff410783590b0a3e9433e8ac3038a01fc06b40cba102148c45e409386b6225a048c24307ae029a03cc1f320f625244c580791dd90216374889a81071ba40278523010607cc376908120f60f344db8911129602144c64083808e35244b8407b978e20543fd833f04c101e64878279131501ce0f98046809f01cc17a804f04a101ce039856300f101ce0398705013901e617a804f000a01e44b2809d0a06068c49a83bd0122160c041807a8123032c04980910409032e450817b0a1e13544dd407b8faa2b74450407985ea013c04e807302aa0014281804707820dd403d81c7038201e40a490cd204101ee03982f5013a013c002896514a201ec45f80838196206a03dc5630cce1f9a039c2f5013a013c02380050b0601cc03d88751db6230c37888e080f701cc17a804f000a140c4b2809d0232020c05e80a90a4642240c9807b1345046603982f5009e0014281809d06ea020c05e85270a46053432b89d481b301e40e2408385ea0274039804f000a259428180bd015223d42918edb15122792039c2f5009e011c47780730aca0bd402780050b06140c4b2809d03460f7449a85270a462754048908906ea020a039c2f5009e0014281804711d60bd402780730009032e3778ab680e708ec28185a3042a3b5a027c1f311de032c04e8705117e032c17a809d0e0a01cc027837101b20ecc27281a3025e046206cc8810ac60ecc1e9858705ea02740aa84e503462d0433486a3025e047c3d8404f80e60f4c0b882f5013a032c38284e503460ecc02781450e861d1469086ff023226bc54f88ba809f01cc17a809d01961c141d983d30b0e13940d1856301b234140f5812f009e22020a2c2cd202501ce2c385630b4e032c04e80731b2a1c140b78371122a158c3ba87b321a219a46e0889f028a26e20b7c171013a01cc6ca816e82e30bd404e80cb0e0a13940d182a502e20ecc0d2812f117e04662b183d30b0e046408fc11f153504be04e81550dfe1c443a287bd216e1ab41ac812e834b0ecc2c384e50ac6036468287eb07a61dcc3ba86ff023e21fa0b8c09d019601cc3828d950ac613640aa84e5122a0ef40b887b10f76343c17a809d1b2a158c2c38d21034622840d2811f03d106961f083d90856264a08fcd21023d05c68688dc10cd236dc4dc416f8ac6161c2d387731a42263c54f89c481b3158c37340cb813a032c06c80728197032c0f9809d02de01cc0b8819386e208c20b8c2290d26152c00c416f813a032c285807282b30e0c40240cb83e6032c46180cb10fe032c49485870ac62fb41df86ff0f66392c0ea40cb917e032c40d81418a1e06f206ccd950855032e07c8140817b) (q (ReplayFast.packedGroup 6 0x34c1ee87190e5e3ad409340058d7a01cc00a800500522612002c00505b20acc0024029805202f44d780150d7a0364047402985ea00a41bd80bd8d7a012c6e380f0805300541b9835905ea1af402589af07d20b9c06c903d0ea6105449a88bf075607e42b280f10b321adc34380bd01d204b44fb84d9005207947248dcf1c3a174c27e40f180e627f206cc01500960b6c16c893520f225941da88ef0396036205ec30121bd01ce0258b05002a02f4056807310da22fc4b289850aca1bcc14940d9858203ca05ec04b002a1af41f48fbb130a005435e80f71e96259437488ef07ba02f449a8073117e0e341b983e91f76160c0fc80ff1e9e31a4078816b01b20e9207fc0bd0d7a3d2c49a8073117e0e341b98fbb0b060d340b5852303d227dc38a86ff054604b432b861d0052087207bc0150dd2259435e83e91f76261407ac8ef01c626ba079c1f904860f5c173835d04b61a8418140e386ba038a078c3dd039207a41a887b681c70f7419740db81b62732039c0731f520052039c2850096132c35e801507d241dc5288fbb0c7e24d4320837d00e62612062c4cb016d02ee1ea8065026102e605d80b780ae0a12053c0ad008e20ba041c2f70171015e267805680cb0edc3ba8abb0ef5015e4ee806500723e84032803901060b6c1f48d53130a015c0538065010600e416d83e9017a25941ee85650b0e0edc0e489af05ce082c2ce84cb0e6627b463b8453018a17a2053c2930107020c17a85270221020e4e58057010626142c3856501e1020e032907911dd0196503803900ca168c04183c30f3d020e03280570072038c2c28565139623bc1d885a70ee6020c17d89ae80cb281c01c806505b6015c2b285a30b0a1ba44b286c911de324c1508d9280cb281c02b80651396029c4774065807201944e5907b135e035c05b40f183da169a053c9650aca0ec405340b987be159a055c3ad058e3e8a02bc03900ae0b6c1e188bf147e02e40ed86d7023604fc055834881c301bc7cb4057939622fc01c80b90796076c09f8a5b0aba137451f8057076602ac00b80e102360afc64a4057917e00e402b88ee81d7158c1e9858703960eb48498c950b4e0a343ba877b0dba1ecc3a58df905f23fea03fc07f06fd03a61db8e8c81cb15a40ee40db8a0605e2049d1150125032e1e281aa8003000413640bd878607ba011c1a3004502b617a80f2800b0bd400240ab815a036a054c1a30361024e1ce80e881071b0c0c8406581c6011a01cc0391269010e21390df0ec604b404f804315f6176404140418dfe1ecc020404395f6406c26d86748083084418f40398072010402185870706206a021c1410083010c0208a51117d00e6021804114a200e403288730a1e131c46f406580860104528803903ee21cc46c850f0a4e066c46f4041808224ac03285870abe0104027860511fd019601c88c3008327dc032855f0086013c04983c50082161c37889ed130a15f48298d690a46100405889fd025a04fc3c3835906e607744d740938126161c0548383117d02a60278281022e1fda049c039009e2334821887481173d5c77281c680ef02143d8407393da27dc31881f90cd6335a021c043122a010c01c88d50256010c03b89ba8087022c0218077124615842c386a900e60ecc1b38ffa8117024c021c08b0256022c01c804f119e370402187bc811702a403b808b007223841e980ab017a2e643348563200e0b4440840ab815201dc04580ab017b013c03b85a30c8225f44f2866b0c2102ae0a78a6f1cca00ec05581e70f3a0c42054c0eb01ca022c05e814f07a602a205ec08b01ca053c732809f01d600e405e80ca81d701dc4f480e5075e01dc0458039009e160c05e88e112fa01544cf80eb10222b744aa40eb8132053c73284790736290205ec42b017903964fe807701ca04ac29189e481cb00e447540cb8646232205ec0770b461b3431f8cb90c6227b2054cdc10c621ec45408d2106b2092203bc9cb126a02a405e82d100ed02f6265881a8153013c01c84cb011602f43eb82d1075e07342d186d31af60b8406589fd0b96158c3208cf5015221043de80ff1189032e01c84cb017a168c3698d7b0fae0b440818798817b1f5c2b1821311e502a602787a70d4502660be82ee811702a448a80bd01520264045858702b1022e054808a817b2284054c0a9017a00e422240bd81321f9416680a90f1a00e404c87d6815300e4054887310fe0ebc1688563192902a604c87d4814f424c64a82951305026605e80a70b0e026426580cb01522432065c5870bc626ea05ec099114102a68538a2c814f00e404c88d480ff074c03f40998082132c45f8935009e26141e9810d13d9024e01c88c2811700e446a40859a421efc212902680e7013c47f405586b60542021c74b146501064778039809e168c01c805500e602140208a5108ea1f0406680428083168c03980410115010e07880eb1b0a135c040842d09fa1cf402140919b3a2d42045c7c100e5021603983f50b421a6c01c81cf009e15e40428b6701ea065c07b818d08ea0264155815302720ea420584fd038e21ec0178d76810b00e40e785cb007201cc2d081cf0b4606341fa849b0da6033c32784030411020e6bb8d7e80ff15e42ad848b06fd01ce039807f147627f203fc03900e627f426c81850b6a013c7ed80eb1b0a3f841bb81c080f3) (ReplayFast.packedGroup 6 0x133426489dd13da196420e8ca08043000c476802d0042000c2c583f70772258c0c18adc80733f440ef814f013203040c381bf00ba0dba016c005139629444fb84cd005314944ee402381a60b2c7a3402180062062002ca030007011c0f98021000602740258023015a0014001809d004600840258d1f135d008e02380050006013c122809d0b820f1c01185a30d9e2bb4577803c8043008c47880050006013c04e80470b82168c02b80230d9e2bb4577870f00ea158c010831b10390086001809d0096001402780470b82008c0494003930a02d40028003004215940148585005a00e44fe82af0af2136406240398aca0014281908716c615e40208130804300841f780708007000c02680468007008c00285a30d9a000c03c803915da01ac032800501760372016c005015200b4766829d10b101ae042806580d627f201cc04b0b06001403c8565014e272c1ea80648007008c0398039211a0c3c10d9087070e000c12f403980e6011c01180050072012c001852305624224500831b01ae01ec47340738042025c0e1804a80e302e40388072817302a401688268053008c25484c7004202a401440b781b60e82038c53300e10216011852910e101e601088be80eb008406c4073905600860108529015227f40e680050b96099a010c86d00f20214039802105a601d2056c18f11a1008602380050072008402688d280e7021402380050072008403940858ac6029c0258583000a169c0428772814f008c503409382c2264a026c0050072008c026408385aa273a03cc81b000a015c436404b800a00e402b8168808f259402580470152073c00280a704ce011a035c0050125011e43680050072012c023806b178e03e40b4818f135d011e023804b0dd21f3c023804b0dd201ac0028039178e07840b4404780f201ac2c2804b008e158c07589ca80f301e405e800500ae01ac025804721c220142c287d50b4e07241d683df0ee61dd43bd86ff0e96437c1ff808307f901e60258079015a27f41e283e7019e2b1c84f40798096033c03c806b008e16142b180eb109901e60258079019e1f3a056ca3b019501e600280b880d701e4025806b0152073c00280a78b963b0a03cc06b0a5e03a2035c0ad00d6008c2d186c90096001401c802307860f9c7a58ec7082626c4300820b0ef901ae0028057007205a405381ff000a015c035402981de001401180b7005a20b442d87d1005201e2077c0230aca158445840eb800a0f4411940e9804627ea06cc0231181012e05a804a818b0c7c5f640ad804621c2053c0231399024e2e5802c8097012c4774073804623ca035c023103d012e40d809312c900ae077802a804703ac011402b9cee19540254023816a00ac02380a70046233c053802300e600ac0358964814f00ac4b2807307a2011c05680a70fae177c00280390f3205a2056c02b015a01ca035c06b0fed02b64b280ad02d203644b280ad02d21dcc6908ab7103502b62c38005009e00e441a8b250f9501ce0158073000a031402b80ad12e50316015804700e6158c06240418eea109c02040cf800a010c01c40c5800a11044014071898e229a016c005005a000c01c402b80e200ac002852f01e203141b481a305ea01cc2d185cd06f2387a062c1cd000a02a403985cb138100ae015828f00e100ae078859900e203a41b480050a5e158c054869b000600ac0e784a5125622dc5388812805703c40018071034601cc2d180e906d20014297856301520bd42e6837915a2031406788b7000a00ac0b940f19d8601c2074c0a900e6131c29989b2818b01cc00285a30b9a172c1bc8ad080e301c406280e91a2a0a12062c005018a03a403882f500e600142d181690f9e20ac426831b106604c471f87930eea0d1c17e8e1e81b3160c2b180d881d303a4075c073085503a603880eb008603a4002805700e2000c4fe80f103fe2592078c0050b06158c3ea87ef07a2019603285a681d703a4002805700e2000c4fe852301d6362c4ad87cd102503ae074800500ae03ac078800511920c6c44540f180d623ba075c0050fae03ac3f740e9939601ce00280c500e5033e2e5881280e7033c03880f101d20a1403982d5139e0892078c0e91a2a01c2074c86d00e6001401c83c305aa158c0b480e90eea00146ac88be81d3160c06cc0050b4d01ce03980cf815214cc26389dc80e721b44b28073008e001402b8b671676001440d89af1712082c164822280e701cc41f80730ac6033c0028454819f01cc05ec7cf016b0014062407392ca01cc47780938ac600143334073800a015c40d4071800a00e443640058b4600140c1404b812604ca002c04b07d2001435e8fbb013900164c280050095010e038813f040e010c0088b0c80e313746d683950796076c38184008087167c0a5813f040e30c403840298b061614433401583c6207a002c5a303061af46bd86bd05ea005472788bf000a206c36d80cf0c0616840e783e90d36259401489af1676010c49a8003078605a458b8695016a198c4d683a9207a1ad483182650c51010e1db81c91fbe090c82540298d7a00545b38dc71d89005600a802910da00141484029800a206c477801502d21af46bd8965157a00a445f906b06e603d2014c7150dfe001440d82f50aca0cd42b5852713ee277402189ec802b23bc35e8935055a001440d86bd157a))) (q (q (ReplayFast.packedGroup 6 0x13c5fc409381fa028404940e9950a2b540278ada81cf32940638cb4810b00d404240e58176031c64e40e18a12316206fc50917e1037601a843b01b715cc0d940d999de02e467840d7817633b2069c005004e06ec08a8d34814f029c40d40d1980e30141108c0a809b116c02640cf88d62772065c46d13b9031e23489dc818b14ac4ee40c188ce277205ec46513b902ee23189dc817311744ee40b788de277205ac0f9004d02c62bb8d3500621e02057c04105c502b629889dc80ff136408e8e3302fe01fa055cc3701f6303a054c24507860f941d440a785a60b244a640a5824a04a402ac1bf00a9028615d8c86813f017c256806508b1027600a8816813710744ee409781361d9204ac4d91cf1024e13888ab0142247202ac05510d9021621e90f7087501ee16a83c320723b042e8807a8107068c6118c25184e06ec0278c1c80f729344f94079940e3dbc4d740778b6e298a03ac9850cd627da039c41909ee00fc69240658ae637f2031c3cb2099013e274804e80c30f1c141816504fd015e34d802b03ed01560d481af034e2e82022c0411035007e2c983088007000c00f80df0216095200fc00303a2007c02286a71fad007e00180070c5a007c12a80711ffd007e00183a3039a0f940318059018e0ad450a8619000e18b42ac8547101e12ac3718a68800701cc00f82d9053e0b5402a83e500060e441cf805700160c640308e6315ad000e1c8839f1b42015c005806115ae000c30e4057a012015a030c5012041015616a829f05b2007c1cf83e500ca01cc1a6806100aa02348308483123d01ce206806e80e31324002406f8a9e151c035c5ad0009019616a829f05b2007c032837b011a000e266800315a101961bd805480130024032800b0331007e002801f06e600b430e806f00d60864580406b80de00b41d183e5056a01ac4ee406f803e153c2a3840d0b5901ae00f802d0c3a0dcc0e881d300c60a7c6b8801704aa00ec276401f805a0e441f2840f003e18745688ac904562b6a032c009206e29a45188a1d044e288202bcaf11dfa2b5a02acaf11ea62b5a027c4691ac61cfa001c00306c90136001853680970254084903e806f2bdc7fb40278aee34e401b40118022123c013404989921b62023c38b1de5010e0cf81c710d9010600184d1140500de01089fd000a163c2bb85ad006e1a7c365403d8c8225dc40587e71026204420e863119f500de00284c9004227f40028037005a163c2bb85ad0d96010400984bb1036039c320806f0d7a196431f89cb076600f41e983ff0e8e1bf41728c8b190e041c64784e70926279201ec8e111a2230c467835b007901062bb84d91fa211340fd81e6806f00142648037007300b430e4037800a00b401089fd007219642c785770b5a1af400981cd0d9612ec0208037096a12b440d850d01ce0b8417940419f9a26cc405891b007a274201cc14f17323f44537813b20a606fc75080b10f39008e24f8f308027004c36b802113fa0f2c011824507ca020c0ca823d015e1e740244023802600844fe80050b1e15dc3c785ad0be20624266861d08ae3ddc0118e451d0a212482c8059081a28e2011c02113fa00143c780130aee163c2d684cd1eee187435e81f71a2607341f189cf06e609cc13783450439004e0118245000a00844fe858f0aee16b435e878f09ba0f2c02081f7004227f40c48013039a1b2c69580390515010600980110b1e16b409b87870d961a2c1bb4023800a15dc01089fd0b1e16b43c786cb004600e42c785770b5a1b2c35e8d13013e1e3c0c48f770b6a1abc2a88fd301a241641ac80410f420e22020c3cb0aee100409689730796077c4e080e5132100e60c484348047001401089fd0b1e15dc2d686cb0796077c200812d0d7a1e3c0c48f770b6a12ec35785511fa641641ac80390fea1fbc011881280731fcc40080e50ff100860108fc7000900860108984805b13340024021800a008435e8f98805701344e540218056294400280210be23d94096803913ee0ee43358569005a26ba01cc9b1040627ea010c02b14a2008400285f114a6265c4e782bf11de281c01c8041102607e412e8042807324ac29284cd123500ae010802b139607cc47783b90b1601544d7402b800a00ac2bb86cb1ee900ae00280210a06206c4e5802b1b162a541728039126a27b41b3803c8057272c40d80051ee600ac47789f7126a0f4c335856905a2401a021c4c913c900e60ef838f1fa202641f59053007218f43428e828057008428181cd07961e3c26e8147002600aa01ec2d10c62029409e8dc0804300147e38021130900b67b886a280430084002803d008e012c021802d14a608d402740438d7a2864021404f8d960b843ed863f1432278c679404b808e00b40108005007a294c025804d8d82281a025c4e505ea190433586cb05c21f6c67a4047804200147b98a530a0600f405b40438d8227ea01eca531ee60bd43e083f5008608d46d6814b1a6a38b41bb81c6805b010c010402394c21ef43a580aa804323bc0168021020a140c2c5881b007a362c7e8809f004625a406a88f90d820b443bb858912aa19f401c403d807a25a44ad86c1008301dc530403d94aa281a010c8ef103600b41e9858b00420ee401e814f1b163f4454a9085013e1af41ff87430e8e348437e81e901c2041a01ec02105ea19044fb866b13ee) (ReplayFast.packedGroup 6 0x21b401e861d01c50236436803d0c3a0234071cbaf035e03e47ad8c42811b21b401e861d013e022c020881b095a01b450a803b0152093c7ad8e1709de038c51e8054807b010405786bd03ee03f401e8555011a06b405f408d8c3a0834050403d81fa083430e80a1011a00f404f84ad002602a40e7839f07323edc07b40fd811a00f4106861d03823ef402f80a081f3033c64f408b816e022a043c0d701a2021a07bc05b06d6022207ac0d501a201aa079c1d30511031e61280c7184d01f64e5881b13da05d445f4013802603cc02f807d012718740504013809e03d404080130066024c6b8861d0439024e040861d009e020404940f5808200b404440f381ae010407984471de103ce0208035009e03cc23f804881e711fc5cd409581ae0252078c3b1215d03be26c80ee812b034404a40c386d6068421d80a501b500160618004815302a4002401d803a0012030c06100090216042800481b7036c00240ef9d72001200fc01f000902c6058800480cb019400240eb9ec20012024c049000902d605a800481d3196400240e795560012072ca270009038e692800481c33f0c00240dd9eea001206ccdbb0009035e2c7800481ab164400240d18ae6001205cc6c7000902be2d58004813f16a40024099816e031c5e74073800a154c2a2854d074e155c2d684cd015101765ed80bb17b1014e1f18d1b1da5011e6d1800b1d5d0036006800b005e11c2015c0b719e1009e37d8620802700140c58013013213648188fab21ce15cc2da86bd095a07dc28981d3002e36142268d4a8027001426480410316004c1b883271f8e07f46d989bd038a00c47de8037021e187422b805d15c621243198421015e384402387db00e5004e00284c90082062c01581c5154a43947de8577004e004c1e28b0a80570014264804103160dcc02781bf0db210d430e8053096a12dc01582e5015e09141f582bd06821b2c030402b89921b6406884c90db200ac32086cb0172027c4bb40d3816e2b6a068cba7019e321a009cfc70025030e3638e70817f12cc86540b997d6033c67e40b380da206a054c6bd0b56108a04bcad5019e00ea00ec58f1ae200742fa408b81762eb201dc03b175d01fe5fc80c717f501ee2bb800480e7036406380d68077031c5d540198032305405c8c12803302ec0638c108007138400282bf07ca354c0018d55011e103c363838f07220e4c01d8573011600642c784d90ab601ec059886b1c1a13dc24b807308fe386a03dc71d144d00ee15f83e51aa619040018d55011601d464b822f18e1000e06882bf000a0f946a9804f00fe0f0c429824500f600642c781950076000c0df801d1471000e1e1824507ca06540db907f0a36085c3948a83000602a201dc07f0786091415f800507ca354c4298019032a013c06880f9007606dc06a8096807709140df8eb91ac21c3401d827e80ff013c15f800507ca354c06e81bf01a615cc00f80e114fa02fc81d80190b1e289c03f84b7096a030c0ae40e18ae6007c692801881a7013c06882bf07ca354c32080d3000a03e45d9810117fe132406640dd809e034415f83e51aa603e40db80d5012e19045d983310202383c5ff4097836e013c15f800507ca354c2b9814302a6007c00c858f088602cc5418e0d15ce025c19840d5809e0afc00283e50cd2034c2b9801f0032163c22184f71efe02cc79584b71729034e15f8d5300e9034615f800507ca354c07c8a511eca3d440a5879500261904027807501f22ecc1988dfb09a6127c0678ca0804300844fe403b8076127c6f8409f85a607d204bc57309b23dfc04b855a813706044b240198d260062049c0a1007e1d3a042c035087a1b542d9809e809b139c52f87550eda0132041c4850141015e20680ae809f0014266803d809e001401e858f0c3a0dd40dd8f6506e606e41ac8985117e26bc173805701063dfc2fa89f70a8240bc35e8f608107261402f8791099203744f68eb90c8201d44fb81350136313a02bcf65117e0dd44c2858f06e638cc030851d0c8201d44fb840d1ae204d41fd403d800a132400284d1009e00141b9803d0d8e2d4c00cc079003100f6002804f0c3a0dd40dd8f6503720dcc7ba80370a8215cc06e8641007a015c16a863f0122039c5fe86a117fd015e7ba85730a8203747b2861d0b2a02844fe905d0c8209f406a805712fe038c4d1403d837600140278f65006e0dd401e83c3082a0e5c81a8046807b013c00283751eea15cc0dd854101ba3d9430e80a11dca18fc01b861d0f5600f404880d1059e24d2030c21f1ec1015e32087a7188a21d44738135119d013e016804f00ae018401a8005037206ec2c884c90daa10f42b980db0b6e16b44fe810f06263a0c2a44061806a001402f84d10111015e01c804f005a06e40508e2f003227f40708509018e3152027c02d01a600140dc81bb06b2068c281861d00ae1af47d58f610a8215d42fa802b010a13442f584b71b12371c6bd804f01060ddc05780610126206a050c0e5194e02e464f4057805a187406980050376132404280e7008a03e401b804501f206ec002802d0992021430e805701d2327c05c80a1194d03a602280f90376001401684c9010a187402b80e5014336240d181bb0a06013c36580e9000a13242c780d303720d6421a85ab02ae12b425b84b506ee143404180af00c2024a027cbef17f6)) (q (ReplayFast.packedGroup 6 0xc45f400b800201c40028023049e1b6421d85c513da011c350863100ca24d40018011117d001e038800501421b54045400580021af407a400381460112000c07113da00b4020804500e20014000800d014621b400180c5015a27f404389f6800701140368073142a2e3c00180c51e623ca44fe808b00aa001a002c07113da001400689cb008a364437f8745001603c4477400b85a60112002c04100e200140f980a700162f1c03e400b80e227b4016886d000a07cc45f8041008a01b4053800a801b22fc002c02d008a003c436800500760104022800f039a010c04384ad0c3a022a002c041008a003c016807101d20034002865b01250036016807101d2000a003c0071a7900160068004802301ec031400f800202d2005c0a3004d002635e80dc800f034425980e4800b003c01780b08007187400d4001805a187403880010012010425b80591de20282000c007001201040008021000600dc4fe800500160284717805f0b5e1eac1aa81ad0f6a000c004804f008200040448fbd03820dac1f18e91069e0af41c6828705bd002e0048001006a1b5421e85b300ee0d542a480db036a0c4a003c009008200040108003006e27f400284b5000e18740508035087a381416a800a800f00240028a870006001c0048e9f0002013c03b8f410439001e00082d509e900160018009009e036407080051d3e2a1c1e18ee50439000e020881b00e2001c00080090082013c04789fd0172008482380cd00960f0c6aa87b51da61a4c0018759062635e419489ae800f004400080090082013c0478021002e020401980310c3a001c14181c101220004004804f011e005400c83e31da60e347db401780120104027808f005a001c77a8017002a3b4c1c68bf7013633340444017800201040108090802b02e40008693000601e46064011801200d40008041009e023c4fe80b914960084039847f087a021403b803708fe366420d80410506002e048808d00b63bc2004c0110016035400483731da634644e781c7038a292c1c9803f0242061c00b805102cd002600e80e7001200b40058039000201043d589fd0056000c00a401d80e200440008693162e007c01680d10871002601c800b0002039c004802d008200ac02b8003013900260388011001600740df8073005a002404a86d8803b007425b87b4803b00740db8069002201c4000802d018500760088001038e071401f812100d211d40d04011801600e40008083003a027c057802d095a12dc04b87ab002200f43da81c5014a1454034805303410076016800b011e004601c804100160dcc00e8024801700b406a8071000200e4005801100d610340e381c5219616cc0f8801a80230004038803901a20d7c00d400b800201c401c8083002203440578439009210ec0e381bf00160dcc0618b170db601e402b401180e200e40418d9900e603540008041004201ac20681c7038a07c436c803f002234a46c280c9103601740338b36800300e4000401d8006206a000c013008a02641ba80010e1a0dcc001801d18ce2e9c11c8c88803b02641ba80010e1a0dcc20680eb0a8200743144001809a06fc04c8373010635c41ba8a390c5210342028f5700de01843948000809b02641ba81a3036e03bc32080751962006c5d7804d193d01d6041809906ea06dc077864106e635c403a8c7f045a2eca03ac09906ea06dc07780748133071c0388099005a1b6400d4099838a062403980d701a21364079816280fb26bc4e583cf00f9022e0458baf017a329a046c08d0a0a037a046cbf30a0e305a00ac693002a015a02ec05d017a02aa032cb93016e306a023c0471762187465480c1195d011e023861d1762032c657404780e202340238b750bfe2d62023c0a9011a2b7c02084ad096e02cc04c804700ca008c36c8db11832314461c8d0101f613ac40940479b321eac02381128167023430e8cf88153023456f8bdf17c628d42ea8071087210f4068800b1cea368a046cadf016e2f7c51a808d17d201c404cc5c501aa12b4279405580e212b428a80650db20152046c071146a183c56f8d99011a034474c8112812b035425684f0811b36645de8041146a183c56f802308761b6421c8b9100162e7c2d982ff0226206c4f689851e6a3c2c138405780ae2f8405d8be480af02f405b8cfe8057015c05e802a80af2f4405d8bd28087035c06884d9007b02a403540098732354c004403b818a27f200dc01b01f200ea00dc0b70075001e020863f000e187401e801b010612dc13b861d007601fc06380fb1035001e003861d007a006c012863f010612dc3658aa1014d001e046861d007a006c31f862d000e020c05786bd03ee0f0c76981ad1eb235c405f8055038a0dd4203812304f618a2012c09919de033c5e9401b80ae023401e801b049e025431f8f5b00aa010c2ed802508160f1c7ac86cb06ee0d0c34440259eb60154021861d004a091479f8628812b3d6c021861d0d7a07dc75e826904ea02540698a14812b385c0058f5b00aa010c0598095018502ce19c833c80af00f40f980b31eb6010c02b808d007a02cc7ad8043094e176c00d809f1a5e18fc076840b078e0dda059c61d0106112c25b87b50d95023601e886d011a03dc02080b2811b038c046803d015e1af40fb8f5b1c2e003c0058055039e022c25b84b3033903de30e803a81c7) (ReplayFast.packedGroup 1 0x227f40168029000a27da000c02d0c3a01c400380090026115c53380050daa000403d89ed000601fa004c00b0035000600480008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24462 : (runProg 6 (evenMask 217) (s24462,get4 s24462 0) p24462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h80 h84 h103 h104 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u20 := (R (R (R (R (R Z5412 u56 56) u60 60) u84 84) u120 120) u124 124)
  have u62 := (R (R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124) u126 126)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4852,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5861 u60 60) u124 124),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1631 u16 16),(R (R Z6944 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2605 113)⟩,⟨⟨Z182,(R (R Z5099 u60 60) u124 124),Z182,Z182⟩,⟨Z1143,Z6170,Z1143,Z1143⟩,⟨Z1860,(R (R Z7421 u16 16) u80 80),Z1860,Z1860⟩,(R Z3023 u60 60)⟩,⟨⟨Z365,Z5443,Z365,Z365⟩,⟨Z1328,Z6382,Z1328,Z1328⟩,⟨(R Z2188 u108 108),Z7834,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3413⟩,⟨⟨Z543,(R (R Z5639 u56 56) u120 120),Z543,Z543⟩,⟨(R u29 Z1468 29),Z6672,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2382,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4906,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z993 20),Z5982,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1735 u33 33),(R (R Z7070 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2681⟩,⟨⟨Z261,(R (R Z5145 u60 60) u124 124),Z261,Z261⟩,⟨Z1181,Z6224,Z1181,Z1181⟩,⟨(R u104 Z1964 104),(R (R Z7450 u16 16) u80 80),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u65 Z434 65),(R (R Z5477 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z6444,Z1359,Z1359⟩,Z2241,Z3489⟩,⟨⟨Z564,Z5687,Z564,Z564⟩,⟨(R u93 Z1495 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2424 109),Z3847⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4981,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),Z6024,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1763 u97 97),(R (R Z7192 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z291,(R (R Z5191 u60 60) u124 124),Z291,Z291⟩,⟨(R u20 Z1202 20),Z6288,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2021 103),(R (R Z7487 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u62 Z3268 62)⟩,⟨⟨Z488,(R (R Z5528 u56 56) u120 120),Z488,Z488⟩,⟨Z1395,Z6510,Z1395,Z1395⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5735 u60 60) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6805,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2523 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5039 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,Z6090,Z1120,Z1120⟩,⟨Z1822,Z7332,Z1822,Z1822⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z333 103),(R (R Z5282 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1251 u120 120),(R (R Z6332 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2122 109),Z7582,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩,⟨⟨Z507,Z5576,Z507,Z507⟩,⟨(R u20 Z1418 20),Z6560,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2331 45),Z3647⟩,⟨⟨(R Z721 u80 80),(R (R Z5787 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z6854,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2557 113),Z4806⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4861,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z936,Z5954,Z936,Z936⟩,⟨Z1641,Z6966,Z1641,Z1641⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z190 u84 84),(R (R Z5111 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1147,Z6182,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z7428 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3043⟩,⟨⟨Z380,(R (R Z5451 u60 60) u124 124),Z380,Z380⟩,⟨Z1341,Z6402,Z1341,Z1341⟩,(R u44 Z2199 44),Z3451⟩,⟨⟨Z547,(R (R Z5651 u60 60) u124 124),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),Z6694,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2394 45),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4917 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z997 20),Z5990,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1750,(R (R Z7078 u16 16) u80 80),Z1750,Z1750⟩,(R u113 Z2720 113)⟩,⟨⟨Z270,Z5156,Z270,Z270⟩,⟨Z1187,Z6242,Z1187,Z1187⟩,⟨Z1969,(R (R Z7456 u16 16) u80 80),Z1969,Z1969⟩,Z3216⟩,⟨⟨(R u65 Z447 65),(R (R Z5490 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6452,Z1369,Z1369⟩,(R u44 Z2249 44),Z3527⟩,⟨⟨(R u44 Z574 44),(R (R Z5695 u60 60) u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1499 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u104 Z2469 104),Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5003,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7201 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u103 Z2827 103)⟩,⟨⟨Z295,(R (R Z5232 u60 60) u124 124),Z295,Z295⟩,⟨(R u20 Z1207 20),(R (R Z6298 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7500,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z495,Z5535,Z495,Z495⟩,⟨Z1404,Z6520,Z1404,Z1404⟩,(R u109 Z2318 109),Z3618⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5743 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6813,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2527 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5047 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1125,(R (R Z6110 u16 16) u80 80),Z1125,Z1125⟩,⟨(R u44 Z1832 44),(R (R Z7400 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2946⟩,⟨⟨Z340,Z5297,Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z7641,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3351⟩,⟨⟨Z511,(R (R Z5585 u60 60) u124 124),Z511,Z511⟩,⟨Z1425,Z6580,Z1425,Z1425⟩,(R u62 (R u45 Z2335 45) 62),Z3725⟩,⟨⟨(R Z747 u16 16),(R (R Z5804 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z6875,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4873 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5964,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1654,Z6992,Z1654,Z1654⟩,(R u20 Z2644 20)⟩,⟨⟨Z194,(R (R Z5124 u60 60) u124 124),Z194,Z194⟩,⟨Z1154,Z6192,Z1154,Z1154⟩,⟨Z1924,(R (R Z7432 u16 16) u80 80),Z1924,Z1924⟩,(R Z3047 u124 124)⟩,⟨⟨(R u104 Z389 104),Z5458,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1348,Z6412,Z1348,Z1348⟩,Z2231,Z3458⟩,⟨⟨Z556,(R (R Z5660 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1487 93),Z6726,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4933 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1001 20),Z6006,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1755,Z7095,Z1755,Z1755⟩,(R u62 Z2754 62)⟩,⟨⟨Z282,Z5164,Z282,Z282⟩,⟨Z1193,Z6252,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7476 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3244⟩,⟨⟨Z472,(R (R Z5496 u60 60) u124 124),Z472,Z472⟩,⟨Z1383,Z6470,Z1383,Z1383⟩,(R u44 Z2257 44),Z3542⟩,⟨⟨(R u44 Z581 44),(R (R Z5706 u60 60) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1503 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5017 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z6054,Z1095,Z1095⟩,⟨Z1799,Z7278,Z1799,Z1799⟩,Z2831⟩,⟨⟨Z300,(R (R Z5255 u60 60) u124 124),Z300,Z300⟩,⟨Z1215,(R (R Z6306 u16 16) u80 80),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7521,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z499,(R (R Z5548 u60 60) u124 124),Z499,Z499⟩,⟨Z1409,Z6534,Z1409,Z1409⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5758 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z6820,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z4750⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5055 u60 60) u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1134,Z6128,Z1134,Z1134⟩,⟨(R u104 Z1845 104),(R (R Z7408 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2992⟩,⟨⟨(R u103 Z344 103),(R (R Z5309 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z6350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z7654,Z2171,Z2171⟩,Z3372⟩,⟨⟨Z524,Z5602,Z524,Z524⟩,⟨Z1442,Z6596,Z1442,Z1442⟩,(R u62 (R u45 Z2339 45) 62),Z3756⟩,⟨⟨(R Z773 u80 80),(R (R Z5815 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z6923,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2586 49),Z4825⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4895 u60 60) u124 124),Z35,Z35⟩,⟨(R Z988 u81 81),Z5974,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1658 u80 80),Z7022,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R u65 Z232 65),Z5137,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,Z6210,Z1172,Z1172⟩,⟨Z1957,(R (R Z7442 u16 16) u80 80),Z1957,Z1957⟩,Z3051⟩,⟨⟨(R u104 Z398 104),(R (R Z5469 u56 56) u120 120),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,(R Z2237 u108 108),Z3464⟩,⟨⟨Z560,(R (R Z5669 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1491 93),Z6736,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2420 109),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4960,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),Z6016,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1759 u97 97),Z7158,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z287,Z5177,Z287,Z287⟩,⟨Z1198,Z6280,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7482 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3261⟩,⟨⟨Z483,(R (R Z5507 u60 60) u124 124),Z483,Z483⟩,⟨Z1389,Z6490,Z1389,Z1389⟩,(R u45 Z2297 45),Z3589⟩,⟨⟨Z599,(R (R Z5721 u56 56) u120 120),Z599,Z599⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6793,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2511 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5026 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z6068,Z1111,Z1111⟩,⟨(R Z1815 u97 97),(R (R Z7301 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2893⟩,⟨⟨Z329,(R (R Z5273 u56 56) u120 120),Z329,Z329⟩,⟨Z1235,(R (R Z6316 u16 16) u80 80),Z1235,Z1235⟩,⟨(R u109 Z2110 109),Z7567,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3320⟩,⟨⟨Z503,(R (R Z5568 u56 56) u120 120),Z503,Z503⟩,⟨Z1413,Z6552,Z1413,Z1413⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨Z696,(R (R Z5776 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1565 29),Z6830,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2553 113),Z4783⟩⟩,⟨⟨⟨Z172,Z5091,Z172,Z172⟩,⟨Z1138,Z6146,Z1138,Z1138⟩,⟨(R u104 Z1851 104),(R (R Z7412 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2997 u126 126)⟩,⟨⟨Z353,(R (R Z5428 u60 60) u124 124),Z353,Z353⟩,⟨Z1311,Z6362,Z1311,Z1311⟩,⟨(R Z2184 u108 108),Z7754,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3392⟩,⟨⟨Z537,(R (R Z5614 u60 60) u124 124),Z537,Z537⟩,⟨(R Z1462 u124 124),Z6660,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2360 109),Z3763⟩,⟨⟨(R u20 Z894 20),(R (R Z5849 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1627 u16 16),(R (R Z6936 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2591 49),Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4855 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1632 u16 16),(R (R Z6945 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2612 113)⟩,⟨⟨Z185,Z5101,Z185,Z185⟩,⟨Z1144,Z6172,Z1144,Z1144⟩,⟨(R u104 Z1863 104),(R (R Z7422 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3037⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5447,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1329,Z6386,Z1329,Z1329⟩,Z2189,Z3417⟩,⟨⟨Z544,(R (R Z5640 u60 60) u124 124),Z544,Z544⟩,⟨(R u29 Z1470 29),Z6680,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2383 45),Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4911,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z994 20),Z5984,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1736 u33 33),(R (R Z7071 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2682 49)⟩,⟨⟨Z262,Z5147,Z262,Z262⟩,⟨Z1182,Z6226,Z1182,Z1182⟩,⟨(R u104 Z1965 104),(R (R Z7451 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u65 Z440 65),(R (R Z5478 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z6446,Z1360,Z1360⟩,(R u44 Z2243 44),Z3495⟩,⟨⟨Z565,(R (R Z5690 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1496 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2435,Z3848⟩⟩,⟨⟨⟨Z87,(R (R Z4988 u60 60) u124 124),Z87,Z87⟩,⟨(R u29 Z1044 29),Z6028,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R (R Z7196 u16 16) u80 80),Z1765,Z1765⟩,Z2787⟩,⟨⟨Z292,(R (R Z5219 u60 60) u124 124),Z292,Z292⟩,⟨Z1203,Z6292,Z1203,Z1203⟩,⟨(R u103 Z2022 103),Z7495,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3274⟩,⟨⟨Z489,(R (R Z5529 u60 60) u124 124),Z489,Z489⟩,⟨Z1396,Z6512,Z1396,Z1396⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨(R Z615 u108 108),Z5737,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1528 93),Z6806,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2524 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5043 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,Z6094,Z1121,Z1121⟩,⟨(R u44 Z1826 44),Z7341,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z334,Z5292,Z334,Z334⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6334 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2133 u97 97),Z7587,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3328⟩,⟨⟨Z508,(R (R Z5578 u60 60) u124 124),Z508,Z508⟩,⟨Z1419,Z6562,Z1419,Z1419⟩,(R u62 (R u45 Z2332 45) 62),Z3649⟩,⟨⟨Z722,(R (R Z5798 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1580 93),Z6869,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4865 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z941 20),Z5956,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1645,Z6976,Z1645,Z1645⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z191 u84 84),(R (R Z5112 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,Z6184,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z7429 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3044⟩,⟨⟨(R u104 Z383 104),Z5453,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1343,Z6406,Z1343,Z1343⟩,Z2209,Z3452⟩,⟨⟨Z548,Z5656,Z548,Z548⟩,⟨(R u93 Z1484 93),Z6696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2395 45),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4918 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z998 20),Z5992,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1752,(R (R Z7079 u16 16) u80 80),Z1752,Z1752⟩,Z2731⟩,⟨⟨Z275,Z5158,Z275,Z275⟩,⟨Z1190,Z6244,Z1190,Z1190⟩,⟨Z1975,(R (R Z7459 u16 16) u80 80),Z1975,Z1975⟩,(R Z3234 u61 61)⟩,⟨⟨Z455,(R (R Z5491 u60 60) u124 124),Z455,Z455⟩,⟨Z1370,Z6456,Z1370,Z1370⟩,(R u44 Z2251 44),Z3528⟩,⟨⟨(R u44 Z575 44),Z5697,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1500,(R (R Z6783 u16 16) u80 80),Z1500,Z1500⟩,(R u104 Z2475 104),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5008 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z6046,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1789 u33 33),Z7224,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2828⟩,⟨⟨Z296,Z5234,Z296,Z296⟩,⟨Z1209,(R (R Z6300 u16 16) u80 80),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7509,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z496,Z5536,Z496,Z496⟩,⟨Z1406,Z6524,Z1406,Z1406⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6815,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2528 49),Z4738⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5048 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z6114,Z1128,Z1128⟩,⟨(R u44 Z1833 44),(R (R Z7401 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u103 Z341 103),(R (R Z5300 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z7642,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3352⟩,⟨⟨Z512,(R (R Z5594 u56 56) u120 120),Z512,Z512⟩,⟨(R u20 Z1427 20),Z6584,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2336 45),Z3726⟩,⟨⟨(R Z748 u16 16),Z5806,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z6882,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4886 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5966,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z6995,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R u1 Z195 1),Z5131,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,Z6194,Z1155,Z1155⟩,⟨Z1943,(R (R Z7433 u16 16) u80 80),Z1943,Z1943⟩,(R Z3048 u124 124)⟩,⟨⟨Z391,(R (R Z5460 u56 56) u120 120),Z391,Z391⟩,⟨Z1349,Z6414,Z1349,Z1349⟩,Z2232,Z3460⟩,⟨⟨Z557,Z5662,Z557,Z557⟩,⟨(R u93 Z1488 93),Z6728,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2411 109),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4934 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1002 20),Z6008,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1756,Z7101,Z1756,Z1756⟩,(R Z2757 u56 56)⟩,⟨⟨Z283,Z5172,Z283,Z283⟩,⟨Z1195,Z6254,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z7477 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3258⟩,⟨⟨Z475,Z5498,Z475,Z475⟩,⟨Z1384,Z6472,Z1384,Z1384⟩,(R u44 Z2260 44),Z3566⟩,⟨⟨(R u44 Z585 44),(R (R Z5714 u60 60) u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2506 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5018 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,Z6058,Z1098,Z1098⟩,⟨Z1800,Z7280,Z1800,Z1800⟩,(R u103 Z2832 103)⟩,⟨⟨Z308,(R (R Z5264 u56 56) u120 120),Z308,Z308⟩,⟨(R u20 Z1218 20),(R (R Z6308 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 Z2067 104),Z7552,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z500,Z5552,Z500,Z500⟩,⟨Z1410,Z6536,Z1410,Z1410⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5768,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z6823,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2550 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5069 u56 56) u120 120),Z159,Z159⟩,⟨Z1135,Z6130,Z1135,Z1135⟩,⟨Z1847,(R (R Z7409 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u103 Z345 103),(R (R Z5311 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1304 u81 81),Z6354,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2179,Z7681,Z2179,Z2179⟩,Z3375⟩,⟨⟨Z531,(R (R Z5605 u60 60) u124 124),Z531,Z531⟩,⟨Z1445,Z6600,Z1445,Z1445⟩,(R u109 Z2356 109),Z3758⟩,⟨⟨(R Z774 u80 80),(R (R Z5840 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1594 93),Z6930,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2587 49),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),Z5976,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1712,Z7024,Z1712,Z1712⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u65 Z233 65),Z5141,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,Z6212,Z1175,Z1175⟩,⟨(R u104 Z1961 104),(R (R Z7443 u16 16) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z400 u80 80),(R (R Z5470 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1356,Z6434,Z1356,Z1356⟩,(R Z2238 u108 108),Z3465⟩,⟨⟨Z561,Z5673,Z561,Z561⟩,⟨(R u93 Z1492 93),Z6742,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2421 109),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4962 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1006 20),Z6018,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1760 u97 97),(R (R Z7173 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z288,(R (R Z5179 u56 56) u120 120),Z288,Z288⟩,⟨Z1199,Z6282,Z1199,Z1199⟩,⟨(R u103 Z2015 103),(R (R Z7484 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3263⟩,⟨⟨Z484,(R (R Z5518 u60 60) u124 124),Z484,Z484⟩,⟨Z1391,Z6494,Z1391,Z1391⟩,(R u45 Z2303 45),Z3591⟩,⟨⟨Z605,(R (R Z5722 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1508 29),Z6800,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2512 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1117,Z6078,Z1117,Z1117⟩,⟨Z1818,(R (R Z7305 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z330 103),(R (R Z5274 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1241,(R (R Z6326 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u109 Z2115 109),Z7575,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3321⟩,⟨⟨Z504,(R (R Z5569 u60 60) u124 124),Z504,Z504⟩,⟨Z1414,Z6554,Z1414,Z1414⟩,(R u109 Z2328 109),Z3642⟩,⟨⟨(R Z718 u80 80),(R (R Z5780 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z6833,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),Z4799⟩⟩,⟨⟨⟨Z174,Z5093,Z174,Z174⟩,⟨Z1139,Z6148,Z1139,Z1139⟩,⟨Z1854,(R (R Z7417 u16 16) u80 80),Z1854,Z1854⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z354,Z5432,Z354,Z354⟩,⟨Z1315,Z6366,Z1315,Z1315⟩,⟨(R Z2185 u108 108),Z7760,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3393⟩,⟨⟨Z539,Z5616,Z539,Z539⟩,⟨(R (R Z1463 u84 84) u124 124),Z6664,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2362 109),Z3764⟩,⟨⟨(R Z908 u17 17),(R (R Z5851 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1628,(R (R Z6940 u16 16) u80 80),Z1628,Z1628⟩,(R u113 Z2602 113),Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4856 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5865 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1637,Z6947,Z1637,Z1637⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z188 u84 84),Z5104,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1145,(R (R Z6174 u16 16) u80 80),Z1145,Z1145⟩,⟨(R Z1868 u108 108),(R (R Z7423 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3038⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5448,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1330,Z6394,Z1330,Z1330⟩,(R u44 Z2197 44),Z3422⟩,⟨⟨Z545,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z545,Z545⟩,⟨(R u29 Z1473 29),Z6690,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2385 45),Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4912,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z995 20),Z5986,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1737 u33 33),(R (R Z7072 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2708 113)⟩,⟨⟨Z263,Z5150,Z263,Z263⟩,⟨Z1183,(R (R Z6234 u16 16) u80 80),Z1183,Z1183⟩,⟨(R u104 Z1966 104),(R (R Z7452 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u65 Z441 65),Z5480,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z6448,Z1364,Z1364⟩,(R u44 Z2244 44),Z3496⟩,⟨⟨Z567,Z5692,Z567,Z567⟩,⟨(R u93 Z1497 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u44 Z2441 44),Z3852⟩⟩,⟨⟨⟨Z88,(R (R Z4998 u56 56) u120 120),Z88,Z88⟩,⟨(R u93 Z1070 93),Z6032,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7199 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z293,Z5228,Z293,Z293⟩,⟨Z1204,(R (R Z6294 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u103 Z2029 103),Z7496,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u62 Z3280 62)⟩,⟨⟨Z491,Z5531,Z491,Z491⟩,⟨Z1401,Z6516,Z1401,Z1401⟩,(R u109 Z2316 109),Z3615⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5739 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z6807,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2525 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5044 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,Z6102,Z1122,Z1122⟩,⟨(R u44 Z1827 44),(R (R Z7398 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z335 103),(R (R Z5294 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6336 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2136,Z7618,Z2136,Z2136⟩,Z3337⟩,⟨⟨Z509,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z509,Z509⟩,⟨(R u20 Z1421 20),Z6564,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2333 45),Z3651⟩,⟨⟨Z724,(R (R Z5799 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1581 93),Z6872,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2574,(R (R Z4809 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4869,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z962 u17 17),Z5958,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1650,Z6980,Z1650,Z1650⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z192 u84 84),Z5114,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1151,Z6186,Z1151,Z1151⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7430 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3045⟩,⟨⟨Z385,Z5455,Z385,Z385⟩,⟨Z1344,Z6408,Z1344,Z1344⟩,Z2229,Z3454⟩,⟨⟨Z551,Z5657,Z551,Z551⟩,⟨(R u93 Z1485 93),Z6704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2398 45),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4920,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z999 20),Z5994,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1753,(R (R Z7080 u16 16) u80 80),Z1753,Z1753⟩,Z2734⟩,⟨⟨Z276,Z5159,Z276,Z276⟩,⟨Z1191,Z6246,Z1191,Z1191⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7460 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z3235 u61 61)⟩,⟨⟨Z459,Z5493,Z459,Z459⟩,⟨Z1380,Z6458,Z1380,Z1380⟩,(R u44 Z2253 44),Z3531⟩,⟨⟨Z579,(R (R Z5699 u60 60) u124 124),Z579,Z579⟩,⟨(R u29 Z1501 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2484 u80 80) u108 108),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5009 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z6050,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z7235,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u103 Z2829 103)⟩,⟨⟨Z297,(R (R Z5243 u56 56) u120 120),Z297,Z297⟩,⟨(R u20 Z1212 20),(R (R Z6302 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7511,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z497,(R (R Z5538 u56 56) u120 120),Z497,Z497⟩,⟨Z1407,Z6528,Z1407,Z1407⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5751 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z6817,Z1553,Z1553⟩,(R u49 Z2530 49),Z4739⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z139,Z139⟩,⟨Z1132,Z6122,Z1132,Z1132⟩,⟨Z1834,(R (R Z7405 u16 16) u80 80),Z1834,Z1834⟩,(R Z2970 u60 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z5304 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z7643,Z2156,Z2156⟩,Z3355⟩,⟨⟨Z518,(R (R Z5595 u60 60) u124 124),Z518,Z518⟩,⟨(R u20 Z1430 20),Z6588,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u62 (R u45 Z2337 45) 62),Z3729⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2578 49),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4888,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5970 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),Z7003,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z221 65),Z5132,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z6196,Z1158,Z1158⟩,⟨(R Z1948 u40 40),(R (R Z7438 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u104 Z392 104),(R (R Z5461 u60 60) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1353,Z6416,Z1353,Z1353⟩,Z2235,Z3462⟩,⟨⟨Z558,Z5665,Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2412 109),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4953,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),Z6012,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1757,Z7112,Z1757,Z1757⟩,Z2770⟩,⟨⟨Z284,(R (R Z5174 u56 56) u120 120),Z284,Z284⟩,⟨Z1196,Z6256,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7478 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3259⟩,⟨⟨Z478,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z478,Z478⟩,⟨Z1385,Z6484,Z1385,Z1385⟩,(R (R u44 Z2266 44) u60 60),Z3572⟩,⟨⟨Z593,Z5718,Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5022,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,Z6060,Z1107,Z1107⟩,⟨(R u103 Z1808 103),(R (R Z7297 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z323 u39 39),(R (R Z5265 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1229,(R (R Z6310 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u104 Z2069 104),Z7556,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3318⟩,⟨⟨Z501,(R (R Z5556 u60 60) u124 124),Z501,Z501⟩,⟨Z1411,Z6546,Z1411,Z1411⟩,(R u109 Z2324 109),Z3637⟩,⟨⟨(R Z694 u16 16),(R (R Z5771 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),Z6826,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2551 113),(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5070 u60 60) u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1136,Z6132,Z1136,Z1136⟩,⟨Z1848,(R (R Z7410 u16 16) u80 80),Z1848,Z1848⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u103 Z346 103),Z5420,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,Z6358,Z1307,Z1307⟩,⟨Z2180,Z7686,Z2180,Z2180⟩,Z3382⟩,⟨⟨Z535,Z5610,Z535,Z535⟩,⟨Z1451,Z6656,Z1451,Z1451⟩,(R u109 Z2357 109),Z3759⟩,⟨⟨Z776,Z5842,Z776,Z776⟩,⟨(R u93 Z1595 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2589 49),(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4900 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z991 20),Z5978,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1723,(R (R Z7038 u16 16) u80 80),Z1723,Z1723⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z244,Z5142,Z244,Z244⟩,⟨Z1179,Z6218,Z1179,Z1179⟩,⟨(R u104 Z1962 104),(R (R Z7444 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z406,Z5474,Z406,Z406⟩,⟨Z1357,Z6440,Z1357,Z1357⟩,(R Z2239 u108 108),Z3467⟩,⟨⟨Z562,Z5674,Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3842⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4963 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1007 20),Z6020,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1761 u97 97),(R (R Z7190 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2783 u120 120)⟩,⟨⟨Z289,(R (R Z5180 u60 60) u124 124),Z289,Z289⟩,⟨Z1200,Z6284,Z1200,Z1200⟩,⟨(R u103 Z2016 103),(R (R Z7485 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3264⟩,⟨⟨Z485,Z5521,Z485,Z485⟩,⟨Z1392,Z6496,Z1392,Z1392⟩,(R u45 Z2305 45),Z3593⟩,⟨⟨(R Z612 u80 80),Z5724,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6801,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2515 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1118,Z6080,Z1118,Z1118⟩,⟨(R u44 Z1820 44),(R (R Z7306 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z331,Z5278,Z331,Z331⟩,⟨(R Z1248 u84 84),(R (R Z6328 u16 16) u80 80),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2116 109),Z7576,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3323⟩,⟨⟨Z505,Z5571,Z505,Z505⟩,⟨(R u20 Z1415 20),Z6556,(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2329,Z3644⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z6838,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),Z4802⟩⟩,⟨⟨⟨Z176,Z5096,Z176,Z176⟩,⟨Z1140,Z6158,Z1140,Z1140⟩,⟨(R u104 Z1856 104),(R (R Z7419 u16 16) u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2999⟩,⟨⟨Z356,Z5436,Z356,Z356⟩,⟨Z1323,Z6368,Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z7767,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3395⟩,⟨⟨Z541,(R (R Z5622 u60 60) u124 124),Z541,Z541⟩,⟨(R (R Z1464 u84 84) u124 124),Z6666,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2364 109),Z3765⟩,⟨⟨Z926,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z926,Z926⟩,⟨(R Z1629 u16 16),(R (R Z6941 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2603 113),(R (R Z4845 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1639,Z6959,Z1639,Z1639⟩,(R u113 Z2614 113)⟩,⟨⟨Z189,Z5109,Z189,Z189⟩,⟨Z1146,Z6178,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7424 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3042⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5450 u56 56) u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1335,Z6398,Z1335,Z1335⟩,(R u44 Z2198 44),Z3427⟩,⟨⟨Z546,(R (R Z5649 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1474 29),Z6692,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2386 45),Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z996 20),Z5988,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1749,(R (R Z7076 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2713 113)⟩,⟨⟨Z267,(R (R Z5154 u60 60) u124 124),Z267,Z267⟩,⟨Z1186,Z6238,Z1186,Z1186⟩,⟨Z1968,(R (R Z7455 u16 16) u80 80),Z1968,Z1968⟩,Z3211⟩,⟨⟨(R u65 Z446 65),Z5488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z6450,Z1368,Z1368⟩,(R u44 Z2247 44),Z3506⟩,⟨⟨(R u44 Z569 44),(R (R Z5694 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1498 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2459 u16 16) u40 40),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4999 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z6034,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7200 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R Z2813 u39 39)⟩,⟨⟨Z294,(R (R Z5231 u56 56) u120 120),Z294,Z294⟩,⟨(R u20 Z1206 20),(R (R Z6296 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7498,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3300⟩,⟨⟨Z492,Z5532,Z492,Z492⟩,⟨Z1402,Z6518,Z1402,Z1402⟩,(R u109 Z2317 109),Z3617⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5740 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6812,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2526 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,Z6108,Z1124,Z1124⟩,⟨Z1828,(R (R Z7399 u16 16) u80 80),Z1828,Z1828⟩,Z2942⟩,⟨⟨(R u103 Z336 103),(R (R Z5295 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2150 44),Z7622,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3339⟩,⟨⟨Z510,(R (R Z5583 u56 56) u120 120),Z510,Z510⟩,⟨(R u20 Z1424 20),Z6578,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2334 45),Z3675⟩,⟨⟨(R Z746 u16 16),Z5801,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z6873,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2575,(R (R Z4810 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4872 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z5962,Z979,Z979⟩,⟨(R Z1653 u80 80),Z6983,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2628⟩,⟨⟨(R Z193 u84 84),Z5117,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1152,Z6190,Z1152,Z1152⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7431 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u104 Z386 104),Z5457,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1347,Z6410,Z1347,Z1347⟩,Z2230,Z3456⟩,⟨⟨Z554,(R (R Z5659 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1486 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2409 109),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1000 20),Z5996,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1754,(R (R Z7081 u16 16) u80 80),Z1754,Z1754⟩,(R u62 Z2742 62)⟩,⟨⟨Z281,(R (R Z5162 u60 60) u124 124),Z281,Z281⟩,⟨Z1192,Z6248,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z7474 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z3242⟩,⟨⟨Z471,(R (R Z5495 u56 56) u120 120),Z471,Z471⟩,⟨Z1381,Z6460,Z1381,Z1381⟩,(R u44 Z2255 44),Z3540⟩,⟨⟨(R u44 Z580 44),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1502 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2496 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5014,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1091 u81 81),Z6052,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1796 103),Z7254,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z299,(R (R Z5244 u60 60) u124 124),Z299,Z299⟩,⟨(R u20 Z1213 20),(R (R Z6304 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7516,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z498,(R (R Z5539 u60 60) u124 124),Z498,Z498⟩,⟨Z1408,Z6532,Z1408,Z1408⟩,(R u109 Z2321 109),Z3632⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5754,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z6819,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5053 u56 56) u120 120),Z141,Z141⟩,⟨Z1133,Z6126,Z1133,Z1133⟩,⟨(R u44 Z1838 44),(R (R Z7406 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2982⟩,⟨⟨Z343,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z7646,Z2170,Z2170⟩,Z3359⟩,⟨⟨Z519,Z5599,Z519,Z519⟩,⟨Z1440,Z6592,Z1440,Z1440⟩,(R u45 Z2338 45),Z3730⟩,⟨⟨(R Z772 u80 80),(R (R Z5813 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),(R (R Z4823 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4891 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5972 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),Z7007,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5135 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6200,Z1167,Z1167⟩,⟨(R u104 Z1951 104),(R (R Z7441 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u104 Z395 104),Z5467,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1354,Z6426,Z1354,Z1354⟩,(R Z2236 u108 108),Z3463⟩,⟨⟨Z559,Z5666,Z559,Z559⟩,⟨(R u93 Z1490 93),Z6735,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),Z6014,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1758,Z7119,Z1758,Z1758⟩,Z2779⟩,⟨⟨Z285,(R (R Z5175 u60 60) u124 124),Z285,Z285⟩,⟨Z1197,Z6270,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7481 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3260⟩,⟨⟨Z482,(R (R Z5505 u56 56) u120 120),Z482,Z482⟩,⟨Z1388,Z6488,Z1388,Z1388⟩,(R (R u44 Z2268 44) u60 60),Z3575⟩,⟨⟨Z594,Z5719,Z594,Z594⟩,⟨(R u29 Z1506 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2508 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5025 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z6062,Z1108,Z1108⟩,⟨(R u103 Z1809 103),(R (R Z7298 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2835 u120 120)⟩,⟨⟨Z328,Z5270,Z328,Z328⟩,⟨Z1230,(R (R Z6314 u16 16) u80 80),Z1230,Z1230⟩,⟨(R (R u104 Z2082 104) u120 120),Z7558,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3319⟩,⟨⟨Z502,Z5566,Z502,Z502⟩,⟨Z1412,Z6548,Z1412,Z1412⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R Z695 u16 16),Z5773,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z6828,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,Z5088,Z163,Z163⟩,⟨Z1137,Z6136,Z1137,Z1137⟩,⟨(R u104 Z1850 104),(R (R Z7411 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z347,Z5424,Z347,Z347⟩,⟨Z1310,Z6360,Z1310,Z1310⟩,⟨(R Z2183 u108 108),Z7722,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3385⟩,⟨⟨Z536,Z5611,Z536,Z536⟩,⟨(R (R Z1461 u84 84) u124 124),Z6658,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2359 109),Z3762⟩,⟨⟨Z883,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z883,Z883⟩,⟨Z1606,(R (R Z6934 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2590 49),(R (R Z4835 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4902 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z992 20),Z5980,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1733 u33 33),(R (R Z7069 u16 16) u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z247,(R (R Z5144 u56 56) u120 120),Z247,Z247⟩,⟨Z1180,Z6222,Z1180,Z1180⟩,⟨(R u104 Z1963 104),(R (R Z7447 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),Z5475,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6442,Z1358,Z1358⟩,(R Z2240 u108 108),Z3488⟩,⟨⟨Z563,(R (R Z5677 u60 60) u124 124),Z563,Z563⟩,⟨(R u93 Z1494 93),Z6759,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3843⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4976 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1008 20),Z6022,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1762 u97 97),(R (R Z7191 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z290,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z290,Z290⟩,⟨Z1201,Z6286,Z1201,Z1201⟩,⟨(R u103 Z2019 103),(R (R Z7486 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u62 Z3267 62)⟩,⟨⟨Z486,Z5525,Z486,Z486⟩,⟨Z1394,Z6500,Z1394,Z1394⟩,(R u109 Z2313 109),Z3595⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5732,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6803,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5038 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨Z1821,Z7320,Z1821,Z1821⟩,(R u113 Z2928 113)⟩,⟨⟨Z332,(R (R Z5281 u56 56) u120 120),Z332,Z332⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z6330 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z7577,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3326⟩,⟨⟨Z506,(R (R Z5574 u60 60) u124 124),Z506,Z506⟩,⟨Z1416,Z6558,Z1416,Z1416⟩,(R u45 Z2330 45),Z3645⟩,⟨⟨(R Z720 u80 80),(R (R Z5785 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z6843,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),Z4804⟩⟩,⟨⟨⟨Z178,(R (R Z5098 u56 56) u120 120),Z178,Z178⟩,⟨Z1142,Z6165,Z1142,Z1142⟩,⟨(R u104 Z1857 104),(R (R Z7420 u16 16) u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3018⟩,⟨⟨Z359,(R (R Z5440 u60 60) u124 124),Z359,Z359⟩,⟨Z1327,Z6378,Z1327,Z1327⟩,⟨Z2187,Z7785,Z2187,Z2187⟩,Z3397⟩,⟨⟨Z542,(R (R Z5635 u60 60) u124 124),Z542,Z542⟩,⟨(R (R Z1465 u84 84) u124 124),Z6668,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R Z2381 u126 126),Z3767⟩,⟨⟨Z927,(R (R Z5859 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1630 u16 16),(R (R Z6943 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2604 113),(R (R Z4846 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24462 ok24462)
