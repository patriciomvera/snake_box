import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008911881324724270) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 1130537662458789992) (lf 12282405043) (lf 12282405043)) (lf 17114587295) (lf 3391835)) (node (node (lf 7453250302387237781643) (lf 15034056780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056383) (lf 1153049057888632852) (lf 2056383) (lf 2056383)) (lf 131957033566408) (lf 864780749256523806)) (node (node (lf 118209782145159) (lf 882790748511567884) (lf 118209782145159) (lf 118209782145159)) (lf 1459221259480481796) (lf 1153054011731837160) (lf 1144026468625399884)) (node (node (lf 8486322024707295297670) (lf 1130537657895387172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1071978771065127054) (lf 141304359002337) (lf 963870386284838940))) (node (node (node (lf 7158066364012550996100) (lf 1135030263077634094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 1152998479547695112) (lf 101716973625493) (lf 101716973625493)) (lf 1990887) (lf 3375485)) (node (node (lf 918828891447050372) (lf 139654083887216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559213) (lf 8707800041680603316260) (lf 12953559213) (lf 12953559213)) (lf 132507057823917) (lf 109964250415148)) (node (node (lf 1286173) (lf 747682759824424974) (lf 1286173) (lf 1286173)) (lf 118210990497927) (lf 139104664576181) (lf 139653010448510)) (node (node (lf 8633859947400709554314) (lf 1130537658029604902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16309182611) (lf 3187075) (lf 963869286907412510))) (node (node (node (lf 13221666949) (lf 123158725574710) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957911) (lf 1062950676256882696) (lf 101717107957911) (lf 101717107957911)) (lf 16443580645) (lf 95668450738192)) (node (node (lf 1140973581) (lf 747682759421771784) (lf 1140973581) (lf 1140973581)) (node (lf 8523341871) (lf 1108013064030961768) (lf 8523341871) (lf 8523341871)) (lf 16175194347) (lf 1080959579020197934)) (node (node (lf 15101075615) (lf 1130512368053829652) (lf 15101075615) (lf 15101075615)) (lf 8560226109437932765320) (lf 135805189939383) (lf 11543085072)) (node (node (lf 1433647) (lf 17181925560) (lf 1433647) (lf 1433647)) (lf 2056413) (lf 3408159) (lf 1144037461258649630))) (node (node (node (lf 13355901063) (lf 1135024766727454784) (lf 13355901063) (lf 13355901063)) (node (lf 105565532897460) (lf 8707800028486463782924) (lf 105565532897460) (lf 105565532897460)) (lf 15638257863) (lf 139648916504592)) (node (node (lf 1946329107) (lf 1098963530357309448) (lf 1946329107) (lf 1946329107)) (lf 12953559225) (lf 7584211053) (lf 117660629622848)) (node (node (lf 88255274414894044026257412) (lf 140747891458070) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8707854109071898132676) (lf 14020088513050675216444) (lf 123158993141776)) (node (node (lf 385041) (lf 1130533262130511942) (lf 385041) (lf 385041)) (lf 15101305037) (lf 3522881) (lf 8855355984270085161004)))) (node (node (node (node (lf 1138821) (lf 123158725509166) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 1099008061853302892) (lf 16308953267) (lf 16308953267)) (lf 17248821457) (lf 3162467)) (node (node (lf 42334217707533) (lf 1144031966787518540) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400987) (lf 9076536757075279380502) (lf 1400987) (lf 1400987)) (lf 1941613) (lf 10603749406)) (node (node (lf 963870386419851398) (lf 936833944040112140) (lf 963870386419851398) (lf 963870386419851398)) (lf 918844288368394372) (lf 1153054011597586640) (lf 1835203)) (node (node (lf 319497) (lf 101166211096614) (lf 319497) (lf 319497)) (lf 1513271052884082704) (lf 141304358772929) (lf 1008918477186629660))) (node (node (node (lf 2483134469) (lf 13423247412) (lf 2483134469) (lf 2483134469)) (node (lf 6936804533563976614036) (lf 6124985639985762959368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925283) (lf 3539325)) (node (node (lf 25840603766799) (lf 1144052858179534972) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 8781695104366632828964) (lf 12685058205) (lf 12685058205)) (lf 139104127590573) (lf 11544059948)) (node (node (lf 10478164998020038606860) (lf 1044920335231418382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8486466154191170060422) (lf 138554908754100) (lf 1144052854756982908)) (node (node (lf 7315234853) (lf 107764488822852) (lf 7315234853) (lf 7315234853)) (lf 1108007568553951430) (lf 3547567) (lf 105563719991326))) (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (node (lf 101717107859607) (lf 9076861008551869251592) (lf 101717107859607) (lf 101717107859607)) (lf 15906676933) (lf 13423108112)) (node (node (lf 1140957193) (lf 882790748243132424) (lf 1140957193) (lf 1140957193)) (node (lf 12953575583) (lf 1108019661100728436) (lf 12953575583) (lf 12953575583)) (lf 17114734831) (lf 12080144436)) (node (node (lf 123158188507292) (lf 1071941933398343700) (lf 123158188507292) (lf 123158188507292)) (lf 1679563) (lf 1144050110474928310) (lf 864786790262095888)) (node (node (lf 61026049810471) (lf 1044942876092203076) (lf 61026049810471) (lf 61026049810471)) (lf 2056415) (lf 3227941) (lf 900818893063749676))) (node (node (node (lf 9195012228) (lf 1753288) (lf 9195012228) (lf 9195012228)) (node (lf 12886417588) (lf 6124994650483552600078) (lf 12886417588) (lf 12886417588)) (lf 16040911015) (lf 878296495806578716)) (node (node (lf 810733704834072708) (lf 140747891343368) (lf 810733704834072708) (lf 810733704834072708)) (lf 565315) (lf 7584194665) (lf 112163609403468)) (node (node (lf 1026915284114751620) (lf 101166076878884) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8707854107422429315212) (lf 9445872513900345000124) (lf 16107044880)) (node (node (lf 7583686673) (lf 140754334302278) (lf 7583686673) (lf 7583686673)) (lf 14832738461) (lf 3227973) (lf 139649520484396)))) (node (node (node (node (lf 1138823) (lf 1008918478394589230) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 1130537662861443182) (lf 64324987297813) (lf 64324987297813)) (lf 876647) (lf 3309933)) (node (node (lf 112710479093899) (lf 9372081008709192351820) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362575901) (lf 828753601907441700) (lf 4362575901) (lf 4362575901)) (lf 68726792233005) (lf 1134996726899245086)) (node (node (lf 172041) (lf 1062934733606715404) (lf 172041) (lf 172041)) (lf 1630279) (lf 16443662547) (lf 16912449603)) (node (node (lf 860197) (lf 936839992360697894) (lf 860197) (lf 860197)) (lf 15101206729) (lf 141303419248833) (lf 1135024764311535644))) (node (node (node (lf 9463472261) (lf 963882482523537460) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 7674521149379438624776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315726437) (lf 3441023)) (node (node (lf 96217938911371) (lf 9372081028500401651824) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592311) (lf 1098979475289178150) (lf 4362592311) (lf 4362592311)) (lf 9298240007368016167084) (lf 1080971124496269356)) (node (node (lf 10551816850382935736334) (lf 1130534357884059662) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 114912455614601) (lf 2023543) (lf 783713199668314128)) (node (node (lf 130303739125901) (lf 138002669437008) (lf 130303739125901) (lf 130303739125901)) (lf 1108007568553853078) (lf 3424537) (lf 963882481047142430))) (node (node (node (lf 9597689991) (lf 1144037462869262390) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418967) (lf 1153002877862707212) (lf 135801968418967) (lf 135801968418967)) (lf 15369543845) (lf 548880)) (node (node (lf 10134659219) (lf 936833943771676680) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 9076861048134287851600) (lf 17114325175) (lf 17114325175)) (lf 16040943791) (lf 1144013269854871604)) (node (node (lf 319523) (lf 738675561106538518) (lf 319523) (lf 319523)) (lf 1679437) (lf 958569) (lf 12885426192)) (node (node (lf 1071961176664260774) (lf 1130537660042870852) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728667) (lf 3424565) (lf 918844286689706028))) (node (node (node (lf 13422895238) (lf 17047289982) (lf 13422895238) (lf 13422895238)) (node (lf 1564861) (lf 1153035863346249742) (lf 1564861) (lf 1564861)) (lf 1908841) (lf 10469531676)) (node (node (lf 98966516703364) (lf 1130481581190922252) (lf 98966516703364) (lf 98966516703364)) (lf 1614019) (lf 141303419363565) (lf 15034024099)) (node (node (lf 88859811120685952352403462) (lf 891802896575283236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040730767) (lf 14093884496544902529086) (lf 139653010145296)) (node (node (lf 4362444817) (lf 1098992668690514000) (lf 4362444817) (lf 4362444817)) (lf 1843423) (lf 3227975) (lf 1144037462198173740)))) (node (node (node (node (lf 1204363) (lf 123159665033262) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 140754334695542) (lf 134702591025331) (lf 134702591025331)) (lf 1990885) (lf 3309943)) (node (node (lf 112711552835717) (lf 16107962480) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094009373) (lf 1062950678135930916) (lf 4094009373) (lf 4094009373)) (lf 132507057873069) (lf 878297596391964716)) (node (node (lf 1286299) (lf 140747891376140) (lf 1286299) (lf 1286299)) (lf 14430052551) (lf 16309182643) (lf 131955757547587)) (node (node (lf 11745468587) (lf 1062940781927301158) (lf 11745468587) (lf 11745468587)) (lf 132506252353741) (lf 9482770506746634698944) (lf 1008900885134540830))) (node (node (node (lf 10000375941) (lf 123159665082420) (lf 10000375941) (lf 10000375941)) (node (lf 11437260579116744491030) (lf 828753600028393480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315693605) (lf 89620801110032)) (node (node (lf 10671480967) (lf 698139315229851656) (lf 10671480967) (lf 10671480967)) (node (lf 4228309039) (lf 936856486981271620) (lf 4228309039) (lf 4228309039)) (lf 9298240007367613317292) (lf 918829992434565166)) (node (node (lf 12819095695) (lf 747682760227078164) (lf 12819095695) (lf 12819095695)) (lf 128106595131529) (lf 140204310421687) (lf 783720896249823248)) (node (node (lf 1062944631225090188) (lf 130854233006190) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 104576584825608356753915930) (lf 3473693) (lf 1135024764445753374))) (node (node (node (lf 10134610055) (lf 15033958464) (lf 10134610055) (lf 10134610055)) (node (lf 9076626847213796245654) (lf 882806691430170636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7986798663) (lf 14362894352)) (node (node (lf 14161207443) (lf 1062934733338279944) (lf 14161207443) (lf 14161207443)) (lf 1581121) (lf 17114718383) (lf 1135007172595253302)) (node (node (lf 1368227) (lf 1130531059885998102) (lf 1368227) (lf 1368227)) (lf 59928551661581) (lf 2089211) (lf 14362935312)) (node (node (lf 8781505959233624260750) (lf 1130517868967493702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810525) (lf 3359035) (lf 1135017068803883052))) (node (node (node (lf 9597722763) (lf 139653010751614) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 7674521155976508391444) (lf 2056381) (lf 2056381)) (lf 131957033582820) (lf 774708756708950046)) (node (node (lf 118208171532435) (lf 1130493675819008012) (lf 118208171532435) (lf 118208171532435)) (lf 1613893) (lf 141303419363537) (lf 13690830915)) (node (node (lf 819750800901554310) (lf 1062939682415673380) (lf 819750800901554310) (lf 819750800901554310)) (lf 1071978771065159878) (lf 9445881521099733975230) (lf 963864888726618140)) (node (node (lf 925761) (lf 1062977065811017832) (lf 925761) (lf 925761)) (lf 17114587351) (lf 3178833) (lf 963869287981154350))))) (node (node (node (node (node (lf 90117) (lf 918844286823923758) (lf 90117) (lf 90117)) (node (lf 12148170899) (lf 1130538761970434152) (lf 12148170899) (lf 12148170899)) (lf 15101321425) (lf 3539291)) (node (node (lf 1155085) (lf 131955086458956) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 9076861015148939018260) (lf 1466539) (lf 1466539)) (lf 7449976939) (lf 918823944785068062)) (node (node (lf 819742003734659206) (lf 1130511268005314572) (lf 819742003734659206) (lf 819742003734659206)) (lf 125907840344261) (lf 1085498367919587536) (lf 1753155)) (node (node (lf 319525) (lf 1130538757407031332) (lf 319525) (lf 319525)) (lf 1071978770662473870) (lf 141304359002305) (lf 918844285615964188))) (node (node (node (lf 1089541) (lf 9372026949020989390894) (lf 1089541) (lf 1089541)) (node (lf 134702591025317) (lf 5534662808028219293704) (lf 134702591025317) (lf 134702591025317)) (lf 1892547) (lf 3391869)) (node (node (lf 918828892453707914) (lf 139654889193596) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953559197) (lf 9002947946860493013028) (lf 12953559197) (lf 12953559197)) (lf 139104396091597) (lf 918828887084204067)) (node (node (lf 10478020865789331144716) (lf 1130494775464869902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 15503909063) (lf 139104664461493) (lf 1135039058432458864)) (node (node (lf 1417261) (lf 1130538757541249062) (lf 1417261) (lf 1417261)) (lf 1089988771729391762) (lf 3227907) (lf 1008905283181117470))) (node (node (node (lf 13221798021) (lf 963882482657755190) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669491) (lf 140749837500424) (lf 135802102669491) (lf 135802102669491)) (lf 15638241477) (lf 98966985670672)) (node (node (lf 44531361898509) (lf 1130494775062216712) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341855) (lf 1108015263054217324) (lf 8523341855) (lf 8523341855)) (lf 132507192090799) (lf 1135002774548742190)) (node (node (lf 15101075613) (lf 1044920335634071572) (lf 15101075613) (lf 15101075613)) (lf 1044945627757707400) (lf 1144050111280365782) (lf 117659287257104)) (node (node (lf 3154436111) (lf 891820488761327684) (lf 3154436111) (lf 3154436111)) (lf 1810587) (lf 3440927) (lf 7084333445201925619756))) (node (node (node (lf 13356032135) (lf 1135030264285593664) (lf 13356032135) (lf 13356032135)) (node (lf 105565532897460) (lf 1153035863212032012) (lf 105565532897460) (lf 105565532897460)) (lf 15638257831) (lf 139646432993296)) (node (node (lf 3557007381) (lf 1130537656016338952) (lf 3557007381) (lf 3557007381)) (lf 17248559293) (lf 7584211049) (lf 1080969474624847936)) (node (node (lf 99517413499013) (lf 140754333909014) (lf 99517413499013) (lf 99517413499013)) (lf 8117504253868195217548) (lf 14020088513050138345532) (lf 1080976068271767568)) (node (node (lf 925743) (lf 1130534361642156102) (lf 925743) (lf 925743)) (lf 16980386013) (lf 3547567) (lf 9371864818334892130348)))) (node (node (node (node (lf 1204357) (lf 1135017068938100782) (lf 1204357) (lf 1204357)) (node (lf 16308920467) (lf 1130537662727225452) (lf 16308920467) (lf 16308920467)) (lf 1153045214564942032) (lf 3178861)) (node (node (lf 42334217805837) (lf 1135030265090900044) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056363) (lf 9076545764274534137878) (lf 2056363) (lf 2056363)) (lf 68727060930637) (lf 123156242350110)) (node (node (lf 1543675913) (lf 1130517865075179532) (lf 1543675913) (lf 1543675913)) (lf 8412634141899923931268) (lf 1990771) (lf 16107044931)) (node (node (lf 860199) (lf 882796796832153638) (lf 860199) (lf 860199)) (lf 14027432137) (lf 141304224686305) (lf 15033663516))) (node (node (node (lf 4630618117) (lf 117661167419444) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 828743704423596040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990819) (lf 3359103)) (node (node (lf 81604190059559036492267526) (lf 1135039062526099568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12684992669) (lf 1153049058962374692) (lf 12684992669) (lf 12684992669)) (lf 130307497500845) (lf 11543273516)) (node (node (lf 10537312397) (lf 1130531059349127182) (lf 10537312397) (lf 10537312397)) (lf 128106595147973) (lf 134706416615604) (lf 109961631989776)) (node (node (lf 7315234829) (lf 138001864130628) (lf 7315234829) (lf 7315234829)) (lf 999917328870719638) (lf 3244301) (lf 13423067166))) (node (node (node (lf 4764852231) (lf 1135024766056366134) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669479) (lf 5534689831825006821388) (lf 135802102669479) (lf 135802102669479)) (lf 15906676901) (lf 13423370256)) (node (node (lf 5435957261) (lf 1130511267736879112) (lf 5435957261) (lf 5435957261)) (node (lf 17114341567) (lf 140753864425588) (lf 17114341567) (lf 17114341567)) (lf 140203907735727) (lf 117659825102900)) (node (node (lf 15033958558) (lf 1130537656821645332) (lf 15033958558) (lf 15033958558)) (lf 13758980235) (lf 7986913385) (lf 11677319184)) (node (node (lf 61026049777679) (lf 1130531062973005892) (lf 61026049777679) (lf 61026049777679)) (lf 1826971) (lf 3309863) (lf 98967589650476))) (node (node (node (lf 109960357789828) (lf 1835208) (lf 109960357789828) (lf 109960357789828)) (node (lf 499763) (lf 7674584203072756809742) (lf 499763) (lf 499763)) (lf 16577781959) (lf 783715955829489692)) (node (node (lf 85771907383428) (lf 140754333794312) (lf 85771907383428) (lf 85771907383428)) (lf 581699) (lf 7584194641) (lf 1638467)) (node (node (lf 1026919682161262724) (lf 138001058660388) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8707854109071898083468) (lf 9445872513899808129212) (lf 16912449552)) (node (node (lf 532525) (lf 1044949473161969744) (lf 532525) (lf 532525)) (lf 16980353181) (lf 3293509) (lf 123159665016876)))) (node (node (node (node (lf 1204359) (lf 8855355985369596788782) (lf 1204359) (lf 1204359)) (node (lf 11363464594523139899412) (lf 140754334629998) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 106994141370981130044981282) (lf 3162479)) (node (node (lf 112711552835723) (lf 1835222) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389140541) (lf 7674593222366639472676) (lf 8389140541) (lf 8389140541)) (lf 110016382146554406048989228) (lf 1134993975838007326)) (node (node (lf 153933104447496) (lf 1130533258238197772) (lf 153933104447496) (lf 153933104447496)) (lf 179225160597510) (lf 16443662515) (lf 17046986878)) (node (node (lf 7046733833) (lf 1130517866820010022) (lf 7046733833) (lf 7046733833)) (lf 16174948553) (lf 1157564759124345056) (lf 1144031963566293020))) (node (node (node (lf 10000343173) (lf 1008918478797242420) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424645268) (lf 828752500516749320) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852597349) (lf 3506559)) (node (node (lf 10671480971) (lf 698134917183275016) (lf 10671480971) (lf 10671480971)) (node (lf 4362592303) (lf 140749837746214) (lf 4362592303) (lf 4362592303)) (lf 8855504637150434525356) (lf 1144008874291871788)) (node (node (lf 10551960982613777399830) (lf 1130537656418992142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128106595147913) (lf 8523800631) (lf 918821190502694928)) (node (node (lf 130303739076749) (lf 127555698122856) (lf 130303739076749) (lf 130303739076749)) (lf 9076798001593970114710) (lf 3375389) (lf 14362591262))) (node (node (node (lf 10134560903) (lf 9372026953419035902006) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 828752500785184780) (lf 135801968320663) (lf 135801968320663)) (lf 1892455) (lf 1597456)) (node (node (lf 12013707411) (lf 1130517864806744072) (lf 12013707411) (lf 12013707411)) (node (lf 12819226783) (lf 9076861061328427384936) (lf 12819226783) (lf 12819226783)) (lf 17114718439) (lf 864791194952532022)) (node (node (lf 352291) (lf 747682760361295894) (lf 352291) (lf 352291)) (lf 59928820162629) (lf 1024123) (lf 1144019866924613648)) (node (node (lf 1071952929991475342) (lf 1130538759554515012) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 2056395) (lf 3359031) (lf 13423181868))) (node (node (node (lf 13422895236) (lf 131955758268528) (lf 13422895236) (lf 13422895236)) (node (lf 1548467) (lf 9076861011850404134926) (lf 1548467) (lf 1548467)) (lf 925801) (lf 1080953531236483100)) (node (node (lf 1237015) (lf 698139315498287116) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 132507192107217) (lf 131954818441328)) (node (node (lf 100617059360903) (lf 1130512369127571492) (lf 100617059360903) (lf 100617059360903)) (lf 13624729743) (lf 14093884496544902398014) (lf 963857192145109020)) (node (node (lf 7583834157) (lf 1130537660848177232) (lf 7583834157) (lf 7583834157)) (lf 17114603743) (lf 3293511) (lf 9372026947921477763116)))) (node (node (node (node (lf 1335435) (lf 1135024765519495214) (lf 1335435) (lf 1335435)) (node (lf 99517816152213) (lf 5460866824533992112136) (lf 99517816152213) (lf 99517816152213)) (lf 1876163) (lf 3449251)) (node (node (lf 112711552966797) (lf 16913268860) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 7674728330355460833316) (lf 8389107757) (lf 8389107757)) (lf 139104127639725) (lf 810742501865848876)) (node (node (lf 1302683) (lf 698139315632504846) (lf 1302683) (lf 1302683)) (lf 15503794375) (lf 9224480056519836713138) (lf 138552827732092)) (node (node (lf 11611234443) (lf 1130533259983028262) (lf 11611234443) (lf 11611234443)) (lf 132506252353737) (lf 1157564758318907584) (lf 95668115193886))) (node (node (node (lf 11074117765) (lf 1135024765922148404) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578662) (lf 1153012773199069192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7852564549) (lf 86865915133968)) (node (node (lf 11745222791) (lf 698140414741495816) (lf 11745222791) (lf 11745222791)) (node (lf 4228309023) (lf 1062957276547874884) (lf 4228309023) (lf 4228309023)) (lf 1957999) (lf 11677491246)) (node (node (lf 8191210140077751713934) (lf 101165472841748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128107132035209) (lf 135805995245751) (lf 864785690750451728)) (node (node (lf 1062952877763674252) (lf 138004682702958) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827037) (lf 3490077) (lf 1144031963700510750))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 936849886958714892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6912794663) (lf 15033720848)) (node (node (lf 14161436819) (lf 1130533257969762312) (lf 14161436819) (lf 14161436819)) (lf 175926223028284) (lf 9372026984762366017710) (lf 1144014369366499382)) (node (node (lf 1400995) (lf 1062934734277804054) (lf 1400995) (lf 1400995)) (lf 100344237589254090412032012) (lf 2056435) (lf 131954818023440)) (node (node (lf 385069) (lf 1044943975603830854) (lf 385069) (lf 385069)) (lf 8389369933) (lf 3350935) (lf 112161729380396))) (node (node (node (lf 11476770955) (lf 1135039060915486832) (lf 11476770955) (lf 11476770955)) (node (lf 1564851) (lf 7674584206371291693076) (lf 1564851) (lf 1564851)) (lf 1080992019110461640) (lf 783715955963707422)) (node (node (lf 118209782145171) (lf 747682759690207244) (lf 118209782145171) (lf 118209782145171)) (lf 1459221259950268482) (lf 141303419347177) (lf 13691805772)) (node (node (lf 1035927981531652258) (lf 1130533259848810532) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 999913480043151502) (lf 9445881521099197104318) (lf 95667980976156)) (node (node (lf 925713) (lf 1130533264412213352) (lf 925713) (lf 925713)) (lf 14967038111) (lf 3211601) (lf 963870387492798510))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13423198254) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 140753058881640) (lf 16308936883) (lf 16308936883)) (lf 17248821471) (lf 3318163)) (node (node (lf 24740957921293) (lf 139651667968076) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466523) (lf 1153055654958497812) (lf 1466523) (lf 1466523)) (lf 16040960235) (lf 918841536971112478)) (node (node (lf 963857191810515078) (lf 891797947766325260) (lf 963857191810515078) (lf 963857191810515078)) (lf 112713432342661) (lf 1153054011731837136) (lf 1835171)) (node (node (lf 2617548809) (lf 140748495478820) (lf 2617548809) (lf 2617548809)) (lf 1712209) (lf 141304358904033) (lf 13423050780))) (node (node (node (lf 4630585349) (lf 1008906384169156660) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025301) (lf 1152999579059339272) (lf 134702591025301) (lf 134702591025301)) (lf 1892515) (lf 3416479)) (node (node (lf 918828892453707908) (lf 131956429471856) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16980123837) (lf 9076734923155465437220) (lf 16980123837) (lf 16980123837)) (lf 139104396091565) (lf 918828892922937388)) (node (node (lf 10478164980977407000588) (lf 101165472792590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14430036103) (lf 138554908754148) (lf 1144046257687216240)) (node (node (lf 3020251173) (lf 140748629696550) (lf 3020251173) (lf 3020251173)) (lf 118211661586583) (lf 3326211) (lf 963870386419056670))) (node (node (node (lf 1105927) (lf 1008918478931460150) (lf 1105927) (lf 1105927)) (node (lf 105015777091751) (lf 1153035862943596552) (lf 105015777091751) (lf 105015777091751)) (lf 15638241445) (lf 100066497314832)) (node (node (lf 1140973577) (lf 101165472743432) (lf 1140973577) (lf 1140973577)) (node (lf 12953575607) (lf 1099009163311087726) (lf 12953575607) (lf 12953575607)) (lf 16175194343) (lf 1144009973803499566)) (node (node (lf 12886196380) (lf 1130531059751780372) (lf 12886196380) (lf 12886196380)) (lf 1044949476249747592) (lf 1144050111280365750) (lf 123156845395984)) (node (node (lf 7449468967) (lf 1130512371275055172) (lf 7449468967) (lf 7449468967)) (lf 1827027) (lf 3490079) (lf 7527055302971760164908))) (node (node (node (lf 1122313) (lf 13691846732) (lf 1122313) (lf 1122313)) (node (lf 12416630964) (lf 9076861010750892507148) (lf 12416630964) (lf 12416630964)) (lf 16577847527) (lf 711654507528044572)) (node (node (lf 99516339626131) (lf 1107970729612066824) (lf 99516339626131) (lf 99516339626131)) (lf 17248559289) (lf 7584211025) (lf 1144019869408149568)) (node (node (lf 125906229502117) (lf 747687708499165220) (lf 125906229502117) (lf 125906229502117)) (lf 8707800064226900869260) (lf 141304224719085) (lf 1753104)) (node (node (lf 4362461201) (lf 1130537660177088582) (lf 4362461201) (lf 4362461201)) (lf 15101304989) (lf 3178821) (lf 15033794604)))) (node (node (node (node (lf 1335429) (lf 112161863598126) (lf 1335429) (lf 1335429)) (node (lf 8929043885775664726162) (lf 1108015261108060268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 843877) (lf 3195245)) (node (node (lf 81000834017446539126980612) (lf 1144037464345657420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056347) (lf 140749837615126) (lf 2056347) (lf 2056347)) (lf 68727060930605) (lf 1080953531370700830)) (node (node (lf 188437) (lf 1044920335097200652) (lf 188437) (lf 188437)) (lf 1026930679425286276) (lf 7986913395) (lf 16107724912)) (node (node (lf 7046750217) (lf 1130511269750145062) (lf 7046750217) (lf 7046750217)) (lf 15101206733) (lf 141304224686273) (lf 131951865233436))) (node (node (node (lf 4630683653) (lf 1135017069340753972) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 7674512142180183867400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 9961448974183116652550) (lf 1144046261780856944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091053) (lf 9076861023945032040484) (lf 16980091053) (lf 16980091053)) (lf 139104127393965) (lf 117659288231980)) (node (node (lf 8117414155484147122316) (lf 1062934733740933134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 110514274869385) (lf 1135041812513980596) (lf 10469212176)) (node (node (lf 95119232770189) (lf 138001998348358) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568553951382) (lf 3162383) (lf 117661167239198))) (node (node (node (lf 4764917767) (lf 1144031965311123510) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 828743704692031500) (lf 135802102669463) (lf 135802102669463)) (lf 16443547845) (lf 112155286593552)) (node (node (lf 5435957257) (lf 891797947497889800) (lf 5435957257) (lf 5435957257)) (node (lf 12819292335) (lf 9076861041537218084932) (lf 12819292335) (lf 12819292335)) (lf 16175194287) (lf 123157383241780)) (node (node (lf 15033958556) (lf 140747891441684) (lf 15033958556) (lf 15033958556)) (lf 1925323) (lf 974965) (lf 12080021520)) (node (node (lf 131403384938639) (lf 1062957274601717828) (lf 131403384938639) (lf 131403384938639)) (lf 1728715) (lf 3326247) (lf 1008905284120641580))) (node (node (node (lf 109960357789828) (lf 16107765872) (lf 109960357789828) (lf 109960357789828)) (node (lf 417835) (lf 1153012773601722382) (lf 417835) (lf 417835)) (lf 16577781927) (lf 109964250284060)) (node (node (lf 98966516703378) (lf 698136016963354636) (lf 98966516703378) (lf 98966516703378)) (lf 614467) (lf 7584161873) (lf 1638595)) (node (node (lf 1368103) (lf 882795697320525860) (lf 1368103) (lf 1368103)) (lf 16040730823) (lf 9335178535360133824700) (lf 17046683664)) (node (node (lf 368657) (lf 1130531063778312272) (lf 368657) (lf 368657)) (lf 8523603999) (lf 3162439) (lf 1135024765385277484)))) (node (node (node (node (lf 1335431) (lf 9298077843139431333934) (lf 1335431) (lf 1335431)) (node (lf 11363716799950764785684) (lf 1130538762775740532) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1892581) (lf 3482023)) (node (node (lf 95118293049477) (lf 16107880560) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074909) (lf 936849888569327652) (lf 4094074909) (lf 4094074909)) (lf 139104396091627) (lf 1144001175226966046)) (node (node (lf 237595) (lf 1071941932861472780) (lf 237595) (lf 237595)) (lf 1468229558381068294) (lf 16577880275) (lf 17046683715)) (node (node (lf 860169) (lf 1044926383417786406) (lf 860169) (lf 860169)) (lf 16175079633) (lf 1157564759124345024) (lf 9372026939125384740892))) (node (node (node (lf 11074084997) (lf 15033860148) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 7674584199774221926408) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 89620666875920)) (node (node (lf 11745222795) (lf 1130480481410842632) (lf 11745222795) (lf 11745222795)) (node (lf 4362592287) (lf 9076861025044543668262) (lf 4362592287) (lf 4362592287)) (lf 9298240007368015970476) (lf 819750800632234030)) (node (node (lf 10551960982613777399822) (lf 140754333843470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107132035269) (lf 13798732086116386390070) (lf 10603446288)) (node (node (lf 846771849111306380) (lf 138004280049768) (lf 846771849111306380) (lf 846771849111306380)) (lf 778333) (lf 3391773) (lf 15033679902))) (node (node (node (lf 11208302727) (lf 13423345728) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 7674584201973245181964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274567) (lf 14362632208)) (node (node (lf 14161191059) (lf 1044920334828765192) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 9076897092324469669996) (lf 17114325167) (lf 17114325167)) (lf 140203773452463) (lf 12214362166)) (node (node (lf 417827) (lf 936833944711200790) (lf 417827) (lf 417827)) (lf 44535388872717) (lf 1040507) (lf 112163608428560)) (node (node (lf 1071961176664260750) (lf 140750642962500) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1663131) (lf 3408183) (lf 117661167353900))) (node (node (node (lf 1138699) (lf 138552828035196) (lf 1138699) (lf 1138699)) (node (lf 1548459) (lf 1153052356020912142) (lf 1548459) (lf 1548459)) (lf 132506789404873) (lf 1080949679992627228)) (node (node (lf 2080563219) (lf 698140415009931276) (lf 2080563219) (lf 2080563219)) (lf 1663171) (lf 141303419363561) (lf 138551888470140)) (node (node (lf 127005875364007) (lf 1044925283906158628) (lf 127005875364007) (lf 127005875364007)) (lf 14966907023) (lf 14093884496544365527102) (lf 900814493943431196)) (node (node (lf 7583670289) (lf 1107999867945271376) (lf 7583670289) (lf 7583670289)) (lf 15101321375) (lf 3342663) (lf 9372080991117006307372)))) (node (node (node (node (lf 1597579) (lf 1144031964774252590) (lf 1597579) (lf 1597579)) (node (lf 134702322573477) (lf 5534653800828964536328) (lf 134702322573477) (lf 134702322573477)) (lf 1876131) (lf 3187075)) (node (node (lf 774704907278172292) (lf 17047486590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8389107741) (lf 7674737337554715590692) (lf 8389107741) (lf 8389107741)) (lf 130307900154029) (lf 819749701120606252)) (node (node (lf 1269907) (lf 698140415144149006) (lf 1269907) (lf 1269907)) (lf 13490512007) (lf 2007157) (lf 139652339359870)) (node (node (lf 15772000427) (lf 1071947981182058534) (lf 15772000427) (lf 15772000427)) (lf 16309215443) (lf 1157563658807279808) (lf 963865988372480030))) (node (node (node (lf 13221601413) (lf 1144037462735044660) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 936849886690279432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6778560549) (lf 94568939094032)) (node (node (lf 11745353871) (lf 738675560167014408) (lf 11745353871) (lf 11745353871)) (node (lf 8523341879) (lf 1062963873617641552) (lf 8523341879) (lf 8523341879)) (lf 69826572574767) (lf 13087653934)) (node (node (lf 12953313437) (lf 138001058529300) (lf 12953313437) (lf 12953313437)) (lf 1044949476249747652) (lf 140204310323415) (lf 109962705862672)) (node (node (lf 8707709974640019669132) (lf 138005085356148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810643) (lf 3522845) (lf 1080987066475347998))) (node (node (node (lf 13355835527) (lf 123159665180736) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1062950676525318156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 131952334995472)) (node (node (lf 7748434236364146507923) (lf 1071941932593037320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575609) (lf 1974385) (lf 12886237248)) (node (node (lf 1466531) (lf 1071941933532561430) (lf 1466531) (lf 1466531)) (lf 114912724033677) (lf 2056427) (lf 13690830864)) (node (node (lf 3154485265) (lf 1130531063107223622) (lf 3154485265) (lf 3154485265)) (lf 6241755165) (lf 3375425) (lf 963882481986666540))) (node (node (node (lf 11476787339) (lf 1144052857240010876) (lf 11476787339) (lf 11476787339)) (node (lf 1564843) (lf 1098979474081218580) (lf 1564843) (lf 1564843)) (lf 128108541542600) (lf 810737553727979550)) (node (node (lf 118208171532423) (lf 1130494775330652172) (lf 118208171532423) (lf 118208171532423)) (lf 1459208065340948484) (lf 132507057856721) (lf 1080976073842098252)) (node (node (lf 1035923583015338118) (lf 1071946881670430756) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1071971074081079438) (lf 9408965512754617893054) (lf 963865988238262300)) (node (node (lf 7583834129) (lf 1071984265065775208) (lf 7583834129) (lf 7583834129)) (lf 2089183) (lf 3244369) (lf 1008906383766503470))))) (node (node (node (node (node (lf 1106053) (lf 117661167370286) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 140754334580840) (lf 12282388627) (lf 12282388627)) (lf 17248821469) (lf 3514795)) (node (node (lf 42333143965709) (lf 1135024767532761164) (lf 42333143965709) (lf 42333143965709)) (node (lf 2056371) (lf 7674584207470803320854) (lf 2056371) (lf 2056371)) (lf 9224444023324234301610) (lf 10940039198)) (node (node (lf 963870386419851410) (lf 1130512367516958732) (lf 963870386419851410) (lf 963870386419851410)) (lf 1026932878649893058) (lf 1153054011731804368) (lf 1835075)) (node (node (lf 7046750245) (lf 140754334023716) (lf 7046750245) (lf 7046750245)) (lf 62127843418129) (lf 141304358904001) (lf 963882480912924700))) (node (node (node (lf 1409392645) (lf 918844287226576948) (lf 1409392645) (lf 1409392645)) (node (lf 134702322458773) (lf 6051198663690790535176) (lf 134702322458773) (lf 134702322458773)) (lf 1990891) (lf 3506557)) (node (node (lf 1171471) (lf 1135039061855010928) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1153035864822644772) (lf 12685058221) (lf 12685058221)) (lf 132507057627309) (lf 918841537910636588)) (node (node (lf 10478164998020038606868) (lf 882790748645785614) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 15503777927) (lf 1135041812513980596) (lf 1144046255204073539)) (node (node (lf 3020201997) (lf 140754334040102) (lf 3020201997) (lf 3020201997)) (lf 135804116066455) (lf 3514795) (lf 1008906382692761630))) (node (node (node (lf 4764803079) (lf 15033876534) (lf 4764803079) (lf 4764803079)) (node (lf 135802505339063) (lf 1153049057083326472) (lf 135802505339063) (lf 135802505339063)) (lf 16443613413) (lf 105564055535632)) (node (node (lf 5435957263) (lf 138001058430984) (lf 5435957263) (lf 5435957263)) (node (lf 12953575599) (lf 140753461772398) (lf 12953575599) (lf 12953575599)) (lf 132507192058031) (lf 12080930868)) (node (node (lf 15033680028) (lf 1062934734143586324) (lf 15033680028) (lf 15033680028)) (lf 1044949476249731208) (lf 1144050111280234678) (lf 1080958476085461008)) (node (node (lf 7449468943) (lf 936856485035114564) (lf 7449468943) (lf 7449468943)) (lf 1827019) (lf 3522847) (lf 1008901985585709100))) (node (node (node (lf 139273) (lf 1080976074177642572) (lf 139273) (lf 139273)) (node (lf 12886417590) (lf 1153051256375050252) (lf 12886417590) (lf 12886417590)) (lf 16040911047) (lf 774708756574732316)) (node (node (lf 99516339626117) (lf 1130538755527983112) (lf 99516339626117) (lf 99516339626117)) (lf 1153027620231151800) (lf 62129722695761) (lf 1144019866924638272)) (node (node (lf 1026919682631049378) (lf 1130494776941264932) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707854109071898132620) (lf 9445872513900345131196) (lf 1835024)) (node (node (lf 7583834159) (lf 1130538759688732742) (lf 7583834159) (lf 7583834159)) (lf 16980353229) (lf 3195205) (lf 131952938975276)))) (node (node (node (node (lf 1597573) (lf 963882482120884270) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 140754334613612) (lf 1482805) (lf 1482805)) (lf 942181) (lf 3244397)) (node (node (lf 95118293049483) (lf 9372026965513663807564) (lf 95118293049483) (lf 95118293049483)) (node (lf 9224227824150015983770) (lf 9076861016248450646038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 62129722466349) (lf 1080950779504255006)) (node (node (lf 188425) (lf 1130531059214909452) (lf 188425) (lf 188425)) (lf 1026932878448541828) (lf 16577896691) (lf 16912769148)) (node (node (lf 303113) (lf 1130512369261789222) (lf 303113) (lf 303113)) (lf 16174948557) (lf 141304224555201) (lf 1080981568782991388))) (node (node (node (lf 4630814725) (lf 1144024268595511348) (lf 4630814725) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 828744803935240200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876069) (lf 3408255)) (node (node (lf 9961448981879765196806) (lf 1144052858850623612) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16980091037) (lf 1044936279760633894) (lf 16980091037) (lf 16980091037)) (lf 9298240007368016167116) (lf 1080958479508570156)) (node (node (lf 1302559) (lf 1071941932995690510) (lf 1302559) (lf 1302559)) (lf 128107132035271) (lf 138554908639412) (lf 123155771523088)) (node (node (lf 130303739125925) (lf 114361558589520) (lf 130303739125925) (lf 130303739125925)) (lf 1108003719927611542) (lf 3244303) (lf 1135017067864358942))) (node (node (node (lf 4765048839) (lf 1135030263614505014) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 7674512144379207122956) (lf 100617327796375) (lf 100617327796375)) (lf 16443547813) (lf 1335312)) (node (node (lf 1543675923) (lf 1130512367248523272) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 9076861042636729712710) (lf 12819292319) (lf 12819292319)) (lf 17114718443) (lf 1080962877555081268)) (node (node (lf 303139) (lf 140754333892628) (lf 303139) (lf 303139)) (lf 1663115) (lf 974953) (lf 12214255632)) (node (node (lf 855780147877691534) (lf 1071964473856475204) (lf 855780147877691534) (lf 855780147877691534)) (lf 2056403) (lf 3391797) (lf 1008906383632285740))) (node (node (node (lf 109960357789828) (lf 16913072252) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558540946620442) (lf 140749837549582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15503777959) (lf 10940022812)) (node (node (lf 98966046916740) (lf 639588121155059724) (lf 98966046916740) (lf 98966046916740)) (lf 680003) (lf 132507192107241) (lf 14362935459)) (node (node (lf 3691372583) (lf 1130511269615927332) (lf 3691372583) (lf 3691372583)) (lf 14027382927) (lf 2089087) (lf 131955757547536)) (node (node (lf 925741) (lf 1062963871671484496) (lf 925741) (lf 925741)) (lf 15101321431) (lf 3211591) (lf 1135030262943416364)))) (node (node (node (node (lf 1597575) (lf 15033810990) (lf 1597575) (lf 1597575)) (node (lf 101716973740197) (lf 140754334679156) (lf 101716973740197) (lf 101716973740197)) (lf 1925349) (lf 3252619)) (node (node (lf 112710479093893) (lf 17047404670) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107765) (lf 1044936279626416164) (lf 8389107765) (lf 8389107765)) (lf 132507057873101) (lf 783720904101576748)) (node (node (lf 253979) (lf 1098963530625744908) (lf 253979) (lf 253979)) (lf 1468229558381068294) (lf 16577880243) (lf 131955757965424)) (node (node (lf 1400875) (lf 1130531060959739942) (lf 1400875) (lf 1400875)) (lf 123709085556937) (lf 1157564759124213952) (lf 94568603549726))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 1153011673687425032) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 85766403489808)) (node (node (lf 96217938911367) (lf 698136016694919176) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523358271) (lf 1153052357631524902) (lf 8523358271) (lf 8523358271)) (lf 9298226494919463764140) (lf 864786796906020910)) (node (node (lf 10671546511) (lf 738675560972320788) (lf 10671546511) (lf 10671546511)) (lf 114912455598217) (lf 140204310421719) (lf 117658347618320)) (node (node (lf 1062952877763674276) (lf 129754721378412) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 778267) (lf 3440925) (lf 131951999451166))) (node (node (node (lf 13355786375) (lf 14362869824) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 1153011673955860492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449927751) (lf 14361845776)) (node (node (lf 12013723795) (lf 1130531058946473992) (lf 12013723795) (lf 12013723795)) (lf 17114325151) (lf 16040911023) (lf 123157517459510)) (node (node (lf 1351843) (lf 1044920335768289302) (lf 1351843) (lf 1351843)) (lf 59928820162573) (lf 2072827) (lf 1638416)) (node (node (lf 1071961176664227982) (lf 140754334285892) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9224371956932425629850) (lf 3424567) (lf 123158725492780))) (node (node (node (lf 1006739467) (lf 139652339662974) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 828744804740546580) (lf 1548443) (lf 1548443)) (lf 1080992019110461640) (lf 1134992876326379548)) (node (node (lf 3691241495) (lf 738675560435449868) (lf 3691241495) (lf 3691241495)) (lf 1728707) (lf 132507192074449) (lf 13691543628)) (node (node (lf 127005338427527) (lf 1130531060825522212) (lf 127005338427527) (lf 127005338427527)) (lf 16040648847) (lf 141304358953199) (lf 94568469331996)) (node (node (lf 532497) (lf 1130538760359821392) (lf 532497) (lf 532497)) (lf 1827031) (lf 3457357) (lf 900818893197967406)))) (node (node (node (node (lf 1335443) (lf 1080987067549089838) (lf 1335443) (lf 1335443)) (node (lf 134702322573461) (lf 828739306377019400) (lf 134702322573461) (lf 134702322573461)) (lf 1925351) (lf 3219847)) (node (node (lf 918820095354028164) (lf 138554572243056) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953559221) (lf 8560226089090658467876) (lf 12953559221) (lf 12953559221)) (lf 132507057823949) (lf 864785697394393132)) (node (node (lf 1269899) (lf 738675560569667598) (lf 1269899) (lf 1269899)) (lf 127008023060679) (lf 8389566517) (lf 138553498820732)) (node (node (lf 15772016811) (lf 1130534359494672422) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 3162371) (lf 1008901984646184990))) (node (node (node (lf 11074183301) (lf 13423263798) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957927) (lf 1044936277747367944) (lf 101717107957927) (lf 101717107957927)) (lf 15906709733) (lf 107213926793232)) (node (node (lf 783713206178758790) (lf 1130493675550572552) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228243487) (lf 1099005864776204392) (lf 4228243487) (lf 4228243487)) (lf 13503521126143666995246) (lf 123156980588590)) (node (node (lf 15100797085) (lf 1130511268542185492) (lf 15100797085) (lf 15100797085)) (lf 936859236700815496) (lf 140204310192311) (lf 918828887084204048)) (node (node (lf 1062952877763625100) (lf 17181376667) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1810635) (lf 3359007) (lf 1135030262003892254))) (node (node (node (lf 11208417415) (lf 1080981571198910528) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719541) (lf 1153029266142167052) (lf 106115288719541) (lf 106115288719541)) (lf 16577798375) (lf 138549404860432)) (node (node (lf 1220629) (lf 1130534357481406472) (lf 1220629) (lf 1220629)) (lf 17248559295) (lf 62129856946257) (lf 12885450816)) (node (node (lf 1351717) (lf 1130537656955863062) (lf 1351717) (lf 1351717)) (lf 130305886822541) (lf 2072701) (lf 117661435002896)) (node (node (lf 532527) (lf 1062958374113345606) (lf 532527) (lf 532527)) (lf 8389369885) (lf 3408193) (lf 1008918478260371500))) (node (node (node (lf 13624270987) (lf 14362968140) (lf 13624270987) (lf 13624270987)) (node (lf 1564827) (lf 140749837598740) (lf 1564827) (lf 1564827)) (lf 131957033582792) (lf 819744752982736926)) (node (node (lf 118209782210711) (lf 101165472776204) (lf 118209782210711) (lf 118209782210711)) (lf 11953940561512599404548) (lf 141303419314385) (lf 1144026466477916236)) (node (node (lf 1035927981061849222) (lf 1130534359360454692) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1071978771065159822) (lf 141304359002353) (lf 963869286773194780)) (node (node (lf 3691421747) (lf 1130534363923857512) (lf 3691421747) (lf 3691421747)) (lf 1826975) (lf 3359067) (lf 105564793733166))))))
set_option maxRecDepth 524288 in
private def p18048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5a129c15904a62c62306c3cd076518161a483788b5b05642d6430185d210d4180418180be056412981808be7111c5ce45cb82b2172a2f3c0b50041176651a8195015514a60ac824b0a51172e12485288b5b11b45cf443b83620a3a1e3c4d916750dd61ba83d6874f0bcc03083a706510e0630f860c86fb0d241eb431786fa0f1c1c042fb8c3a16b2137c1ab086e0d645dd406f806601ba03ac0750159099601b806a846b18b42ec826e815702ac11a8057146a01845ca423581562a7c54e8a950c320154549805114d6070c0228053150e116c0a882eb000e004418b85ef0be6187c30285e70b9605c411a823704ca2a9422f8ba51536043453d822515462d5c21d802b05f629541a88bb88c3302ac30c8a93031228d2553c2a704612a861f8840a8c3328d402f8b948b5f10fc24284ef09651036206831481572a7c5cb8a35081e02ac5cb8a35153e2a7454a80690c322e642d78a928c332e5c51a8069006629ec0868a868b5f116c02781510012002c0188a55018229ac09b80bf02062d8c0e08235171e17ca055cb97146a2a7c20780aa8a6b0564294440f866601c2055ca9d05d62e5c51a8a9f152a2e2c5438b991526013c22d807106722a6c03480230062295418b85ef0be617c430f86050c2e179c30c85af16ae0c04551840f086e2a8429a8b05025e04dc5358077038602aa29ac235049a2a9429a856f154e0b9427d8ba8971704345e84b838be2185c2d780aa8b4b116c027815105d62e0c5c585a4861b0bc41864bd194f62f3e0198068979b0c545e5c0ad17932c342f84b8f971e05c25e3c3cd078e0ea25e2c479085a067c26181d4978700c40344bc1806201aa5d2c33917492efe1268266977b0d241bf4bbb8906124a5dcc12b013d2ede0958144976b108c21280209743110c5d04bb387ee0f5a5d8c2e906012ebe22b84be975b115c18a4bab825600e404f425b808e096a289c513051d2ea62b28594972f2e5c54f417f82b205fa5d3c46106562e96221847c972f2a545cb818915252e5e2318b96974712142594ba1865611da5cfc24b02fd2e7628785650a492e6e0128b569733118c59a4b97966a2e560878a86968f04ac01c8b4684b70bac12d4b93802603aa5c8c00700262e225c7c6050b9517b62f685e4971b109c26d4b8b8bb617d418b4b89825603aa5abc2e908760c02189c2eb06250ec6179832d16ad0ebe1d783c50761116601c812b16d9096e22c831684b3096413d825a970f00c45bb4b85888211f25c1c04900ee00125c0c03516ff015c0374b0d8c2e16ba582c00b000e040a119c007020908be1198273045d14be1fb8319075114a60318b0482130b5458641078212004c08344b986920dea25ac52f083214a220bc4b9082e12d203fc38106f201fc05f4b7d80f202723c4c0890f112bf62248afc8bdb18742f64b7b81a203ba5bcc079017d2dde03c80a08a9315642ab85968a8f151c2108548830311b40c04b0f858e2c3a5bac2f107c20c3a2ebc61b0bad2dce23285770a892dc61788451061d066e0db81bf0336027a5b7c5450a86094c1d54b6d80f2027a5b5c11f0232027a5b4c15b033600825b3c57709b52d9600a842c96c7116c18ac2eb06292b262a88ac896c30564234842c96bf11a402a817c96bb014403e4b5b8e9a147c3b54b598a9627da5abc03706192d56216855b0a2a0f5a2f6c2eb0bda0c5a5a9c45d08f10bfe17482fe96a318742f64b4f87860f541b14b4d80a601aa5a4c55b16912d2e174843505fd2d2628883d680fb066403e80be968f034407540a588020b5c2bd40a3814600240524b458ab20fe429f85789687045c15d80f702650a6e14d84910ac515ae2ac82cb07e616242bc8465054a0f8c2b5848501e12d061f985590b122cfe165857a967b0f9c2b540f18aae15a42b5850f088e10b2076c0ed001603c2039c157006a113c111816a80e301cc00380708b63186c2d84b3b85aa15f259cc443060d2cde222847a966b0564124817e9667052c1f28144966308241474b2d826e2cb405f4b2f808203ba596c019020915f62ac857c96530bc45944b2b85e2055c021802096530c3c1c5830c926306640da46138c3a184a497c931125e0f5a2f5c6050bd52c9e09b8103003202fa592c0d3051d020608f80809647119c23781d096430f841a4838d06c52c761b78b1c963f12ec0ea4b1d86da075258dc559030211a4236857c963311b40bf4b1782b2060258ac0d702052c4e0688102962302f40ea4b0f83320752586c55907fa13642bd4b0b8bd216ae30b85aa8c1f185c3074b098aae15aa583c61f0bcd2c16237817e96070a845794b018ba2186c2db4aff8a3e0a5c2b04afd890a12c2240c19903a111fe23f841509012bee2d3862695f311942a24ae185322b8257bc62b0c412bb614a8aec95eb056c0ae828e95e706640dd4af186960f5a577c557055a12b42b645a98aa616a2576c55307be147c2b04aeb8bc20b6a574c5df0b6b18942da4ae7854e06d22e7c6250b9d2b9617a82f707ad1926325864900412b8e10b8adc95c30f7c246856295bf080456ec199054e0a3a304c11507be049a2f0c6230bbd16a61ef85608b4316a42f044138b4218242094adb81a20082311c6250c4516fe31685be8c0f18cc2e2c6070b8918ae316862a8b770a9c0db45a78b4e16ea56cc48705120f5a56bc34d06f1) (ReplayFast.packedGroup 6 0x163c5844b8d88422e325f8c3db0ac52b0e28b8ac2963f029c58f4b1987fa2c625f7c44b02cd2fb61578b0885370f6c14d4beb894212642164be9856e15ca5f0c2ad17c12f9e25e8574861b11241864be587da16e25f1c5d70b852f861f18be082f711a40bd4be18b162c9a5c1c1b5089605aa5b7c29d07be12242b14b498a3a08b259cc05b00412cd628f8828964f12945844b17858615cc3038134961b2d242954aff81c6049a56dc6230bc517de13e81b68b730af4299857286b70d6c2fb85b895ab113c0b34ad3888a059a568c445006a05a2567c44115592b3602c8ada9587034c1064ab580b62c5a556c45d09ea11e2547c4f708f52a0e02d8afe8e6f00fc39b4a7382fa2a6c0bf4a6580be2cd23b7c03f089e089c0b5475b8eb60c643b74a55807a0c22524c1a1051d1d8e228804306190dd61b983748eb304ac5be4737888a1cce110816a8b4b110423b42578402095a2cfc46106562e12014c5a50e662b4c0148a490312063c55a8ac3155a2a9401f859f151d1cce0148195149117c6237817c8b4b00a452485a5031e2ab22d2c02914922b0c2d28189156916960148a49032a2b4c2228aa502d62a3c110859f82162a0a1b2c05517850c4e227816a86030a9c5794075888a05a2014c075005100be0178bb080eb01d455680af806a2e5a03ac19103062b4c55a8aa5158500a603a8acf00ae00a45e18a6480eb0c040148a6500620c441d7807100ea2b4c057818b156902be5478a73009201d45698455062a17bc5838055015e2b4419b8acd14aa2f3c54140af80ea2b4c539838509da031c3b78503099a2ce203aca8f062229cc024833b15a2031c18985f10bea0c5c58685cd08ba02bc55a805506220c5c0be8bcf038201d2057c0490386116c057430180522994036c03100d70144034404d88ba2dba014ca8f005229cc026805100d501360148a7300a2020c547804d00da2b3c196833306622b345698ad106ca13b41aa87630a06062c57f8ab480db2a3c0148a7300a2013418883af060201b4569430181060ce419d8acd15a20d9407ac3550ebd01b60c88ac3155a01cc2a88ad4809b032c568833100da0cec5678acd15a6013401584550bda0c02014ca8f00ee0304014812f01ea2f3c024805700aa2b3c55a845b03862e0c18a40f597c22a3a014c759018201dc54780490b3e2b3c1d787371586043407a8a830052169455a8055179d00a6019802900562ab456682210c9b11440b5459f81060cb41998331159a2b4c568836505d200ac1aa8b270c9a1ccc2f280f50b3d1d660608759151e0ebc02b806b80d600cc5f0c10d150501b601b833700d92f7e228816897930fdc1d44a87806a01a21b5c051150d0d961b283bf06d52c5e0e68469162d2bfe0e68afe968b013418a4659815a2f24189407580960c4c32c85f116362c3403a8b4497bb0b141734bdb80560d54206c3890bf617e45838b5108192f2e1af830e9677012c59d81c717952f660cf842c97af0f2c1ea837a97ab107c2574bd380f606825e8c19f033212da5dccb2706aa2e7a2fec3890bfa2c9a585c43700ee00ac0d5808d16160bfa5d6c45d087e13bc23c4ba9887e11e25d2c05700d12e7e2fe8388973b0d241b04b9985a20a3a057c0af01ee05c25cbc05300d12e563128aa0971f2d440274b2780562c9a167c3ff059e04ea002c00501590c2e01b844306152e2e266831696ff117c23e4b71806e2dfa5b7c4f508ed2d7e02a806c968b0564234817f0042081c06e4005961a00125a0c34906c517f62fe85e8967f112451a4b2d880204ea1a5c34b010125ce4b8897307ad103620682fe955313b42728aa8964f0d545a54b1b878a0f341bd4aff88d205f2312c3bb0c492b861f884b895b311bc194462d88c20ca2312c3bf06f518762368b6e8c37010c5b8461780b22c9a30ac0591659180e0ac8b1a8ad7157456c426f89c209ba14dc553053505862b58b40824f04540934131822e04c209ac1170269053e0a78160825304540944123822a048a092c11502490bf617482fc8267045c099417182a205c22b8c5550ae115ce2aa85728c03154c57045e38aa62bfa2b0c5530ac1158e2a985628aeb15542ba45c78bc6171a2dec5e30b7917de30a85f68ba3186c2e845a38c4a168a2ffc62d0bfd174e31685d28bfb185c2fe459f8c3a167a1dcc603077117fe2ff83b88b4718041dc40058b4600122cfc59f00092cf621384b09677012c5d64b3982b22d7a027c04f16c52cde2ab8b3c9633156459f4aef85e22ce256fc463166d037608e80dc8a37156c28d41a182b606822bcc5590af115ee2ac857a82fb05640be417b82b205ea096c119025905ae0ab816a82cf055c0b3416982ae05a20bcc15902f10c261788308861f0bc418744878aba121a2b4c5570ad1159e2ab856686530bcc194420d82ba08321d1c2f7074504ee08d813a8adb155c2b645a9853a16a2185c2f106150c1e178830684a7017c12943c787fa0f1a1d3c46b074d2a9602f8b9895470b445a240a58ab202920dfc3e715dd06e60dc8275037d2a561df837e952713342814a55805a0c022ecc019013902ae2ec80ab152a153c55285db14aa2a4a54fc485095d2a76097814a95370b3456f4a87806e01a22edc0550b5917362ed85cc94f70b4c0a54a6b847e0a3a52ac18b015528d61a483668c3f01440354619890a)) (q (ReplayFast.packedGroup 6 0xd40198369125e23dc0c8890d0a16167c60e87da8b3f117419d84f70b49142e47988f704ee0a143e544bf886e2e7c17f445788ae09bc25f8195121a117448681e3001a003c13b8289037609fc0c4818f11f623dc285817d088a167a25fc189150623ea22bc26f03c612fc3058457032a0dc44944457832a115c4e480430c27063c4ba44578192115a305c3d507860d9c25f80c9035609dc14481bb0e7e0d5c0ca89ea897f063c25f45eb86a22bba25fc4bf00ca30640d58277051206ec1ea811d0786047c59583690312262c1ac87da8ad706244c444bf84de117406481e3001a003c13b8289037609fc541817d0ad6111425f859f884e2f122b5c969154a043c4a844bf9506003c08e811f165611145b08167124a26a422bc3591615059e14283d10b5a059a137c1e3001a003c13b828903760f541e5827f07860a141e8856b0cd2074425f818f032a142c137897d13fa115c4dc450b850a0f4447b890d11fe115e22284630b5a184a137c3c307aa078c1e583d10ad60a2413f866903a212fc0c781950b3e0da40ea8023001a003c13b81bb019209bc22b83590d61115e0d5873e84df09bc31f89c884df115c17581ab0906118c2f589691352111421b826f06b210b430586a30a16104a2f5c463050a0f4455285ad0bd61114309c42d02cf059c28d45eb87960c441e883b312da0d643ee459f80861a9a25fc28904fe19a40e883c307960f541e8856b03c600340078285097e17ac17c8aad032223544628463088616b4216851b170a167c19a83788bd712fc45981ab04ee0a240dd81e304fe19a40e8894909c2120c0e083d507860da4464826f06b2182c309873f175e304225fc1e3006a24bc1e183d5006e0da413b8289037609fc33481d1129204641e583d1097e2ab44808191139226a42ed8aa5075a1de43ee80870e8512fe144827f0cd2078c01a892f07860f5401b83690066138424181d10382008c13b81bb07960f442f588f704de0d64305873f0c26032c25f80ab08ae2c744b945eb89c209dc14281910bd60d6460e890d11e60cec2318b850f97245c11882110f9517ae21b84830bd6124a4a4c8dd181e00cc0c8894913fa26e4552810d12b93046144827f116623340658b1d11a1303e46e803512f92ab65568043006e22f2556c8c9006a25b249bc24916091ac64e1836f18391a9e0208699926e047408d810b12d2254412481028cd319a434c86a7117a30640ca817d08c625d2353c6990cd230640c7819102fa118c46a46998cd21a6447b81910306243435888fa8d330f0c1ea81e3006e0da413b8289037619a449780370d321a9c4b64699806e06440c1869906b22724358898a933b0d6417f46b188c605f2334c3c307aa047c08e8b2b06d2078c01a8277051206ec33488b3031223ec0be8463032a2432334c1ab0cd21a9e1ac86998f8a078439f4669919206244c5817d08c606544e4463f86b210dc308c26f0bd718442f582fe83c709dc14481bb1842078c13b82890376047413f811f133a24bc353869903a2056401082f10c7e3074334891509c21ac4608890d09fe2462334c119182918fe49781190cd218fc4884699925e1a6455683d5023a0f2c08f892102b200841798382925f24bc6078910933b078c13b828903760f5408e827f0786047c1b482f1004205640e88aad12421a644978c25122124be0d381ab12f1248649081c703862672490c3d507960f0c1e88921038a24ba556c11f023602fa0f1c277051206ec13f8aad182630a40e781e2984b23ec47688f7038606a434c41e3955a0f5408e83c3023e309c0d5869903c6308460b8c2b00421abc27b8367184930ae1ea83cb05e61ac427b837a9843047408f8c209853304c13b828903762ab41ea83c306e20d9c6128c2791f6060c0c588f700ea2432612c11d023e06ac3538c1d06ae2cac4c88c23830602aa610c16902ae106c0104c1f856a0b6a353c11d023e1a943538020983b30741ab8353120130764848359138d306660c8183031e230260cc965031222f260bcc170322062c4b24c1792ea060c4ca4c1384ee0a240dd811d023e304c010891102ae25e40d381190cce305c35280870c79305e488815712f2069c1ea83c306ce0dc431e80c11259304e13b828903762ab44cc8c13030625e2609c41b02d12ab61ea811d0786047c0ac802105e2106c1b48aad1222304c0b48978982704640d38c16955b0f0c1ea82f106d2304c0d486a718322ab460dc19112192ab61e183d505e20da40d486a71832106c55689189833106c178835906ae271c60c89c9155a275260cc1a905e213a435884f913a9304e20d8119182606ac60bc6a7182b19a431fc0870c7d304613b82890376047408f8c1102b200840c8841b182705a447b4c11831623ea34cc11d023e1a6434b8020981f06a447b41678446059a606c08b0251125e24b849f08592e2e1c98319017a2e2a605c0f901fa0082291c2f105ea0d82290c5210a4610b2604c421082a14aa603c62b0b7e0b0c5fa81350976029c1c1460d87ee18341c14c05871e2ef2601c299010a04a25d1c4f317452fb6157856883af0fac5f641d383ae09f40e944cb8b0a132c16a857a9803147c4374bf387c62fca5ffc4bb02da0b1c0e84bfd873e03725fdc2a516112fe629a831697ef12f45fac2c307da15d2040c34f01012d2606f8b4897e7) (ReplayFast.packedGroup 6 0x12ce20784ed0762032c5dc447b881e13b404681e301ea05643348023175a0ec4065811d023e0bcc0108bb9006a11ea207c08d03c60f541e180f502b219a41b18023175a2a0c1d88289023a09dc08f89c906aa2f5c1798021006a06d44ba81a70fb50ec6011808d07622eb448643b183c6008c54180f502b20f5408e83cb023e0ec401a802105e60dea1d8c19111ed008e20780f503c6056408e811f004627ac2e482f3004200d4137c1910155008e07a81e302b20f5408e83cb023e008c01a83b0804703d40f1840f00460f541e181590cd20d8c1448277036a12cc137847b939206444b643b18042057e17983788047068c0af802308f5057e01a8c208047056433483b1023a047c0af850b05e6008401184b30196069c1aa897515522e7c5a544b3983623da207c3d501ea0f2c207837888f724240d380aa876312cc48043ad89f611e20f1c28904fe047c08d83b103c6074405f41e3876217ac13b828908f606d40f1811f02360eb405f89050a16133406587470b5613b44ed450b87aa0f2c1e183d1120a069c4b943b184ee0a2423d81b501ea02342858921076216bc0c88929038626522d7c9650386247a1d8c3d5079610fc2d78b4f07620dea285c50b04fe0a240e785eb04ee11ec0da80f50232192420e86970cd6069c04589710d720ec45a7464981ea1924334c11d023e0bc401b80208c930a2413b847b036a02341ea83cb07860d8c60b85af06fd142e23d850a8bd70c4423d85c90b56305a2e5c7550e56022c39e45ab811a09dc144847b036a03d42d78b4f006e0ce4186450b91f6060c47b44e5899a0742259c1a712d911ee54380f4875b0a2413f811f023602fc1bb81d083c7264407a8a871845057e18885c881eb057c28580f503c60eb4046432b939e0cac49343ad87aa0f2c5d6837886572a0c4c541e387aa04741e1811f0236243446a89eb03c60cac0d3897502ae2cac1b183410dd2008401f89430312042c4ca847b13650cae48688d513d6078c1ea811d02320f0c08f818f12ea055c595836306821e0c3e886e9004200fc0b1894301c6209a0f1c11d023e0d542d589c881eb142c07a88d5023e047417981e302b200840c78975007e250c195810b12ad0cae2e589b281eb02345d6808d03c60c440af83d507860cac1b184b30b9617c42d680f50bd60eb40878954875b0eb44e784e50eb613ec4ea43ad87960f441d6875f06aa2454272875b09f6246207ac3cb07a20eb41ea83c306c622cc46888c9182203d2259c08d096617ce27d89be8293046408d81488967078c2378ba90119059e27d840b02cd0cbe1f68b168657023421f811f023a0bcc0f1815900420a2413b828516560cac02081b515b20cbc259822911fe17cc0d386988be704643ba87c901c624ea259c3cb07a2172c5bf83ac865f11bc5d084fb11d1078e19788c102be234445981e3011a0f54144811d04fe0f0c08f8c1916560d8c4648355175a074446e81c510190cbe0f181891832262439b81111271078e28588d5031226520afc50b03c62354197828902be09fc1b781d5031217c44ca432f8a16078c46a890d02be0a2408e827f023e276c19781d1096616ae5958612896723540648343023a047c08d8649031e25d44d9803f1286042c23dc93712ad0cbe28581e302be27f4486811f023616ac05f892883c7078c0af83d507960cbc2308382865f078c0af808d09fa10fc2f9832f08f5078e08f8277051212cc0da808d09fa057c08c827f023602fc0e881e315bd12ce25981190236182e1c681468be70f541e583828967023427e843f0966107c23c416785ce05220afc08d09e617cc0b3843f174611740af4167811a17cc28588d5090a06240c7899512ea26cc0ac8469089630840b3800f085917ce28585f30c1606244ca89b308d2299408789568c7f01dc5e6460b88ba02342798277051206d422584788be7142c0468277051206d446a845d089613cc23c4427884e12da2f5c0cd019224222e4c3d507960de22d5c07701822cea2d2c1911179167e12681028a1702342a8854f032a238447485f311c9115e2428b608873058c0da4369823a04640754335823a047c5da41e38722051a0afc38b08f5053e20f84b6811b078c13b828903760f541e1808d1222057c1b489cd029e236401a892f12f20cd413789ef067606444fc433582320be639e8775010e1f42137c3550fb5053e04681e3031e25e401f814e8423053c46c415f806e2364020814f8222251a046c1e304ee0a240dd83d5078609bc22b850b0356023401b8369029e057c55685a5067606444e4415f83560d6439f81e103f61f1426687e0829f0f0c01b83d506d2142c0d5814f06b21f420a7c0370356053c60e87d0829f06ac1b8892701821d02046c277051206ec0f1826f08ae142c19a808d06b22ab446485eb0b3d023622b826f03c609dc14481bb0a16084419a81ab00460be455688c9008222e40a785c90b56057c03b80c101190be61ea83c305f20da43e8433583c609bc22b8277051206ec285821107aa0f0c19a82f906b20da421c4335955a232419a859f8322235221cc1e304de115c13b82890376142c0d587da842306ac13b828903760f541e1836711a20d5c2cf415f86e222da0a7c43902be06ac0a78c190322084423488d5170a23822d2cc1d138e167e065873e8a170f541e188b3006e))) (q (q (ReplayFast.packedGroup 6 0xb3a2cdc3e1071a102a2bbc39506fe0efc205456b88020b5c2bc40a5899202922a3c1d103aa01e459c450b87be04a2279c349071a0d9a276c0f7026111ee09485bd0c52158a22dc39508150f2e1e5837e861b0104186440f895a2cda1eac38f14690f46043812887972de402e8378875b0b5c5964369888e115a1aec041061d059e08e811f02cd0cde1c584b8864301441bd42eb894e027a13fc01716c905ee1bb81ce82cf055c01d802080c7112401e8bca808f12142bb84f109b500be017804582ce01140bd827f011a008c0318167008a09fc046802302f6016c023427f832a184a023c04507aa0f2c13f8382808b059c023804511aa02342d2427f82ce05ec234821114ca06540c7895712ea112c0468023000e05ac110810b128508460ca89b282cf059c22f843f08f217cc0b3845f05d610fc108808d0046001c0b583cb04fe0f445d68b7f03c608dc2bd825f0a8e0c841d542eb842202345d6802300c20f541e580590705059e0b3827f08c60f2c22e857d042210fc0468023000e05ac02380450ad6088c230807505d613ec23f82e50b3616540df861b08120cfa175c211008e0234022816708c60baa0b3c211011a008c0038075087e05ac00b8157050a0f440b382230a3610b424c847882cf09fc1e5843f04ee04641e1811b08f213f40b3408d80760232108c0471832118c10881e311d108460238c19031e118c4c281e3887e0eb20b8c061075105a646289b3031a2622046c44b036605a2023c3d50796011c046805100aa015c02989530316255c5d68382811b2f0c0114047808e00c40038022808f011c03483d5079601440b8404780e201a419d805506d2078c0c5810d128500be023845b13de023446c833113be0cec4fc8455023a046c01785e516a22d142a7895b141a014c2cf89b6805f0cdc4e6821112f210f4017408d881e011c032808d066e0d0c1088979030a266455289b6811b04444a3810f12b601845a3808c84230844003803b011908461ae89f904221cdc4db4211808e0d744fc845b13de0cec108435d86ba1544504435d86ba236403989b686bb055c08e811f06ba277c179802100c2103a1aec04700ca11c419b831106850cde19b894700820d7419bc45b13de011c19b811111b10d761b48946808f011c1ae805500be2364207c95b032a063c4fc89790a1626da1aec35d09e626621aec999008e0a241e5827f07a2014402b8053125a073c1d581c3100d011e046840f13f2011c018803b11b2064c4bc4047881e27e402389df05e6047408f847b004226640ab818712f1011e22d89ef0b560d744e68351081e27e4276843508aa009402382fe8b570a2413b8119023e027c051803b036d011e02385ec881f023420784ed97822362207c40f08c6063c4bc844508f911ee08e811f02b2018c010445b88b611ec4888385051209dc259c1b707aa04641e1811f0146027401e836088b711ec488838507aa04741e1811f007612cc276838507aa0f2c1bd805111b2116c2074539814e0dea276c06112b6015c08788d888b70e141ea83cb09da016c22d450b8e6e042c4a344ed88f6244408f803b070a0f0c1ea811d09672cac1b08b6a88f7020c23d892d09da12cc279c18911b113b64cc805b004512ce23d892d01060144046447b88f62364053838507aa020c1e5837b00ae023223dc0a7070a0f5404183cb081e008c22dc06306f5103e0c4899887630fb409a432b87be0a742b142eb83122692137c0630be108de08c811b028905ee0c48195132905c602b837a81eb0fb45f28607168501160118007008a22dc02d817b04ee0a240b8817b0046011445b805d00b6016421f88c107aa0a241e5827f175a23740e881c501ea117c23c84fd06f105ee0118045116e016c0bd88c081eb22ec46083cb04fe0a141e888e504ba0ecc11b87fa808b008c02288cd00c6230407a817b8316235207ac023008a233403180610512231445d800704ee03d40da8737021a22e20b8c1bb01eb01d460c40e18232046c0a340458622029c1ea83cb06f6008c07088c100be0f2c1e88311075622cc060828904ee01140e081c711ba03d40dd88d903561d0a07ac02309e611a424284db00be22ec00b828507a205ec08688b9175a23540c888bd08961dbc5b085390a35011601188b300ee0304022865881c30bac4598077014e030401180450512046413f815102da070c0e78c190316235446287371172009c3bd80e10009030607a817101820314459417181ea008c0b888b311da016408788f482e303d401180450196032446888b700ba016c02c88cd118222ec22d832b0bea17340f0826f02e208dc472432b96c62302137c0f51182008c003828904ee30640c588d5088a01d422f81bb09fa11e207ac02300a6014407a88f50182247207ac02300a20f2c02b81190236051c0a2827f07aa09dc07a82e708120dea07ac02300aa001c1b480f503c7043449c40f58046001c08c811b028a0f2c1b4805100a60f4402b83ab04fe0a2402a81cf01ea043448d40f5823a046408d80c103861e7408680f711e61fec12f80e8804703d401181190236051c1c8807080470234011832b03c62eb44f541e381ea078c195826f135e16b403989f50a9627c2137c26f065711ec20781e3004611a40be81c10762032c25d80f502b219a40b684b313860cac22a804b0c7d) (ReplayFast.packedGroup 6 0x51c163825f1232247c23484d482f305e410b419b8aae0a9c1f5833903ae089410c843b025905e60b4825f02de0a9c2c684a50946075c2b382230372066c018800702f21634033895282d305bc2ab881f01c22a6c0b782a7103e0b1c17385830b1a06642ab816902ba081419a87bd027a1ff40e6846902fe005c02f895d0276115c1dd88c5036d1ff615382c705ce155c1018199161e1f2c21187fc8f7b207c163816f054e0b9c2c68583066a155c0b4820502ba080c0cc814707d622b43de846902fe005c46281b70952115a462c205054e059410e84570ad922b6153816312190cd60cc81cf017a0cd23fec0b102c606d40db809908b215923dec199058e2c3c3e584230bcd0cd63de8607115905a61018199054e0a3c01780c1091216ac0db809902ae059419a81690ffa08420b4c48116a605a219ac8c500aa0cd40bf48c5805e12241e1811f033212040e7837100a2148c0104827979e00cc5c9481f82de0a9c40f82c9104d207e0b782a7103e209e173858d042d207e0b7814705be075c25282168ffb118c494475f88be24942a24125810e049210bc1e1103d05be10b816f058e29ea3a3c29d07a118260ca8189155d10e625d8bf488030a74304427b86360c5a0b7c1f710b2085c16e8217058a05bc0bc875f00be0b14164894882df085c162816f03c21ff20b7c21705be2acc10b82df059209ec0b7879f00ce03dc54684011485085e10b81f710b10eb616183ed11ba2fd210bc93b12aa0eb43a38119118a209c0bb8463033210e408c8067042d209e12f817f002e06643e58055054e13444138165036e2eb4033892d948e064451b48c585ca0eb23a3c147027a24ec4aa83ad04be13542348918842f23ac5238add0322085c51b44d582360664532877b02fe1f2c09d801712ba209c1e484850e8d0eb61d6893b12aa051c4968119118a135454d48c59276255449682a705ce05640cc89570b26133458787cb0846118c03388c7147e080c0c885e702c628ca108c21111891ef60fd87bc92af13641e3846d0f9523ce09581b4904f209c5b044d580ce231a1d6c2a712760b9c4aa88f3023606642ac84d5153629cc3bd805f075925564aa895b12ca24ec0cc81cf0176051c08c81990872255a4b2c2e512b70a9c49d82e712b612024aec00700220a9c0b281b7036a12ac04f495b89b213342c948ad83f622b2303c2c30c0d255e033895311d62b8a21cc2a70871255649d891f8332247a4a9ca3b030628da23dc29d07be11ea175c2eb0369254609e878a929307843fe879f00ce03dc5174929925211e24a3c4ff09ea0c5a494c2a71251207e0fd881e92870f4c1c1492d80aa24b249dc1e1102d24e6299832e926f0c64497c3f706f124b61538bcf178601a40b18229050606d23eec3f70fb924a60b284410455249e0288069001202fa25ec2bf0979249620c84789243174c2d94401854e014c03481630801246e04a891a887310e4034491f817a073a48ec05900f9181e0cc81cf0902029c25d8607076110e65e1843891e706644798592904f156c413491b854e04ac04788b30451246605e8b0e897b12f43b786078c0e2fd248bc4bb0ae124565828b9692230664479c2d311e5243604a81b4920b03dc11e48ff87da2d0a47dc09b07d228d247bcb1b075523d615882da8fc3037c3f04401806608a20c0c40105ae06020d6c119035a0a3a479c4cd162107260e48570916f0c6c19f419f833e22da3eec7dd0755121e1a684cf090d23b618c833e91770f1c3e5846d03a1135616a84d503a211b43a14181830222ec3a145658aca08ba136c4c904d9128e2518b3691cb0a441e848e186320c5a2cfc27b0506167a46ec607026523661ff84cd017a301246ac15d116523465fa8b1f076123361ac8ab8919315740ce828e91830fdc602476f87da1dba400c09b100109b61fe857a816702e405941c984da072411d48bd8c46158a2f3c0bb0bcd080e08e820315b902de1ef829d117a049a058c0b7016122f657d85a88d4f149411541ad854e06b435340e78a4a08b2072c0e501ce0082301c2a70506086c0da40b3816600820c0c1810c06016c1d648bb956a180c02f813a917307f40f2881e84eb0a0c13a82890f8902c60588020916f0d3424348b384060082413c2a715ba2bd4102842c8b4b01542d2480187d204b23f0c51d04611f761e683788f9707443bd81d48f8b2bd45ec828e8ef7016c0bf477983c220023bac205051d1dbe054813482bf0bd40af4747854e1d1a3afc05502f11d6e0cc82a7005e2b8c0da4747836e085c147474388020b5c2be473f815213b239ec2ab01362bca395c48b17e11ae61ef8c028d6318041ef8afb18051a9e095822889831304262842c8d470fdc1bf4699833206da263c319075d130e26184c7085915de1f885768d2f0b045f345af869216ba334c29515fd00b60168bb08c270a6430945f187da17c22f5c3f10bd5166e1f8859a8a170a7428544f387c213ca023c465008d19660168b568c93153c56445c987fe17221aec44d06b918fe0218bde8c370a945f9433987d62fb2185c3390615184e1ee8c0c8beb0f7416d8ae9181917ce0e38bf48be30b0c2b945ed853a0f7c2da8623024e2d242d445eb86920e341bf45cd87c20e6420543d187ba0f422e4c2d3017a04ea2d7cb3f06c5169602881d28b3f080c2a342cf81fe)) (q (ReplayFast.packedGroup 6 0x113c51d47c38f86272a125c55b0ab211b41258544927f272c4a287c38cb217945a8893f08da1f0a49fc55b0ab2151412587c3809e265a399c0350442262a35ec54b11c516662ab855905ca10242cc44f7807e1cca17eca070a96285a12dc4f70f86096c2f78b0705fa2e6c08889ab0e6e24fa17ec7c309ee14c42228a3b04b617bc58389d1004a28dc17e802906a22a5a27bc3cf088a0c442ae828b0ab60f24140855902ae291422f861d085a11e427b81d10ca6078435e4a45888a1f0c522847909fe2862522c4630312268a014ca0b0a9a00a24a1c189134d1f0e522833b0f860f241888445151e250a522c445148a2aa4471847908be15344734aa9888a28ea54bc55d0aae13f42574a8f88ba2a3a54ac3d307820d8c0468360952329cc0ab84510bae29fe0c4899694f7152c4d5852d13a129ce0ab8445125129c658e826e93eb13e44f445d78aba156c17989f4851b0bcc2ae83d3051a0f241e081570a9e268c2eb844f0aa22682532c55111c5293e2a889e4948f27942a589e68a5b156c2ab82230a59291627f88ea925315742ad82f3125128fe17985d69477156c2ab852494730db446f4971971e265a21ac55d0ab6055c1788451085910ce21a843313a112fe1a984be862b0a944b8400186a610dc18a800105fd28de012843717610c4e11183129467044453f461186b200ac308406f80aa01ba1e2c3c5081525c62c785688b3f0f940964205840a16a42cf46a3854a163425144d18d460c5a092c3dd0249082e1058970833f13440cf4779851200bc24482770375151e3bc854694430fb46034169852205a24b2c11d12c922f614988bc82d305a40944a1f87920dea506cafb053528261e483d306fd27f61fb83aa86532eac114406180c20ca24fcc011000e02724fac46f08591a8e351832884a7094c1d449f1882a0ca24f7c01b013927560ab89d493d70fac2b649df87920f4c1bc45f5853217d24edc8c7032a26d24eac15b036d12de22584b6939f1104222822a8d4f287c0658a3c842f0a9c10b43bb87761a9a304c609139e062c51c49cf8c1228fa213c419084d053e20a814e939b002400380be919b233455e48b388920c1a138c27104611f0e01a861e832715641008b98830f1f0c4598187032628e2459ca33031a2a423e1ca97155e061451f473b889a149219cc3390e751d2657a88b3051d1cee39d87c303da1d2219cc1f70671143e0ab815d0a1d1ce6253838f11f51a9e1df83788a1f10ac20e86a681cf08b428780e68673077c0f5873881cf0ce4073473b83c2076c39d4775858603dc3ba472b93721d9a34bc69715ee1caa3bac77511fd170e15d85c29393226c28f88348a5b113c29642519386087206bc25101ad271e0188b6c9387006400980be81af035c28b820c90030aac40049bf80be2c524dcc1fb11311dbe160876e936f038c3c5498b93162f3a4d9c0ed14a126be56a8bef0acd08e61698238935300fc0da49a581fe17224ccc2930ac516e601e8b76839318ac0e483b70b71175e2358b548b87170c2eb8904932b23fc2e185d70a6624124c8c3db0bc524160ff89049317004c0774825812a04b23d1c7a3104a20f2207c2ad081d2626156828e81b303641eb4985889612ba4bec01b002a02fa4bccb010cd1243614e890c92eb14641cf820c92e70eec54a49718742146a4b4c96901960334510496d94e20314522496994c6032452249658ab6082c147495d8032002c04f495b8032027a412c0f5104923462df862b11a107260ff81c892af0c641a245018a120dc4280495582d219a20e4c5550a6607224a9c0ed149d252615b82da92732c04091492988c210b22bfc57f014906964578555057a069411a42398ba608d40cb85c9017a03cc0e7816d047124960cc8af302d706dc01d844502d5247e2de862915d9246e1ef85a715d924661ef866891a30b0c468463183fe18bc31885cf0bae0854086823c921b1d1c57d872a8f9b07b43e6464d8086193247bc4410a4d189e16382e68b4f189c2d3866891e7002c009806891bb06ec0db831380760c4a462c01b001a027a456c03b007208a2410c3ed058604ca1d8c2c30761207e18c87fd87ee23da3e3c0bd0f8d1f3e25d80a703a51f1e26681d28f7b2fe40e9478983da1fba3bcc15b02b207423bacbe3047117de215841d0a4916a626884d70859107e20f84b0816307b405845838ab61dd2290c7f112721f3a26ac1d5039e11a40bf4457810a1e2221dcbcf178604b21ffc39f07ad0ce6114844f04590cd629883b2857307744104227871e142206ac0d501d5089600c80ea843f0b640a6421d80b2040a0e4c2b90c56174c0e48234843714c42b841cd807a2df20d7c14705920b9a0d6c5e10b5102c605887e483370b2c2c3826c82df07840f687c682d32ba416d40e196f2001c5b640b1816205a40b78557039a038454d826682ef014402a81ce816307340b4816f0aae0a9c0d780e1029a052c56e8af507d6066c10f821d025a02c41ff8ae48163155c1f581ad0936066445682030162246c2908177039d06be0e6816914f506b615381af035a085e141821d036d06be15381b9044e04b20cdc3eb0aae0a9c2b681af0506066c479822e83370a9c10d819a835f0a9c14781af045507360b481f70ef1066e0d9812c82f3163425285f705cd05a60b7816902f20b9416380e10336) (ReplayFast.packedGroup 6 0x21c1cd840714c5088e0078121003a1bb4039809f01861bec3298221010e0e6c4848a631216101457242218ca6243438641c185e6005c00782f1073601a419f418d83fe08f20c4c08706b5054606f840080e70e5c03940c38e12003c090801d070a01cc04f82f10ca61bec04380c314be2404202815080e70f84039415185e2297c481840715c9030e1aa835308f502b657d832a80eb147406f80b680e70bd4178852306c61224041847a809709145354043844a0272015c3e3062900060158043000210d432689b1044627cc2a8854d13ee117c4f640438002010c2288b28806b0a74575832a80570e14000843508a20f4c1e48157005600d402588d700ea0de4234807280eb235c2eb80738316230a025c385015a00040218220806b00041c2843514e6096a015c065070a000421a804b152200ac1a2803480571174015404b80ca0e14000843508e200d418d8344806b1d8c000402b870a277a000c157000201cc2eb842f009629cc01a802b00ea272c012835305fe03342758b9e80eb012c01a802b0866009427380cd097d01ce01a800114e629fc0c6828c8097000453982f3006a00ac1c28a950ab6055c0ca818913f6265c4ac804b08de2faa000c03500020bf401a8001138a00940158385152a055c22280c313c210dc1a982ff0bd2183c03981a300ea278c0e084dd16a501d626f8bba80e700044e2802b018627841a98035004a10dc17f85e5088a0ba42ae855b02ae2b4c03a800f085a05444f28223135900d60158385152a00040ab8035088a29cc4e28073018627841a989df038315742ad845d085a1bf427a89e881870004539802b070a2a544ac84fb13d101ce000803514e600ac1c28a9509ba13ac4ac89e0806b000403988cf006a01a40158385015f0f4c1e4832080e701cc05782f300560e1454a855b02ae262c2a8854f141628544ac804b08d62faa057c07305e600ac1c28a950aba0a2c2ad828102ae27ec4e5808d0896243c2eb842d06aa265c23389ff03a20714401831f101d01ce056807305e615742ad815711ae237c233842d089e2992039c02b015a232c1a988d709be12ec2448385152a0a2c14081c10a06204c03981d113b601742d6852d0d7a239a056c035174901ce25d828b050207541378813038e248a015c001005602bc03980ad04fe2772056c44514e6233c19d8a8f05f6278a039c0af005601cc00080ad138a27741748437088a030c39b852d1282279432c85e502a227a427f847882a3114c22e845f08c6278c4f3898f090614340a88412818700044d640ad815e00ac5398189015a265a057c0c300560c440008313015e26b2189c313015f02bc51c43138a5a00045274311818611c4015800100ca0c444f18313068627d4436431389d201ca188c0c300560c44296836d0aa22842188c0c300560db44dd42fb806a12ec1e983c90c3e0e0a061c02b018602bc17d819511950bee01580c300e610c430882fb032a22d418988e30a96239c0c5852911850bee23889da838307040e2826f1185030e0008073086227143088907031606544c78365119d01ce00080c313c20bec4ee8311119e062c4d6898f0bb601cc523431185f60bf60ca89dc85f7112c54b84fd05f6233c0c4898f07162b7a17dc33b08fd030e0ab8a73018627ec22585d7132e062413fc0af11ad030e145828114e2062c0ca88c3015f0cc45c040ad85160a04538402b80022764539802a809715742ab84b6800701540344001800202bc001802b93da00ac4f981950316234c4d889930bb62d62015c19511a601cc4d84003815e0c444ef8001015e1114188855d0ab6055c22e842d001e15742ad845d04fe0f4c1e4837b1506264c0c4806911a5000649f80af152a0c442ae83d30ab60f242ac81571296000c222845d04fe10b400780750056000426d837b150602f4025899b031201a446d404b850215641a987010c0e1a12000c28b04f2137427a81bb00960d4c00089351506250c5e188ea80971ccc541899b03122f0c46d402b8aba155c27784ae800724fc001835306aa11544fd808d121d000e0578a950622000c4ac845513f6187427588670bde0d02001c94b015e00ac001808d121e030c17e88f0800713744a5893f08aa27ec000892b1506265c0c485ef11ad000621b804b018e0e2420685fb0bf2000c1c08b0716a20bec00080ad0822076c2494455929602bc18883d307920dec17eca83031606542f788c281870c441e983c90a7100ae17e893f09ba030c4a580cb0bfa27ec495843700562a0c4b885e485fb252c27880af0896252c22a89a70312269c0c588d7031626d403984f714020bf44a287c31405030e02580c317b5248e495818b1245115618883d3079211524acc55d0aae261249fc93f12970c4405789de927f24fc21989cb088a156c2ae845d1506263413f8189150e232a49fc0af0e670c4430ec3d3143d10ce0ca818b1356232c4c680550b5a10ca2f7c051150d1156541837a886729ec4e9425b88ba277a015c02b133908861e983c9064201a2057c25b08660c4405783430aae262c5008c010a9a20a44da8a03044224fa219c0af0622156c1e48559079e15442a7898b11c628540c6861d134102be4c5825b086626d43998945015e04344ac4433806a1154219855113a217bc5a28b9712bd17be2f78b07005a252c39989bc9317)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc108405b80b60584163829f05ce058c0b281b30ac90596163829f02c6016c0148a9b15ba06642dd82170ada00ec0df83eb0309058e02d82c700522b7414f8af50332058c2dd8165007608120c2cb6d002213520b1c16100b606cc1178447058e066414f85830a49016e0148a9b058e2b740cc829f036a058c02d83c9016a135202dc29f033206d416380290602112c2c18af507362c3c02d82fa82c30664014829f058e05843018779051d058616380290072080c5c44029853e0a1c2ab855b000208ac014835b05e100a614f8287000208ac2ad85570a4a0a1c14f800104560b1c17380290b22050c114844d139e1142014c29f050e0004114822b0aba0a2c1e9855b0782155c2ac82c705ce06140958029014607540e7816106d211341b084f90b25061614f8287000208ac2ad85570a4a111c0c280b10e89114601285570ab2164c2048827068d00460088007013d0cde1fb8319066d11163fe831701e612ec1d6443d8a7a14dc0554437895a1cf221ac31913f902060cc808f016a0202219c3f30b120b2c2bc4073852201cc17f443187222a82217c391047902be1f983e30af202bc2bd442d89a6133c055442388be145c05540af88ca2c2424280ae88370fb4202440d8b661884208416987be05a4206803488270c1404b83628823142c195840d810612242794405858616fc31583b10aea029c25d85ea880700f4031830f089a15b2007c00f1599081600782048793003c46a43a7801e1d22072c00f01c90e6e00785a88733003c2604389801e179a059c00f01650e0600787c484eb003c13a436f801e151a0b3c00f02cd0da6007836886cb003c5f54359801e130a19dc00f18150bde00784968323003c5b44161801e2d82078c00f02c102be00780f08157003c2164021801e0082037c6c103fa1ada014c0390eb10096014800112d60644012402d95ee17c2012c0af00e200b401485570ab60cec47b806f088610fc23f84ff09ba0bdc00088bf015625bc4bd80cd004a12fa17bc001051609e40db82f70aae06a43e48c0113790cee13c8287139e01be19d892900dd0cee212847c85fb15742ab8281887e12ba132c4fb096102be01489b4809f0dbc0ec4029805200b417284090a9100a6027802904ca02bc014424b83220bf20f1c67b03b619e2014c02903c6000419d8976830b00040c2828112f506160d481a71225013e0148001009e25dc12581850677063c46b4185851609e400081b512ee061417ec183132d092e014804f000225dc0c788d70306265c02a87d3034e2f04487404f8496013a057c057015d092e0c8800106ca15444c041e3832a00040c888be831700040c5819112cd06160188b5e809f00a4000804f12de06444e5404f8052013c1e083d306c20614000828b04f206dc014897713da06a41a987d0830b0f041e9836100020a2c13c81b70002064405583530fa207b43aa404f800225ec0c889fa8053003c01680010aba0a2c1e9855b04f20f04027815908c6092c216847f03c62e1422184ff036e0d840c282fd0052000419d89810a9a260a19dc1a90fa2063c1a9835911a62e1c48542fd93a615344e84281835623e20c2c02d08fe13fc27a8a08809f00b42ae828b05021564027833b030a0bf219dc46106ee13d40e784da85fb11840f1828b05020744230847d085e000413c81b707820f4c5d3836105fa015c2688b87067602ac0c189928677000419d897f0306267a19dc001067607140c1897b12de0d4c406433b9336263430888fc85fb0a2c14081d105fa0cec0008967038a201217ec00105fa25fa19dc183031e230a027c02d0aae156419d84f5009d0cee01683c907a60de40c2c4ff0b3101be23f84f509fe277a027c2e50b2900b60008987067627a4037894f030a275c21e802d0bca2d441c0804f134d0e064e0833b0702281c1c48868830b003c19d8381140e110c5bf806f129e00044c3855d0ab60f241e783a90dde10b423189a7030a23ac01b8b4d021a258a1c4c3c9079e2a9412583b287030e044e0824b0316269a1c0c54f14310d962ad855706b7111c292433b801e0cec50c854f140e11842ae855b07920f041ad842d0de2102c2cd836d072a2a5c50986f309c2283a1adc4410a9a285a19dc3a712c601bc086894e866312d450b406f8002261c0c7818311d601bc4d3432198022cd4416431586461832189c00f02ce008a119c00b04650c4614888f485ff0a444a442fd831e237a12bc2c504ad0bee163848084af097c12b42f79532063c52042f185160bc217ac2b702d1049e14f812685e706a452b42f1800206da146c001051609e40db400f801e1c2213fc2ad094a159a137c2ad164d096e2c684a517f509160338a290306289a112c4a50d3107062f08c1e82bf0abc096412784be2f7200ec29f003901ce5748126803b080412f822c802f0a4c47a400f801e0704122400f80e60914112800f05ea0bdc00e815f080613f41cc80170c961ba41eb855704f20a2c00086f5036e1a8405084910112244a0afc073048a08941f8815f09ea102a122c423044a106c23c4017802e003c5b58022847b0f8c1f985810815089617982f10dda0e4419e407387c60f9437a80730cd9088e1f783aa84430fe41eb415f87e2057a056c0ad0801030e506861280e71c24376807301860484007801d013e088c37d86530442) (ReplayFast.packedGroup 6 0xd41568225001900d600b81210069005e214841d02b6055c05f866f055627540da809b095e08b4214841d017e19bc15589d502b6055c0da809b095e099424482cd05a6005c05082930e5203d436c40178d221a0c33f801707b622f42ef40bf80de18d40b182cd05aa0b4c322866101ea18e2052c2d5051d02860ac8c1f0142177c37f87290c460f6c4cc40a18792307a04ec5f307610116022816080df01bc2ab8369055a027457a8045029102760508369055a10a42128015003e055c04e80a505ba0b7c16382c502f202dc26d810301d1027604e82d301d602fc06186e281d70da415684a513a902861b482ad05e601bc07582cb014103ae1b482ad05e6027205fc1fd03d21ada05bc015003604e405f40a182c6051a04ec14b00df02dc050809d02c601bc16a82cd05a607f4424872501ea1a32074c15915662b1c5378a8d039619ec07b86b481870794360406f8142079416c806e814302740a1809d055e030c05081630dc604fc34081e90d6e0b5416686e501ea1b4a061c09d055e056c0ab81b504f1027604e80b797c20da204ec09d02ca02da006c00d003602dc0618182813b162c05b800d00360274061c2eb013d02de0ad8157016e059c0c140b782b6055c15281b502c1029608d8557050902862c580a080eb0a840ac82fb058e27540228bad031501ce0ae8157054e08a201ac70507821c3c33780b70e1e00d403a866e806b19bc0d980350cde0a4420e800d003e10ac07585250d0e08ac1cb40358cde00d429880730e260bcc06181e280e70bfc2ef85b50e1e193c03986b9054e1aa201ac70f0cde02dc337870f014a0adc15a8035083a003400f842b02ba055c07585250d0e08ac11881e3018611443f440c38b0a15aa052c29105b606b42ef851d0b6a100406f80b7045605a437b80c30d5100d601a870f014a19bc05b829102ba055c074853f03c60bcc15882db035a177c28e85b502a208c2074c2d9084a10ac2ca8545048e03a403981e3854e078a074c425083a11e4006815b002a006c392845108e61acc5038a05054e0e9a01ac41d0856092c074852504e219bc148800d003e03ac11581eb0bba177c31585b50e260adc5f483b50252020c38780350912101c2048a35048909c633781b3816e1c3a074c41d001a007c21582710a4e03a40d98361150909c605283ef0b9a19bc148800d003e17dc075822b03d617742ef862b0e262fa41da824483d719bc17f81eb0fd109162da8129048a193a125c0a505b2003400f853f04c617dc075822b06b6193a122c085010e1a9203ac2a700e90296229866f0e360914179891b014a092c15386cf03fa190a125c66f08a61c6c12280a503c509161228585089a0914148815d02ae092c22a867b056606b413882da88ab0a440ae8157056a307c0d682718bbe14742da840101be09c41364245848a092e1ef829108aa18a42b0824b056a25543654455852216842de8c1f0802038c33e424582b6055c22a850b01062b9c12244558b7a18a4195848902b6055c2dd824588aa0ad4122445585220b6c2ef862308a9091634681f30cf102de12281b3016d08ae0ae8157154d01d60ae8157045601d411444558d5a180438b4073856e0a440ae815707be06b43f0807288a719bc38d871d056e0a440ae815707be06b4039851d0a3e037c3658231054e1ab40f8865488a307c4330441187e61042052c585014911361f984ca879317742df862b0791070614981c10bc510462c285cc835b06b416d42f382360bca1e4c3b10f9e2fd2158c2b5056219fa1e0c3690c9d0e5e60f85df0b6a188c35482b50bea1bdc208870e86df0214091436984f20d6e0f886a885e7156416b8af484f3058436e426585aa08b60ac815b09c9057e1f5815e8307060c0f1c22d0c7a07cc32e41838c8e1b8c0fa869e82c3058416382cb04f210ac0b082cb058a10942a28265058e0b2400a801f0206078c0ac81570a6603dc5448183151509960b082c7058a1a7413286b484f31acc36281dd0cc109960ee8644838f071c0e28a6c8497147c33e416182c2092c2ab83610496107421581610aae149c0ac81571302060c4d0424b82c209e42ab850f0496097c0b082650ab21acc0f6866084cb10ac2ac84250a8a107423c815902ae09944d38183130d09962ab8429083a05640ad815709ea09940e882f312fe259c4c181c50a661ad2179c1590306268c4cd853303521a72125c161031705640ab818b049625da0b0c15b02ba0584152835a82c31aa41b482e3054605841b7815703560bca1b7c00d13dd0da60ad815d06b70d6c14743618e1e091628f86c682c300bc57a81610489069e54c81a714b90916151829f0c6a197c32183df0b4e0caa0b0c02f15ea0a8c14f8361003e0034074815902ae07b40b0824486c3003400a806886b7003400a801b02320274011404582b6057415089d5008a0a3a178c6cd0a3e1c7a175c4ad055a2752142c2c9054a2bd2117c2a1001a056c0ab801b05d62752116c1f103fa1aba108c5df0b6a188c208420582420512101c12f028907561f8845a836719bc07186c68143003400d8be1094602820c2c3970815059e15681b482cb003400d809d081e23120b1c1190aae0abc57a41618d36038c333405b82320b141518af48053016c3bc8029058e080c0cc829f050a22b41b782e702c208b41148acf02ce)) (q (ReplayFast.packedGroup 6 0x181c468816d0b6604a4334826b10761dd4093884a83d3078440d41099126162408488930b120b2c00e8765103607a413688a6845f156c598401d845e07dc3b24005803a0012117c245045e215a11ec5d9020908be449822f047e05042cd8589081a1ecc20d8896845f08fc449824b0b2208bc226823d1112246c41881271086050407a87b0847b092c449823f045e1d943a385bd0c5216441ca84cd16de1412118c489005e10fc150804503322c3c17d849908c61dec055855b009508be11781410f6216440cd888901ea246c4218127106108be2c887650e8e16cc2de85bf0c5205040cd8231072a08ba118c23d07be049c0f08230845f1d1c2de86290b6618ac043879d0f762bb416087a108f612240938505045e245a11ec23d109a207415d873e849708fc43f8765121a225211fc893049608fc129c5910b3508fe3b2889304961e1c0a0877303361e4c1ed8591072a094c3be82c7099a141c282843f01ea1e04093823f0c422f44468425382821dcc0cd879307da0b0c1ed85910ede17042e286230c6615d425d85050912158c14b877f024e03d43c0424b8f1e07ec3b242498282224a123c391068d0916449814310ad08fe2f1877e844b097c112423d8ede23fc3fd42318bc61fe2117c5330f49064e0a88192845b0fac12d422b8b862d0a114c5890211089614f82010bda086e2e0862f0be2208429880f304ad0626168853f03110036267800c83d7097c014401d803a1c1a0f1c31906920e2c497418987fa0622039c3fb02320e2c1a4833707ae01cc1cf80b282770fec09c813a838f117c04bc0b708f102460488097004102de220843f016d06ce1f4834907160cdc039893700b200840b280790b5d06262bc857d099216720b4c2af07d6100c0af804106ba0c3c22480b680c30d241f0811b07e2172405e85eb02d2135c03083a5022f00941eb401d803a1baa05fc309060e001c4f8401585aa005200ec391003a045c0c481e3017e071c31d40bf803a045c0c481e307c602fc1fa813f081618dc2c581b283c71a4c09f86768313045c00e81890c761a4c0e3c3e3086202fc00e858b038d062632883f503c60f8c11e840b0b1602fc0c48715056e0bfc2ee87030c560d2419b8937026e12ec10d84c683131be40c4870a83c7045c3884189870e06220d9c1fd0ce9045e32881170e0606cc0f1813f0ce1078e05f83ef003a1a5433283e5081616140e3c1fd0d1d06ce05f8651022e007434487150236156448d81f10d921aac0d985df0b6a239437c841103d506ce0f283110d762a6c36a4117817e06cc08b82f505fe021c0e34117803a045a0d9c01d07be045e338813f0d1102fe36f81410d1200761c8801d017e045c1f1823d0dce163c2184117803a10bc08b418985d20bb447283dd0311045e05f801d07c610c42c5872703fa198a05fc0bf072206cc32b40bf803a0f8c1c884310b1e162c0d986e103fa1c6200ec3910e060074388855307de102c1de83d9063227f407980bf05860fb408b40bf803a1c541f780be822f045c17782ed0772171c09941b387da0b0c0c5c1b3014e04d419785c50a6218cc21c839106322f1c49b401d8e22078c00e83ed0e2900760f1818b02860074338418b83c61b7c08b85530452062c1ed82248453177c10842258526307c2ee8715080a1be2108c293183d00762a9811705de0bb41ef829d0bfe168c2d985dd0c42170420086690ac22d0c28e801d183e1b7a00ec0df021a2084368801d0db5078e0f186510b0a07ae0fe870a83c7162436f40bf86320e44218810915460ef405f418587c206120e5c39d02c9071e10886f88387122c19541b3863211120d6c12b135203ba0c9c19904e6081c0db8af3007600820c6c669124206320c5c2ed05de168a0c1c38d15c105e602e862c82d30e3425c416787e20e3430240179052038c3c2400d801a005a0b2c00d0859058e006843c802b003400a400f801a003a0b0c00d1251039600680e482bb003451f415b801a0e6a0acc00d0731055e0068388816700340594151801a0d920a4c00d06b104e6006833a81e3003417b40eb801a03c2055c00d01550086006802081d3144c2b440dd854e064a03bc0f30669012629a8252800b012403b80048187081c5fe40bf8c4a185c1d540b7855e27aa057c249047e0372039c3e9082501be0ae842280b700cc5cb40458542189a00dc27d003500d615d8994803f0aec482401b851609d200bc3f9087a15e200ac581015d00361e08429084a05640ad815d001a005c15089d5091200bc05f801500de129405084db05be190405b81c714ea070c55b40158542275401a801b002a050c35f4015802a016c20e842b028604f44be85270cb61a2c17880a912650056244802f017e005400f8143027a040c4be86bf0dae1a2c07b81590cb61c8405483ad038a29a200dc2a113aa056c0ab81b5006a026c244802f017e030c074815b02ae0a840da809b02b2006c09e8bab12fa01cc16e82e5008a269c0e1893481d31ad436280f5027a19ea061c15d02ae006c12f8328817f056c0ae855905960a3a01ac0350d8608bc32f81e90e4500d60ad8157054206d404189d5091211ec3358635045e07a43394017801a00d400b40a18aae262203ac08708f500d60ef81f70c81005e00686b703c2191a006c00d078201d436e400d87820b640ab80170242) (ReplayFast.packedGroup 6 0x31444c876711b20ae4351814c818b0a6408a80ad004e220c445883301c6048c2d9857f111a155401388330ece077440889a503d22112044c08701121dda056c72b004e20d43b3821f0f16045414a83d1010e16cc0be81af018a213c43187ef03fe02b40cd81a4818b0d443b380a3052a0f442db85b107ba021c10b857f01c61d9c14a82430b9202f45c580f30226031443c884111de0af40ad42438ece009c121839312a5085e2bf8767052a0f442db85b101c60fec1c28217019a044c079824306320d62121c7d703ba202210bc5c9029a09b426687c70b1a0c420d7c76702fa26940b7417d842e226c0a682a1004e1634252827f035e0ad40be4217829a1d9c3c5829507a216dc2e88027042e213c4e48214842f0a541e885b70ba2163413f851d042a211a0bec9110592046c16780ff0172140410b817d0485071655881c5158909762cb825c82b704540ff815b0cd1001614e828907da1554002429188f222dc23f428987da1a5a13bcabb157a0d5452e42138b122a8a102c12f040907364598290800b0454245800483170e440c540ad81c624e4056415f871a0f840e684f282a7105420f402f87c22e72011ca2f022229da00cc2f50032123c1954019860e223a003c11d02ae00bc24481190236001c01180190c1616aa00cc02306260a2413b802f091212ca004c2a307d6163458484950012057c5e9815280130a8c1f5858d161212542ab82dd003200240a9c2dd05460fac2c685691612111c08c80e90a5504d6299889c826700d444e40ad83fe038c109402781621d9a002c29d038602b423d8621004e16fc0a98133000a04d21adc29906dd0d6607d84c50fb9062e1f6818a869702f40a24151891212840178150835710fc54f41a98ab6157405541a7834e06a40d58a5286770cec3248abe867714742a686491581097625a825c82d713ec0b5430d82ea13341ca80bb0f790ade1f883d684df09bc4dc419386922eca048c119099a02420bac2ab023205d20a8c199059a08bc0a4815082eb0204266815183320b34117848102ea064c0a881b681230fdc46080bb050a0e3c1f48349056e09f419183d701220e7418642d589b20b5445d433583e61d02194ca7d05ca2a12141c0530209085e141821684db0a941944245823a0912106c0db041906b60d680ec84d7046c13640ef84d603ba00cc11d003103a62ad80e8865f13ec4ab432d863a0dea195c48d11210b061a482c085eb0bd43f143298b1a189a153c3f706920a9a0c7c18f12590c46552850685630ac403540fb81f60eaa187c55907fa0df2186c0f107a90ba603c8020841b1464106403180622df212ec9c91595090e12e84410485027631785c1013908e605b8b52843318c42b9419d968608ac2e0854d0b9e08520aac19d090d003e020800e82a7054c0aa823482f305e41bf41e983fe0af411c415b847216ca050c02b0c36111c2c782a507c6155c1638199008a082405080e9028608640ad81e9041a002c4ae82e8842f085c46e42ad855a12a4220856c848b0664166824481cb039409642d385a603ba0f4cb0f05f600ec0ba81e8861302f418441938002064a184c4cd0f790c1e24888b080ef0c6431585bf07ee288441085f1079a01da006c00d1631085614a821482db16440b6424f849e26fa17fc55f0039033e1968b70800b033c00242f7928e0ac217ac7f309161fd212bc03104ad0b061fb8b0c832706640c9422185820882104c02f04121de2165c0ed04f212d45ad8a84832b08fc0958bfc831f06540c78aaa848714ec2a0824281f703ec1d7400d85960032179c96d019a031c51242b59812159a0c9c17303260c4c147403b83320a8401d40c1805e0304104c4890b55064e10481750325090e12182b48443156411042f1863e117c1d742ef88862d4a07dc39d0a89030e11f812b01f6030a176c3f7062e0dec5e3834d08ca2d9a081cb050022040a0ddc3af073a2dca01dcb03007606da0b5c16b0375040e4ad810285d728cc52142e983320a845c18b0285b710545ea42d3823a2c92168c1bb089606d2160c3cf12ea0a3a15bc3d3126e009215ac8c9015508560ff80e304290ace0d08b1285630cf401b8344854f09f40ab415982b20c8c142429386321f72148c76303710a2e15683bd073a15a41248b08850b0d241c78378807700ec5b641918166064213ec11d07fd06460c88093004109e639680e30e9909c61a2833f08860c3a052c5590332029204dc09b100101ce1f4807281370fa404d834904e109d6100825c84e712ac24e80aa83230644010427186c60c341b3426d81660e7c1ba89fc84d72cbc019834284cb2a340878a42832306441a542578066057a125c39d0a3508fe047823e849312a42954245840e0282118c129003a16342c7876503f622920d0c013000e03ba004c1a1001203ba00cc01901a629220f8c12903cb050c44941cd839a2e72094c01d03ca04a42c583e303a904a6094876483cb2174118814b0eca079448881f10fd507963b281e5103108fe04a802084631d9442e81fd114907a6254849b015504a60fb81fb10bd042620c8b3c803b1d94449801d021204a40fd8253114d05b626683950a0a08c42834109803a1d94084812983ee2182084c01d110e224c3b282490f72042445481e902861e4404383dd03f6229c2c8812903da1fb2094c2c70332))) (q (q (ReplayFast.packedGroup 6 0x1cac0cd872b016201ac0a387a30e72022c39584dd004e005c3d3884510a20f6c01685e2802f1cac26e8027006a005c00f822b0baa0ed456d4017802e1f02032c065019a03a2004c1430e5606741f582a3008e15a40a1872b0162075c223852b0a2230240f280f50abe03dc16282e7001213342838123170903de39584dd004d03d602383eb028609ba023c58f0b1a1caa017c13f06320cdc05c80bd026e011c07a802f09e6057c01e819081270f8c04940f5873e088a010c11d0041001607a87690eba070c31085bf000a1d9c0b1876d0e9e05642c482bb01ee04c43b280a7027a003207ac00503361db2002c005034a03d43a74005800a1da43b385910242049c1654005800a06963b3814102b100163ae82c30009068e15d84ec831f063c3ef419d872a0e4c435402f871a00ba06fc377013901261f785350092088a054c27701be02a2091c52f049a10d2035c06b0245005e299851f052e005a06cc11d01b1065e0cc82cd15360b4a023c349071a24dc26380470b35063e311899081c707b40714177859a06640bb412b8256008a04dc09b028904ce0998a30831b251c5ca414d83ee05320c4c1f703f6216a091c76705fe048a0c0c135044505f607280410045058e0a08766825b04b4072415b846627e411e413d863204f20acc73502b207dc3d441598e6a05640f6879682b305643da873503c205b43cd41598f6e07ec39a404d888601320a6c7ff03c21d42056c3f70159052e52a81cc822b13bc0d54113857603dc08983b50339044e089854d0319005e00b83b5076e158408a8620827b0e4431284308273066415082c7051d04ce0638a228193032435340238046043e086810f1455049614880e481d303a40868111146103a653c810f145903961a3800c81bf0d5c46640c9819a032452d40c5868a0032054c27714b20d4c52d409d86820032042c2a901c900ae16f82e3051d005e15e8218801b04f443581410eae21ac042858f001a00ac0a58785002e04941ad8865081e1f4a042c00d0056052c3c281330056052c3c2891910dd00363d5886b001a03ac438886b0b1e03d4062400d8f56052c3c2802b10de100406f829f10d6003441f820104be0894073843310e1003607a814b0f0a00ac437850b010621ac43887570e8e21941f08589003a00341c685ae805721ac0ac80a9054a21ac01580eb0b1e02142d9862b0b7e0274074882f076220842f88bf5014e03cc29884bb10562c3c18a89af00e22e140c740e990d602a407585b30c5616d443885f1043614cc41f409d90d602a407585b5013a053443840c5824e20fa04ec0a910d603ac04285b5105e02743fb40a990d602a42c480e8815303a44358757018a1eac2d985bf015208a440240e9818a02142da88710f56053441440c5828221aa042c0c510d603a443a80eb10ee02140a087ad0b6621cc20d81ef027103a62de862902962bb43c240c5810a16f431485b30c5616fc435814b0f0a03142c4858f15da21ec43e81410f5e0ec45fa8bf7014e12ec4058b0f03de1f62062c86b0b6e1744062883f02961e1410a851d0a3e00ac43740c590d605043d5886b041e084c04285b310e221b40a580ed10d6005c06284b501d103163158bf50c3600ac604844708ee0312042c14b0f0a247c437820f029603b443580170b222f84351808482b305043d5414d81ea05320a5c14b10d5053610d883e8297050c09ec85503ee1d5a09dc9a5025104e600e87650faa2f840508873097a201a054c0a9057e04c400e80f7154620fa00bc143002d04d61de83c4810b028c528808505f104ce0908017080220b2096c06900e2015c19e4123804e13744dc41158a660af42aa81ff0c56174c0e482350ae208ec3cf819717fd022e09a8846804f009c01ac08b0295009e01a8899004e163408a4027806a009c08ac7bf011301ac4494027804e22640448847045a1e2c12d83d904fe147441a811392f20852071c799027a1dda044c089006a25443da40898242051c044806b0fd50226044806b1071022644c86a30242022405180e3136500d644c8a9d004e044c42380351069044e0cd88510ee202c4099883c81ff06a41c040fd81fa16442c488b081fb22bc2c388aa81f3092c105810481e30f841a482b6811701ac094408988ae1d84045872e810b068c04485cb010a1e0a077c0ef0222043450e40ef9496043c50d40e986422a12044c0890b9503162718a80816f12d4076827916b629f2049c58b081501ee2b48b0901d20922039c2ab104901ae049813d0ece009c0358073031226e44e484b504c613244358b8b0302071440b407390d6024c039816907d60abc03582d7004e046c18c80c501fe03e407e80b701e208841a180ef04ae04b403d802081e30c641a7813904ae0d0a05bc093027a04dc2bf83eb0ece216405b80f1069a058c1e388b881e315641fd811b07ae072c1c140c5812601ac2bf8767027a21642e488b880d71d9c04989b9018a01cc0b4886b0726024c1f582af11da095c21d806b01fa207a062c093027a009c134825c80e7024c09e802710d601cc2ab854913920cc2049c027106a009c0a680930abe147c07689b7096a0ca2056c49f02b203c2049c78b015a22040a680c511360b24013811b0aae0f9c0df84ad0582113c0dc8099012604e4135813a818b1d9c06280850fc903163f2876703ea) (ReplayFast.packedGroup 6 0x16e0098323064a0644139809906cd00f601e82e880a30b0c061404d80260232025c55b07420332005c01300160c3a022c233020a01ac06c404381aa27f201ccad10c7e016201bc039008500c602d80d2805300dc0144023859a03ea008c07b004600440064023812a00c40888bad004500c6048836b007e025403d80c509ea0bba015c0070289008e048803f00262d04036809c80230c64118400780f2005c01889c7013e00f40728031002e271c020814301c2028c0508079013e00f401d804b008a0bec003819908b2004421f816105ca00ac12780228097015c30c82810139011608a80de8063010400b8045009a0174028803116f2135c025405d809a0ddc022835f00b30cfc006404d808a0d7c1a48041002e015c04a83cb01e201340188059175201141af8095002e010402b83490796013401880e480b31184072404d858e01740d88b23009501161a48041002e015c08880c7007a01f41e58041002e031c088803d00fa2de402c8051051a011402682e51722008a026cb9111d22584085894c808b0ddc0208017018e044401e807d16f20144066804d01b614540478b8d009e0114280404d818a013406840db819a010400b80c7022200f403e8b7900b201444e1801301de0e8c08f82e5004501f6003828d02ae04e406d80cc80970b1c02082a1013201f4139896502ad011602b80d30023010400b805701460044070814305420824050807d0076011421f82fd022a12bc17d8ad7009614d2077c03902821162074c9cd04e1032e06480cb05ba0b8409f80590c2a0904093824d01fe12d407c40cb81d2032c0774143802e028c05280e0817f039405f80c482830354066413f8082041a054c1b9034e02a209ec0130692057404a4137966600d209ac02d099a04ac1a58972825b077c3a5412b809e141a092c0470289048e1a4805702f20252014cbc100cd00061508199036a00045818489058e1d6c014411f80b600d2054c0a90fb50446009803f173903ee134827504cd02be1dd80ae81ef07f40f38730805f06ec4fe402180b600bc0108192805f004c08f8af0801300bc00440938126002207ac181001103c6129800881d72e5400440e3827a002206bc18d0011034e0c2800881a304d400440cd81e20022063c15f0011030e0c580088163084c00440af83aa0022050c0a1001102960b68008812f08a4004406180c2002204ac167001102460c18008811f10cc004408d88620022045c577001102262e6800880f7166c004407389e60022035cb750011017e075800880b70fbc004405787e2002202ac5810011013e2c880088093162400440418282002201fc38d001100d62058008805b0f94004401587c60022009c3e10011002e1d08164800700241f28119027e06641558017002a000c005843b0026167c11f802d059a081c14783cf015e24f408888c6805b0984083812a8027002400b813f055606645db81b5007e00b2005c1a10012005402a805f002e05cc13082ab027e00cc2cf40038012005400b82ab027e0f94005859f00e6000c009817300be09840194013801208fc061839f0091002e00582ab033206b2005c015055604640058013073e034c068803502fe065c0008195126100d600483ef08da11bc1d94033976e008a013c3910011007e18c800c802b002400f801704c6009c09f801505d60acc1324015803e005c13180270556066400a816b0c110056004801f002e098c0138015055604fc08c859507e60294019802315860f1a019c20d020e035c0b88b14804f002400f8015002e0aac0cc83e500e210ec16a8431061a165200ac009004e04fc00f8437055600540f8800907de095c038891500d2015c11180fb05160bc40b48032804f0024013801f002e10dc1558015025200245f083e507de00d4156875f075205a4035828a806b05a40204027886e05a40068017004e0c7c094402780122f8404b8009048e003200fc009003e09141668199086e2f8415583e5004e013c2cf8073047e2e5c02c81d9047200d2027c009059a04640cc801f004e10dc5f082ab07ca016c02782ad00f605a4035c4090249013e013805b003e10dc0cc82cd006b002415583e5023201ec0b4840901c9009e004801704d2007c5f082cd055606641f2811904b2071c013825700f610240be4027803e0aac2ab8119032e002400f801704d20914155859f047e05dc00482ab0256167a00fc2ab004e20040cc82cd003e249408a81d0803f00241f2802700e6007c0bb8068803f009c01a864d00120aac0cc813f0b3e2004047801f036d00d601a80418686003201ac199006a0b341b6804e806b0664166809d02f6074200fc2cd033202340a881d1039e007c54f837706e2112404e4033881204b2013c0090232066416682ab045e005c01a8095007e00cc0208027037a2c8413482db1752061a033cb21001100d600b8269059a0aac08c819716f60a1c12a402d83322e0c5794027890205242508af2802f050c004c7670112005c01a8147024200240718789006a009c395819d00ce0a8c00b816f099a00b405380c703a625cc0b9843b147a0b94179402d8162005c3e6816f03da00d4004872b0336005c3f883b1003a1704048818e804f1cac01a819d002e05bc266819b0f7a07b40538520802f1cac00b8089028e05d449d401f96ba01b40da4017806a)) (q (ReplayFast.packedGroup 6 0x24741d74003801a005c016808d0026013c02a802a800300340008015040a000c003800b00e6019c037807900da1cec04a81e3174e150c03d82e50675002e0018027024204bc007800b091204440638091066e00dc067815b05ca0194087807c8017020c003800f006a11ec022800b0fe9003e00180310039001e00180490099000e0018097000d000e001805f0242028c01f8027006a00645338a6100ea01740224003803e00d4001889100c21f8a001c01f012e003c03087da8003004400d800d040a000c01a8007000100d6028801c80030004442400f803e20540318891000f01fc00e400180360004001801d00fe0144451400380360484097801d00e20b1c0cc82a1004e0c640018035039e1874127828e80070664150803b000e015c16880468003017c00d812100d201ac2d985bf0086007403b800103d6000c0124001812e0484097805b001e068c00080a7020600d2021c01d0b7e009c090812f00ee0c6402980a701c2273403f8059057e04c407980f500860b940868a4c80ff009c18c8053009202c430b80f48037003400ac015024204bc092808c801f0094089805a800b003c00640038006006c002407d82660012032c0650009012e025800480eb01d400240798006054a00cc0030031015e02b861880a7000c029407181820012037c003021101b60018afc80d7243400240698e8e0012031c4bd00090186358800480bf021c002405d870e001202dc00310a501660018822809f000c4504047800612ba01fc003082d00f6001885a8067000c3f3402f80062122015c003113d00a6001802a804b000c41b402380061e52010c1fb0009007e001888280270024094400f80ae046401e83490ab200b4012853f04fa0e740d984c6801707d4002c00b00820564006802300090026028800c800b1db4005808f000a14fc3b240058016017c3b5801700be0024002872c80171d4400181f90ed10026004802105b20034009811106060c14007803302aa051402b811b003e002c09e8742803f015c01f8349032202cc1964013800600843b48335003e12ac01082d9001202540b28237007a0e743b2400f809e1d02004c00300121da419a80208013000c004802105b2003c03d80470289003e004876d0eca003c00187690042014407b400f8012008416c802e8013015c3b2802105b2004c08d8349007e00240308117073a0e7c19c805b012202e40598029001d013e001876903e60082023c4370b2900be01f809a804300843a8802f01621d92017c07b008e0b9401782e3002e01040ac876d04361dac10085ed0e5900be00b80b680430084017876d009201ea017c76500421d4c2ac800d004b015c018801306920cdc0f18319001209f410e802e804300843a8402380a21d92010c56f00821d940108059003e00bc04a401f803e1d92010cb0500460c6419283a5004a0082011cb05012a0244128821d009e0e7c011802515f214ba02cc0310019014e17680ea8043004c010404f80260a9a005c11d0015012e0018188808b011c07e403d80260c3a01cc02711c100d6013881e806700fc47d402b83e21e3a011c11d0095006e00d81fb113d006e48d81fb0f19003e04a8349007e015c1bd8013018a016422e8443007a02ac30c83668007014c0ce801b009e000c09d83088007006c0278053099a008c00185a5150e2f0c49882ab0289000e00d819d0056000c197800c800700ac02980230036013c02b819d012613340cf8a93003e251c1bc80590fba02d45e381450886003c0378bbf00060aac073402b806a006c011802b09f6013c02981750006099c0838033060100d603f801a8057014c02784cd033a00d428180e5001a0c740a280810006018c01c4023833a00ac011801b009e01740064039805a0212011c02b006a006c027802300e100d602984cd033a0112015c01b009e015c0ce8053099a13ec015894707760a1401c80b50176051401a80590b72021413481a700d500d60ce806d0616021413480a88057003400d804f00470c64094401b8046015c0ce809300a613340448035015e022c1df83c3005a04d405e834b005602941638505084e10fc00d847d0f9624dc199812701da032c165402380ae0674049805300d2008c09b80a500f9008e02984cd00ae0674011847508c201c41428aef00b1008e02984cd033a008c2358045818a0c5c15880708047013c02984cd00ae06740118379178e04a2011c04f00d210542108057033a024c02984cd08de0c6c191832700e20094072807906e6011439d833b0046099a03cc057033a2ef405f4069833a014c26680bd04f60032029c05300820534096875080a7067402b807900a6004c1a484a70e7228d41e58069044e01fe027814480d313d403d405380fe0264027806900a6067404e80c501ca14241bb88b301c6007204ec06900a6003404e8319003902760ce80e901ad026603f819d00a6015c09b84f500f203940a5807f033a014c02b813709ea01a44ab801c80ff01a4006801d00ae067418c829311c201fc080861680fb1314210819d009e04ac2828475029e02b40914079867203c419c805300fa013c00b80a300f101f63a081db0e9501e60ce896880d703243a0406980ae06740494053924e06740388053103e015c049801c80a723cc038819d00a60a0c034831905ee038a02ec9570251) (ReplayFast.packedGroup 2 0x102b201040254001804200040018029000a002401140058052080c04b807f0019000e00b80030016003410885df0c4617742df81290abe04640978027006a0c640278005003e0f6c14d81c100660094003802f0346029c02984d90071001e013800701b9002e00b803c800f0c6429f8bc91636)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18048 : (runProg 6 (evenMask 217) (s18048,get4 s18048 0) p18048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h44 h60 h64 h72 h76 h80 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5537 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),Z6664,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2424 109),Z3735⟩,⟨⟨Z244,(R (R (R Z5797 u42 42) u48 48) u106 106),Z244,Z244⟩,⟨(R u93 Z1492 93),(R Z7282 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2680 u84 84) u124 124),Z4210⟩,⟨⟨Z558,Z6062,Z558,Z558⟩,(R (R Z1736 u36 36) u42 42),(R Z2888 u88 88),Z4620⟩,⟨⟨Z988,Z6392,Z988,Z988⟩,(R u103 Z2028 103),Z3293,(R Z5132 u43 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5579 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R Z6730 u64 64),Z1347,Z1347⟩,(R u113 Z2512 113),Z3873⟩,⟨⟨(R Z296 u72 72),(R (R Z5849 u42 42) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1528 93),Z7541,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2773,(R Z4332 u36 36)⟩,⟨⟨Z671,Z6118,Z671,Z671⟩,Z1800,Z2979,(R Z4706 u48 48)⟩,⟨⟨Z1091,Z6440,Z1091,Z1091⟩,(R u109 Z2128 109),Z3318,(R Z5241 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5667 u36 36) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z6834 u28 28),Z1389,Z1389⟩,(R u113 Z2550 113),(R Z3994 u72 72)⟩,⟨⟨(R u24 Z356 24),Z5978,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1568 29),(R Z7721 u28 28),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u103 Z2816 103),Z4406⟩,⟨⟨(R u80 Z813 80),Z6200,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1867,Z3045,(R (R (R Z4806 u42 42) u72 72) u106 106)⟩,⟨⟨Z1148,(R (R Z6532 u28 28) u64 64),Z1148,Z1148⟩,(R u109 Z2316 109),Z3462,(R Z5306 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5741 u43 43),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z7011,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2604 113),(R Z4046 u72 72)⟩,⟨⟨(R u12 Z460 12),Z6018,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u80 Z1644 80),(R u24 Z2844 24),(R Z4531 u43 43)⟩,⟨⟨Z908,(R Z6290 u64 64),Z908,Z908⟩,Z1971,(R Z3181 u64 64),(R (R Z4871 u48 48) u72 72)⟩,⟨⟨(R u24 (R u20 Z1207 20) 24),Z6584,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,(R u109 Z2357 109),Z3619,Z5477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5546 u36 36) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),Z6678,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u80 Z2481 80),Z3765⟩,⟨⟨Z263,(R Z5806 u43 43),Z263,Z263⟩,⟨(R u93 Z1496 93),Z7318,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2734,(R (R Z4227 u42 42) u106 106)⟩,⟨⟨(R Z563 u76 76),Z6070,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1760 u106 106),(R Z2892 u88 88),(R (R (R Z4656 u42 42) u48 48) u106 106)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z6406 u28 28),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,(R (R Z2053 u36 36) u39 39),Z3300,(R Z5160 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1354,Z6751,Z1354,Z1354⟩,(R u113 Z2517 113),Z3879⟩,⟨⟨Z308,(R Z5862 u43 43),Z308,Z308⟩,⟨(R u93 Z1532 93),Z7553,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2778,(R (R Z4342 u42 42) u106 106)⟩,⟨⟨(R Z695 u16 16),Z6146,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1815,(R (R Z2995 u106 106) u124 124),Z4730⟩,⟨⟨(R u24 Z1108 24),(R Z6494 u28 28),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2236 u108 108),Z3339,(R (R Z5261 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5689 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1394,Z6876,Z1394,Z1394⟩,(R u113 Z2554 113),(R (R Z4010 u36 36) u72 72)⟩,⟨⟨(R u24 Z365 24),Z5990,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1582 93),(R Z7730 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u103 Z2821 103),(R (R Z4443 u42 42) u106 106)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6218,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u109 (R u103 Z1899 103) 109),(R Z3050 u124 124),(R Z4815 u72 72)⟩,⟨⟨Z1161,Z6546,Z1161,Z1161⟩,(R u109 Z2320 109),Z3491,(R Z5433 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R (R Z5768 u36 36) u42 42) u43 43) u106 106),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z7055,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u113 Z2614 113),Z4132⟩,⟨⟨(R Z506 u76 76),(R Z6026 u64 64),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u49 (R u1 Z1669 1) 49),(R u24 Z2853 24),(R Z4556 u36 36)⟩,⟨⟨(R Z932 u84 84),(R Z6358 u28 28),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1975,Z3207,(R (R (R Z4885 u42 42) u72 72) u106 106)⟩,⟨⟨(R u24 Z1211 24),(R Z6600 u64 64),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u109 Z2364 109),Z3635,(R (R Z5493 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5554 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,Z6692,Z1327,Z1327⟩,(R u49 Z2495 49),Z3816⟩,⟨⟨Z282,Z5816,Z282,Z282⟩,⟨(R u29 Z1503 29),(R Z7490 u28 28),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2754,Z4246⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z6082,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z1765,(R u113 Z2927 113),(R (R Z4667 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6418,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,(R u103 Z2061 103),Z3310,(R Z5181 u43 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5619 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z6771,Z1358,Z1358⟩,(R u49 Z2523 49),Z3883⟩,⟨⟨Z340,Z5871,Z340,Z340⟩,⟨(R u29 Z1554 29),(R Z7585 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2782,Z4356⟩,⟨⟨(R Z745 u16 16),Z6156,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1851,Z2999,(R Z4770 u72 72)⟩,⟨⟨Z1131,(R Z6504 u28 28),Z1131,Z1131⟩,(R Z2240 u108 108),Z3434,(R Z5279 u43 43)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5701 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R Z6916 u64 64),Z1402,Z1402⟩,(R u113 Z2558 113),(R (R (R Z4023 u42 42) u72 72) u106 106)⟩,⟨⟨(R u65 Z434 65),Z5998,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1592 93),Z7810,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u103 Z2829 103),Z4467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1924,(R u60 (R u44 Z3066 44) 60),(R (R (R Z4852 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1196 u88 88),Z6560,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2324 109),Z3566,(R Z5464 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z5773 u36 36) u42 42) u106 106),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1484 93),(R Z7151 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2628,(R (R Z4163 u42 42) u106 106)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6032,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u113 (R u65 Z1695 65) 113),Z2868,(R (R Z4570 u36 36) u48 48)⟩,⟨⟨Z962,Z6366,Z962,Z962⟩,(R u103 Z2013 103),(R Z3233 u64 64),(R (R Z4897 u48 48) u72 72)⟩,⟨⟨(R u24 Z1215 24),Z6618,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3645,(R Z5502 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5572 u43 43) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1337,(R Z6712 u64 64),Z1337,Z1337⟩,(R u113 Z2508 113),Z3856⟩,⟨⟨Z292,(R (R (R Z5843 u42 42) u48 48) u106 106),Z292,Z292⟩,⟨(R u29 Z1508 29),(R Z7517 u28 28),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2764,Z4316⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6098 u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u103 Z1796 103),(R u113 Z2939 113),(R Z4679 u43 43)⟩,⟨⟨(R u93 Z1070 93),Z6430,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2070,Z3314,(R Z5217 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5638 u43 43) u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1381 u28 28),(R Z6807 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2529 49),(R Z3982 u72 72)⟩,⟨⟨(R u103 Z344 103),Z5962,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1564 29),(R Z7689 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2786,Z4386⟩,⟨⟨(R u80 Z758 80),Z6182,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1860,Z3038,(R Z4799 u72 72)⟩,⟨⟨(R Z1144 u88 88),(R Z6518 u28 28),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2312 45),Z3455,(R Z5301 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5733 u42 42) u48 48) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1410,(R Z6982 u28 28),Z1410,Z1410⟩,(R u49 Z2589 49),(R (R Z4028 u43 43) u72 72)⟩,⟨⟨(R u65 Z447 65),Z6010,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1606,(R u103 Z2833 103),Z4506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6272,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1943,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4862 u36 36) u43 43) u72 72)⟩,⟨⟨Z1200,Z6572,Z1200,Z1200⟩,Z2329,Z3589,(R Z5471 u36 36)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5782 u36 36) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),Z7180,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2676 u84 84) u124 124),Z4194⟩,⟨⟨Z551,Z6048,Z551,Z551⟩,Z1712,Z2874,(R (R Z4595 u42 42) u106 106)⟩,⟨⟨(R Z983 u84 84),Z6382,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u103 Z2024 103),Z3260,(R Z5096 u43 43)⟩,⟨⟨(R u24 (R u20 Z1219 20) 24),Z6654,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,(R u109 Z2420 109),Z3689,(R Z5515 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5542 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1286 93),Z6668,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u80 Z2470 80),Z3741⟩,⟨⟨Z247,(R (R Z5798 u42 42) u106 106),Z247,Z247⟩,⟨(R u93 Z1493 93),Z7285,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2682 49),Z4218⟩,⟨⟨(R Z559 u76 76),Z6064,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1750,(R Z2889 u88 88),(R (R (R Z4651 u42 42) u43 43) u106 106)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6396,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,(R u103 Z2029 103),Z3294,(R Z5148 u36 36)⟩⟩,⟨⟨⟨Z35,Z5583,Z35,Z35⟩,⟨Z1348,Z6732,Z1348,Z1348⟩,(R u113 Z2513 113),Z3874⟩,⟨⟨(R Z297 u72 72),(R (R Z5852 u42 42) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1529 93),Z7543,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2774,Z4333⟩,⟨⟨(R Z692 u16 16),Z6120,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u103 Z1808 103),Z2990,Z4714⟩,⟨⟨Z1095,Z6444,Z1095,Z1095⟩,(R Z2133 u106 106),Z3321,(R Z5242 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5674 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R (R Z6838 u28 28) u64 64),Z1390,Z1390⟩,(R u113 Z2551 113),(R Z3998 u72 72)⟩,⟨⟨Z357,Z5980,Z357,Z357⟩,⟨(R u29 Z1569 29),(R Z7725 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2817,Z4414⟩,⟨⟨(R u80 Z819 80),Z6210,(R u80 Z819 80),(R u80 Z819 80)⟩,(R Z1868 u108 108),(R Z3046 u124 124),(R (R Z4807 u43 43) u72 72)⟩,⟨⟨(R u24 Z1154 24),Z6534,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2317 109),Z3463,Z5420⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5745 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z7015 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2605 113),(R Z4047 u72 72)⟩,⟨⟨(R u12 Z471 12),Z6020,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u80 Z1648 80),(R u24 Z2847 24),Z4538⟩,⟨⟨Z926,(R Z6292 u64 64),Z926,Z926⟩,Z1972,(R Z3182 u64 64),(R Z4872 u72 72)⟩,⟨⟨(R u24 (R u20 Z1208 20) 24),Z6588,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,(R u109 Z2358 109),Z3620,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5549 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1299 93),Z6680,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2482 u108 108),Z3810⟩,⟨⟨Z267,(R Z5809 u48 48),Z267,Z267⟩,⟨(R u93 Z1497 93),Z7330,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2748,(R Z4234 u48 48)⟩,⟨⟨(R u12 Z567 12),Z6072,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1761,Z2893,(R (R Z4659 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6410,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,(R u103 Z2057 103),Z3304,(R (R (R Z5173 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5611 u36 36) u43 43),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,(R Z6753 u28 28),Z1355,Z1355⟩,(R u113 Z2519 113),Z3880⟩,⟨⟨Z321,(R Z5864 u48 48),Z321,Z321⟩,⟨(R u93 Z1534 93),(R Z7556 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2779,(R (R Z4343 u42 42) u106 106)⟩,⟨⟨(R u80 Z708 80),Z6148,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1847,(R (R Z2996 u106 106) u124 124),(R (R Z4758 u36 36) u72 72)⟩,⟨⟨(R u24 Z1111 24),(R Z6496 u28 28),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2237 u108 108),Z3375,(R (R (R Z5270 u36 36) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5696 u43 43),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1395,Z6901,Z1395,Z1395⟩,(R u113 Z2555 113),(R (R Z4012 u36 36) u72 72)⟩,⟨⟨(R u24 Z369 24),Z5992,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1583 93),(R (R Z7731 u28 28) u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2822,(R Z4446 u43 43)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6224,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R u109 Z1906 109),(R u60 Z3054 60),(R (R (R Z4819 u42 42) u72 72) u106 106)⟩,⟨⟨Z1167,Z6548,Z1167,Z1167⟩,(R u109 Z2321 109),Z3505,(R (R Z5436 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z5769 u36 36) u42 42) u48 48) u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1469 29),Z7087,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2615 113),Z4134⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6028 u64 64),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u49 (R u1 Z1675 1) 49),(R u24 Z2856 24),(R (R (R Z4563 u36 36) u42 42) u106 106)⟩,⟨⟨(R Z933 u84 84),(R Z6360 u28 28),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1976,Z3208,(R (R (R Z4887 u42 42) u72 72) u106 106)⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),Z6606,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,(R u109 Z2365 109),Z3639,(R (R Z5494 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1328 u28 28),(R Z6700 u64 64),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u49 Z2505 49),Z3818⟩,⟨⟨Z283,(R (R (R (R Z5838 u42 42) u43 43) u48 48) u106 106),Z283,Z283⟩,⟨(R u29 Z1504 29),Z7493,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2757,Z4247⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z6084,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R (R (R Z1787 u36 36) u39 39) u43 43),(R u113 Z2928 113),(R (R Z4670 u42 42) u106 106)⟩,⟨⟨(R u20 Z1005 20),Z6420,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u103 Z2062 103),(R Z3311 u124 124),(R Z5182 u43 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5620 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1359,(R Z6795 u28 28),Z1359,Z1359⟩,(R u49 Z2524 49),Z3885⟩,⟨⟨(R u103 Z341 103),Z5954,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1555 29),(R (R Z7587 u28 28) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2783,Z4366⟩,⟨⟨(R Z747 u16 16),Z6160,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1854,(R u60 Z3006 60),(R Z4775 u72 72)⟩,⟨⟨Z1140,(R Z6510 u28 28),Z1140,Z1140⟩,Z2241,Z3451,(R (R (R Z5292 u42 42) u43 43) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5704,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,(R Z6948 u28 28),Z1406,Z1406⟩,Z2575,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u65 Z440 65),Z6000,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1593 93),Z7835,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u103 Z2830 103),Z4470⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6242,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1936,(R u45 (R u29 Z3115 29) 45),(R Z4858 u72 72)⟩,⟨⟨(R Z1197 u88 88),Z6564,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2325 109),Z3572,(R (R (R Z5466 u36 36) u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5775 u36 36) u43 43),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1485 93),Z7165,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u60 (R u20 Z2646 20) 60),Z4174⟩,⟨⟨Z512,Z6034,Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),Z2869,(R Z4574 u36 36)⟩,⟨⟨Z979,Z6368,Z979,Z979⟩,(R u103 Z2016 103),(R Z3234 u64 64),(R Z5067 u43 43)⟩,⟨⟨(R u24 Z1216 24),Z6620,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z2411 109),Z3649,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5575 u43 43),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z6714,Z1341,Z1341⟩,(R u113 Z2509 113),Z3861⟩,⟨⟨Z293,(R (R (R Z5845 u42 42) u48 48) u106 106),Z293,Z293⟩,⟨(R u29 Z1509 29),Z7523,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2769,Z4318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6102,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 Z1797 103),Z2942,(R Z4686 u43 43)⟩,⟨⟨(R u93 Z1076 93),Z6432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2073,(R Z3315 u124 124),(R (R Z5228 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5641 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1382 u28 28),(R Z6817 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2530 49),(R Z3983 u72 72)⟩,⟨⟨(R u103 Z345 103),Z5966,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1565 29),(R Z7692 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2787,(R (R Z4395 u42 42) u106 106)⟩,⟨⟨Z776,(R Z6190 u28 28),Z776,Z776⟩,Z1863,Z3041,(R Z4802 u72 72)⟩,⟨⟨(R Z1145 u88 88),(R Z6520 u28 28),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2313 109),Z3456,(R Z5302 u43 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5734 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,(R Z6984 u28 28),Z1411,Z1411⟩,(R u49 Z2591 49),(R (R Z4030 u48 48) u72 72)⟩,⟨⟨(R u65 Z452 65),Z6012,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2835,Z4511⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6274,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1946,(R u109 (R u93 Z3150 93) 109),(R (R Z4864 u36 36) u72 72)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),Z6578,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,(R u45 Z2337 45),Z3613,(R (R Z5474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5784 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1489 93),Z7207,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2677 u84 84),Z4198⟩,⟨⟨Z554,Z6050,Z554,Z554⟩,(R (R Z1733 u36 36) u42 42),Z2877,(R (R Z4596 u42 42) u106 106)⟩,⟨⟨(R Z984 u84 84),Z6384,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u103 Z2025 103),Z3261,(R (R Z5108 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z1220 20) 24),Z6656,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,(R u109 Z2421 109),Z3690,(R Z5526 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5544 u36 36) u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R Z6670 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u80 Z2471 80),Z3756⟩,⟨⟨Z261,(R (R Z5801 u42 42) u106 106),Z261,Z261⟩,⟨(R u93 Z1494 93),(R Z7291 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2708 113),Z4220⟩,⟨⟨(R Z560 u76 76),Z6066,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1751,(R Z2890 u88 88),(R (R (R Z4654 u42 42) u48 48) u106 106)⟩,⟨⟨(R u20 Z992 20),(R Z6398 u64 64),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2030,Z3298,(R (R (R Z5150 u36 36) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5593 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,(R Z6747 u64 64),Z1349,Z1349⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R Z299 u72 72),(R (R Z5853 u43 43) u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1530 93),Z7544,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2775,Z4334⟩,⟨⟨(R Z693 u16 16),(R Z6126 u28 28),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u103 Z1809 103),(R (R Z2993 u106 106) u124 124),Z4718⟩,⟨⟨(R u24 Z1096 24),(R Z6446 u64 64),(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2230,Z3327,(R Z5252 u43 43)⟩⟩,⟨⟨⟨Z88,(R Z5675 u48 48),Z88,Z88⟩,⟨Z1391,(R Z6862 u64 64),Z1391,Z1391⟩,(R u113 Z2552 113),(R Z4002 u72 72)⟩,⟨⟨(R u24 Z359 24),(R Z5986 u28 28),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1580 93),(R Z7727 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u103 Z2819 103),Z4418⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6212,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R Z1869 u108 108),(R Z3047 u124 124),(R (R Z4808 u48 48) u72 72)⟩,⟨⟨(R u24 Z1155 24),Z6536,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2318 109),Z3465,Z5422⟩⟩,⟨⟨⟨Z141,(R (R (R Z5754 u36 36) u42 42) u106 106),Z141,Z141⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z7029,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u113 Z2612 113),Z4123⟩,⟨⟨Z491,Z6022,Z491,Z491⟩,(R u80 Z1651 80),(R u24 Z2850 24),Z4550⟩,⟨⟨Z927,Z6350,Z927,Z927⟩,Z1973,Z3195,(R (R (R (R Z4883 u42 42) u43 43) u72 72) u106 106)⟩,⟨⟨(R u24 Z1209 24),Z6592,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 Z2359 109),Z3632,(R (R (R Z5489 u42 42) u48 48) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5552 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1304,Z6682,Z1304,Z1304⟩,(R u49 Z2490 49),Z3811⟩,⟨⟨Z270,(R Z5810 u48 48),Z270,Z270⟩,⟨(R u93 Z1498 93),(R (R Z7352 u28 28) u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2749,Z4238⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z6078,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1762 u106 106),(R u49 Z2895 49),(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R u20 Z999 20),Z6412,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u103 Z2058 103),Z3305,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5615 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,Z6756,Z1356,Z1356⟩,(R u113 Z2521 113),Z3881⟩,⟨⟨(R Z323 u39 39),(R Z5865 u48 48),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1535 93),Z7559,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2780,(R Z4346 u43 43)⟩,⟨⟨Z722,Z6150,Z722,Z722⟩,Z1848,(R Z2997 u106 106),(R (R (R Z4761 u42 42) u72 72) u106 106)⟩,⟨⟨Z1127,(R Z6500 u28 28),Z1127,Z1127⟩,(R Z2238 u108 108),Z3382,(R (R Z5271 u36 36) u43 43)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5697 u43 43),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,(R Z6906 u28 28),Z1396,Z1396⟩,(R u113 Z2556 113),(R Z4013 u72 72)⟩,⟨⟨(R u24 Z372 24),Z5994,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1590 93),Z7761,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u103 Z2823 103),(R Z4450 u48 48)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z6230 u64 64),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R u109 (R u103 Z1911 103) 109),(R u60 (R u44 Z3055 44) 60),(R (R (R Z4831 u42 42) u72 72) u106 106)⟩,⟨⟨Z1193,Z6550,Z1193,Z1193⟩,(R u109 Z2322 109),Z3506,(R Z5438 u48 48)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5770 u36 36) u42 42) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1477 29),(R Z7106 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2616 113),(R Z4152 u36 36)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6030,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u49 (R u1 Z1678 1) 49),(R u24 Z2859 24),(R (R (R Z4564 u36 36) u42 42) u106 106)⟩,⟨⟨Z936,Z6362,Z936,Z936⟩,(R u103 Z2009 103),Z3209,(R (R (R Z4888 u42 42) u72 72) u106 106)⟩,⟨⟨(R u24 (R u20 Z1213 20) 24),Z6608,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,(R u45 Z2398 45),Z3642,(R Z5497 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u28 28),Z6704,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2506 113),Z3830⟩,⟨⟨Z290,(R (R (R Z5839 u42 42) u43 43) u106 106),Z290,Z290⟩,⟨(R u29 Z1506 29),(R Z7514 u28 28),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2762,Z4251⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6086,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1788 u36 36) u39 39),(R u113 Z2933 113),(R (R Z4671 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6426,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,(R u103 Z2064 103),(R Z3312 u124 124),Z5189⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5633 u42 42) u48 48) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,Z6798,Z1360,Z1360⟩,(R u49 Z2525 49),(R Z3978 u72 72)⟩,⟨⟨(R u103 Z342 103),Z5956,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1556 29),Z7625,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2784,Z4374⟩,⟨⟨(R Z748 u16 16),(R Z6168 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1856,(R Z3025 u43 43),(R (R (R Z4777 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1142 u88 88),(R Z6512 u28 28),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2297 45),Z3452,(R (R (R Z5293 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,Z6951,Z1407,Z1407⟩,(R u49 Z2578 49),(R (R Z4026 u43 43) u72 72)⟩,⟨⟨(R u65 Z441 65),Z6006,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1594 93),Z7846,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2831,(R (R Z4487 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1937,(R u45 (R u29 Z3121 29) 45),(R (R Z4859 u36 36) u72 72)⟩,⟨⟨(R Z1198 u88 88),(R Z6566 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2326 109),Z3574,(R (R Z5467 u36 36) u43 43)⟩⟩,⟨⟨⟨Z194,(R (R Z5777 u36 36) u43 43),Z194,Z194⟩,⟨(R u93 Z1486 93),(R Z7169 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2660,Z4175⟩,⟨⟨(R u12 Z513 12),Z6038,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u113 (R u65 Z1704 65) 113),Z2871,(R Z4584 u36 36)⟩,⟨⟨Z980,Z6378,Z980,Z980⟩,(R u103 Z2021 103),(R Z3235 u64 64),(R Z5092 u36 36)⟩,⟨⟨(R u24 Z1217 24),Z6622,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u109 Z2412 109),Z3651,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5576 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1342,Z6715,Z1342,Z1342⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5846 u42 42) u48 48) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1510 29),Z7531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2770,Z4322⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6106,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 Z1798 103),Z2946,(R Z4690 u43 43)⟩,⟨⟨(R u93 Z1077 93),Z6434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2121 109),(R Z3316 u124 124),(R Z5229 u43 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5646 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1383 u28 28),(R Z6831 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2532 49),(R Z3990 u72 72)⟩,⟨⟨(R u103 Z346 103),Z5974,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1566 29),(R Z7707 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2796,(R (R Z4396 u42 42) u106 106)⟩,⟨⟨(R u80 Z806 80),(R Z6192 u28 28),(R u80 Z806 80),(R u80 Z806 80)⟩,(R Z1865 u108 108),Z3042,(R (R Z4803 u36 36) u72 72)⟩,⟨⟨Z1146,(R Z6524 u28 28),Z1146,Z1146⟩,(R u109 Z2314 109),Z3458,(R Z5303 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5738 u43 43) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R Z6987 u28 28),Z1412,Z1412⟩,(R u113 Z2602 113),(R Z4034 u72 72)⟩,⟨⟨Z455,Z6014,Z455,Z455⟩,(R u80 Z1638 80),Z2840,(R (R Z4526 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6278,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1963,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4869 u42 42) u72 72) u106 106)⟩,⟨⟨(R u24 Z1204 24),Z6580,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u45 Z2338 45),Z3614,(R Z5475 u43 43)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5788 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1490 93),(R Z7245 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2678 u84 84) u124 124),Z4202⟩,⟨⟨Z556,Z6052,Z556,Z556⟩,(R (R Z1734 u36 36) u42 42),Z2878,Z4608⟩,⟨⟨(R Z985 u84 84),Z6386,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u103 Z2026 103),Z3263,(R Z5109 u43 43)⟩,⟨⟨(R u24 Z1221 24),Z6658,(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3691,(R Z5527 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5545 u36 36) u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),(R Z6672 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u80 Z2477 80),Z3763⟩,⟨⟨Z262,(R Z5805 u43 43),Z262,Z262⟩,⟨(R u93 Z1495 93),Z7312,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2731,(R (R Z4226 u42 42) u106 106)⟩,⟨⟨(R Z561 u76 76),Z6068,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1759 u106 106),(R Z2891 u88 88),(R (R (R Z4655 u42 42) u48 48) u106 106)⟩,⟨⟨(R u20 Z993 20),(R Z6400 u64 64),(R u20 Z993 20),(R u20 Z993 20)⟩,Z2046,Z3299,(R Z5159 u43 43)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5608 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1353,Z6750,Z1353,Z1353⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨Z300,(R Z5858 u43 43),Z300,Z300⟩,⟨(R u93 Z1531 93),(R Z7545 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2776,Z4336⟩,⟨⟨(R Z694 u16 16),Z6130,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u103 Z1810 103),(R Z2994 u124 124),Z4719⟩,⟨⟨(R u24 Z1107 24),(R Z6448 u64 64),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2235,Z3337,(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5688 u42 42) u48 48) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,(R Z6873 u64 64),Z1393,Z1393⟩,(R u113 Z2553 113),(R Z4006 u72 72)⟩,⟨⟨(R u24 Z363 24),(R Z5988 u28 28),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1581 93),(R (R Z7729 u28 28) u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2820,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6214,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R Z1870 u108 108),(R Z3048 u124 124),(R Z4809 u72 72)⟩,⟨⟨(R u24 Z1158 24),Z6538,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2319 109),Z3467,(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5757 u36 36),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z7030 u64 64),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u113 Z2613 113),Z4130⟩,⟨⟨Z502,Z6024,Z502,Z502⟩,(R Z1654 u88 88),Z2852,Z4551⟩,⟨⟨(R Z931 u84 84),Z6352,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1974,Z3206,(R (R (R (R Z4884 u42 42) u48 48) u72 72) u106 106)⟩,⟨⟨(R u24 Z1210 24),Z6596,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u109 Z2363 109),Z3633,(R (R Z5490 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5553 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,(R Z6688 u64 64),Z1307,Z1307⟩,(R u49 Z2492 49),Z3813⟩,⟨⟨Z281,Z5813,Z281,Z281⟩,⟨(R u93 Z1499 93),Z7390,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2750,Z4239⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z6080,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1763 u106 106),(R u113 Z2921 113),(R (R Z4666 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6416,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,(R u103 Z2059 103),Z3306,(R Z5179 u43 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5616 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,(R Z6768 u28 28),Z1357,Z1357⟩,Z2522,Z3882⟩,⟨⟨(R Z325 u39 39),(R Z5868 u48 48),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1536 93),(R Z7582 u28 28),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2781,Z4354⟩,⟨⟨Z724,Z6154,Z724,Z724⟩,Z1850,(R (R Z2998 u106 106) u124 124),(R (R Z4763 u48 48) u72 72)⟩,⟨⟨Z1128,(R Z6502 u28 28),Z1128,Z1128⟩,(R Z2239 u108 108),Z3385,(R Z5275 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5700 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1400,Z6909,Z1400,Z1400⟩,(R u113 Z2557 113),(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨(R u1 Z408 1),Z5996,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1591 93),Z7789,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u103 Z2827 103),Z4454⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6232 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),(R u60 (R u44 Z3060 44) 60),(R (R (R Z4842 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1195 u88 88),Z6554,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2323 109),Z3564,(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5772 u36 36) u42 42) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1483 29),(R (R Z7127 u28 28) u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2617 113),(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6031,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u49 (R u1 Z1679 1) 49),Z2867,(R (R Z4566 u36 36) u43 43)⟩,⟨⟨(R u20 Z941 20),Z6364,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u103 Z2010 103),Z3211,(R (R Z4890 u43 43) u72 72)⟩,⟨⟨(R u24 (R u20 Z1214 20) 24),Z6610,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,(R u109 Z2409 109),Z3644,(R Z5501 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5567 u42 42) u48 48) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1335,(R Z6708 u64 64),Z1335,Z1335⟩,(R u113 Z2507 113),Z3854⟩,⟨⟨Z291,(R (R (R Z5842 u42 42) u43 43) u106 106),Z291,Z291⟩,⟨(R u29 Z1507 29),(R Z7516 u28 28),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2763,Z4314⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6090,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1789 u36 36) u43 43),(R u113 Z2934 113),(R Z4678 u43 43)⟩,⟨⟨Z1042,Z6428,Z1042,Z1042⟩,Z2067,(R Z3313 u124 124),(R (R Z5215 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5634 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,(R Z6805 u64 64),Z1380,Z1380⟩,(R u49 Z2528 49),(R Z3979 u72 72)⟩,⟨⟨Z343,Z5958,Z343,Z343⟩,⟨(R u29 Z1557 29),(R Z7629 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2785,Z4378⟩,⟨⟨(R u80 Z755 80),Z6178,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1857,Z3037,(R (R Z4778 u43 43) u72 72)⟩,⟨⟨(R Z1143 u88 88),(R Z6514 u28 28),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2305 45),Z3454,(R (R Z5294 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5732 u42 42) u43 43) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1409,(R Z6958 u64 64),Z1409,Z1409⟩,(R u49 Z2587 49),(R (R Z4027 u43 43) u72 72)⟩,⟨⟨(R u65 Z446 65),Z6008,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1595 93),(R u103 Z2832 103),(R Z4494 u48 48)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1940,(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1199 u88 88),(R Z6568 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2328 109),Z3575,(R (R Z5468 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5778 u36 36) u43 43),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R Z7177 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2675 u124 124),Z4183⟩,⟨⟨(R u12 Z518 12),Z6046,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u113 (R u65 Z1705 65) 113),Z2872,(R (R Z4594 u42 42) u106 106)⟩,⟨⟨Z981,Z6380,Z981,Z981⟩,(R u103 Z2022 103),Z3242,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R u24 (R u20 Z1218 20) 24),Z6624,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3675,(R Z5511 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5577 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1343,(R Z6720 u28 28),Z1343,Z1343⟩,(R u113 Z2511 113),Z3868⟩,⟨⟨(R Z295 u72 72),(R (R Z5848 u42 42) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1527 93),Z7540,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2772,Z4326⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6114,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1799,(R u60 Z2959 60),(R Z4702 u48 48)⟩,⟨⟨(R u93 Z1083 93),Z6436,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z3317,(R Z5230 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R Z6833 u28 28),Z1388,Z1388⟩,(R u113 Z2549 113),(R Z3992 u72 72)⟩,⟨⟨(R Z347 u72 72),Z5976,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1567 29),(R Z7720 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2810 u39 39),(R Z4402 u48 48)⟩,⟨⟨(R u80 Z807 80),Z6196,(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1866 u108 108),Z3044,(R Z4804 u72 72)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6530 u28 28) u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2315 109),Z3460,(R Z5305 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5739 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1440,(R Z7000 u64 64),Z1440,Z1440⟩,(R u113 Z2603 113),(R Z4042 u72 72)⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,(R u80 Z1642 80),Z2843,(R (R Z4527 u42 42) u106 106)⟩,⟨⟨Z883,Z6284,Z883,Z883⟩,Z1969,Z3158,(R (R Z4870 u43 43) u72 72)⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),Z6582,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,(R u45 Z2339 45),Z3615,(R Z5476 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5796 u42 42) u43 43) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1491 93),(R (R Z7247 u28 28) u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2679 u84 84) u124 124),Z4206⟩,⟨⟨Z557,(R Z6058 u28 28),Z557,Z557⟩,(R Z1735 u36 36),Z2883,Z4618⟩,⟨⟨(R Z986 u84 84),Z6388,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u103 Z2027 103),Z3292,(R Z5121 u43 43)⟩,⟨⟨(R u29 Z1255 29),Z6660,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3733,(R (R Z5535 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18048 ok18048)
