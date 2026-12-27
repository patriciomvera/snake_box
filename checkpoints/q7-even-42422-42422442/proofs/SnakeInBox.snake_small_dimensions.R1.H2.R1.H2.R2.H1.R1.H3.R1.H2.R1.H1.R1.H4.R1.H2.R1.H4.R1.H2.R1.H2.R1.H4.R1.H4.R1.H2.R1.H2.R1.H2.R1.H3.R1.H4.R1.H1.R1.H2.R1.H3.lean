import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s38104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443580601) (lf 6789140487533087719438) (lf 57349)) (node (lf 1261038683667218440) (lf 878297595318222876) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515703) (lf 139648446742556) (lf 1515703) (lf 1515703)) (node (lf 12618104422856248672326) (lf 891797948437413910) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 13356032135) (lf 3522845) (lf 7674593214670058078230) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 900827139535339566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 109962840309806) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3260743) (lf 135253084520516) (lf 1171471)) (node (lf 130304007577741) (lf 1008918473160097859) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532526851584983048) (lf 117661971955796) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16443580645) (lf 1130531063778312272) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 3187075) (lf 7674737355146901635140) (lf 15944596496403)) (node (lf 16308920467) (lf 9371846788543219826704) (lf 16308920467) (lf 16308920467)) (node (lf 14966988999) (lf 698139315632504846) (lf 14966988999) (lf 14966988999)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 107762072190996) (lf 1597575)) (node (lf 1302683) (lf 10469531676) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 105563719991326) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 11811553307) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110511187370119) (lf 3309863) (lf 8707800033984021921814) (lf 110511187370119)) (node (lf 11879637129) (lf 963877534721294388) (lf 11879637129) (lf 11879637129)) (node (lf 106115624304824) (lf 9371810779537410097204) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 1130531061630828592) (lf 1843423) (lf 1843423))) (node (node (lf 96217938927759) (lf 3391829) (lf 134156257230956) (lf 96217938927759)) (node (lf 34637770711055) (lf 15033172035) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490495625) (lf 16845438984) (lf 13490495625) (lf 13490495625)) (node (lf 7449927751) (lf 1130538761970434152) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339658901) (lf 774698305241579536) (lf 9003056051943247773766) (lf 99516339658901)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 936833944174329870) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144045712696983726) (lf 9076689871766028861448) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8560172037099036901396) (lf 4630683653)) (node (lf 1302559) (lf 918821190502998046) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 95669054717996) (lf 2056347) (lf 2056347)) (node (lf 1646745) (lf 15838961772) (lf 1646745) (lf 1646745))) (node (node (lf 1155085) (lf 3506485) (lf 135250937036836) (lf 1155085)) (node (lf 1044936280432230564) (lf 963877534855512118) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681115941660810297348) (lf 7896107283534492270646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1071957876786708536) (lf 942181) (lf 942181))) (node (node (lf 44531361882121) (lf 3440993) (lf 9002893903664964468772) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 85771570872336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 1130533257969762312) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 1008885487811190800) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 139648178307096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 108861046964236) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 127553416003606) (lf 4764803079)) (node (lf 1351717) (lf 810742495423397932) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 1130531060825522212) (lf 1826971) (lf 1826971))) (node (node (lf 86321394720901) (lf 3522875) (lf 130853695766576) (lf 86321394720901)) (node (lf 59926403964965) (lf 12885450816) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 8265096213702441074752) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559501) (lf 3162479) (lf 9002839867066505691184) (lf 114910844559501)) (node (lf 11879702673) (lf 7527055287578597376016) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 828747552983023628) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 900803493190197272) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 7896017197248293535772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879316) (lf 1071941933398343700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783975) (lf 82472901722126) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286727) (lf 2089211) (lf 9002749776382260445198) (lf 286727)) (node (lf 10268893333) (lf 878301993364799516) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 94568603549726) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 1044920335768289302) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 40133315338247) (lf 3473695) (lf 7305739397988488773654) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 918841538044854318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 8265105211006091182126) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 1098969578946330662) (lf 15101304989) (lf 15101304989))) (node (node (lf 25840603766799) (lf 3457353) (lf 130855172161606) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 1144026466477916236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 123159664394326) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3441021) (lf 9076689904751377694788) (lf 29139004497941)) (node (lf 31339638579221) (lf 123154966773776) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966988943) (lf 16845488142) (lf 14966988943) (lf 14966988943)) (node (lf 1648386740300103782) (lf 7674674271766769500168) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 1335443) (lf 1040449) (lf 129752305074196) (lf 1335443)) (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 112160789856286) (lf 1548459) (lf 1548459)) (node (lf 1843415) (lf 12349300792) (lf 1843415) (lf 1843415))) (node (node (lf 110511187370117) (lf 3457325) (lf 8781695096670051434518) (lf 110511187370117)) (node (lf 15637733513) (lf 13087703092) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 112162266251316) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1098975076504469552) (lf 17114587351) (lf 17114587351))) (node (node (lf 10671480967) (lf 3539285) (lf 6494001601647080685604) (lf 10671480967)) (node (lf 91277957880799342247591950) (lf 17046986878) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035209) (lf 792718755695558664) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670533) (lf 819744752043212816) (lf 9003074071839315427408) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 98966247473176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 1062934733740933134) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 8781713103371979554824) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8560226080294565445652) (lf 11074084997)) (node (lf 855771350710796430) (lf 963857187447791646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 98967589650476) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 16375832692) (lf 761931) (lf 761931))) (node (node (lf 24740957921293) (lf 3424567) (lf 108862791794726) (lf 24740957921293)) (node (lf 1044936280432214152) (lf 13087719478) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111478853765) (lf 9371864823832450269238) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 1130538758749208632) (lf 942187) (lf 942187))) (node (node (lf 10035389073414974177288) (lf 3228003) (lf 9002902910864219226148) (lf 10035389073414974177288)) (node (lf 35737416622125) (lf 7084261372214724771856) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1130537656016338952) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140266056) (lf 8559955857719852957704) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 84022336846697872777953286) (lf 1143993478645309456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104703966975552176150) (lf 7895918118056491204636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1130500273425743892) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 134149814779916) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 135249997512726) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 918828892922937388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 7084360467899201519662) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1107975678689460260) (lf 2056395) (lf 2056395))) (node (node (lf 112710479126669) (lf 3440961) (lf 108863999754296) (lf 112710479126669)) (node (lf 59927477723173) (lf 918844280247222307) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130517868967493702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638247921714299016) (lf 3342703) (lf 8707746005082144538672) (lf 7674638247921714299016)) (node (lf 106114751766673) (lf 98965710602256) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 1130512367516958732) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742797) (lf 107761266884616) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551489900690) (lf 954852741401444376) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 1130538756333289492) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 91268994875406) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 1711431637323710524) (lf 8707908115977032499214) (lf 1106053)) (node (lf 10268876937) (lf 918823944650850332) (lf 10268876937) (lf 10268876937)) (node (lf 1581241) (lf 7084360459103108497438) (lf 1581241) (lf 1581241)) (node (lf 14967038151) (lf 1130534358420930582) (lf 14967038151) (lf 14967038151))) (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 9002839852772854530070) (lf 79791760533807327459983364)) (node (lf 12282290311) (lf 13087653934) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 7084369478396991160372) (lf 17114325151) (lf 17114325151)) (node (lf 1008927826794610844) (lf 1130504673351368752) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9961376916589078724614) (lf 3457357) (lf 129756331606096) (lf 9961376916589078724614)) (node (lf 1433647) (lf 14228676692) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130480481410842632) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1130538760359821392) (lf 15369543845) (lf 15369543845))) (node (node (lf 83417800140907063963435012) (lf 107214463729699) (lf 9076734940747651481668) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 7379400274593406222360) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681615) (lf 792718756098211854) (lf 16040681615) (lf 16040681615)) (node (lf 1648386740300070958) (lf 7674728314962298044424) (lf 1648386740300070958) (lf 1648386740300070958)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7305649324896429572116) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 810734798842003486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 117658348077086) (lf 1564843) (lf 1564843)) (node (lf 15101239497) (lf 16845930564) (lf 15101239497) (lf 15101239497))) (node (node (lf 13490135177) (lf 3408175) (lf 101166076067876) (lf 13490135177)) (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 882806692436803640) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 3490135) (lf 8560036937906308562980) (lf 1187857)) (node (lf 131403519221927) (lf 6346364587667236257808) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167996939) (lf 1130511267736879112) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309074) (lf 900827137522073616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 1098963530759962638) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 9076897043945958047764) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 8265006130714777223212) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955020955674) (lf 16846340214) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 42334217805837) (lf 3178809) (lf 134151559610406) (lf 42334217805837)) (node (lf 11611234443) (lf 918839882200670272) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 117659958689846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1130517868833275972) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3260777) (lf 9076843009546522525732) (lf 79724190736521)) (node (lf 1369129474381430828) (lf 6420241635954756255760) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344827939107644646129676) (lf 698139315498287116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 6124994647185017716744) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879251) (lf 702645109250031640) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 6641602571436743295004) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 891797948303196180) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 7231862344203410636812) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 7231862349700968775702) (lf 10134560903)) (node (lf 15369347237) (lf 11544059948) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 7379517380278345973806) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 882796796832153638) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552835717) (lf 3178821) (lf 130854232637496) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 963880284506996808) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874311) (lf 117661166649416) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3195253) (lf 8560172056890246201400) (lf 1204243)) (node (lf 3691421747) (lf 7379562399781945344016) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1130531059214909452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 129751499767816) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 1405158271937314840) (lf 7527172387765978988572) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14295802005) (lf 747682760361295894) (lf 14295802005) (lf 14295802005)) (node (lf 9372058511608756486326) (lf 108861181181966) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1597573) (lf 140204310388959) (lf 9002686729286012026900) (lf 1597573)) (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 499755) (lf 7379517371482252951582) (lf 499755) (lf 499755)) (node (lf 16577650839) (lf 16845668388) (lf 16577650839) (lf 16577650839))) (node (node (lf 9740205143287027277828) (lf 3162407) (lf 8707745990788493377558) (lf 9740205143287027277828)) (node (lf 12416508069) (lf 900818892459933748) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 9371765743541136310324) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1130512369932877872) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731956875) (lf 3244369) (lf 129757942218856) (lf 9731956875)) (node (lf 61026184060967) (lf 14362001475) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 1130484879457419272) (lf 14027399365) (lf 14027399365)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108257235091) (lf 702640711203520528) (lf 8707800060372300988486) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 8264852997332330070040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999913480043151502) (lf 882790748645785614) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 9076680864566774104072) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7305739396888977145876) (lf 1409392645)) (node (lf 990878240020267148) (lf 864780749256523806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 139648580960286) (lf 1466523) (lf 1466523)) (node (lf 1745049) (lf 13959913552) (lf 1745049) (lf 1745049))) (node (node (lf 9597722763) (lf 3211569) (lf 127554355527716) (lf 9597722763)) (node (lf 15637881009) (lf 900827140072210486) (lf 15637881009) (lf 15637881009)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 936849887965347896) (lf 15101305041) (lf 15101305041))) (node (node (lf 26939175854089) (lf 3440987) (lf 7305739405685070168100) (lf 26939175854089)) (node (lf 131403384938639) (lf 5829873768000938803216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 1130517864806744072) (lf 1925323) (lf 1925323)) (node (lf 16577781959) (lf 8707502788712033533960) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 954852740864573456) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 698140415546802196) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 91268860657676) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1105927) (lf 3244301) (lf 101165136543766) (lf 1105927)) (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 499741) (lf 109962706092076) (lf 499741) (lf 499741)) (node (lf 1810587) (lf 882795697320525860) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743115) (lf 3391803) (lf 108863462883376) (lf 95117487743115)) (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 47833655336967) (lf 7896107289032050409536) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3178861) (lf 8707745999584586399782) (lf 114908697059465)) (node (lf 11879702701) (lf 94567664025616) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 738675560435449868) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 8559964864919107715080) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 819744752580083736) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 1044920335634071572) (lf 64327672045637) (lf 64327672045637)) (node (lf 13798700558169410289718) (lf 7674674273965792755724) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 9002749780780306956310) (lf 11208351879)) (node (lf 99517413499013) (lf 878301994572759086) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 936839992360697894) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 114362363281476) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1144024269602144328) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 117661435084876) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3252619) (lf 8560181064089500958776) (lf 12013723795)) (node (lf 12148170899) (lf 7822320286348798918672) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1098963530625744908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233612) (lf 8707601867903835865096) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 31337759285257) (lf 711654507528044572) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 116558702215196) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 828744798566572054) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023657) (lf 130851414065166) (lf 2023657) (lf 2023657)))))) (node (node (node (node (node (lf 90117) (lf 2007225) (lf 7231862345302922264590) (lf 90117)) (node (lf 1261038683667202056) (lf 810737553593761820) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526453) (lf 6420241643651337650206) (lf 12953526453) (lf 12953526453)) (node (lf 12617996332616565440534) (lf 1130512368188047382) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 7305658333200028598407) (lf 3359007) (lf 8560036930209727168534) (lf 7305658333200028598407)) (node (lf 10847144912193109418018) (lf 918829986595848227) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 7896125293534955274286) (lf 12953575583) (lf 12953575583)) (node (lf 761885) (lf 1130533259983028262) (lf 761885) (lf 761885))) (node (node (lf 17043571204107) (lf 3293511) (lf 114362497499206) (lf 17043571204107)) (node (lf 130303739076749) (lf 13691543628) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 9371909876321398472788) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241477) (lf 1062963871671484496) (lf 15638241477) (lf 15638241477))) (node (node (lf 46730922074131) (lf 3219847) (lf 8560181070686570725444) (lf 46730922074131)) (node (lf 8929043885775664726162) (lf 112159850332176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730823) (lf 698140415144149006) (lf 16040730823) (lf 16040730823)) (node (lf 130307430383788) (lf 7674638242969750470664) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1204363) (lf 1148555359906676926) (lf 108861583835156) (lf 1204363)) (node (lf 1269907) (lf 13087506460) (lf 1269907) (lf 1269907)) (node (lf 11584834534455200006170) (lf 7896107270340352737310) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101255893) (lf 11812429872) (lf 15101255893) (lf 15101255893))) (node (node (lf 13490004103) (lf 3326247) (lf 8781587010278994346006) (lf 13490004103)) (node (lf 15637815463) (lf 1008905279020490804) (lf 15637815463) (lf 15637815463)) (node (lf 106115624304816) (lf 7527172400960118521908) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114603743) (lf 1062946279485440048) (lf 17114603743) (lf 17114603743))) (node (node (lf 10671497359) (lf 3424597) (lf 135255768875116) (lf 10671497359)) (node (lf 61026049777679) (lf 15033983072) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 738675560167014408) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1071986464089030764) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525703317) (lf 878296495001272336) (lf 8707908152260916215888) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1130517865209397262) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 9076680871163843870740) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 954852741804097566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 7084360466799689891884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008923978503880856) (lf 16846258284) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 24740957888523) (lf 3522869) (lf 96768163708966) (lf 24740957888523)) (node (lf 1044931881714614408) (lf 1008906378532118582) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115943859833552900) (lf 109963377180726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 1130534360702631992) (lf 876647) (lf 876647))) (node (node (lf 44533509398541) (lf 3514795) (lf 9076680879959936892964) (lf 44533509398541)) (node (lf 8781505959783715618958) (lf 9371648630159615164432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 1071941932593037320) (lf 59928820162629) (lf 59928820162629)) (node (lf 197919140266084) (lf 7231790284410349322248) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 30238650327059) (lf 10939924496) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 6346391615862070296604) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 114358605185036) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 129752439291926) (lf 1543626759)) (node (lf 29140078338053) (lf 864785690951942188) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1062939682415673380) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743109) (lf 3350935) (lf 134152230699056) (lf 95117487743109)) (node (lf 26941055082509) (lf 13087801408) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 116561118134336) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 1107993270875504708) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559497) (lf 3244399) (lf 9076626843361478115376) (lf 114910844559497)) (node (lf 106114751783057) (lf 95667175669776) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510062301325) (lf 1130504670935449612) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 900827138058944536) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 98966515908636) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 1130534358286712852) (lf 14295916741) (lf 14295916741)) (node (lf 17114783959) (lf 6051207674188580175886) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548871) (lf 2056435) (lf 9076536752677232869390) (lf 548871)) (node (lf 101715094462601) (lf 864780749122306076) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515701) (lf 7084333437505344225310) (lf 1515701) (lf 1515701)) (node (lf 14430134471) (lf 1130531059885998102) (lf 14430134471) (lf 14430134471))) (node (node (lf 40133852209159) (lf 3490079) (lf 7674674279463350894614) (lf 40133852209159)) (node (lf 12282355879) (lf 963865988708352046) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 117659421818926) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1130537658029604902) (lf 14832804045) (lf 14832804045))) (node (node (lf 25840603750411) (lf 3375437) (lf 134153707094086) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 1144026463994478659) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 139652339056726) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1098992668690514000) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3473789) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 29140480991253) (lf 139647641436176) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730767) (lf 738675560569667598) (lf 16040730767) (lf 16040730767)) (node (lf 13503584176538450182190) (lf 8560117987306438590472) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1597587) (lf 8523620417) (lf 134150351650836) (lf 1597587)) (node (lf 10478164980977407000588) (lf 774706001822973982) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 9371864810638310735902) (lf 1548443) (lf 1548443)) (node (lf 15101255833) (lf 16845832248) (lf 15101255833) (lf 15101255833))) (node (node (lf 13490004101) (lf 3506477) (lf 9076843001849941131286) (lf 13490004101)) (node (lf 12416589989) (lf 1144013272338382900) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 7896161325630509187124) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1130537658700693552) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222791) (lf 3359063) (lf 6789149506826970382372) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 17046683715) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 828747552714588168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 1099009161364930670) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136348821) (lf 878301992559493136) (lf 8781713156148537688168) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 1130533258372415502) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 9003074032256896827400) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 8707800032884510294036) (lf 13221568645)) (node (lf 999886538786652302) (lf 1008893184392585246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 9371756731943835041836) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 16846323828) (lf 761883) (lf 761883))) (node (node (lf 42333143965709) (lf 3473719) (lf 114360350015526) (lf 42333143965709)) (node (lf 1400875) (lf 1144014369366499382) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 7896161326730020814902) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 891820488761327684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 3178857) (lf 9076689887159191650340) (lf 10035389090457605750796)) (node (lf 26941189365777) (lf 7379409277394614468624) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 1107970729612066824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 197919140249672) (lf 8707529810309797806088) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 84023517546404981246148614) (lf 1144003925214478352) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 8264852999531353325596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 1130504671472320532) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 135249326424076) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 6125057705276382412822) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 918841537910636588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 7527082325669036064814) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 792724804284579878) (lf 1663131) (lf 1663131))) (node (node (lf 112711552868493) (lf 3473729) (lf 114361557975096) (lf 112711552868493)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 139650862661696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1044943975603830854) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256140) (lf 3482023) (lf 7674737344151785357360) (lf 936845489248256140)) (node (lf 12953460881) (lf 7379517363785671557136) (lf 12953460881) (lf 12953460881)) (node (lf 130305886822541) (lf 936833944040112140) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 108860778528776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026202252887867526) (lf 963853888912908312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 9371765730346996776988) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832804037) (lf 10403102742) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 96766553096206) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 82473304375316) (lf 1138821)) (node (lf 12416393365) (lf 918820090991370268) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 98966650126366) (lf 12953526425) (lf 12953526425)) (node (lf 14967038103) (lf 1130537656955863062) (lf 14967038103) (lf 14967038103))) (node (node (lf 9740205138888510980100) (lf 3260709) (lf 7305793441184017317910) (lf 9740205138888510980100)) (node (lf 15503515783) (lf 819754092724666420) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 882802294390292528) (lf 1826911) (lf 1826911))) (node (node (lf 9961448974183116652550) (lf 3490125) (lf 130855843250256) (lf 9961448974183116652550)) (node (lf 26941189349415) (lf 1144030864524427348) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 698136016694919176) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041038983332) (lf 1062977065811017832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840614172431630340) (lf 734170311808974864) (lf 8707908145663846449220) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 7895909108658213191704) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 1130500273023090702) (lf 14966907023) (lf 14966907023)) (node (lf 13503584176538450182190) (lf 8560172030501967134728) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 9002758786880050085908) (lf 1409359877)) (node (lf 103914386137229) (lf 819744752982736926) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 1843413) (lf 13288128539) (lf 1843413) (lf 1843413))) (node (node (lf 7379382255801213173892) (lf 3457327) (lf 107763145932836) (lf 7379382255801213173892)) (node (lf 15637880997) (lf 878307492667850806) (lf 15637880997) (lf 15637880997)) (node (lf 1630403) (lf 139650057355316) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130511270958104632) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3539287) (lf 7305703376888051138596) (lf 9346855575561)) (node (lf 131404458762415) (lf 6641512492847125954576) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679563) (lf 891797947497889800) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 918813493921341456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796951) (lf 7896107267041817853976) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 1130537656418992142) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 7674512144379207122956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 90170020102166) (lf 11074183301)) (node (lf 1335331) (lf 1144003926154002462) (lf 1335331) (lf 1335331)) (node (lf 499765) (lf 105564659515436) (lf 499765) (lf 499765)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037))) (node (node (lf 80999653353768227677749252) (lf 3211577) (lf 135251071254566) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 954868685058244672) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1044942876092203076) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015053) (lf 3309929) (lf 6789194543922755797030) (lf 97316511015053)) (node (lf 1369121227842879504) (lf 6641602564839673528336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100344827939109294114897932) (lf 1130484879725854732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908965) (lf 7231799291609604079624) (lf 1908965) (lf 1908965))) (node (node (lf 87421443301511) (lf 774708756306296856) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 7379472334386467536924) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309182611) (lf 1130512368053829652) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 7305649320498383061004) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 7305649325995941199894) (lf 11208302727)) (node (lf 12148056197) (lf 11543273516) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552966797) (lf 3195205) (lf 134152767569976) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 13423108168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 123158724870216) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3309941) (lf 8707746009480191049784) (lf 1543675923)) (node (lf 7717953587) (lf 105562780467216) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 1062934733606715404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 130851011411976) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13745439023113) (lf 1144003925751349272) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 109961632350236) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443416725) (lf 1130494776001740822) (lf 16443416725) (lf 16443416725)) (node (lf 16577896681) (lf 114358739402766) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1138823) (lf 140204310388927) (lf 90169885884436) (lf 1138823)) (node (lf 237595) (lf 963856087936163868) (lf 237595) (lf 237595)) (node (lf 516147) (lf 7527091324072197799966) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 11140382747) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 84122371432583) (lf 3211559) (lf 7674737329858134196246) (lf 84122371432583)) (node (lf 11208532105) (lf 900818886352986164) (lf 11208532105) (lf 11208532105)) (node (lf 106115557171377) (lf 7822284277342989189172) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604055) (lf 936845489918836784) (lf 8523604055) (lf 8523604055))) (node (node (lf 87420906365063) (lf 3293521) (lf 130857453863016) (lf 87420906365063)) (node (lf 61026184060943) (lf 14362894422) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 698140414741495816) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1099005862830047336) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 878287698908119056) (lf 9002947965552190685254) (lf 99516339626131)) (node (lf 103916265447573) (lf 86871619387416) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071971074081079438) (lf 1130511268139532302) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 7674737322161552801800) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 7674674278363839266836) (lf 2483134469)) (node (lf 990895282651873428) (lf 864777994370547742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 6641611587432091074604) (lf 2056371) (lf 2056371)) (node (lf 1843401) (lf 16846028880) (lf 1843401) (lf 1843401))) (node (node (lf 13624254603) (lf 3244337) (lf 129753378816036) (lf 13624254603)) (node (lf 15637815433) (lf 954863187500105782) (lf 15637815433) (lf 15637815433)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 1130517868027969592) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361898505) (lf 3318163) (lf 8560118002699601379364) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 6346382602065745772560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 1044920334828765192) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 5534689829625983565832) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140563) (lf 954842291477438480) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508519) (lf 8265105198911463276568) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 1130485979774369812) (lf 114912724066449) (lf 114912724066449)) (node (lf 64329148440629) (lf 96766418878476) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 107762206408726) (lf 1006706695)) (node (lf 1368227) (lf 783720897659125804) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7822338316140471222316) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 891802896575283236) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787531) (lf 3440955) (lf 114361021104176) (lf 112709673787531)) (node (lf 26941055131685) (lf 1008911876090257472) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736542807803314182) (lf 109964048269376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 1071964473856475204) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559503) (lf 3195245) (lf 8707800042780114944038) (lf 114910844559503)) (node (lf 106114751783085) (lf 6715398548333900709904) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 747682759690207244) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535279146) (lf 8707538817509052563464) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 118207768879239) (lf 819738699561877528) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 95667980976156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1130531059751780372) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 8560226075896518934540) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 9076536757075279380502) (lf 13355835527)) (node (lf 125906229502117) (lf 864786796906020910) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 761941) (lf 1130517866820010022) (lf 761941) (lf 761941))) (node (node (lf 7527046286980976582794) (lf 3162439) (lf 127556503011396) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 954875282128011340) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 9371909871923351961676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1107994370387132486) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3277175) (lf 8560226100085774745656) (lf 14161207443)) (node (lf 16308936883) (lf 7896107262643771342864) (lf 16308936883) (lf 16308936883)) (node (lf 14027415751) (lf 1130537656284774412) (lf 14027415751) (lf 14027415751)) (node (lf 130307833233580) (lf 7305658325498614562824) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10330428896601853558792) (lf 774708756574732316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 8265105201110486532124) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 1130504671606538262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 134149948997646) (lf 16577798329) (lf 16577798329)))))) (node (node (node (node (node (lf 155653) (lf 1908921) (lf 7305649321597894688782) (lf 155653)) (node (lf 84122774184073) (lf 810733699330375708) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 7084324430306089467934) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104422856248672278) (lf 936833944711200790) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1122313) (lf 3408159) (lf 6789194535126662774806) (lf 1122313)) (node (lf 10847144907794593103878) (lf 918829992434565166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 112161863598126) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045))) (node (node (lf 25839664226315) (lf 3342663) (lf 127556637229126) (lf 25839664226315)) (node (lf 6936768500368374268044) (lf 13690830915) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 123159530176596) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1130533262801600592) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465171) (lf 3391869) (lf 8707755023276515573828) (lf 29139004465171)) (node (lf 1482805) (lf 116557896908816) (lf 1482805) (lf 1482805)) (node (lf 14027382927) (lf 1130485979371716622) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 114359142055956) (lf 1335435)) (node (lf 1269899) (lf 1144003926019784732) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 109961766567966) (lf 1564861) (lf 1564861)) (node (lf 1761493) (lf 16845766704) (lf 1761493) (lf 1761493))) (node (node (lf 9731907717) (lf 3375405) (lf 9076734915458884042774) (lf 9731907717)) (node (lf 12416508041) (lf 12080930868) (lf 12416508041) (lf 12416508041)) (node (lf 106115624272048) (lf 109963242962996) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 1130533260654116912) (lf 15101321375) (lf 15101321375))) (node (node (lf 11745239183) (lf 3473749) (lf 135255903092846) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 1144037461594194016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 747682759421771784) (lf 15638077641) (lf 15638077641)) (node (lf 7986798663) (lf 1130534364192292972) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190661) (lf 783715955024183312) (lf 9003056057440805912656) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 1044920335231418382) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 9002947931467330224136) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 7674737328758622568468) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 954849988058832926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 15973179502) (lf 778333) (lf 778333))) (node (node (lf 42333143932939) (lf 3359031) (lf 101166210285606) (lf 42333143932939)) (node (lf 1044936279761125512) (lf 12215148598) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111747322053) (lf 7896125297933001785398) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 1098979474550980664) (lf 942183) (lf 942183))) (node (node (lf 44533509398537) (lf 3162467) (lf 8560181053094384680996) (lf 44533509398537)) (node (lf 8781505959233624260750) (lf 6346391609265000529936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1130534357481406472) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 7305577260705321746440) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47830836371475) (lf 9664225296) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 6715326497336932417564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7718215763) (lf 1130494775867523092) (lf 7718215763) (lf 7718215763)) (node (lf 16443547861) (lf 127552744914956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 130851950936086) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 900814494413422636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403))) (node (node (lf 112709673787525) (lf 3375425) (lf 135251742343216) (lf 112709673787525)) (node (lf 59926672416805) (lf 1144019869408149568) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 9371900858127027437632) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851))) (node (node (lf 792713258540826760) (lf 3285391) (lf 7305793455477668479024) (lf 792713258540826760)) (node (lf 12953460909) (lf 7379508356586416799760) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323533) (lf 882790748511567884) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 96766150443016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6715326495144419672198) (lf 918823944382414872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7084369465202851627036) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295916693) (lf 1098963531162615828) (lf 14295916693) (lf 14295916693)) (node (lf 17114783927) (lf 7674521152677973508110) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 8707745986390446866446) (lf 155659)) (node (lf 10268893321) (lf 864776894858919964) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8264925058224903012382) (lf 12416622745) (lf 12416622745)) (node (lf 16577650899) (lf 1130533258909286422) (lf 16577650899) (lf 16577650899))) (node (node (lf 40133852274697) (lf 3178789) (lf 8560117995003019984918) (lf 40133852274697)) (node (lf 11745419399) (lf 1008901980485607470) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 123156980039726) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1107976778201088038) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603750407) (lf 3391821) (lf 135253218738246) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 1008922871206674499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 139653010145376) (lf 14027399367) (lf 14027399367)) (node (lf 16443547845) (lf 1130537660848177232) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3383707) (lf 8707800059272789360708) (lf 46732801155093)) (node (lf 64324987412517) (lf 6346382606463792283672) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681671) (lf 747682759824424974) (lf 16040681671) (lf 16040681671)) (node (lf 1648378493627318318) (lf 8707691939896383438856) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 7158066364012550996100) (lf 794689) (lf 135249863294996) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 783715955963707422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 116558836432926) (lf 2056381) (lf 2056381)) (node (lf 1761481) (lf 13153894427) (lf 1761481) (lf 1761481))) (node (node (lf 10268844169) (lf 3522861) (lf 91270471270436) (lf 10268844169)) (node (lf 11879620745) (lf 1144013269854871604) (lf 11879620745) (lf 11879620745)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 1107982275759226928) (lf 2089183) (lf 2089183))) (node (node (lf 11745353871) (lf 3408215) (lf 7231871364596804927524) (lf 11745353871)) (node (lf 91277957943850287122137102) (lf 17047249022) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 1130504670667014152) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130537662861443182) (lf 16577798375) (lf 16577798375))) (node (node (lf 6641530511650192507012) (lf 878307490117713936) (lf 9003074085033454960744) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 7822284261949826400280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010118275088) (lf 1071941932995690510) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 9002947938064399990804) (lf 10000375941)) (node (lf 999903581552459926) (lf 10940039198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532541) (lf 100067101294636) (lf 532541) (lf 532541)) (node (lf 680011) (lf 16509747227) (lf 680011) (lf 680011))) (node (node (lf 42334217707533) (lf 3506487) (lf 129753513033766) (lf 42334217707533)) (node (lf 3154485291) (lf 900827140743299136) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1130512371275055172) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750792) (lf 3211625) (lf 8707908128071660404772) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 7526983229984559317008) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827885064449117683724) (lf 1130538755527983112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257865) (lf 9002677715489687502856) (lf 15638257865) (lf 15638257865))) (node (node (lf 87421443301523) (lf 1143993478645571600) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 86871887822876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 882790749048438804) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 6493992586751244533782) (lf 4765048839)) (node (lf 12148121765) (lf 954857689941966892) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 98967723868206) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1130500274633703462) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049477) (lf 3506497) (lf 127555697705016) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 954873083104755784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130531063107223622) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256136) (lf 3539315) (lf 7305793459875714990136) (lf 936845489248256136)) (node (lf 864788446912544912) (lf 7527091316375616405520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629901) (lf 1130517865075179532) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 114358336749576) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900678) (lf 10939990040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405154423445291032) (lf 7822284264148849655836) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832803989) (lf 16845553686) (lf 14832803989) (lf 14832803989)) (node (lf 140204310421687) (lf 101164599672846) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204357) (lf 8523800687) (lf 7305586274501646270484) (lf 1204357)) (node (lf 12416393353) (lf 918841536836894748) (lf 12416393353) (lf 12416393353)) (node (lf 1515673) (lf 9371756724247253647390) (lf 1515673) (lf 1515673)) (node (lf 16577650887) (lf 1130538756467507222) (lf 16577650887) (lf 16577650887))) (node (node (lf 9740205143286557491204) (lf 3309861) (lf 7674728322658879438870) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7896026217641687826484) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 1130511270421233712) (lf 6510338135) (lf 6510338135))) (node (node (lf 87420906365067) (lf 3539277) (lf 134154378182736) (lf 87420906365067)) (node (lf 26941189349391) (lf 1144030862041055299) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490512009) (lf 1130481580922486792) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 9003056050843736145988) (lf 86321931657363)) (node (lf 64325255864341) (lf 85772107743256) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 828747553117241358) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 8707745983091911983112) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 7231916391796985692180) (lf 2483101701)) (node (lf 121506572181645) (lf 819741998096760862) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 123155906297886) (lf 2056383) (lf 2056383)) (node (lf 15101239449) (lf 13288824902) (lf 15101239449) (lf 15101239449))) (node (node (lf 1138699) (lf 3506479) (lf 108862657576996) (lf 1138699)) (node (lf 15637717129) (lf 900819991971561526) (lf 15637717129) (lf 15637717129)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 891813891691561016) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 26939175854093) (lf 3359067) (lf 8560081973902582349860) (lf 26939175854093)) (node (lf 131403519221903) (lf 7379382255796850196496) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 1130512367248523272) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957683957892) (lf 918813493921603600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508531) (lf 109961363914776) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 1107970730014720014) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 91269531746326) (lf 13221666949)) (node (lf 303139) (lf 1144001175226966046) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 7527172396562072010796) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 101166881374256) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 954868679756505152) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1130531062973005892) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059469) (lf 3342697) (lf 9076590809066900946982) (lf 114908697059469)) (node (lf 1369129474381430800) (lf 7379472327789397770256) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724082885) (lf 698140415009931276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908937) (lf 7305586267904576503816) (lf 1908937) (lf 1908937))) (node (node (lf 100615985504407) (lf 810737553325326360) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 7527046286976412385308) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 936833944576983060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65427854778423) (lf 7674584201973245181964) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 8560027923010472411158) (lf 13355786375)) (node (lf 15369412773) (lf 13087637548) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 8264961095818015064110) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 891803996086911014) (lf 794717) (lf 794717))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 135252279214136) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 13422362691) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 139651399532616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3342709) (lf 9076680890955053170744) (lf 10134659219)) (node (lf 3691405331) (lf 9371810759746200797200) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 1071941932861472780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 134149546344456) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301653) (lf 1143997876692082712) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 112160655638556) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206597) (lf 792718756635082774) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 127552879132686) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 96766955749396) (lf 1204359)) (node (lf 253979) (lf 1008892084880957468) (lf 253979) (lf 253979)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 11141341222) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9731907719) (lf 3227943) (lf 8560181045397803286550) (lf 9731907719)) (node (lf 15637733541) (lf 918833290969448500) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 8265006135112823734324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 1130517867491098672) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387271) (lf 3342673) (lf 134155988795496) (lf 96216999387271)) (node (lf 25841409253391) (lf 15033172003) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 1130485978969063432) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 734173610343907344) (lf 9076734941847163109446) (lf 117108525670547)) (node (lf 101716973625493) (lf 7527046284777389129752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159822) (lf 891797947900542990) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773452463) (lf 8560181037701221892104) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7305793440084505690132) (lf 4630618117)) (node (lf 990895282651873420) (lf 900809546275553310) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 15101141145) (lf 15570526312) (lf 15101141145) (lf 15101141145))) (node (node (lf 11476787339) (lf 3309873) (lf 130852890460196) (lf 11476787339)) (node (lf 15637880969) (lf 954863182198366262) (lf 15637880969) (lf 15637880969)) (node (lf 97926090784102505085681668) (lf 105565330604086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877))) (node (node (lf 44533509398543) (lf 3375457) (lf 8781478931584518651940) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 6641530507245635469328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650343447) (lf 963859940119330832) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 117657945423896) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556881) (lf 10403086356) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 101164465455116) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 108861718052886) (lf 1543577607)) (node (lf 1400995) (lf 878297596391964716) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7896125292435443646508) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130512369127571492) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3473723) (lf 127555160834096) (lf 95118293049483)) (node (lf 26941055131661) (lf 12885426211) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 112163071557696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515))) (node (node (lf 97316510998665) (lf 3244397) (lf 8707908129171172032550) (lf 97316510998665)) (node (lf 97318524526737) (lf 7084333429808762830864) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 9002686722688942260232) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 864780748853870616) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 7084360458003596869660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 1062934734143586324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 9002947933666353479692) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 6494001593950499291158) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 878307492130979886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 105564793733166) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 129755526299716) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 954875276826345539) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1130538759688732742) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 8707800052675719594040) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8265042144118633463824) (lf 12282388627) (lf 12282388627)) (node (lf 16040730827) (lf 1107970729880502284) (lf 16040730827) (lf 16040730827)) (node (lf 1067481769849749676) (lf 8707610875103090622472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261021641035644936) (lf 878296495806578716) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 882790749182656534) (lf 1761367) (lf 1761367)) (node (lf 2023609) (lf 135249460641806) (lf 2023609) (lf 2023609)))))) (node (node (node (node (node (lf 90119) (lf 135256306679992) (lf 8560027918612425900046) (lf 90119)) (node (lf 101715094462613) (lf 819740898585133084) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 7527046288075924013086) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 1130517865746268182) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 13745036271623) (lf 3440927) (lf 9076590800270807924758) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 918829986596020270) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 116559910174766) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037))) (node (node (lf 25839664226311) (lf 3375433) (lf 129755660517446) (lf 25839664226311)) (node (lf 8707709976289488486564) (lf 13691805772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 139652204838996) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 1071971070926241872) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 3416479) (lf 9002902928456405270596) (lf 46731190509587)) (node (lf 31339638579237) (lf 117657408552976) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845521) (lf 10403037198) (lf 16040845521) (lf 16040845521)) (node (lf 69826438291503) (lf 7305739390291907379208) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597579) (lf 1040481) (lf 127553281785876) (lf 1597579)) (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 15101255881) (lf 12348489755) (lf 15101255881) (lf 15101255881))) (node (node (lf 10268778629) (lf 3391789) (lf 8707908120375079010326) (lf 10268778629)) (node (lf 15637880999) (lf 12080144436) (lf 15637880999) (lf 15637880999)) (node (lf 106115490054320) (lf 7896125296833490157620) (lf 106115490054320) (lf 106115490054320)) (node (lf 1827031) (lf 1071953478740197424) (lf 1827031) (lf 1827031))) (node (node (lf 10671480971) (lf 3490133) (lf 135256305746036) (lf 10671480971)) (node (lf 91277957943850287122169894) (lf 1144037459110920259) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399305) (lf 1130494775062216712) (lf 14027399305) (lf 14027399305)) (node (lf 7986798631) (lf 1099008061853302892) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626117) (lf 810737552788455440) (lf 8781713142954398154832) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 7896017195049270280216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 1130531059349127182) (lf 44535388905489) (lf 44535388905489)) (node (lf 13651122103080490516530) (lf 9076734907762302648328) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 963859941058854942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 7822230229749414133804) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 16375513115) (lf 761939) (lf 761939))) (node (node (lf 24740152582149) (lf 3408183) (lf 107763280150566) (lf 24740152582149)) (node (lf 1044936280432230536) (lf 12214362166) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 1130537659237564472) (lf 843843) (lf 843843))) (node (node (lf 10035244958226898321416) (lf 3195235) (lf 8781541981979301953572) (lf 10035244958226898321416)) (node (lf 1450033) (lf 6420178585559972954128) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1098963530357309448) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 7674512142180183867400) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832447049751) (lf 13087408144) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 7526983236581629083676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718232147) (lf 792718756500865044) (lf 7718232147) (lf 7718232147)) (node (lf 16443547829) (lf 129751768203276) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764852231) (lf 3522833) (lf 134150485868566) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 900827139401121836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 864795044384964764) (lf 139649520484396) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667))) (node (node (lf 95118293082253) (lf 3408193) (lf 107764488110136) (lf 95118293082253)) (node (lf 59926672416781) (lf 1144019866924638272) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 936857584546742342) (lf 1990819) (lf 1990819))) (node (node (lf 936828446616682632) (lf 3309935) (lf 7674728336952530599984) (lf 936828446616682632)) (node (lf 11879686289) (lf 7527082309176361648144) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 891797947766325260) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 918817891968114712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 7896026204447548293148) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 1130537656821645332) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 90169483231246) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958573) (lf 8707800029585975410702) (lf 77978150488493595035746308)) (node (lf 12416393367) (lf 900827138327379996) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 95668115193886) (lf 12953526425) (lf 12953526425)) (node (lf 14430134423) (lf 1071941933532561430) (lf 14430134423) (lf 14430134423))) (node (node (lf 9739988966106397196292) (lf 3195173) (lf 8707691947592964833302) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 11678277678) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 139649654702126) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1130538757541249062) (lf 14832738461) (lf 14832738461))) (node (node (lf 81604190059559036492267526) (lf 3440973) (lf 127557308317776) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 14227767363) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 698134917183275016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1107999867945271376) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 3506559) (lf 9002947964452679057476) (lf 46732801187861)) (node (lf 33538930286629) (lf 7084252369413516525592) (lf 33538930286629) (lf 33538930286629)) (node (lf 13624729743) (lf 1130494775464869902) (lf 13624729743) (lf 13624729743)) (node (lf 1648386740300103726) (lf 7305793433487435923464) (lf 1648386740300103726) (lf 1648386740300103726)))) (node (node (node (lf 1089541) (lf 3162371) (lf 6789140490831622602772) (lf 1089541)) (node (lf 10478164998020038606860) (lf 810737553727979550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 1761433) (lf 13154607172) (lf 1761433) (lf 1761433))) (node (node (lf 13490069641) (lf 3359023) (lf 96768029491236) (lf 13490069641)) (node (lf 15637815461) (lf 864791194952532022) (lf 15637815461) (lf 15637815461)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 1130538758212337712) (lf 1826975) (lf 1826975))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 7305658340891777351716) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 5756068777307456864272) (lf 97318524477583) (lf 97318524477583)) (node (lf 7181279307) (lf 882790748243132424) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 1108016360619688046) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822122132367603810436) (lf 900809545336029200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 1513262256791027728) (lf 1130534357884059662) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 8707908119275567382548) (lf 11074117765)) (node (lf 999903581552459918) (lf 10603749406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 7379562415175108132908) (lf 4094074925) (lf 4094074925)) (node (lf 679963) (lf 16510050422) (lf 679963) (lf 679963))) (node (node (lf 42334217674757) (lf 3522871) (lf 130853024677926) (lf 42334217674757)) (node (lf 11745468587) (lf 918839888039215168) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 936856485035114564) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605734408) (lf 3228009) (lf 8781695104366632828964) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 86871082516496) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 698136016963354636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908967) (lf 82472499068936) (lf 1908967) (lf 1908967))) (node (node (lf 100615582834835) (lf 734172511369134104) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 9371657643955939688476) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 1130511268542185492) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 6789140486433576091660) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3326231) (lf 6789140491931134230550) (lf 9597689991)) (node (lf 11611185285) (lf 1008900880973979692) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 7084369475098456277038) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093893) (lf 3547567) (lf 129754720993336) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 954873085252239432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1062958374113345606) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248239752) (lf 3178869) (lf 7674728341350577111096) (lf 936845489248239752)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1044920335097200652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930162339885) (lf 127552476479496) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7896026205551422750854) (lf 10201096216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405158271937331224) (lf 105563585773596) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16443416773) (lf 738675561106538518) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 107761669537806) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1335429) (lf 14093884494345342271550) (lf 7674521155976508391444) (lf 1335429)) (node (lf 828746454143238280) (lf 954852741669879836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 7084369466302363254814) (lf 499763) (lf 499763)) (node (lf 14430036119) (lf 11007123492) (lf 14430036119) (lf 14430036119))) (node (node (lf 9740205143287027277830) (lf 3326245) (lf 8560172038198548529174) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 864790088998453300) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 100067638165556) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 891809493645049904) (lf 8523620447) (lf 8523620447))) (node (node (lf 96216999387275) (lf 3178833) (lf 135253889826896) (lf 96216999387275)) (node (lf 26941189316623) (lf 14362632278) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 698139315229851656) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1071984265065775208) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 734172510832263184) (lf 8560226107782356140102) (lf 99516071190675)) (node (lf 64324987297813) (lf 6641539518842936737816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 1130504671069667342) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773485231) (lf 9002893888271801679880) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 846763051944411276) (lf 878301993499017246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 1745097) (lf 16845946950) (lf 1745097) (lf 1745097))) (node (node (lf 1006739467) (lf 3178801) (lf 114360215797796) (lf 1006739467)) (node (lf 12416589961) (lf 900819985864613942) (lf 12416589961) (lf 12416589961)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1130512370469748792) (lf 15101321425) (lf 15101321425))) (node (node (lf 44531361898509) (lf 3391835) (lf 7231952429390097743908) (lf 44531361898509)) (node (lf 131403384971407) (lf 83572547584016) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 936833943771676680) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 78074452492296) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 918841536031588368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638441930791) (lf 112160387203096) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206729) (lf 1130538755930636302) (lf 15101206729) (lf 15101206729)) (node (lf 7852679253) (lf 90169349013516) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 96767089967126) (lf 13221798021)) (node (lf 319523) (lf 783720896249823267) (lf 319523) (lf 319523)) (node (lf 499757) (lf 7822320301741961707564) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413))) (node (node (lf 86321394720907) (lf 3359035) (lf 107763951239216) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 963875884313002048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1062957274601717828) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015049) (lf 3506539) (lf 7231952430489609371686) (lf 97316511015049)) (node (lf 1369129474381414416) (lf 7527046280379342618640) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724082829) (lf 10403020812) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 810731500307120152) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 94568469331996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1130517865612050452) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 8560027917512914272268) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 8781388851895389683734) (lf 10134610055)) (node (lf 15369281669) (lf 810743601377476654) (lf 15369281669) (lf 15369281669)) (node (lf 8523341879) (lf 100067235512366) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 108864805060676) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 13423370312) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1098987171132375110) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3228023) (lf 7674737348549831868472) (lf 14161191059)) (node (lf 12282405043) (lf 7527172381168909221904) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 135249057988616) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759301641) (lf 734173611149213724) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 7896161312436369653788) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1130500273559961622) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896633) (lf 129751902421006) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1335431) (lf 1148555360443678910) (lf 101165002326036) (lf 1335431)) (node (lf 1286299) (lf 10940022812) (lf 1286299) (lf 1286299)) (node (lf 516123) (lf 7527136360068471586846) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110510650499207) (lf 3260711) (lf 8560226081394077073430) (lf 110510650499207)) (node (lf 12416589991) (lf 954862087988478004) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 105565196386356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523603999) (lf 1044931880975925296) (lf 8523603999) (lf 8523603999))) (node (node (lf 9731956871) (lf 3375445) (lf 135255500439656) (lf 9731956871)) (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 10402988040) (lf 15638012101) (lf 15638012101)) (node (lf 7986864231) (lf 1108013062084804712) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657349) (lf 774708755769425936) (lf 8707908146763358076998) (lf 86321931657349)) (node (lf 134702591025317) (lf 94568200896536) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065127054) (lf 1130512367651176462) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718383) (lf 9002902895471056437256) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 7674728321559367811092) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 1843353) (lf 16846225512) (lf 1843353) (lf 1843353))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 134151425392676) (lf 7453250302387237781643)) (node (lf 828759099600830600) (lf 954870335600754742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681079912863791333380) (lf 9371810780636921724982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645))) (node (node (lf 26939175837705) (lf 3408225) (lf 7305793448880598712356) (lf 26939175837705)) (node (lf 8781442908838841073806) (lf 7379400270195359711248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 1062934733338279944) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 6051198663690790535176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836387863) (lf 963849490866397200) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 123155503644696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229187940496) (lf 16845537300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724904574675183108148) (lf 107761535320076) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 114359276273686) (lf 2617319431)) (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415))) (node (node (lf 112710479093899) (lf 3506491) (lf 129754184122416) (lf 112710479093899)) (node (lf 59926672416811) (lf 12886237248) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027736550504384708614) (lf 9371864829330008408128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3309933) (lf 8707691961886615994416) (lf 114908697043081)) (node (lf 12953460911) (lf 7379481334988652527632) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 792718755963994124) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 9076473698983914684424) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488019) (lf 900809545872900120) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7527082315773431414812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544200348022960848916) (lf 1130533258775068692) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 6051198666989325418510) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 7305658333195195957270) (lf 13355901063)) (node (lf 1368103) (lf 900815593925050414) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 9371810776238875213870) (lf 12953575607) (lf 12953575607)) (node (lf 761933) (lf 1130531060959739942) (lf 761933) (lf 761933))) (node (node (lf 7527046286980976582788) (lf 3227975) (lf 134153572876356) (lf 7527046286980976582788)) (node (lf 103915728511117) (lf 963882476215304259) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101424440460528091144) (lf 139651667968076) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906709733) (lf 1044949473161969744) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3449251) (lf 9002947957855609290808) (lf 1220629)) (node (lf 16308953267) (lf 109960827043856) (lf 16308953267) (lf 16308953267)) (node (lf 14027415695) (lf 1130538755796418572) (lf 14027415695) (lf 14027415695)) (node (lf 130307833036972) (lf 7231916385199915925512) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1261038683667218452) (lf 783715955829489692) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416639129) (lf 123155772080156) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007273) (lf 6125057700878335901710) (lf 2007273) (lf 2007273)))))))
set_option maxRecDepth 524288 in
private def p38104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c641888fb09b54a8600f86e8a53f1ca426dc4ab09b54a76255806d09b94a6e215843d06094a6602a81aea52f096c39b86e8a52b0a1c949d1d310954a460bd860f0ba94a3e3508598a51b178c938528b8126223e447928993062132943c94f117725e445d52858e8a4a0e1429281a3a6252a48dc93b123549fe4c088b6a4fb499c48b527b8956136c93cc09324ef23ec4c0884aa4eb01bc2cc49899312248e4bf8922a4e71e7c0978598a4e312c4290926f8096134a936c6e910161eb4336526b801e22344c0882e897f12a425f4fb18076010c7d85269911a499e4c088faa4cb19643358570a4c7001c06a526184aa09a292fc0710165497603780750b311eae40587aaa4b712a437884f7097d496642c8890a4af14cc2b847ab8f5619b292ac3910de600fc135525384ae01a41dc828511a30fb444c898111a149469288143026a3fca928cfad027a3f0a927c175035d03fe3588491104503ee07d801301fd49362d4814aa3b312248ec52418d1613142b8522f90121aa43f78820a437087423a81bd0489432e24290c990121f6c4104ff1844209322a9c6a310e515362a686490aa521ce4048485104520e630288359086221a3b2cce9094f20a468641b78a7220343568795104610c43b241b1836200540db44a5894e1094252483380aa133a2abc00f106a20ca05dc0bb0aae03e232dc8090fb6208432d87b28c3725fc4394087891e2092005c7030999002602e805f00c2016c0988089010e04fc005861b1fe2417486c90c9065e20e438a8008912f1bcc1344009854644140048001052e0a7c85a889721d120e602c82a3220a096c0048001053e0a54874829707aa42d488686f30e3220e230dc14100ba016c30d905f0b0a3f8246ac4b3245d186e0a0806100b6186c46a8ff32436444a46ac61b00b616142c18ff88c37002c09f8141010e0224098805f00b6016400480010c36436c7f990cb065e0a8c90a910f079e0a5c38b90eb216e225e37988398e8e25344a888351072223c46a826907de0b64249836c8c37017c02d9241112e186c15185851fe9225e920808900be016c30d84b300b21cf42c288971fdf185c27348978a0a3fbc44b82971fcd492e245881ea493185427352478bce17d433652458e2e1d22921c68b0ae948f61bb83d8a44b01540d948d3a462234a90cc981129544260ba81ea904b202441250c792ca2352005c13f00ba017c02d8059075e431c0058fe120aa415c1979214a18f0ebc09f81410112017c030805b00b2002400091031fe24364864832f04b60a5436686d70e2a1cdc39882972212441485a86f3112e1d1c912894d106a223c13482d905d648f4883400b8282017c02d800b2196186e2c28fe886b31574336400b875e04fc0a0805b00b2485400590db065e3fca005c059075e4854188873d096604fc0a0808900be018402d9243218e141427386a70c3e186c90c857b0b0a160c7fe82a306b236246c38ff91fea19b42ae800b1fee1c243c15243875e016490a808900b64904198832f05460a5c7fc8ff5112e3f9a920c13f0282018402d9218a47f12c412c8057005948f62af877ca4771b6c36684d50b62134a2b3c7090ace133291cc68b0cd948de3e8874692e7252c4b0c98112c120f641e8972a46b15ec2c0861b0cd925166d78dad0cd91f46918894c8f171c4402b84d080171c7c00580090dda1d643a3894b106225144b086cb0fa21e2a919c93b11ed48c64c1888ea45f185c28684e6a41b05d402983a10365225e38b86f1001200049068747019a255413488419082225a05fc225017d48b606580cd17ad48ae34385330b6615c2914c26f0059220e2c28583068106a60d48882a18f3fbc86b832f218d489e40482950e6e1cec4125225a1ee4854863522384b60a52910c17503c946e634491b8a43f0b3c1ac8340a43b119411d41a9931a24f20cec1a9033a00b211dc68d0475486e2c585952205486686d8feb0b0a4362127c6af044204b41275203843e480a90bc8090d5a1e7c411521584b61cf414a521388be128a908c45d0941483e47a885992f22162906c71723f5480610f920090d32594434495d92f22572461c6870ae1212642488c2a417260c47952098016000437a8773097e25744bc88f492572634495520790ca24fa453c987114d24c64a189309087210c49752059262250c46652038d1e480622f823ca3ff23dc49d8894a3771a3c8dd51fd917e25fc43d481f9012207a8fdc00b00021bc425f91f98e8e47de4798983129947d63ae877aa3e7105c1e351f184ba097c22151ef96fe0d3c62c51db88d6476a422c84510c6052a43cc8e710cb261c43c4847908e21928f6c26d08c20c128f5c17b049926c625a84b70cd926be4d889af005947a62e18604a3cf0ddc8f2c2cf08c2110a8f1c21b0d0608b28f0c463034246ca8efc23d0472118c0d951dd865610841e351db86e20f1a8ecc22103aa09328ebc70d09a5475644691d3930222628e8c1091fd5473e41889450d9522ce4b588b2915f263445751cd82ea00b28e5c221049d26164c38984a39323948e3c98d1105222e4a1888aa38b109c1ec51c38806470622d849ca37f118418351bd8d96252c4c08944a377087c07991b988ca08f28dbc84710fd46d60a5886190f2261c430423b843e068c11d51b3843e08ea8d8c765087a19b28d7c5390b2d) (ReplayFast.packedGroup 6 0x1bdc13444b7896e4a4294fc06d253d3ec601f8fb0906712c441945678962159a005c4b10015235603f88d4a373087c8dc417d844605f23d9c80b0f650b5e12e82d6903b202440e482190122082411c809104508de10f82368473087c11c423f843e08fa13ec25904f9133e25884ce89ab12c426a44e78966139a1c1c25f0705175625b85d484970884125425184420942124c2210491134625884d0899b12c426640878d5a021a9b4c73926d148be245922e81ff202407f5215810248523c5c4b10f154ed6033806d1ffd4ece2b084d0a763240c49d89530e914ebe0e6802c8d7f0454016430f8d7e1e32143c71d04ae4e641434309861210a418745f58caa16722f3c04b09661c3493784d10bea179c2cf53ad8f1a4eae35f8742a75302dc08953a7804603d29d2c515096618541ef52198ca619542cc48998e36226490c92e6a4931c2492451e7890e479a43fc87f0846250c46f53a182ea4e829d1c3850365228e47188a291f7102c0d9489984ae12ac44c88fb050e13741d785fd03d54e861ea81eaa507095c922831925054e7e299857490df1e942ff83c310dd4a1612b831925094c3638d930ca73b124c1f849478e364b2a437c1cb0fb2251c437539ba54a4e669408746a72f155c47e53958de21c6c96653938a66165a06fc68f01bd4e4637787429243261c490538f84b60b129c6c879092d17de3d5866d02f617522f4c5f70bd14e2e12b83230509130625484c0a713095c143535184ae1c749a8532b84ae4d0c191932aa70f1c6c95153858266024a95fc07d04b60f5495f53838e36136a987c257261d4e06300892f8ca224bc4bf8938a6ff1c74996537d8de24dee38b8744a6f304fc04953778eba1de2969c85525a61d129bad2d310a9021e3cf8086a6e74a4c0474fef80fe3fba2f2c5e50cd9164e2c9866ca6d312cc03f861f09cd4bae03492ea8f27095c39183230eb20a1c9b48792a6b7017c9ad43ef892a0fba9b8c1f9072a23424adc98312b5167e299866c8b37166c32e859ea6df1be42ed87be91a30eec46892a490bb260442e496392f2258a9a6c2e70dea15249a6536da4fe0d4a974c3c30bfe4ba4999535384ae4d4a9b5c78d26d3228c4718968a65f1c0c997536791461efc4718974a6cb1a8c35d536385ce152406a532f8be24cba46bc98d11ae108a996c25726594d8637f8098a6bf0ee4999535d8422011c059532780da4c9c999535b8e4e4a943d287d9128e228a9acc7e907b94d5e03692a5264f4c9c45144d38962134a9aac11310be23fa99ec68d047123ce479898300da4cf29a9c28506aa49fe93f889890d72604435535187720a1a924c4b100a24922994c061265202529a7c5330b394a9612b92a4a69b1d643b94789902a1e22126c24d258d4d2e0b981ca9fdf1cbc25985131fdd4d2636d86dd00594c5e25583c3260a4ccc98b8902a68f12cc37f80510a1249262b584d08e5b12cc396851324914d16390878ca6871c8426d534180c2136a99fc7db0dd125f635e927a928f238c4be48f79306251c365483d907a23da99ec8fd253d4cee12b805f254b1c9c95240998eba1df204bc0970002026299cc4a9006e1302884c20722114cbe258932ea66f1ca493d533590ca2212944d28911e54cbe02a932ea667095c3948286a66312541aa532f8a3e134a94ac25703ee0ee494a8096a65b0c5c142532b92064c5c142532990aa4c9e4718905253d4c96026924ea6471244990c6b11fe14c7e4a9874692ab2554451531d87720e5446892eca6370044010870d0bde134a17fc5f1035d0bde17f82f708854c6690588fca61b4c3445153179276228298ac83111e14c4e180856b01f1184e37687468c1f184c307866ca623499c4a5530f86320a12986c8e3120a136a937c4b30a1649ba985c7a90e1a1ba2984c70d0bde49c28ebc4b123ad001602e81cb000a0252983c3c325d9255647189550e853f5601a80311fa94c1639285ff09b94c0e97380612603254c97fc09510a724ec42943df8e7201d427343dd87ba10bc1ef52fd808a0544961525584aa4952976c25725d94bee0f581e9002a048c05952f984ae0eec14392810e914bde44e885f92f2217a97ac6e50db23fba979c01500220792978c01103cd4bbe12b828525260252976c71d00d20a1a975c25702e607d41dc828725d3072c44f886d92ca21b21d6c7e30fca07a21d4c3ad084e0ea290bc6a10d7507b6247921683d307b400e81e8a4971f9492547839e7a3dd41cb8f608eff14cc2cc40df8046037c8ef46cf8f061b3c3bf48a992d622a2456c8ef11594b9e38d8746a5cb0b3419552e38e2209f22f4c5e90cd94b863ae87a0a5bf02e407a52dd824e00b296dc7850b2d0a56244848d0529494e1c99252a5b3121c1eb52d78dce00b296ac17503cd4b4e4718954a5a31c248fa52cf80da4b363a392cb9062252a134c25500760bac13452c982ea06ca963c0b9025d4b16353866ca58702e407c51eb844247ac33652c184b64afe39d8294a57b194c32a8596a5770d9495cc41109490936357824ca56f0d9425148e1884623bc47048c992fe232295ac4b10e1a135434685f92365093e246824e847b087c11e52b388221272958c4810f414abe05c80f6a55b089410f80f6a557172c3d94971929a260c4b852a984ba0b44016527b80c249ea953c257254b0eec14352a39096)) (q (ReplayFast.packedGroup 6 0x41e4377906d92aa0a12144c07525f20b0403a92f927ee01d41ef92f927d2139c38a82890d9a4c2493885f127b24fc40fa901a851341bc838907520d641dc9ee930900ca0c8c144907923a61bbc9ef490192023f9a818c7f920152406836903120f6245c8598215042207c415490b500ce414c80d90b1215a05cc1dc929f120221b40e585ff0ff24302859c045216a500403390b7054242e4857871b027a136c47f92671232252c2d6902f0e8a14f49eb90b2a80308549ffd0b520a642c49de90aca7fb117c8d953f9890609229ebc6eb09a14ef61dc9326a6174c2c8584b7b96d6071c5bd506da06201d497d92f907be10549de498da0da018c85c90ad217a2634857506da0ea41ac83b93d720d940c685b903127f24fec85b53f1a16242e4856901b263a42fa998c68f047141ee7db90b727e24cc448b821527fa41ec8598545216e4cc490c9257015a2dda9f9c6bd097d41ee03a83df25f24bec1ee907b1fc640049f98ffea0f70f7483d90b127e642b29fed3f927f742d427590b2a7f301d497c93f7a16613dc85c5071a0ea13dc83846638cc615c298ac71b00ce00f498a93c2a7eb246447a53f3877202b45b5507ba0ea41bc838907b20d61bc40328982a77b4ef485853f1a062084410a9309216e4cc405683a916ca42c480d8395217d1d2e4a587498e961af43a453ef8e124e7a9f6c5f923ad4f8e03a92f8a06340c4025870327c54fae3588250a06342dc8188075277d4f9e72d8e5d0cd940c685b903109ae4efa9f2c6af049540c685b9031277e4bec8a4c215058140c60258917216e0adc15093e703e241cc8a293e5225e08449849031263a45229f3c4e70d9a4f8e31c84d2a7bb0ee41dd907aa78b20ec45053b58a8a12fa9cbc07126094dfe80284eb20054cc67f381371f6d245e0388917002a029c982512ba3ee40ba894d281205d3f3e81786f10082253490584c0922f245c99882bd2161245e9988071041a02cc9828131004605c40ba817b27c63f3c0b593c5122e0a94800913b279244e248bd0b705824f743599129122e40148958ffe922f16bc48b91d324ce4dfc8a2929f22614dfe93e912f276a4e0a93ec06526fd44f638e8284a25344a4899912ba4fa4a7a817c6f10e893f3e15b82a102ba0d84800902f22563f3c12b8065016e00e49f3913d27d244e42559397253d4fa639a84e6a7cf0c8c64053e380e20834982817b02ea008c0599331216e4f640b593c527c60a949f2d13b09e244e29f1d2190582485c9ee53e1a00e13c480253df92961d0a9eed2190c86100440181e90bf61abc8e592490efe10942188307236603f29e2d30502f605d427392fb0d9a1cd416093c50d42167432a86baa7b7401c27b9002a78b190c200880303d21abc2ce86550a664f1293ed27d0b5d4f6615b90b0a7af01944c653d585760aa49e953c38a8a496a998c07126624f0c15d82a925f24f4e7f390b5215a42bc9e8c06727414e6e9cd929ea79f1c2426853c3a6624f0a9e6ccc3176a0f9c65253c3a7864f2e7f390b9216a4f2603393718e364dc29e1c07126d24bec9decfe7261742e4856930b21814cc603893c3055242dc10680b3277a4cc29e3c7530ff21ffc3d986e8a78b13442fd5331a5f204c47f390ad215e42d40338729062e0a1444e88bb26614f0e85b8071041a02cc9de83e305824f0697d93bfa17213c485a53bd841a0f8c03882bb05420d847f390b9215a4c1427884f702ea42d4859901b09ce4c2439a83a9217e42f41ca832318d94eee06b802ca7731a948e553b78d12118c11e53b38d1208e29d8c6870d754bde08992f705094e8694f8729062e4e6e48288a305094dc69d884daa6bf1bb43a1535b872a2ea2995c6a10efd4c5e35784912395003e434800ea6170194942530583ce07ac24493038d5e472a97dc73d09cd4be639784e6a5df042c2ab45f7936217da2f3c50b0bcd1e4e0328792a5d301dc97d52858e3a4be2913c05f25dd477e27a9302a3b7087c8ef51b18e3a4a124c6c71d2505261e38e874893071c749cd49818e424caa468c05f11a125fe03692e892f7096c9134979901a46c24b6c4b1276525ae03e93a092cb016c9bf495787764d6a4a4c05f26e1250e02f932c927712c4985493980da4c5a49bc4ab2609249e036935e912f095444b422d843608b2121c21d0485091e10e824684cf0954133426584aa0992135c25504d508be10d822e8463086c1184229843608a2115c21b045512f625484bc898712a426148ef87ca476a122c21d04890a2612b82888503095c14044dd89561372142c25705090a0e12b828289bf12ac26f48cf91de233a440c8ef1101219e47788669227250c49348e39286244a43ac94310e920fe471883e90ab238c42a483b927620ea481c93b1205216e49d885a922325ac488490992d62422431c96b10c522fe4bf88be91bb261c46e4837930e20da486c9871219237e4c688de918b2634462493592ca25ea48cc9791231215e4c18856905f260441747a792da1e9a3adc9570eb51b2e4a486ca8ca324e432848df926a194246ec9370ca1108e46f842291b7236c21148d991ba108a41bc8d90845003e41b800e905f20bc007483b9076003a41fc83f001d4d0e36f877aa67b087c99e533380ce4d0a97ac07f25e94b8e036933287bf12cc1ef429584b60a52955c25925c54a4640592aa84d3) (q (ReplayFast.packedGroup 6 0x235c45282f2a5df160c2ba41c9909621ac8e9884d04ae4e8c1dc81730d8e0a0497781c8a88b141c269544389fa1d22a20c39104c9506e388941aa87f1bec1cb808f111e09aa899c6fd226550f60b680fa87e312541f853818d2a170c9c0543b925a1802a1cc051099d245e2838916a86f04e493d54358dde50ce01981f923bd50c637993c2a85f1c4402b84d4a85b40c4049542b8e3613d401a94298de6505aa13c03124f51d8e3b182d6a84b00dc04a503190a640c2a11c66d02ee17529bdc6f326f550863798717246e4f0aa0fd2d3270b00c402d9384a83b185c28392faa837015c269541980621c5c0a09417a5a6024a308c6110c1619b28a0d14104d55056191913ca82714144b6541183e60252a07c5f1106550362f585e30afe502e2c4866ca8131c5c96654078dfa12fc930853d05b24b0aa02c7030a3625b29f6c05527d925b6028896ca8071c0c9ed45938b1e164a987c723261d50062d68919109d4fde39189428f230e4c9fb478f8f1e1b0c3c853ff8a7a4fee37e84bea7bb1c8c018813327b94fde37d826aa76b1bf49da53f58e4200c40a0927a91a70ddc1ed43ed91a60fb28a0d14103254fc63918284a7c31c8c02f813b27bb0c8c049929305094f6e28484d0a7b3016c999927701214f5e2788744a7ab24642d6525f841a497a98cc53d09b64c6425f53d3a3f212fa9e5c06526fd4f260378151041a02ca9e1c03b05c649829e0c041277f0e4413553a380d20ee49c4537f816e04d43c9537180da1c7437884ed25994d6e4918650a6ab45144a6528786a64a1c3a4535383a205f29a8c48123854b162e492c4a62b23e4420826aa617228c44652f780ca0c5c38e9352a5db48dc44b41bb837620ba907d25522a31bcc91b514f8d4e4d3a8a5c6f324aa451e918894d0e854516918826aa2871abc7f8514190d2224a1efc3b907bd44fe0d084630d1e46ca89dc0430de61d144a6920b246212fc930853d05b24bf289cc6f30e8d44de4818953226b1c7481751338086130413585d72745398638e8e60a17b0f3c85e92148af3231c1e345738ae619542bc51318e5201b418c939aa25f495c299912d8ca6165a895c33922531cdc91146bf82ea1afc96a50bd851604b40f445eda25633022f2c5ed0bc907260b981f50391028e0518fe6a17314f43bc50b39152236283dc8dd127d41d6033933306364d52839c17524491d5e3ab878c85ab0b5437450718cc219ac2cc506b8dfe4dda144c5f909a9028e0518289055242e2805c6d70ef10a268058067051213a49b8500ba01642d27ffccc10a8a3ffa804c4850945401e24184a2a00b1bd405b803d05ce035490784bea007120c98150018a86496a7ffd3f50b593f5e214823c8e9701a49a840a385121d5414480a30e9613a48039131226a4f4428a91448e97028c3a582889cc344a493e474b89d214547308fff0e964012730cfd710be1d2c899485f90be49f2051d0b901460adc14484e91cc23ffc800806907720a1c37786f120124c248014e6181460a24856906b1cc20adc89b86f10e3a13a43a3894b24ce4a7c28a91389cc3018c2748e60a0d70adc274850b20d61d2c89c506b80c6398642f93508147028c7f34e5d9296228e933929e81470a2427480a320ea41ac28a9073253e499c4a5817189d21d22051c2b70512028c05880af015613a40b8900b216639747308e5f228a44c489d8067253e26048389327120a453c1d783bb114607ac0f49151050a008c0bc817b0e6641ea72ece5d225e44b403393949cbb41c472e9139226e4a7c933894b205d39760328e5d03d60ebc85e93889cbb0194011822302f205ec85e9389050a4a941d78e5d03d141e635891ca9cbb0c8c72e929f24ce252c3a386ef0de245043fa91429cbb0c4472e914b228e1ccc83c50bd9142474c481894b253e40bc89f50b38a420a2283dc31120f34864357877f0cda03e43b082f709221e827ebd3c9225d1d2e94f92670e953f4e343856e9fa3482c7e6c94d0e91217e8e9874a82e30a2405180b109d242dc8058fd70a423f340b8912f262a44b20b8c25710be05c4254913e9f9b3f4c7e68fd1253e1bc4933894b25cd05c605b806520e2217c89f803d02e13f5e8a2913110be3f5a837c75d127540c64a9874890bf019405b8137253e4c9c47f83af10be07a41208110a017145414443df8de20a1a0b8ccc111e2474c417938902e20ebc0f5428987be0aa414483df00e64bec9e54fe38dde1d1a660c03d2785308e37c84c087bf0f7c14493e327a9306660c8c23037a330260cc1c1037e30621efc3df1fcd3f7e0e084dc931b474c9c449178be2134a1efc3df05124f4c1ef8289122e0adc9ff497f8de246c21efc917051201d49f483df26160adc4c64289a16e0a244bf8fff00e64bec15493e092ff245c1448fe3216e402c9f1937f265e3f7c0b99005057a40040fa897f2061402e9f0900727b60f7c38e9309201640241e186ef12aa4bb2144c28905520a2403993c1216d406e02589018e061342144d06f057a42c485b8917051241bc15e890120a64fec984932f217e0ea480d81f526b541de32e86baa0e31c743949144a0df42dc14493be8f270c5c97b4289a16e245c144807507be4be49f484e70e2a41bc85690b727ee0adc480804b016605ac92490bd218242ec1e188150f2541be838907520d641dc98480650646) (ReplayFast.packedGroup 6 0x10cc32c822513fa27ec418833b1e06096491f802d0aee12cca9c8d5b1a9e35946b38065274213b42778d6f056a343aa9cc2e72a7a2972781c433085610f418589fd10620cec4fd866b04461964112953905ce3c0c52e802d096215dca9eca690a9254ee73883171b3154e66ad8d4f1ab20c5c1728a5c9e0710ac21e830b13f60b9c538483193f610ac21e830b13fa19ac32c858b0aea16542c58223044a3c0c1738a691b52151c258923f1cf23b9c01690b70e5201b436a826909a2223427488309e07162c11182251e0635641728a691b5212c4a9aca7100593c0e2c58223044a096491f802d1b522c1a6eed293012529a6111822514d229ac0164da99b52151c2a18d649b5335ac2a48ece93f710ac21e830b13fa088c1128e811bba00b412c86d51e063b5c9778eef0e5235cc12c8e6305c6087c4fd803b0daa36a453484d1019613a44cf927b015e34fa6d4cd7304b2398c171866b0cb215d42da858b133e04d46d452ef8cd61964a9a92ef09a154d6285850905853c0e215843d06163a0412c8e631ae60b8c3358659097251c42bb888d14d2474c2a28f032a6a160c77755358e5201b4a9a4ddd885610f418589fd1d0235cc3358659096212cc2bb8ed71dde00f4394806d1bba398c17186fd14d649842a2888d1e06474ca9ad32d0b1636a26eece8109663bbc39484b11dae00f4369827d1bba3c4c15a8d3f027e13bc93d4ddd9d0212cc777806d0e5212c476b84ed0de23774a9a890309b554d60368729044a0884450895324fa0a149eb8da906223c0c793c159025d37762588ed709663bbc27687411d0201b401e8d3f058e04fc1ce839f01263774793884d2416308a4fec66b04461964112825b005a12c425985772a6a35cc76b8eef007a27f4731829b053a34fc789813f09f654ce38d927a93fb12c476b803d043e0b8c53589fd019654e478984b11dae1bf401e84b31dde0aa469f84ef2a6554e64d184b31dde12c476b84ed112e299c44a80af10a634fca9bc061012554d6a9882e514e954ce0309462aa6312cc258953105ce29d2a98c223043e35946b38d590dea0a6414d829d1ac2343c6b7803709f6018438d8745129a254c9058853098202542eb81f103f206bc6a84a5d8446089452e8a59005954be1728d58aa5b0894111923f1aca1c5c12d952b005a12cc6b384ed05364d04687552b844a088c91f8d65005e01240298d0f1aa213ec3a2895310a654a40fc82991ac154a604a946d00c2353ca93c5851acd5496068822eaa4723244744761901a1d8433655218cee5242a8fc3a12a1546f625884b50add1dbe3b7876b2379547624486ab03c63fc2a8dc48903aa09220ebc6ab03ae3fc2a8cc48903c2092217ac67723150bc617a841905e1462e22a80c9045d3e8e8c58fa309de465aa8bc4eb09f23e1aa8ac67b0f7a20444c49512a37b46f43a2460d8c1a19b2a89c5c30bc154463f2848b2a1f1ab4410550388920d24a81550d8b6a495aa85c70f04f95426326853f0bbd0d0e3f186a910410cfe1a18431067d4cf60d1933ca9d7118ca7555078fc6021aa82c07b09cd540e16682f2aa030a2c1ee54ef8fde53baa7fc6a3091e208aa7ec68923c153ee0748238a9f31ef41cc54f5890253d2a7bc41329a953d61af849ca9e7116c20284a0a9e34da497d83d8a9df07741ed54ed81820bb2a75c1a1046d53a60bb94e78f5a1752a72c45b0941538e344949ca9c31204a6fc407094121ce3568872a9bb1044a4054db8fca2082463c837118e0f12a6cc88b1169535e22d924ca9ab117c25054d3915646dc11854d181d2480aa67c35f094553363b8867f10215316299856ea9831a2435194c48a7714eca6054cb824a0ceaa64c3f90939531e1368379074553162dc86baa98709b41d154c1823202faa5fc36704da0afaa5ec377074d52ee32e8574a97312e42b854b78ae252d638484d2a96748141e354b181d605baa57c8c9110d52b634491b2a9531194a5454ab8b9a05f2440c881125152a6344947ca94f06841d354a584da0e92a51c45d06b6521aa50c0e7046d527e20984a4a93b16e490b549b882652661b284a4a92f05fc1d446df8da21b7aa4ac4070949524e23f83fd094152460c4822ca91f10dc183548d835646caa45c9230bb952261b194878902128aa42c68927f9520e0c78230881f103ca40c36b094907eea3d81faa8ff244443e547d81ce08f2a3dc86510e151e6182947785a61de29e7c055279d1b7e36f8778a38311fc1f991c0a8eb0a2c19d52018d124802a39c6890479493623f83fb094141fe06681090696091c9268f7b90c622227a8d07f1ef601b40358f509ef741fc7bd80691ea941fe02e805f00c241faa38c6fd278551be10292d4a7c7145c9f143ed8f220e4c1f6546d80b604e4047546b83f24f044478096a39b01dc8e65469828a025aa33c175247d51963948284a8c74f0c09f928aa8c31af4142545f84fa03cc0d8545d80f244aaa2dc6f3006a2134425923123a6225c135913d089e0b34a2b5459806a04fc9459430801302540048096a8af1c7402f913d27120dc423988d9865622cc46c54558e3a44e2a29c6a31041308e2ed8c22a8a304c493d51df806e477aa27c7110a3225b2a26c85312a6512e38e8746a893070c2ab54478de600d438e805b109a212c91891d3112e09ac4b2913d27120dc4227831d0642)))) (q (q (ReplayFast.packedGroup 6 0x298417286f724c22234448896112ba25646a1804b1db5256653086f705ca0c4421e84330eb21e343b9872112b2012c6d488831d95256621e84331a1e34cc0a188831a6d130e215843d06160c444ad8433068219ac32c84b90aee130c4bc87591402343c0a1934d1a6e25644418961268a34ca500c0491c2d25e66a180491cc9130e37a802f043e0b94930888d112222544b0895d246625e46ba8d430a92011c5ea8a01098525e637a84b90eb21e349a687730e42549c6d4495b805e25e44ad8d0f009601246b28e631ab21bd41a99261173b48c445c495b85ce0d4c45c895b24624d341348a6194c2015c0258d2294c334bc0248e5892f319ac32c8d751a860b9c02585771db615244b3c0a516ad22f621e843301160cf41a08311106200bc45e8e6312f21bdc930888d1122258445d8353087a10cc1888145027e35ac6ba88830eb21e343908d66917b10f4219808b067a0d0418888310446089491f88bd028a04fc6b58d7514e6220c3ac8d670e4201843c684db1206259a45ec053044a088c91f8311005e08845308b9d1ae629cc1738353117222f44ad8853269a023c6e681f103e607e46fe8eb11d030f3c9794a739aca13bc5394d73844a088c91f8093109a212c427920b24ce22ec1a982e71aca354437a8c23097e35e46d4952d0ffe35ba5cec3111aea3b6c173829d1e2e13ec9434a61844a088c91f800714c22e7404b884d109e482c42b88bb1ae635d49b18eda9ae701740308d7306a60b9c6b28d670dea1cf425f88d51b512e7602e8061044a088c91f822103e22e746b981e703ca3a041e78dd103f23ad2740c05d0c2e35ce3ac8d551bfa0b9c2a49208973b37840fc82991d812986030800714e6298476d8ef309f22a262c28f0694e735946b384f90b0a35aa530c2e706a622e44ad8857269a035476585851b5125e6017866b0cc219643338e631ab2399409f8353117222f44ad885710a64d3472c80551b82257c047800700c203549f385470b0a42da4afc223044207c40fc81f31cae37bc1e781e48117257c0458e168e6304fc017866b0cc2196433387310126018402e93e71fde37ba398c13f1cc600bc33586610cb2199c274873128da023c6c5806100ba4f9c6f7858525f607742ba90b70a8e2e72398c1f903ee37046f780551fde39642778e5a81172a2468f8731085610f4185895f1c8a1d6473186f704d222444ae87730a8e22ec44a813f06a60d5c18c8e1d011625e46d4408b827e09547318831005e10ac21e830b0cd6087c330805514c237542cb921517ae031404584e90a12508477f408b94e6087c5eb885318b24bec6b98b9f0302022c41d4d7383e20774047805d1c092986215843d061625e65ac85b9105a3192398ca89085610f4185883112be391473186590cc219ac3338979005e356468786f724c222348e987311ab61e1e02f930e8e631d646ac86f7005e4984918894d111a21ac12a8017003210ac21c8d731ade1cc415392231ac21e1c6b284a914c2473c3d186e90e0235e41d283931891298638f87211afa1cb46b347879ac2356412a8017003210ac21c80550e0635441d186e907221e8c5308c3b239e1c7c3c38d7d0fda312a6b9c7170e8a13a427d84f51aca359c02a941d25f648546a88d550bfa0ebc02e81f326952a265448d569a7f08941108f26951319643358831009615dc215843d0616257c72287591cc608941108a890dee09a4448895d11764d343b98da9187a3c9c6cc4c3d863604d41a94a89809608941108e590a9230f418d80a5025e362a500c0a71bc227ee0c58b9c92bf391432c866b044a088c91f8577106210ac21e830b00a601241128223247e00bc13989fb05ce257c6978dcd027e280473883190e46017c1a9927f050928061128223247e0a6414e8eb11da607e438b89fd0c264dd400449fd886610e427484f509fa3b2c767921525f61cf446a861507b5257e173821f0a921bd49a68c3d17aa31144af8319246612fc261818f1b86345c14e84fb1bb127ee3ac8049044a088c91f802f1aca343c37a89fb1ab60a746b784fb0e2e54ac3098d6b129a482c80049fb86321c8c02f936b050920c6215843d0616088c2198225106227f412c8261247e27ec0168ea314020b9ca988d751ab60cf418c8a90940312cc32c866b0aee10f410f84331ae63c8c76b8eef1a7e0cf47408319151203445004d3f8e4200f414d829d1a7e3c4c09f84ef25df0184781c09326ea40ba751c42b087a0c2c75149fd885610f418589fd1cc63a8e111822514ea54d2731ce632a5e35ca731c2e305ce398a535ca6b06360c5c7424a6b8cd6198432c86671b1a0c644a24a15844a088450a49fd906210ac21e830b0cd6088c2198659044a08847518d5f1d4e39544fe82eb0aea15dc258802d04b60cf47358a5d0646364450ac5b5025d20c6215843d061619ac1118659044a20c47518d5f13f6395417589fd0aea15dc258802d04b61b5473592ef04d23a5c446872900da474c14282211452162c2da8d910212267a4fece5505d6088c1128a690a8e152474d8e93096200b412d86d509a2147428d82c293f7357c751842b087a0c2c3358223043e19641128259247e00b42bb8e930966152437a803d1d2e29ac50a80c9136e27ec57584bf015e23e469488552a6d27ee27684ef1d3e0ad46944831885610f4185866b0446) (ReplayFast.packedGroup 6 0x35643798035268a21344278853241624644a987450e2e1c646ba92d70c2a4fa428385951aca16bc2d68169098219c429f9381170d3ffe7118d1f2a6e4bbc3358659044a088ca9b923f0ae2001c38593771ffd550e2a28cec9fff388c68f952f1ffe54daaa0cf131bf954de7118d1f2a5e54ac89595371c2d54fe19c8e52a2571d0433586610cb2199c9f394592842017c02d805d1de639d46ce8e01225654f61e782c8aa733b2ca158e58a5df00c4a9787410cd6088c32c8225247e15c429592ef2a663b2a977c0312a723b9c38d92eeaa7309640188223043e089466085450bda23e45758bf10e36215401682730012014c65181891ba13ffea9b84b30446089412c923f005a014c7ff8edb1b9a4914018894d12a6482c42980090dea07c478995389fff12cc0188fff129a254c90588532a7a330400486f503e23c4c7024fffa6fa3ffc783553d8446089412c923f005a014c6ea8cc11b9954e611182251bde381491f8cc11bf954de018943128b2508444a805b00ba214c00481f11e26383c2ca8d82a68b4d1404981f100ba54d2a98d5290966088c11282590e1648fc0168d65005e014c6a89531268a1bd40f895359e263552a98c84d10a6482c4a98c2326fa40bc6bc8d750e321c743ae8d7d1ab61ea494b5529844608946b395290e36018491f8d65006e3c0aa97c145027e35aaa96c13f1aad54ae0189532aa5335646b3942b80c250aaa93c09300c238d25b8c5850a1a388c21e842b086610e41a0941f16be29ac39e922325f6235430a83db05320fe41828b7106922d52a0fc139027e353a9d0c66b0cc2165a9b5c06d23614d8e05b813520e94d362c18ecaa693157c04c5345aa524a1a96bcd7d1cd25164a10806100b63cbc77d85951b694a1e04b8009028a35aa904c223043e014c0d75005874206d2793c25904b60b02791c7091cc53c4e11182210c2e079a777c6f10de63a4c02b8e549daf1c643a34ec58446089437292d69d471c2428c8e638abe134262dc4f70bd9311e111822526912f5636b878096af005c00c84390cce1d749e3420f844610cc21c822103ce07bc10783d893f7157c3674979911e023a4b3cc4704d1001e0038e229063050c2a28b56800f001c72046f580ba07cc04744c38856087c21c8bd518b6063c2618c4508120e8a261c9fb17a9022e05b813501a9001e215843d061620c404580071a3e130c0258e2f0cb219ac0258577008e012417385490dea25e46ea814312cd25e62a486590cd615dc21584390a4e160c62a8dd109da37643ff83ab100a25e237aca010a4e160c62a86f51b5338d42768e3c940302945ab81431c711bd60258049008e1ffc10f8bd50856196421c8667075617ec622818f18b5130e0178d0f009601240238d651cc6356437a8d6f0ffe35446ac8d650856196421c86671af20eac2fd84c28deb1bd444b8895246248cc4a690011ad6160c6b384ed25cd001e0038d5683031ffc6bc40c5828a162c6b54007811620c4017842b087a0c2c09f8007018a28040c089590b1636924acc0610dda13d438d941683030184255813f05ce00bc05b8da912b23b4c02b80551cbe376412a8269111a224444a882f10b2214c0698181011d256609f84ef12b136a637684f50e36507a500c02f0b0604fc1738eeb1402213444d88b906a60c446d480551ba2162c6ce927d28da39d40f981f90e6e488c7008de5879e3ad26d4c66b0cb215dc765854918bd2806376866b0446198432c8667044a482c918826927ce48fc76583ef8a9213ec25f40c5800e04fc1738085011620c4017842b087a0c2c33586590aea03141f785471b523bfc7738057216e0954a18888d112a214c2ca81691b42016c500946c87df19ac32c8575027e0b9c042842b087a0c2c1f74d7389fa16547754c47912a214c00440c58cd619642ba8007027e0b9c0428831085610f418580c507df05bc5ab40c580c204fc2a38da91dfe015ca1590b6800f04fc173808b106200bc215843d061619ac10f865908720fbc13082550dee4f0c446889510a61ffc6b98575000e12ac0309463011e13bc2798ecf1e1601541d58dd5072e2f4462280c5030220ba003c66b0cb215d437b93c3112a214c4488859111a095409f82e7010a00bc215843d0616001c0478a0102d216546234a01805e087c5ab8b3b1342151c6d480c500aa20bc0c08dd4800f001c02d80d50a8e28026b9c3ef0dee4f0c44a8853011620c401785831ae6518c9c280610b1636726b9c7ff0dee4f0c44a8853027e00bc623806109de023c4078edf00aa379440281f91d89311e21582e7087a0c2c2198805093e256c75a4a019b421654773495b892a314a1f7c2e7106210ac21e830b044608941f7895b247e014c13982b30ffe25e632c866b0aee087c33385fb12f231145ea8c5b0f7a063c6f249798a923ac476f8dcd072a31224adc085057e20044078e668f3312fc398d28901250fbe4ad808b0e5620c400b8019085610f418584390cce0a7439883ef278d1cc609f945d0e62213c2c58595123242dc72d854709e616b21f7c95b01161cac418842b087a0c2c6c580b707de1e6491143ef827e0b9c01783af0e6221344288857218e03542a48e5900aa37044af83ee92b70a741538e5692b3152480248bd8f860e9a261c5db072e311a045c43d01160c44418802f08560c2c45e895b0986)) (q (ReplayFast.packedGroup 6 0x7cca1f87ff1d1114fe711895b2a5e12cc4d092d7268a00c402f853f26821cb47f7808f1e5e383c4258727078626329a2c42b087a0894111923f060a256c71184330b2a05a419d82bf08223caa9a0d32f1fde37840f98e0e8a7f10f4112895b0cd6198421982210f0a14fa96bc95b0cd610f433084330cb208941108571245214fe19e853f0b394ace02f9373261d496678384f91db548a600386ff087a088c21582250eba1df4182826f04b200b2541d47123fe4ed24d0c95b018a388c11182251ade34ec77f8e7d134248a478b805f027e00c42a284f901262134425920b23a612fc35e8943150548a602f813f0062088c1128319261e227445088bb10a60d4c04982e309f2397c91f8ed29fab16146d24c4f8446087c029839d042606b24adc0c512b638f250ac51925ad2686769923f0585256e50a843d134210ac4ad8305189e49626f2cd5b1d0a39d49b18d8c989f09641118225096648a250ac225044610ac21e895b060a096400386ff134210cc14e833d142a09bc01686e10ef127ee01880371ac9256e711895b2a5a268400389fb12b637942d88e23087a10cc7ea833d06820a742c28ab3054e4acc9668c3b1c2e355c1718495189d4b3671784ef1c694ace215843309393f567ea842b08664aca92cc66b0cc216827eacde5142a388c0b28f2b96c62dcc77dc34916b1379636780069a273bdc79593331b6131ae390927a9877358475a8eb11cae018437e946292b726846a18d0f000e388c21e84330d9e256c692833d0e4628549e58d128f2701943c9495b854e343c711829d1a460b8c4ad4a87a4b203524adcd2b085610cc24f895a9343001c3ae89a1150e2dc637f877a956700d40188d58950f031471e4a5789de295a541c5951b49296e029951e934303144d08e3c94af160c77549a1885610f418287f9000e1d74330843310421cac14e843d08661e842c5833a836b096421584330872199c0da84ef1dd61cac14e82b30ff24f1c73a8eb507b2127c0698efa836b096421584330872199c769872b053a0acc3fc93c71ce23ac41ec849f1dc6034e1dd849515650316003843d044610ac11280c501a606d40dd923f060a44aa0ddc583037613ec27a934c837734cc2768d2e836b001c069875d018a388c21e8223085608944fe8709247e0c140da8d0f1a4634dc171803b286213c44488d3310b21654689808b0a7a1e020dac42b087a089411180c513fa48fc18280d309d2388c11084fd09ea54bc6b58fd5216e3b9c12a82e3286216549f4888d112a05a46d0861710a626845a280b700b638140dd946c81a70314111822501a606d491f89fd93fa13ec27e8ece93fb34dc27b8d2e836b034c0628e23044a08840da8d0f1a86348c69b82e32862050c44888bb187a0d4c68983110a7f05bc09741b58446089427d84fd09ea54bc7678d6b1faa3c1c85b8ee709620b8ca188891112a22ec4298353063239e412d941d005a381402a86f51ba9034e06284e91c46001c21e842b0a7e0c144fe84fb09ea034c6ac8d651ace00d4384855f279e13342c28d510bde507c6a78d7900b650fc0f881f32a69034e4c88e450b0a034c72c81b51b31034e2c2842b08721c24751855f00aa13342f783ab01a637046c081b585c650c45ce8c3c81a710f42198585068204fc018821f01a60b8c6c580b700b60c6c5ed80d118d6295c0c481b494af03440c28a83150e155a069c13f00622dc442b92312862362c05b805b0636034c52b8a5b187606142ab4b71827e00c442688b90dea30f41a98d83283a29aa4c8c66b0cc2196433393e713223bca4fec53f1c46343c6a18d2313231c5c3799147286114fe0628e23087a088c2198225247e14fc6878d431a5e13b469985851a260d0409a831b044a088c12c84b3005a087c5b18bdb04de310406885b5190914fe1128223247e388c21e843309f613d46b28edb1d9604fc38b85850682366405b805b0f2639c414c89fc836b213404740c59c46347c29f8b71018a00c409f81b51bca54cc4c84de5836a347c711853f16e203141128223247e0964259802d00a604fc21e84330b0a220c6f2884b10a6474c43589530a1a4b346d6805b12ca3a1439e92fb11aa17f490452cda6fa320418d8d98a41336b46f08e0f12ca05cc0f98e8503960ebc9114fff80b6017446a8d829bcb00c40049385012607c402e8f131b05264609f8031044a088c91f82211de63b2c9be86f1129a254c90588530982002404985d703e2017c02e92091cea38046e881e503f237920dacd1f1c4614fc5b880c5027e00c41128223247e001c3858259043e1d747ff934d09521bc42c585831b3a02dc02d9385109a482c42b84c1097e175c29e877d05b209bc13680d3005a06d46e88187031e26442ab4fff9a3e388c29f8b71018a04fca9540c5844a088c91f8e231aca3ffc0628d749fff0894111923f1aca00dc378871726fa3ffc4a58d6724ce4d02062c0370b06359c0629532a2571c249a440c5818a507a5b8c53f1c46347c00392cd006204fc9a2912b085610f4182821f0b0614345b88bf318b203442da8ceca68b1c6c030942b0126214c4a98745205e1bac3778e591cce4bbe28c855f25af17bc26652cd9ab21bcc01a8fff1ace1c6c03092cc9fff388c2c18d7516e21c5c098874526ea4d1229fce231a3e001c10c952f1ffe35aca94953109ae) (q (ReplayFast.packedGroup 6 0x29861118225009600b45308a6594ca050c05789c294cb2994534c2e31c2d2986215843909d213c4a5a8e5f0bde17c41718f1b1bb20eac1cb8a5e936f001c3ae842b087a155c1828b7092fb135c33586611ab635644be8d6f030e165a4bec4f112f33974a2a495b8dc61e02400c6e1085610f42ab8305000e1b4c33586590962200245bc2e31cb1155e71c8225044648fc33586590ae209640488049005a13247118d57044a088c12c8049005a48fc71781430a8a13ac4db80af15d513262598e34897b0964024802c836b10f42198225044204bc2ca833c83030c143be40c589ae4e82061c979288102464ad80c31a6e060477380610992388ca978d6b018a024433586610b2e06d499b8e79053a22dc85b41b592b606040618ee71a6e388c0628091000e10f4111842b044a13bc0c38ecf247e0c12061c0071c4603144ad8181012219ac21e82230856198411280c30a7a12f4a9784c90b2e1d749b08305247e06d414e85570a8a3b2c45cd3371ce1155e6b393371ab513261118225156648fc4fd44bd818614f471180c512b6060404880070cd610f4111842b0cc2089468785451a5e48fc18284bc8187001c71180c512b6060404886ff0cd6088c32c822501861324691923f0ae24ddc9d0453f88120afa264c18112b619ac3308597085610f413083051c46001c062895b030202440c3c6ff23e9030e0038e23018a256c0c080910dfe10f4111842b044a030c27984f91d9648fc182818723ea3bca0c3c66b0cc24b6a061ce2312b654bc0c080c31ace01841118225030e356491f89fb1aca130e049884d241625f425f418780c200d413c40c39c4603144ad81810122001c335843d08561964018818704c214fc18280c30ae23b2c9b093f51db5030e4ad80c31c46061c215843d04c20c14a978181117229a462a80550992130c2ab8dd0917312c4215843d04c20c14711895b2a5e088c11288b9005a05bc4cf48b9885610f413083051c4600c44ad952f0302087c02a84c709962f4c62b85571ba2062c0c78097111e09922abc03100c222da0c3ce2312b603140c08091000e19ac21e842b0cc219643338187060a4f9c37f93f51171061e0188e2312b654bc06281810122061c14e8e7500be09e6a008092830f256c0188e232a5e018493c806112b60894111923f0062388ca9780c503020244049884d24160a7494f84db27e639c2061c0c31096474c71182e305b2256c00380c50302024437f818704f24fd42ab88b9a3ea39922abc2d90cd6088c3308659044a48fc2b884bda6c2165a13cc2e305b219ac1118659044a396c91f857126c23bcc987829d1ce9061e711895b018a06040c380908187388c171895b018a060404880c3030f018402f8e75053a396a061ce230062256ca978092812319ac111821f0cb208946b78d3b1dfe3bac018952f09e612ac03088b901220b8c72f8259247e15c42958ed317e22ba457580c3005a014c6ec8187109a024a0c3d20b0aae061c25e40919ade34ec77f8eeb2a5e22e403084f3006219ac111821f0cb208945308e5f04b248fc2b8852b1da62fc462a8aeb005a014c13c8dd9194606240c78091251212f2530c06109e600c445b48b980c213cc0188223044a1514769923f1cbe22de4be9462830303140c08e3c8a7f13e454141818a7e001c21e842b0dfe06043ae829d060a1dea0c0c53f054e14fc0c088b712b61984335859d14c219642b88e23085610cc411849f14e634dc6a18d2f1a56151424a8cdf0e5a22e2539c4330cc2208c335859d0e7a54bc92c872d131a488c0928b4309f23ae45398f0e96873ac47718a73892a20545ba4a6194e6343a45bc755116d272618286ce916f19ac4ad8659030215c445b8d0f1a6e550c69748b78a7e0a74711895b0a7e4bec0c08225044612cc12d802d005e10f421583051fde54bc330866b0b3a27246ab82e3116d2726219843916aa04944b4d2150fd20f6a45bd52f216e395c6f78e5903ee1514a0092868303388c4ad853f085610f41128223247e0c1445b952f0966096c0168055005e25a46ac8d511fde355402e81f3287e06024b4c6610cd616744b489a1a42a0a9c4c6c43308721cb47f783da92d3142497d8225044648fc09289691cca4d04171862f166125a61888225044612cc12d802d00aa48fc017821f0cc210cc5ac82e31b821cb47f788251cd237bc02e8173102a27343c78b43139225a4061883e916f089411184b304b600b402a923f0972343c53082e3116d22e640a8d4a916f345c2158439054e34ac1d18391189114fe4ad8e23087a088c2198225134214fc6878d371a4a050c4c6833d1a860c643918c73247e348c01d82e306a622e445b923112c20c3c9304c739a4a34dc687866b0866196421c85711a5e15143968fef1a960f8468d83c318e5263629f8d0f1c46256c69b8143134212cc914934524c920062b8877c8ff71bfc21c86670eba1ba440087fb0f6514fe711895b2a5e268400386ff0cd6196429f8d5b00be2634797857113f6024c42591d3261e4ddc6ba4f2f931a14fc6ad805f1c46256ca978223044a48fc9a28ab31aea383e0499293261d263629f8d5b12b635ac711952f1342088c11284f91aca48fc9a2932f1fde2acc6ba8d511aaa07cc959453f9c46256ca9789a10966088c112803125ae48fc29f8e53265e3fbc6e18df100ba) (ReplayFast.packedGroup 6 0x35bc7048da51cfa2a0c5e94d5980f619ac3308d590b392f466d08e051ad639e46a58031016e0c5c5e84d59803e39043ae870b00421cd4374807b00fe020402c8d591b1a360c6a7871d0062024c425885323a6254c98387451b6a1bbc3d48db09ab302046a5884b23a649f470e4d4ba70a355a49dc00700f6020403f801f1c8239ac6c88e9f1abe37d474d871d006213f49f093851d4e213442588530eba1cd490591d312a633049838e931d5a24ec7f18ea89a7f157c3c54d3b9bca39aa68dc3f7081a07a217fc05505fd20f641e936e9a2f15949564d0f82a2055c0034cdf835e0eaa0c0c223044a0602651c223044a1b84371802c98e701bc8384c578cd6198492e800698ab1b5c3bd45f98bf240125f8c6fb072e45025e9c031270a02dc5e8c10f10952e7618b81f7077251b4949828096cf223c92a4b5396a603445b34a158e1a28525bbd1d524c12dd6028856125592dc621e842b043e089407b80fb009e0c1a5b0c4ef09b523ce47993fa96ab088c112825b010200b25a1c6fd00862cee94592608d8f07dc04b44bd80be024a0e1c223044a12f2087c25710ba474c1428281021e1b1c0e1882e950313f438e942894cf0c5c5b04a658d3e091a52ec4f31ae527264fe8f031d9d26be74d8f07261e39e24d6ce9f09ea3a5a4d1c4fd0de6506217fc223043e0bfa4cdc66b0cc216724cad43103272e741a9416ba6ea184a055c4f327e9029618c936d261d024637792ce801f003c0c9403d800e388c6ab8135027e361c0378d1e800f001c7118091014a22dc01e84e90a521444055816b0536355c7178e3d1c6a387409a86f126d6361c2c58e4482d702ac04880a5007a14a42748e231aae272409a858b1b0d02ae048803d015e02ac711843d044610ac112816b005a09641828a5d133d05ae0528091007a144400388b7016202bc29484e91c4610f4215821f132a266c6ab8e2f1c7a38d4378816b060a2a0406889a282d710ac219829b0562387424e8e2900da26b41f48286807b001c04880a5116e10ac21e803d060a09bc623827104b23b140b587750dd212cc15a85ed15ed00f60038091014a22dc71182230866089401e82590e16012414d82b504fa00b425989af238617b4566834f14cd26be25988b70446089453285ed135d299621e843302b2361c19d85ed1c3a0c5c640403d800e024405288b71c5e388c04880a5000e22dc0b58d57167614f421e8433007a385c1719471112221640458a64967714f4540ce171c5e29ce02186fd168651c2532cd871a7e162c2c2833d055236a2500c49d1e55272671e8d571c2e5084722416b800e10ac21e809102d601244e4416b844608940b581818da61b54016416b800e024421e822308560894500802d0dc205ac15a818082d708941118a01005a1b84003877d1aae08941118a01005a12cc0038091014a22dc711866b087a10ac330843305b20c1414d8a7314ca3b2c738871b00da05ac45b8e710b164dfc6cc4a73896639f4775872900da29cc2c5937f1b4929ce259866b087a1984219816a94cb12cc21e843314ca0cf469f8a6b150213b473a8d9d1de649f493f8c3c94cb12cc2c58af709da39d46ce871d27952806003843d085609643718180916f1c24025851d1cc517b66d48e2e82d70cf469f85a0814b02440b585ed014a0aa477f40a5812205ac12d8a610bda3b3c3788d6b0cd619642b88e23087a088c2158225054a0a6c1828a65216e4f0c918894d014a00b42598ee7106313b438d902e814b42dc75c842b043e10e402380a51baa0e8c500839117a2032c5a945ed8cd61964048816b04b629842b88e23087a088c215821f087208946ab814305520a9414d83050bda12cc0168047014a02ac05383a314e620c427b88b71b9a2cec598818916a520c67698e5f05c620c22f6c5ed1da6397c7758545007a0b8c37e926109d62d0e8ff84be8bdb19ac33086590cce2ba45a18cc10bda23e438d884128624f9a5a1cecb1cb21c6c8a8943095d313c427b8eca94d312cc2cb4a659ad60b8c85b48b7916e3592400c18d2a29155e0c58dbc89931254714416b8122388c21e842b086608941108557060a05ac57484c9067a04bc098880114bb29a46ab480194ca2972264c16b10021322575c66b0cc219643338d6705c64f9a574c16b1002388c2648e1d06323912264c5951c6905ae215843d0aae0c1471c8e23000e05ac2648a6b030e26dc5419431112a48cc9688cc12a752a0e6d283171cf926de72983171b15132621e842b0aae0c1400384c912fb1b54371877a899338e4711816b028610cc21e833b100210ac2ab83050122001c33582230cb208945308571136e1324016897d14ca0b8c72c84f71cbd29960528b5092fb19ac330897c94c3088c11284b1009600b24dbce391c4605ac0a1843d100210ac2ab8305012219ac111821f0cb208942b884c9150600b24bed3610b3905ae21e88010856155c1828e390122388c003866b0446198432c82251ace356c6a784b30b3a05ac016804b0ae235944be93611cc235ba0b5ce39086610f419d8e231ab6353c09e831702d626924bec66b0cb215c46b2936109ee35ba400c80109ae10ac21e8557060a38e40488e23000e19ac32c897d274226dc530857114ca13c42758ed294cb050c10f8a65150702ac0528a7396ee2cfc0688b5494cb088c1128a650059))))) (q (q (q (ReplayFast.packedGroup 6 0xa46720821f044a24e44c889ad026203dc68b80f515660b6418188f9052242da4d6c991127254cc4d64ab38a7a1fb408749ad9c82087c1128ee70aca345c0aa80fd1b3a0b64181805b1cb6024c4478896932324e40a28991109a549a4c8c1451c8219ac10f86610cb2199c112920b24622644717925b0a7a03f416c8303112e54cc9f34991828a3904335821f0cc2196433382250e1215ac26a80fd0bde0b64181889727ce399c030871b0dde024c9ba93d6927339040088051009e26b449c853d01ca264490587ed1d96043c72c8a5d828a50aa4d6c04f00220b6407189912462225c70b4991932223f49c18e3493230894110806100be016c73a8d9d067204ba49cc04f009a014410f822101f604c449c884d0126025c030805f00ba07c47658dd11cb639d470086f128d63a0475a4939aa72482c37895331ba2396ca358c231d6a200c77b41119c82087c1128e9700c204440898093109a214c905923112a60a4c49b80fd1dde4b9a49bc53d0aca15ac74d925b1d250a4e72082d90606225c72a4113843e0894089411180c2390410f822502620444017803701ee15ac74941118262390410f8225022203dc68b80f50a7a15ac74d82d906063a4c92d8e5511f20a464208896822304c438d821f009e395414880511d263bbc38d93188007020c72080030262044474b8ea700c20a4c33586611a2e165a149ceef28110a4607d82d9052504460988e41043e051408880610e360a4478385651a2e03ec017804f05b23994149c89724d2136a148c71b1c82087c148810f255a03ec0178051009e0b6472c86f325d90a4638d806125964df2088ce41043e3bcc77385651a2e2dd407d802f009e3b2c16c8e5b26fa1f4444b40038106088c10f82210222096c14880032a663bcc38b829326fa1bc44a689532416214c2608093012e175c02c805d03e238040f283cf1d6a07e49928dd08527390411182251d9612c4028802d05260164a1448ff85b203f242ec303216d043e2b2856b1d9d000e12d8e4104460894000802f000600dc01a80330fee0a4c83a87eb00f200b425895391b9a0c0ca8f810f1dbd0a4e335821f0cc21964333822527ce0a4c76547f7843e089476d82931cc91fae10f82251b320a4c6c542918106390410f8225189e044e01787ea8223020c720821f044a044438e81131d2e0a4493d87eb806e00d47498e55052715ac18180fc8227044c0884291805e49ea089ce450e3a017c9414111810602147208e751d0a0184a158e530e160c0c02782c704fa0e7c744810f8dde5022041ce41000e00f40088059021e020c03c81110522044c6ad8e751d0a00c49fa80931cf2214c4a98ea317a5044e003808300f20444720810f05220a4c03b8059007a1c743f580311abe359c6aa81131aea4dac94a86ef1ac21fdc6bc47eb8e3a001c02c803d0126212c8e9913d0fd60c6493d8e968fd71c7401e927b1de50a4e0038059007a3a7c6b78e7d1e2e00c47074291800e00444c882911aca3baa148c4f5126d0446041858b000e020c03c810f007a0a440888eeb1ade39f401893368223043c04182911c821d740038059007a044438d927b09b627ec01888ff0e1235ac48c90b90b590446087800700b200f4088429194ba3bfc27a8ee6822735bc6aa8d5b1afa13d449c41119dd6359c773803109fa50b2041c10f000e0164010803d1c820a4c38580831dd63a5c6ce8d67016e24dc9c2884b23a6217493e8e7500fa3804088811306220c6c779875d0e6e4a5c148875d00b219ac33086670b321fac3bc86210b6a16c45bd493789fa3b9c27484fb1a7e3b2a041c00700b200f404184f50e36509c38d84f51a9e4a8c6a547ed8de212fa041c00700b2004401e8e411d3e35bc6d280311aca024c42591d30106382403e8e7d0e52250a041ce411d3e36946b78007002235949b18f170eba00f402c80310126212c42e9267016e0a4c385810f004202140dc893701063c7c39b9297135a0c443f5c75d0cd619843d087790b3216c43f687eb0b6a2dec08849ad9c8200446b280590062024c425885d27510a4e087800700b200f47208ab31322024c4269231052626b2146c28d067526b67758e9715d6225c72d4293807a2acc720810f132254cc003808505860a4c03e803d00b22acc720810f1322024c4259267109a48c400f8e9f1cbe35bc6d28e0928e2518c9b189371da61bec78b8f1f20de3c6a4c8d29b000e00444d6899109ea35966b284f31dfd26467758d6709fa13ec7738ecb225626426b2c4f509de3a8c7694d599b164ccc7324c4f935a3a5c74f8ea70e2e49ea087c007010a020408782c292ff1414791493b9d3e13ec749410f800e01ec040807f00b200f40428e41058e043c2c18a8312763a9c7498e6b1b223a7c6af84fb27b924ee49d8c4f1b5a36946c6897f1b31313e6a5884b10a6474c4a98bd312ca4fdc78b4bd39cfa3a149be8e709507141469f493b9c8213a469f89fb12762a0c27d8e711bfa313c4b28dcd1142214c37a4a83927627ec6b78e091cfa2a0c6ac493b9b4a13ec6cc410f810a001c04082c700f601fc02c8011007a24ec5e9810f1b4a13f46d0410f89d202147208d6509fa27f47028d6b1cf252d401880b7062e17c40878dd510961bd26b2cd6f1c1239f454180311ab302dc087884b189e1bd46ec4bd380f601fc04080591ab2) (ReplayFast.packedGroup 6 0x19ac2158661086610e43968fef0a262d5c40288250b3a0e8c4c68101242a049408981451baa42dc7878e051d720e441de8c928227088410f8b81167e2d2c5b2869f08fa1144123888510ca08bc11486770cfa06245be8b790c6a2cd2044c011000e013c0dd408380060044003804f009a02140418089022606ee40282be8227000c0088007009e0134017843d0866044c0c2c8831341044e27c8dd5216e3fbc40286fd1c0a3ae437a888f2781022627c84e925f23904098811301123752089c5650c5216fa044c089011a13e427492f90bfa42dc3968fef0dfa3c3c7028173100a3ae49e083bd0223223443581ca81070044003804d00a2373410c8083028a04e43f58ece81070044003804f00a239640268dcd000600bc7f78dfd00ba50fc3ff8ede80070214720843d043e10cc041800309d2492449d811109ea13f427d89fd021e3b2c0898011005e013402781bb1b9a396476d858506821bcc6cc805b02720c6c5ed8219011e4acc426884b1ce248c4435873d25f6485413588d50bfa0ebc0c281cb1bf908660f881f32a81044e2598e41043e08945aa8d1701fa39c40aa82d906061c746cc8e59128600d48ea88968223000c0418e4109d2492449d8085043e089476984ef09f23bac77f84b30aca04445aa8290822313e477f84ef1dd600dc274843d08660044026811114ae376478b85851b4a0d0402d8113011e4acc4258e7d10d61cf497d921511aa17f41d7934b1c11044e0f881f31e263822088c14502723f5477f40039c7a020c0428e41043e089400184b3022608640178037006a00cc5aa810f022203f449b885c8433044c0018083052608644af84b309ae2d54028934d1d9d0866041800302260a4c259821916aa0144026804f1d9e3a4c47c81390fd716146cc42198106000c08982930432390411182250fd648fc49b90b71e0e3a6c73c86f310bd1fae73887f700be3a4c6cc81390fd6024a49bc70928251fae7498a6b126d0866720810f0182086410f822500220164040807b01fa4ab44b28303026225fc72c80931ce2511c6cc42938226000c0418e41043e089425c87eb0526004402c807b12ca15942c18d1701fa04c416c830301262d0c72a89b7126d259674d89651cf10a4e3f5811300060a4c4afc5831cf2017c4af85830b2a25966d081391bba2592149c7eb0de212e408980030966020c04282931cd63a6c02f89c9009e0b0a4e4ce410aca088c10f82251a2e00b407e813104b20b645a18e5485271fdc535829300b624dc4d6c139012524de425885323a6254c89e8bd285273634149885f80be46c23fbc085020206d4149813102aa1c5c73c805f13911fae08980030966020c5aa804d10be388c09c87eb1baa16146c047eb935a04c42598b55009e1cf404086f11c82087c09c82930fee1c5c4a689531f9e482c9188853126e2acc04a80fb0fd60b642c28897216d26b62ca85831d36251609c8da09273371c09c8d8090bf020c00184b316aa013c02686f1022624e442f8dd526fa160c6f0485f800612cc5aa8083009a013c378893902260214720821f10be2134425920b2462474c4358ab3098225142ca8583216e225c16c943c92bf160c74d4945810212cc5aa804f0de224dc0268085087a087c21989450682485416483ff079e257c72a8e9b04d614340c78b9092bf1cf43f5808126fa3c1c904850d0bfa4bea4a2c1010fed217e2598b55009a013c37889390e7a024c02d87eb0b2a1fde9be82928fd7016c7ff8da0852719ac33086590cce2a244a241138006020c08987eb00a2013402787f70526217c2ca88f90de21d2449cc011129a254c905923110a61304049809700ba07c449b8f131b7124de49c895e91f3088472c8dcd0de63b6c38b8745129a254c918885324aa025c37a8eb103e23a046fe485f80a20a4c027804d0966390447c8e591b9a3664379805b01262134429923112a609ac3a283970e321c5c76f8ee310be3b6a47cc0510526013c02685a309660214720821f11f2496c29e816d01f60b644d6884d10a648c44a9889726fa40bc6e08719184624da4d6c09300b6361a47cc22111f2482c42a894d0126025c817805b00ba07c438c8d831b6a0f549794939831a09aa49bce651cd2399c42fc75d0f521c1c94b42939c82087c098814502763a4c6c885951d4e1c5c817894d241648c449b829301f51fde3f5801100061fdc0988145027606d46c847f78fd6004408980030fee024c04b805f00ba07c47898df08fef020c3f5804f009a014400b81130006214c4a987f710be017c540485f90a6254c426920b096639047388bd31b861d7439a8c23205e3a2438c87071d1a1ea437447f79cb244d472947eb8226000c25980831c82088c1128b550fee14f42b5885f127226b4049884d1096482c8e9893724b63964738825912ca00b403d87ea935b088c112805900be00b412c8e529273000c2598b55010a0984161485f9c82087c1128131028a03d414991ff126d1fde00184b316aa020c0428e41043e0894148c0fd06060b0a089c0030966020c0428e41043e0894000802f006e00d4019811316aa0514088856b01fa0b641818e53014a1fdc42f85950fd5044672c8dcd0e160c0c13e839d058d000e0418e4100060444148802f006e00d40198939132315ac7174939843e089407e83031cb2370438485f109a9)) (q (ReplayFast.packedGroup 6 0x39e485b8f0f1d7238147738f0b0e4a494a062ce2f1c6a387427582928107000c21e8433067a0314041810f00de29ac13c828d013a00f421e842b16a20ad4182428d807a10ac21982d9013a0af450042799c82020c008810f02264e82114cecf027a36620c2d0b7027a362a089c15f1a2d043e0018d1e8113010c37e92608107001c04180450111020e720800724921bfc0018ca30ef2159404140c58cd6198469482290cd6198403785a08107044c0418e971d363a9c7358e931b2201b427589808107044c21e8433067a001c111842b044a020c535804509460af42648a7b14fa00b2041cd331a6e350c6978d2509d644c2001ce4101060314087800304f20a3437f866b0cc2061403c85a0830b13a40038ca303090a3627486ff0eba04ac00381858ef249242b2818484f33904001810f010a09e409581870682001a13cc10f2742390404180c5021e000c28992cc836b04c468b803c821f000c71184b301062d54087800700f63904219843d06760a34535803d010a10ac2198805093e05942648b5c821f12cc0418b55000602141118225021e01ec01682590375043e72084b301062d54001872f087a1984219833b021e1d7414687a10e5a2082087c66b0cc2167472084b301062d540018085043e08942b2834101f903167118083000610f4219810f018a12cc5aa850f0b0a0cec2c18a6b1901043e08780c5818a38d2087c10f1c46020c0018e4109662d549a38279061e06d409884c31c5e12cc5aa8225044600b412c8291006e024c42591d3261e16543984291852239c2261c05f1c390c3e259808316aa0c3c02f805b1b190c3e21984b301062d5421e833b1c46217c112822304f200b4651810f000639049a3830f1b3239c418b875514fd0c3e12c80031c824d1c259808316aa388c01b8093109a212c90591d305220c3c29e93fb097e26dca30430f8006390437f87788523087c1128e5309860a445a14279821e000c72093470966020c5aa8e23087a087c219822500b201fc03d885f06760a34535827906060acc07e853d0fee00dc049884d1096482c8e98961097e1af4142830f1d091fde6fe8e711db63ac43919294851b007c39784b30dfe0a3213cc85f0e6209e476789af006e3772398c21f044a399476d80351686024c16c884d01fa482c9ff4279843e089413c82d901fa14f4261930f27aa2272261ce531ce200d439893fa84f302947298b431ce1043e26180831c460314003803d04f2043c02c8e4100061bfc6b380310126212c8e9907100f239d498793771de5130e0418e23018a001c01e8279021e01640108e4100061bfc042843d08661cbc5aa807f00f64f6c19d816913f6024c42687fb0986356c6aa8d4f173a3582261c43908660f5c11084c31ce237c46c684a90a8a02dc4d98b4d28922db2261c8b9098637f43fb8d828ff7001c00f80211c821fec4cd48b99d6236543fbc54514cd130e219843907c60ee45ce83d71b3215145b6427980b200847738b5500fe01ec5e8410f8a7a001c00f8021007a388c0418e4100061bfc042843d086609e4087872f16aa01ec19d816916be29ac146c75d0f421fdc374410f800e016401e80c5021d09e6932853d000e016401e80c500061424087cd67006209e2062c003018a00c4019810f13f64cbc6a8410f818a00d470b8e410106031401b821f044a0c0c4c880fc818b018404180031c82087c112828d021e031428985651a2e055407e813105b20c0c049884b24ce35645a18d9926663b6a062c0c5021f0a3426b8e231c82000c37f86610eba1de43bd853d0aca15ac16c830301d6130c3bf886b1172051473c88f3021d22e60308b43117121ae1128221067201e4097485f828a2512261c061216e39640a284c290bb0084950428d800e135c0018e4102560314720800309ae001c0958061007a024c42591d31c46020c289828d10ba0184049884b24ce0a746ac884d2462135c1538c3b0f221ffc689485d89ae34ec5359464851b018401e80931096474c00380791c8a4c3c70e412b803e008437f843d08661d7439586e90fee1e84095858b05191fde3308433219104ae335866102561e82390ce41043e089407b80f50a7a0b641818e550dfa149625f91ff24c104ae09585988a27146c7914341900a0c0c15f42918a7a23fa041c0831c4503c6188829281070044003804f009a01440178003010603c414883410a260a9c29280610e421fdc0fc885d012a1fac42592671ab1217676d8d9902724f623fbc011000e01340178de1127231aa390cec11b2a1c84a1b47eb839607e497f88948a4b3b2c6e88e5b1b3a3ad437e813928d5144e7208003010603c414883410022001c027804d0cd619842cb842b08720894110856502aa14943ff85bf025e20141d5863f05164f3471443418022001c02892cc852339041a0800281e30a440418011000e390400180f10022001c0288e711cea13bc0178e8502261c84a1b8d8c868300440788006852309fc148800285271ca49cd42918022001c0278085037508a608985a0830b061427784f91dcd061676584f31d9d044e21e8433067a001c112822127420554097408380060214041827f011103c637f875d0ef203c43bd40838006004421e84331c3a061470e808300060044003804f009a03040898e4084331bf4a3541cb8dfa4f02089c72f0022) (q (ReplayFast.packedGroup 6 0x10f416a4b999776071c5cc4dc39fe247ac0f54dc1977e34246698dad038241626dcc37b0f6520f641e8b5c9b6b2efc6328d0919a636b40e0846b140236c60ff887511d936b666983e9177d36a658f8b230dd1196e1bd87c30cb53696247812d243d36861bc802c9b3b1f1c40343bf864a0efc12145378d1e08fa29ac40b19610b5e29a853705ad36668d98d9904790b568f882d5088530fe1a6834f187d31d62368c749b33013407c4d95847a46cc02692c2879352bc1e442c384da0b0a6c8d2511f76436c09b8fea98eb11ac63a4d8d82823eea6c5c109048d360e0e382429b031a3411f4d7d888647c416986e894d312d45344d79a392125a6bac05109a935ce356881c9adf01bc3924d6b898a15ba6b3c34f18c920963588491104935960d5823e8f3b1e743744a7d8d1a29f269dc7711a7535863f280869abf1a741234d5b8b6249026acc5b1273d355608481bd04852d2e2318b4a9aa3071c6a7c69d0489352e13a82c89a8f1a0c8c547b78f6e23da6a1c7df0fce1ba269dc0cd05e534de47188aa9a67118c8d94d2f816234ae13682c89a531a9c2ce41c980d20722692c47920fd348e026945e9a2f00fca1f428d89e20a325cec05f1739344e38e86128c931924a8449678076259a687c4f12811328e38d93d6992713dc7304c7389da4e5262bc05f2529037e00980de939314cc4e4498d89062632574c69523d1132657484c8989f1bbc76b42938df60a4a623c34d1df52d860308b609877122ca77480188a6200237ac0330de9308e23194a697a71144a484009806200225e8c46129492e4601f94409703017ca0a4b7d80764ed25bdc05126252de6032932c96eb07d498e4a8188aa2a0251ec6a1147924de22c89368fc31ab43f048ff8d0e23fa5b6c04327f52d96036946496bf01fc7894b5d8082308a5abc07128dd2d5622b94cc96a31194a3e4b4b8d1a523248bc055122d2cfe03f941c966b120c9dc4aeb88be08ea4fdc6af13f5106e385841a85131c341444ae989662d5255ac52320352ace04092fa9513015c95541d78906075a540c6812a4929fe340938d2a4929f68d9823d01720672535c67b031611641164a6785164b6252bc6a30916208251ec5330b661672500c449069e125a4fec67d23151fde34087f693f71234096825093934fbc2b849b781ce53aa4d9c0e926790756244837703aa0fd43f283da935f1184a614839907209120a6c2471ef60532007c0b70072003a4d0c69d037e09124cdc12302cd26468e388e5110e23241f4834d23e6125a4c6c3690945260635789658246472a4afc48728e9251635884911041250e0ea848907ad24ee21b842704da0c1a49cc461291e529249bc683045d1f863cd87e1103923fe29985b30ae923e63f1881c91e701e4960477f8efe167245cc0550bd252d2435c68f0479217e3ca86e88ff7116411747f7819608ba3bfd2c700f6165a398c7e1267d1cb66408cdb069a2dfa392c49127d51c86210846b0cce125a335c46b06920b3424b84230ccf0ec4192441b809e0c0c13e43cb8a6619b42ae859c87930f2c20d83c88cb3017c89e45c9a41648c4899428980aa0a22292d3e30d4e145c381926f20361a2c2e4859e8a27010c37e84c089931c0c28493db0102134c97c84c38d1614cc962434180e205d410281ea861f355c0998d86836b01fc9b481b485270e5c13542918e124bba146c06d2811083e37992e683870aac1d341b58c2e083a0c2d399050906062d8877e82570ee414341138abe1de2087c07703dd03c60378d0e818b1bf4021812a8007000c087822900ea145462384e7018a18bc05940c5821e000c03a8515096608a45aa8225044600b40e180071c8249240898c4709ce185c9d2843908660f840628ca3030219ac33081510b3a38f40c380eb0ef103161148741010638bc71c8221015a13dc51e8ab513be06f46f54083a29202ca001c0031a3e03c40628e410452020c0da80072492388c1498291000e390433586610b3204941468184852708843358661044a1664687812e85232ba477384ed1d9d06d66398083845203140418e41087a10cc45b8113036a001c039806f06760a4c1488e22852701bc6c3429180e617b470e8317013a2d7a078c0831c790316041866b0cc213a408785210a4e08a40628e9f1dd60a440788e7d0b3219ac3308d0f10d6165a078c291044a088403693d11b4a343c078812e852301cc0378e7d27a23692114c011008a001a062c229018a0a42146c21f044a0a32062c09f018a001a148ce41043e089462b828d860603d2114cc5709d219ac33080c5051a49d40c2c21f044a03dc29e80f505b219ac11186610cb2199c1108293005a08a4378829127ce42dc38d93d71296271c0c292c7114654fc2cb42298cd619841108ecb1cb21c6c3798745138e252c11488a3258e39c419c85968527088412d9071258e0c4418786f305223b2c1498e70861f19ac33086590cce4f9c729829380da0a4a148c0430a490a3672a8e9300861c8213cc06d130103163358661018904ae6118397262903160a8859881071d54001842b086610e4041829d0ffe0aa415383a51a52351c6918d2b093e0e4c24a8c9e8107390437f86610866020c3ae872b16ae04ac0c387ff000e0c0c3fc88050ef2492441082bf0aca03ac3d080b324be0c440f88279018a38d40368e1c84f3) (ReplayFast.packedGroup 6 0x3b3c22c91e310fa22a463280c9059a0bb23b6cc8d08b600bc76d82cd019211540948ecf0436351c43b887d11520bb41308cd3074a11cc6fe453780a24b7a017cbff005e04a409882510a6e0db46468ecf21aa1db47f58c6501923eec96f804d008a40747b281f9177d1db60808109262e30d229bc02f0ec909460db8ce8820f150c5b641058906472a017ce5f005e088422d8483101247c407f894516461ccc3d487951be100be5ff85371cbe120c6468edb01921154166821b02523b3c22d87b5070a1a0c6a38bbf10ee21f443d87c9115e22a449182f305da2c8458e8d0d1a0a3a4c3b6826108f6544c46b8d0906de0e8c017832510c209fc042808d058a1d54679402f8d560404083810504a2078c9278cd3005e0dd4935826a9cbf116c72a8ed71919396e35791d88d2711e48e388af048e0cac3498e5a8a6f116c74b8c8d1dae121476d8c35191a3b5c23c8109059a04a47678edf06ee30ec7718537111222cc72f827f06493b8e6a38877238e357c6844edf82523b3c5ff845708f204241668d4710ee0efc6694edb8252319276bc1291da7319461b8c3517fe351c43b91c7108e3432767c34b18c93b2e6ee82ec8ccf221444488371166199a61bc47908f630da762c473043621fa760c2170c5e07ba75cc6b113613ad62e188398d3a20e2758d47b04053a9e33e8ea69d5b10c412e865b10bd3aa633e844b1d4f062c1164e9f8316544a74dc019005606ba74bc48309413a4e5ff818b1a093a3622c87f69cfb39f4443412982521f746744db988b2478a3eec4072931173e2e787dd0f8636e2744c3bb21853a163e981c11ebd3a062768f9a9cfb186c1004d6f80e235ba73ccff100ee472a73ac461034e03b411b4e71a1863fac19190e09cd71a9c2cb4e69886e0c12733c04501653996009812e90e71e144394861926e21840a3485f8d5a1f8442f882283f711640fd91e29cc7231443b4def8d5e3fc46f791ca9cc301e403e8fe09cbf0ddc3f283d89cb71e144114e598eaa0b1272bc07103d50f2613f83c89cab12142504e5384f624e2438c92110e1391603991288253124c0944e3d8fca251271cc1bd078d38d60dc8ff09acb1a346b24e2f8d3e486a6e0c68f273d04a620587652a2206dc230826d02521ab43f08dc110422074217879517a222f43e18da89b831f8c6e041298d6212444a28ff123961f8c0948e2f03d525ee358849112f538be1bc81750745388e1bc83a49c3b1ac407f89451fe2472c3c287cd037204048ee4e0f915222226d2cda517fd106620c84969c131a9c55948178f9a1e1440b4def839a36c26e3c7c704ea0ea26d2c44b19a633f4235938d0fed362e22587f6836f10340db454d8b4e12ec2a641b7836e07b43b24bd984be36825e5c653297526be3cf8da4836f06dc3b248eb901a0b4c22148bd88c209ec3e383a4877f08748e388af077e235a423c69f1b15204e0e993ae836f544409881b706da26442268c75117a32346698c3518ca0ecc10e82cd11d6204c0d08847110a22c46ac87e31bdd211e23188a7106e34ec1b7884719f923ae226887710ca46dc45788e70cd522f609881b706da124435880ff128a196c47587331b8e09d43a982c0902731946a38bfe836f54440db453797962f620dbc8bd036e0ece61a810919190dee0798536836f1ab4098838510260ecc3f089af03420dec3ca81b70a7220743ba87e30b7e46bca82859c935f22f461a8cd3191a1f843568c75132211345ff89af0f0a1e541bd817f23c621dc43291c7115e239c121832d0772125a1bdc46111560dec6d449af9046207421787e3135e35640bf888510ca478a45ec0ff0f361e542488461044220248f888bd032e069483c8b231b6122f6455865b1b510dee1bd88bc9c0b12440809078915709ec3e383a8908f0e8c347826129da08fa422c8451111052e0a58847115538060e694aa9b6304a496e4bfb9b62125a5e5cbcb1abe2fea6fec36f11ad37d623c82469be31f1c3744def88e60424121832507860ee48b14d5f821211e46af4de58192351c6f0d5031bbb22a443e4dd9a2be203c8b04dd58d1a26c26e6c6b123b136d60cd81a7005936c68e482429ad71a2c6b54bbb8bb63f3a29ac1c720b10f36236846f18190ece5dd8535196234341d983cc9b0707ac7f8497b92f601e483c4d59991a30d46698d090212360a4c8c34d19190f369258c7501fe11346468c3519a60d3410e81091ab21f343f18d090d3a071c12389911112221c8e3888b177e22cc46488e50e420f3413f8755016219ac162826d18c9356692580ff186a20743498247238e239424b86411b590ece6868cb10a6a2eec1d948eba8ba25ec03e82508ea31a3c6ac4541818224da1d9c3b30ea21f1c6ce87e30fca19042a0836d1ace36d46d6817f22c20ea4407870b22bd150613d83a902fe31d42268bbf191a34246698dad03820d346d88496876711342a08dcd1ace1e146328c35191a08742378109059a0cac45888b511661e543cd8837111623ac6d482431402196c1d9848b19a515063aa8dcd0a82201c3f187e50c8237061d68dc08a8337343e487b50c5a19042268bbf1a1230d468281bf043a11bc34e82450cf6170c44288651242261446e8a6b0bba20445ff8541237633f26e6c491128a196c6e64dd184da0ea26e6c7331b8f1e546d44bbb83da343216ac4370852)))) (q (q (ReplayFast.packedGroup 6 0x3fc10f880922be110c05e82f7046e0d0c88440a7892237bc13789450fb6105435891d901fe4c5ca2e84911bde217c053876ca36f3eec7b281331fd546be011801d025d217642e8027025d458620a82c70c82029c92f4ee39dc60db28afc17907054546a8884a68f5f102413980a7057d0e0e3d78382a2931d4c0538277058945061b88eff88ea3bfa61bc4510cfa520a210c68f033e30da201c6af1c690e2620194e48463086c210838904610dee232837aa27b120c8a1484788f6211a899c45d292544a61b88d588733111c1cc4c3781de08e2253c4a7186d43865328e66a1930c4c1e250b98e7249b2859c18d2a25401e44388c91c714016166844f106d3ffe22f90069c730dc41f38e389e5f149c9ae481188a62042533c40114cd3c4e1f383988027004c01181b2986f07ec7898c3719d134368fa875d1e5d30de2089499186a07ec22f8ed3191a30dc63282cd08ae00bc658821d1a1a211c442883706e2524c6694f1399d23bce22f84831bfb104425049919bfa31921c5ccd307ca32c20fdc1fb03da4012165c3e51af107ee5ff8ef3200a0b2c0fd8ffe859700bc65882cb200a0e2c358842510423fc40dc87cd088a38f467489911e253c7e1068ff09e2731d46698f0787ca3c1a6d2c58b262d0b2e5ff802f196240147ff82cb03f732341a688092a2207ea165cfff200a00bc1658cb1191a38f41a68da485973bcc64690051ffe42cc017834d18ea112c66990b911ca239c45788c510ca3c0c1658d049ab311446ac4ef79ebe3c7a6accef71e050f36012801f025d07ee1e6845919a630d46d2837107ca07ec7858497177e34144728415238e38a42618d5885971a2c23986b10922088440480ff128a1e143e688ef03721c94080832b0596110c789859ea1730f9424b50b39c7a401283fc45d256d41e61f383c6871740141c5907588ba0d94804506f81820c1280ec47306e221fa0fdc3e508de1a0c2288189037a2f4c0fd887710ca471c47382430272125a785c4511e0647f4785437f86fe0f622fac6530be91ece28880b28ba7174c3d9501b804603da802cd0d10523ffe1c592bb19d13f563b387b51021369666983e51b493d7e4c88ce89def063c77b4f2f8d9a1e824c7c4ab131d3c7e20a90d49e37063c7d74ee381fe0cd498b4ed38902533a702c47f2991338639786e8981b3814195438987220e2485982ec8843113c210498f80da4f145b2481788fa1a7c1af848105160fe4606888b131e127c213842907b2205c19e438b87162ffa644c755058d30361fc835f08fa1a7c1288245020206e478d895e871731941c58c0d0926351c43288e7186a3bcc2378a011e3e54443b24c0d871633847698ce903da12146a38877238e0d0c6698ee3191235446064ed39da633a46468f2386be4ae2670d51119c13c6e21b8a669dc73b8c61a4ce187163b4c6468ce9083b0fe420e4129825221ea65dc3e707d632ea1c5c38b17fe33847794f138b9a172c1c14ce19e263c6c6708f1f99a60f946744ce199a631941b884591a8e21ec43288bf11ce3c2c78f863919c13c7e2358a009e3700bc23387651e2f088440484910d624c5c07f83431fe239e40f58179088602f619b80bc9e2738f43b24ec587f21292210c87710fa235c45484208717104420e838b17fd1086210838705d90e2e7628c651a8e21f445480c91c7a115c208848302623bcc646834b059a0bb4686847b1e260e2c1c386af23963ef480f804d25bd3b16632802f1962093c6698bff06e23b146464f1388ae086c43f8d46883b0d7c252432d8f824a42194c32d083a0ca2787c7670ae53c1e78388ee9e17063ca7c4f07aa46125a781c4510cfa063c11643ad875a351a6a8c4751aa13bfe0e3869d078e52bc1224ec5859a115c7628d469df712041ad849e9def47f41cc4ef3805e32c23e2c7c50dd13bbe99a8a809dd704ec7b24ee789c61cfa76fc18b1e793b6e22482ee8387070c1d5479d8f2e1e7276bc44905e516863af85a09d8300440d74e93874e014c1d24a658036004407c4879804e006407a45358d3e11f4122425188fa2992017c02f049e00bc1288d610eca0944017835f23810eb643c8a0084a3102c6698e9304a23b040178c3519d236b40439507075a14d468442519d260942767c1e920b13b063b28e93805e116ca7a4dfd8ee233f261fc0c1187d359e3da949698a3359c6744c2f838206f46174c3f82fe08fa3b1c70b0ef507860f081df005900be205802e817b02f43b141b7910e04a630d81fe805f04a40178c3f18a237f40db813106da43543568dad1cbf122ca6d4e5587461c3c1d34dfd805e33a266ac48907b131ee03f81ea98a300bc3b24c3f987e314463d402f805e118c72a802f08c63a5c61a8dfd025200bc2318c65191a128474b8c3708fe335408482cd069608740f8813108ae334c0de86671fda416403b92c7244208da6fec4a5177e04c4094802f08c63a5c0d0924d227e53aca79842f074609cc15680f90036008c7604df19116108a6aac457106d0bc6066877105e1308e611842f29e533564238d5519a937967bd814691c7238c2a74c51869a0d2c6284ddd81f63f1a430cddd05e500be0178bfe8edb1d4c162402f8eda32340988493025230fc017836d21c63b6c4078de48edb1db467447a980ee07923b6cc8d08b600bc094876d06ee0e941d3826102fe) (ReplayFast.packedGroup 6 0x6da0c8c533247101060fa81730082064293fc43908660f5a045cb790116216444e5263a4c6023a1a8c06d06324c3c93f8350a4f301bc059527580624de2936c035012549ae02e8094925f24bc30452698e524a728bfd0b722fe49761cb903aa4b312447f85253a4a62dfc2d28b82a4a716ac2d48ceca4a32edc5cf80d117293b0600e8ec0a497116c88484a0a483481c35a52338d1208fa7afcdb9266a0912700cbd3266a2682611c48f103d166e7af859a880b101461140df843e037a4c6c45f1d2d06660cc8e00852700fc14948b588ba26322e9c4512a410e061c085d2887b10f4001876708560c2a335c8b50cd522660368898a453010ca0346bf80ee1afa910c7172759487e3a793c690df01b44374a7f88aa29fa904c07f29e131be23b8c6e98f311d423e8c789ca71c0472951ff8c2e45828fec47108da11ac63c51f3884a0f6a619c6410c5e139a1bcc19706f11a5e34b86990d2a30ca8f1c5ef074d470623789a0a36f01f496a4df5821237d28d7c65f0cd216728b0c07f09cd457e00d801101e93eb639e86e89dc746dc7718f37027e3eb27f9d41b05893d7e69484e69aeb15ac6ba4dd99bb23d7c79b81451fe525ce4b98742a2a31b342735109885e10941d24fc38a923f0a867c177035d35962318d64a18702341004db59b6a46ca804c06118e50de62e88378a00f1e2c26688330e1a0ea27ffc7010e0a0e927fac1a7099d371e38184d2834f118c0d38051046d36366e38d8c97b3118c5ec83a7074a09646da4f658d1e15ba78bc259271d2f0e12c8f16934b032c5e1499f9eca26941a4899e9ecb0d3c1a68a5881cb0394016495b8daa256a1bcc37926a52f563668bd49ebf376409c813d1ed93cd6356882509224da47f84d7d88c235f278bc25b057d3bde85882eb21dd35d63848d749dd710bc21283aa9dc704e409a8f349d132dc400341379fda43ac09b8fbc9ccb39947448fc302663db2744c13702763cd273ac1a9048939967f98fad02823cda6eccfeb1dd6436a5e3c0cd01922f1a601c06902552d1e5a38c029b8f371c7e1813f1ed9371e0a181451e69363686d8d8d1ec9368627386d90ba9302e231821f23e236842214c0586360c5c8674c03980a302c1a58b488a7f09b429f486b81d221aa5a3cb4718060d345a24b4786920d3c5a34dad89ce165a65dc72325d51c4e4198712993b1a5430047c59e064cd46a8431d88f2087418e47c18f821f12628c53301d616d49214c2f891226025ccc123262d2596212882091d70fec252485d837e06dc4d0426f84de3ffa1e2c4110789129e357848312c90f1625384a4863b471c46288d704860c741e247f38516532a253c36b088b029c5c441fb8dfe1c1c40340a7814e0d1c0fd84a703da11147af47eb88be53223b6c475200d0ece01b87ea85ef0f3442e86e882f301bc73280b2814f129c0f680a6821f01f491140a782f2029c1d98feb094e029c0bc81fb088a0ecc087915119a60bdc356881d28ba43947448ef685ef04c48728feb0d5a1ea440e905728ba0f0c861410f814e129c0bc83b302621f943f18cd305ee10547f590d511e6043c86183b920ad0bde0f482f720ad111622f900882f3129c0f6817887172a2413e870b0add05e63f984a7088a029c356876d103a20842348179082a00bc8a88cd319d230d41c5844d21ea125c7f688e528ba471c86283c304851fce05383b287a70f4c221410fa35e043a3b6c4a70fc645440538cd31a121db40e38c348edb11148a88cd30f9a00bc6d64179888a454405384a70fe605e414f82ab05720adc098836d005e0b646698bbf07661db447585950f522e640de8c349733414c8308f4f20d2415482e87190de6023496748eb9ffa3fa47f38ff51e6e1c9c01a86f3011a4bb23b6c7e322bd05e60538179026200bc3b68cd321ea0ecc7f6945d0f5243141e190588f5346bc3d447f3894e35cc0bcc0a7005e129c3e687e302f111160fd84a7066f117c2428dfc85ef30bc5cc4179977e32c46698c351a120dc41f38efe814f129c24886b11fe24c5c0fd82f71ffe03fc4a2821f1012029c7af8c510f2e0cdc23291bb23e2110c1e981791cea24ec6d886d30ef10be62058dc6814f129c40481fb0d6203fc17b8b23262e32eca2e84911fe2087c17c80a729d6118c3d780b923e2204a053c2f9082a07ec17b84a719761ac407f8b23262e51742488ff1128a087c09883d3014e11948b087530fe647d4222838b094e07ec4a287db05ee3ffc591849115b2217a222c2f71bb1029e98b849101fe20248f88443014e02f217cc4a709220d0c40481fb0d6203fc17b8fff16464c5c65d945d1fe239e44a2821f03d600a40bc8175088a11944758443046e1cc417c87530582102c64e4445997607ec17b8fff094e3c5c231844509221ac47f881b9128a1f348e04cbb9c7a129a64ec1b90f9a44223b6cc9d177d0bde3b684a709221ac40fd821f101204c465d8ee3262e3fc423282f723e22c8c6d891dd81da067c11b4cbb894e124435881fb101232ec73c8ff105ee47262488e3d068607aa17bc465043e05e40ba82f7046d457e3e68bbf19a634240e0910999a636b6674844d221132ee3b684a702623b8a1e9c3d322bd327665d8dad19394706669910999d232c4783c46b1e0d1db625381fb08be3a5c203826f928a117c74b84910d623fc41e88e79262e)) (q (ReplayFast.packedGroup 6 0xabc19d87331e42353470a8efd09ea1d2c0fb88a123a6214c4a58621801202547f18d7f00663ccc17d8a5b1bd10cee0be8f5101a60abc21d843507ae0cec1dc8d1d1c16380c27a89470c412ae6274817d1a7a347427692eb1a6234644abc5f128351f9e4078ef88c4334747058e1109ea491219dc80919ae10b421a8829094232f2069c17d058e1d3c12c843b086a0f5c0be82c70e0a1fe4406880b085a197c33292f30dd212cc31087ff0eaa127c19d85f30f721f9c75b80d31d311f9e3f384ef1bfe3acc77085ff12ad1f9e6968d1d077617fc56047b99a9a3bf42778ee48be7349c73b84ef1ce50cee32f86650966188421d843507ae202455c8af115f21f4c7648e8f077238520bec29b055a0ac419d8d850fce05f427493a50be64bcca0d93090be22d6c75b8e770f72380a5add3a50be617c498484f11b2610b421d83a70e664b5c21a8639093e1d0c4a591d316b63a447378ec31b564c3a5adcb5b1cda37cc6e28e8b03ea0e5424a8ba496b701b44938df7261e38422f9d2d70be613b46ff8e731d661d2c8e9894b0fea21be95987428be74b5c5ad417d8fce361419d84e905620a6c0be92d70be621bc5adceb71cee380c7668b5b0e9521be2768e308be7197c3328621009210b421d87112836134498485d70be20e9c13e837b0be63b247478e150fb337a45ba8f328be710b421d83a725ae10d41eb85f31cde37ec75b8dcb1d8e0f0c2ff817310de32540c48be68be74b5c2f98df31cee371474583bd0bfe0e5464a45f3877617cc7098dbb1c061bbc1ca87a526ce4b8a2f9c74b113e24d42f985ff0f733be45ba8dd28be70eec9758c950fb21ee46f3417d8fce361419d82b1053605f42f94c698e22245a2f9ce3b1c5639446f68e1f09ee1c643a58e3123a64c244a593911c9505f603a84b30fce361419d84e9055a0a6c024843f0cd210ec33282590be64d740be802d0b0a02fca278e51258238c438c8b5ba3a61bc49ef45f380ea160c259843b05621f9c19d84e9056a012421f86690cca0964056815902be02fc016817d0be60ac414d82b5101a202c12c8ee70dd21c3c40345f38b72190c2f988068fcf0cec27482b10536012421a843b00e21f9c9b483d9041a185c92f92e927d207a463491ae8fcf0ab414d82b10676361427480490fce36dca0d925f0c3217c45ad4db79c6213b471b47e789d2012421a843b0fce0f641a0820d24be07a45ad8c691b6e13c427b8ecc9b6f3ba42768ed098d3197c21a815923952d6e96b84e9009210fc216843b0e22506c26893090bae0e9c13e80eb06161d9c45b8c6909e23c446c992cf16b639ec6eb8f0d07761e949c4839526cd31a6216843b074e10d41ec8eb71cee3bf46e98ef907760e5464b47e789d2012421f843524be36dc75b8e991cee47ec399833d1dea0c6474c8eb7085a10d421d87f50fce127c77c8341092a374c1d38c68a3f704c49798ecd09ee3ba424a815925ee367a6dbd2d709d2202c40484ed09e236dc97987f11ce60ebc3fa92e31b2625526dbc7e70e661b34024925f026210fc216843b06821fd41d3827d05b2364c6db8e951d3a22dc4b6830a9b6f4b5c3a1894f11760d5c24a8e6f1d8636ac0524d938dda1bbc9598f0d116e3ca2634c39518d1361615a8e3e86770ac4156829b056a10d421d92fb23a60cec75e8e7f1d4236147058d931dda4e9428a8f2107b24bb48ff4d9386760ad497d829b114639fa6c2c069124e0ee49878eed05024bbc78c433ba5f6499c8e982b1055a0a6c6c9833b25fe49f438e8db71bf636148fd8e1507764b8c1418e030632165470851fba74a4a7c7014db78e3a4e8c9838ec9274a4a7c75b433b85361d244a6920b06761c5438e91fb25ad0cee14d82ad05624bec6c991d31016202419d92ff24fa4e241d78db726264c5639c861f0fe14c4e93391d3261e4e241d7880b10124c4c3f88733253e3bd2989c5fd09ba38da6dbd2fb23a64c3c1588db71b2e3b0c2ca88a31d6d36de97d91d3261e499c9528db71e62165494f8efca5ff0a6c70f51fb887610d414d82b1274a0f64259880d1016096497986e91ce61c3c7458b5d1b8a185c1a0433b86764e9414d91fa86770a6c19d91fb9c6e01b470f4dab9d6e01b47374b5b9cf601b4774433b85360ac419d8e1f1c560eec728433b896610ec21a829b05620f6415692fb1b26474c406843f1016096497f833b16b64c4c93e83191b5e1cd497986e91b361c2c2c191fb1b56150c6d153138966203440582591b1e0c6c743873525e61ba4739870b0b0647ec74185431cf52d6e1418c711b1e14440578e7b027a2d6a97fc29b056210ec21a83d925d1364e8e98435087639b4748874b1bee4bfc1ec8eaf07764a9497180651d32364c974c5150c2e083497452ffa4ce4e9494f8e98a5f7252c15a87491c7d4bce406880b04b212c438886e8a5df0c5c2ca8da6a5db39fc1dd843f086a1cd419e8f190632145463852dd8c263f8c79452d78e361c7473b52cf9d7e22dc75d52c19c3e389493e8d88a56f3bb476a84ef1a794ace37886ef1dc14aae3948b7923aa0222951c2e524c14a86032831703094a7635c8610a5371dc45c1529788be08da41ec3951079198e34586630bf5061638e8184a52b11bc2238371092e0c744725291831604a4753528b892253ca943c48510414a0e35284831fe148e60de921b07ce) (q (ReplayFast.packedGroup 6 0x9f42c28d3884fb05f462d925b1a2214f4027c04f05f609e60a992c284e705f49b88d350e3a202c40482731296474c95293891a9a0ebc98a42738de21c743a1412b8256070e27a874909ea01844a3412b812205f43a082c71c56001412c82731ce6017c38e81c32676474c4a5935f02563b620e1cecd1016202477281c30c3e1ce49b486eb0fe213a41d7828684e713ec7e880051c5609cc13e84fb0de24ce42eb827910a6254c3a3944b0d8a3a2c17e883d1b8909e60028e2b04e609f427d84dd04f217cc7458b5d1b8917ce27d86f11016202402f828706760ebc0fc93151ba5137637884fb2672175c0028e2b04e609f40ba82fd00be0a1c19d83af03e238dc30b8c7a85fb05d4029880d0cd2110432f865704b239dc74784b326d242e43208275036509f627d86f1086a10ec3e6871907b21d1c4a6894b2416474c99d8e771d1601fc5ae8dc50c2e05d410481ea84e713ec3788037101a202c38782fd0e321d1c4a6894b12a6482c8e98853267212fc99d85d70a7a1f2c139826d07421e046e28e8303f209f404a80971aba016c09892c31b1d0bf638784fb0de22034334880b0882197c32b825905fa12cc37490b90e2a1d1c4a689532416214c99c82790bae0e843e542fd8fea3bf213cce8f1bd2017c0fc833a8387203433484410cbe195c7728ecd096642e2069d39d06d9024606982fd09ea01843888e2b101602440e18e8b0bde1f2c1d085f31b89070e979871525963f8a048c2fd01a64bcc0be8741058e38ac00284dd0e661fd49798715085a10ec13c81c315120bec2fc86210ec607c40fc80910156354a3b1c4f52651188601880331aa517e679694351bc5024627a80911e1a379c28c81f9176909e627a92f30e2a1c4402b8175041217c426a941b0a3217e47848f0d04f21bbc6d18077113117e627a88a312963f8c79680ab1a2635ec2b58f2889bb034c17e84f500c24bcc38a8e2b09ba17e40488f328bf31c4440585ef0f960e846f485f3806607e4980874889bb13d49ab42fd81a605f43a082c71c56349c03682fd0bde506c27487f5250a353217ed2f302fa10b421d8d490dde1374a0d85f103862a2417e880f1a81137603684e90a32260c69c8d4d051a1ccc6a243ef80ae17e2069d2f30e2a1c44258817d0e820b1c715880d0cd2110432f84350cae202421d825901a6349c69a825721721cd41ec8d4d1a8a0eec0958cd7158e3504376875926be253447b87cf09c63342069c17d0e820b1c1f780d302563bc2069c3ef1c5605f43a082c70cbe1c4412c84b10cae20343348441217210b421d8c690a0e506c2f781c315120bf474180d322450fbe3a087110962203433484410cbe195c12c83ef2172141ca0d85ef100d0fbe3768e2b25e61c5473b83ef1dfa1fd43f343ef92aa4cea069cddf12923ca2004c0310282024a002c17d101610d4404843b07ae034c15780051a5a39bc75e8dfb0e3a0fbc76485f30c423acc81784dd00123ada26ec71d00be252c4a991d324ce214c97184dd03820cea310c17d1a5a0abc75e85f300be203433484410cbe195c12c84b10e2242e475b894702fa34b41578ebd0be618543fa8ec68c2b1c747f145f389f613d47598eb70e724bca1f7c17d000a34b4737805f1bf6034c1578ebd085a10ec98388a123a6214c4a583ef0be613a427d84f51d663adc6348a8923c6506a2f9cc4f1d8e296c6e5803328210fbe06982af000a3af47378dfb260e474c4a5871d05fa4d7c75f427d80621bb41f7400581a60abc0be880d1016096400287cd0be6185473f8e0b00be4cec0fb889b1142214c3b18ed5095200dc04a808f256e13e42598f0111a20e143dc827d04e21884374427d8e4e095ca85827d1e3a1bac38587a51e2a23dc3ac85831e311ee60278d71026616146d34763855e39fc99d88a110a607dc3e692f30c422a241c288d08c430abc73f805f05f635c4018808f026605046d38f010b0a162c39f461581a600142f9843b086a0f5c09586211be63a0c1de81f70dda18545d584e909f639cc31c941a8c431c642f9933b23a6252c9af812b1c85185630a805f130518566f983bd03ee330c3208baa8257203409545f3855e05f469e8d271a3a4c1c8e9894b00d21c740be92850e8613a437886ef1a6235241efc5ef283504ae17e8762800b034c157843b086a0f5c0be880b1012001409580091a9904ae405880902563a3c004c739001104ae02f812b0e2a1ce47908e150e9607dc45091d310a6252c19d8ee50c4213a4a0d85f10bde1f6219dc4fb284904ae02f84b3101a202c404825925e61ba4375833b07be00240958e1487bf202c40483de8677202c404833b07bf0024790433b9016202427d8ee5001318543f8400581a60abc21d843507ae05f4405880900124bcc00287b90be64adc3f892d70bfa0cec27a84fb1d990cee0be8ab91a6900167a8886d000a34f469383df1a6100164368005067521b640588091c1638547018dff25ae1fc42fe84dd262220c2002c3b903ee0014493874b1dd900164058809113e22844368853000a02542fe80370fe23b9219dce7f1be639dc73981f70de2477a004c17d1ea2034c1578715067639fc6938df31cee3a3c27a87331d0e002442989531fc61fd4745400983ee13d400480951aba00dc01982fb1ce6371452d8e8b0dde343ca278e7a86771c540be8f5101a6) (ReplayFast.packedGroup 6 0xa5c14c811309d2110439e8ab325e604ac0e18d3d09f2049c78041c389d22acc39e843f086a10ec27d84f7024e34e2095c4e915661cf421f8435087634c476a84fd1da2049e44191ff12d1044e2208273038604ac089800505320a5c14e82590e7a1374385827104ee049c1438e3f073e14bc1898eba8a5f1d244a988531bda0f5602e81f706750e7e7488df700ba07dc3a4937506750a1e09886690cae0a1c09f813911aa15bc6b692c31b450a1e46a8e9c824f001439e812b02260a6414b829d024e3a847488e9d11aa0f52093c259000a137413b82710e1e020439e82730256044c14c829d024e0a1c1cf83d5062737ec02e831326fa160c76143d58e92254c42986c71bd90a1e7808ebb1c0e40c4363412791aa3c0478681271bae1d248fb8b5c84fb40c404b42739c62070e0e1800504b20a1a095c1130386001414c8297053a0964095870f09ba3adc7768e99028a09f476682730e9109f612c800502561c3c26e81c304fa3bc414e8eed022620341ea853d0a8a1e041818d6887ab1bc401b8fd1097d09f6002829d03860964095870f09ba168c0be86690cae1d9c13e856f0a563b342a18cec84fb044c002829703860964095870f09ba3a640a2829d1dda0a6475b92f30e2a184c139c95310a61b1c04b8e0303e207e46e985ef241904ae089800505320a5c14e8259025609cc220873d09ba4bcc375827704fa0f543a2894d12a6482c42982fd1d663a546ff81450d8d0f567508ed51c16051401b854300ba1e6213ec4dd0dd6020409383d504fa3af47598ec71776372a13ec52f028a09f42d685d90a86214c98f8ed484fb247448d885512a6025c309827c8a5f3a547578eab0a5e37222ecc5ad012e150c0fc8dce8a5f1e9441e4127896605d4016865f086a185c10492d5024e472a220c1c31c6d0bf601b900084e7070c002825904e60a1e38884dd1c6d09ce220812b0226001414c8297050e1c2c13b82751d7e3b647528f2925ba05144a689532416214c17e8b5d0d8e025c2eb8ddf04e63832143c4410256044c0e18005101a096426e8ef91d9a3f8c01b8c5b129a35a4905925b0a7a0a1c77844dd901a202c2598fac8883070c002829d101a202c12c8eed1e2a12cc39e84dc8257044c0e1800505320a5c14e880d1016096438a92f3025611047768f150966137638586e88883001414e82970532070c089871525e605f412c812b0b46203440587190882051426e870b0dd212cc2958af689bb3afc891874912a6214c36383d51c1911060e18005052e203433484410cbe195c12c8e991d5e3a94259870b217104ae26e8eb31daa3a547668719028a3b943a4895310a61b1c6ff861f0255137635e80370a8612fc47a920b123225343a48ea1098305142d641c382fa070c69043d58c3204aa0e1c1c3073f001414e8e3e862700dc4a689532416214c3f680930a7a04c409f81391ac64b0c6cb412b9016202439d83d50fe1001670f8005022705f469040058256044c00284f500be4c3217ec6f109f64ce2002c11323a6252c450885302561c7400282ab10060c4c3a1805f0dda1bbc17e8eab1df23ca427e92750a0e49246bd4313800a200c08991d3129604ac38e886e850f0c0c3c0411380be04ac00282ab022613f427d84f508160c4c74a82871d390c4e93e930f06260a1c76685831db90a1e1438a8886273c2477485951b450a1e02b843f085a0a1a17ec6ed0dde3ca47868a831df1044e095800502260bf4260898685fb00dc17e41138256044c1cf84c10626392a260c05f000a0aac09581131c4a252c987927d1dba366c2ca88a31d990c4e0958113073e253490592b30e3a095c25493390f6e0014155812b022638941cf895310a600dc25e8145129a482c02f92b3267217643f692750cb20c4c98787690a5e238c3ad439fa566512a17ec6f110160e7c38787cb0bae13048fb944a822700141558e2500be04ac38e800505664c3c08982fd1e12051426e839f073a3cb46f186ef006617ce3a293750979137602f930f24fa36bc38884b10e3a4e2440686690882197c32b82590be63cc485c8ef5206249d404b8d7708363c94689894b24ce49a40e08e1100ee13722f9c05f261e49f46d792f30f9a4c1c39f8e1100f613746bb903124e9137602f841b01723c9491f8d1302ea254c6f188530066024a17ec12b0e9204ac02f8113128e4bcc399873524fa367c77e8ee9260e0514701903100ee017c93a80931ad200cc05c94671ba5044e02f930f025649f497981131296254c429927505fa1cd426e858b1b3d1376095805f128e044a17ec7111aee504c4518ef48227017c98792f300ae04ac00282b31a26044c3998ea31e49044e689805f261e49f49798711101a137439a82fd0226448a26ed2f30e7e2a0c79242fd989e4bcc02b873f2476162c2f78db2850f513c751830a825700141598e3e800b04ac0028e3e84fb07e46ed427383e24b22095c74f04b21c1404882731c562034405843508764bcc374812b1cee1fe41ec8efd07762b22095c12b09de1d5457b412b82561fe4772412b825639ca139c0051c5605f412c8d3d0e0a1d3c406880b0dd209cc3fc8d4c84e7349c095c43508761f341dd83d915910246406880b09663382002ce2b000a05f43a082c7012204ac6938d310e3a1bc49b88d3504e600040328d150e861c744a6920b02fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a24004483d80be49b23f3c0b3008e08fa1c6c38d0e1f4014473452f89e614ba382c15f1ccd1b1609a80e48c33011c03882050165155e0bb91eb084a46ca115c18b045512ce2ba88b924ad12c621b842907450396171899481b7001c06d80e4824f001c07093ba810f41647b381f3203d00ae00a92f0804343f42ed9120800f001c04340199246243a003c63f0962001c4c18b22800f1c140108019000e202432b865f0c7602cc09384b115f220a45664007800e12cc350870f0e0a26c435d821f0c3218cc093863b00562bbc362855713c51d6e3f48a188e0b1c14043473f810a0b22382d49d000e1ae438247198d462072387c6b925791b9632b865f0d751b6e08086da896312c4043c08716451b4e23f86d287e70fcc91e46e1a1a644941918ffc8db7301473846d387e6234a324c35f14f1021e043875a8c7b11f44d04631811a053a30cc0210032149c05946139f8242d41759106896b0d7ca4f44b1800e12cc25a84b10d7244b22c3c4f109fa3e3a258c5870d6e18fc31d87e715ee049e25984b1024e29d44d84587800e1c12015c02b003218fc31981ae8adf12247f845418b86062c32488de866b35e48e0402782421c62003c007004e29a2092c5450a863f1a013c0270b46001c4378125066a288a092c1250e1d0cd60038335160e150457b86330c7e27c443784b116223a6c0c589488a832944437802b004218f431886271d3627c458881e71636062c39f4335800e1a8c0158021092215047f841258dc21b4c3b387790d0e220c0018612804f161c0928007003212d42588027066a21bc2b780f501fa16f47e94587824a1b84369877a8adf1b84369877b10121a8c2b786870d7220f4888456f8dc21b4c3bd84b5096226c42bb883d1c81150631f91c8824b001c092886f14d1049609283359646021c0034125800e1e7c092858b0d7216e4440861310da361a092c6a30dc21b4c2598019096a12c42cc81250c32220434392af0a822c1a092c6a3096a12cc2cc84b1146e049419a8b070dc21b4c25885418ef20ce687c8fc322210cd60a88af1157d0496075922a800f1b842c380070da612cc25a84b1066a049490c877b0add049600385870db61b843d086d3096a12c40928a9110f10cd636d86e10f42161c5508a51165a001c2588aa914460cd408082510dca221491588650a810cd625984b50b321a8437240078db61b843d08587096612d437286a10b320ce419a8125000e008400c863f0c7602cc4e38af71572169c5834007800e008400c8abf09d218fc40280b3057e00144d88689255e36344e34abf8c762bda2f6d44b25020a0a2c3c587157e1b942db85b30d7212cc2588af70bda26c40938021003218fc05945ed896612c400385ed057629d625984b114e92afe2dc86e4955312d4258868f01e615c2550c4b3096a1abc0968598848f21141234a918ef63d9243cc6e10da612c443c877b0ae529e622f849c94d3021c591486d90da271a4d5c121262d021e4d58491068626ac71e89ab09221ac4043802b0042360a4c3c677130d286620095009413112c94849ab930629440f69511010e27c44d5847514d126ae34c86ad250e1f342428343101226ac44388c910860e2450c81bf0c0a2ba43238aa91c0238e45048abf043e375250ccac11c722a824d5d21b13422b024c1c82d15c51d8e24294f6810f021c4168762810f190431c862f10121acc3568b5d177628dc2df898313562c6c34a80870d6926ae33b86711431021e49e91c714a235440439511135528de35684b3004212d401392730b2d021e49e91c7010e357ca888a36810f021c3f281ed14f1021e0438a909777190498b80ff0b162cec5ae86ad09223c7c55c8af696bb271c2d58af6957312cc2588ab91f4613b45adc4f51f212cee3fc894495e312cc258910321f213bc7b64ac98cc2479a55cc4b3096246043349196951341ec35a4a839d4e062c7584a7da3924962440c221110129d69668d1e94e712441a14a6988f229e2507c18d2471261e35a92070ba506a60d486b49307087c34789b092d311e4700488190123ae22f0cf03110217824a4c4bb2041251e3de902a923b06f4809491b86d6525247bc68f01d208fa1bbc45b06ed23d634794fa91c702b410b48d589de3dba1bbc37707e60e9a468c37707e611fc1eb489f8906537a44cc40b1ba1220e37086d3096a12c42b7857106021dea003c02100324ab4003486f843e1a24309486d94a20424548483d960e1dc453a47e780420064a6e80b28fb3439c24a90d68f9f1c6c3a147b98ca646ca3dbc71726bd1da635692868dcb1b8436d86d30dca1d6c6d44763881e2b8a3adc82716591cfe0df90128e774ef487a4719891a472a387c68723791c163508a688dd71a8433646c5843e18ec507466989f63a02310c36704da0c2230cc4b3096a1abc30c461f90f6248c2ef4619824616622a3c54721f9184e40486a3136117e666084f723f117ce099808e8bb3016c09d84fd0125137602e84dc8b5b474c9338fdf271114be03080351675137601a81f70129110622f8a7c873f151453943138dee4a8a143c72909e6051462b42778e3a05142f9418580be0612139c3190cb1019e033938283870ebc2fe834082fb252c933871b16c104ae030803303f20252093ce371a4213bc718411392aa49f2002c43f086a10ec0be8005053a) (ReplayFast.packedGroup 6 0x31c06080290dce097c09b8809007a04cc54289ff0d1e1ab429985770cda4cf41ff8c3b0ba904ce09b80c1018e077401e8a7101920334098834b061e4c5c09983f907fe0f4408489f7147e1ab42bb43d1826234f2099d3170916030412d801f0052097c1ec83d71fda1fbc099810903ce3d9c4fb8d45147d0c3e37186d504b225f4245801f004a04bc99086d504b20fe41e8882506da47d46b4403d826208841e6803c826f0774098861304820f3453880c9019a031c0608017003e10047f68137026604247b38a8513fe0c3c6a280b292b70d2c8e8430f819a16c4542403d807a38a418782b71a3d184e53880c9019a031c06086e30daa096430982210d5e47644ad83f912fb1dec77b495b94e2032406680c112b6282c2bb8ace92b729c406480c70182256c2bb88291449256e12c895b08023bda2bbc5330dc61b5434793311aba08f421685e90ef615da309c9f7147e294c90188291471077653880c9019a031c6b0824f0c26077451c87519052294a309c25906be25f46b441dd83ba2b3c4148b0883bb07745058ae50d1e209c3498ad883bb11241a7846f092e23940ee8a250d1e20b43498b2483bb471c237825f0d3e09140dc8a66816302c472c40c794e20f8c12d825f075e07746a683d907ae25f412c80c7018204c400b801f0ea202cc9b486131aa60bac7b089ed011a2bca6a9c3e304b6096485d90cd25c6226c918879122421ffc78b475184ba354c12f825914221d442214d699ac642ec17190de9ac70bac17390ae9423385c1758e408ea3032406680c114221d4450f4d5d802e00a434791da942328444f2846308be2a741f58ace9aa71b8c36a82591c321dec1758e429a9b0304098825b002e007c12c847f0912121c1e6836d057e3c9c6c88529016534f61b68fea83bb07740648a1e83bb34f4060933d29d6087c1f1825b04be07c406380cd00521b9c12c83af07da38646a4868f1a8a08f47b08425026605041eb8fe7216e07742ea85332815352654e87bd15f5351612d825f0d1e4cc411e82051a8710941eb4d3d818253ac36a86e7267a1f2c3718259217e0bac3bd91209a7311fc22f91f09a6b273c06489d29a630dc483c4d2d87ca4502693c3e52251346694d8b589a2b34547ab908b03f2405a68acd151e8e07dc81d4d1583ea07cc7c44d118036004407b41818d4e13840c04ce1825236e264ac67b11b931ee3528ae2974f32f44168ba719a5123624693b8974f32f43148cd1183a001c5f4863f0c662eac8e08ccd110a219475449ab88e211b466b89ab18ed001e5d38cd3000e31a2091c12327c904862468121049131a64168cbc974f18fc5d58007197a18cc66686891052335c3518ba70d7630746d280fe8c9312043244c578b46485a003cc6908be37f45b7848519ae209c6698689000e331c349c6a10b661aea003c48519ae209c669845f18ae51cc026848118ee1a4c62680dd000e18ec66146938ee21a4a634cc69090a335c4138c7a98d3117ca688cc709460da462686cf0ee231a463dd4e319a531a66348c1d104e335c3b18343175633440f481bf20c531a65628c4f19a6117c4138cd7113e09ba627c45f0d1251cc62791b298af46cc344882719a519262088648914b395c00a925e8d27115c344834b059a2b14900845f2366030417988a5189e1a4c60e4c4fa5062c6c59a4693a38e211c0848cd7090a1a4a605c0c910c20bd25cbd513172e26825d3cc0b110a47045d34c0b88de1a8c4328ea917d21a24314863b19a2330c8e081bf1746221c3e6861b104210948d9817f293a07f40468b6e980b1a8c94340078cfe05fc5628829197a18cca518629199a31dc66884bb0b86177c48f91c7108e307424186a52772001c7f84bd983da31da5ddc46f036f06dc1224ba78c5233422f0c67d031e17825d1c1bf1d692e5e491888696fb1e6c3ca86e896ef00d402f8b7727110ca623c83bd0776090ca6c832896bb0ef41dc915490df421c1dd907c81530e4443740a1815202840164b2d8de2017ca26833a8f3300dc27c805f0f312c8e17380d4963702e402680069623472c583c4250479295e037815126b91f963f28a5695f300fc3a28fcf129a06348a249ad80b626b2440c1f311012bde93e929328d92bc688b8ffd02763dda007cdb9001e24da263c809092247aa077c4c701de15c2577c5c30d2a180a571c6870b7a1aea566c6991cea1ad23ddc6ad0a721e542ce46f98df212a4044826b0f761dba560c15525852afe2799468800f001c8e64441800e110255cc0071b692aa60038bd89543001c6be4a91800e302a3e0c0070f81078600381e09027001c409479d800e1e7242fc00710bd29d60038dee94d3001c7564a51800e36c216ac00705a91cc60038730946f001c6a1419d800e067235fc0070d7d288e003921e9433001c95446e9800e1ba2016c0070059041e27c810693e31c7402f86f3006a27c49c48a19012a0f9c9aa944a94331bcc96949f18e3a278e379939884f30c0413c49c780be516c41e48f98d5223e24d8c04b00ea142c273926f098613424cac13b24f525260ba82090c2e31ec03f92d509122cfc4a4898387ee48f213ec14504f925262f8820920e5234e2f89224917301149e448838096133a440c03524d517260ba8205008e17223e8c7d124a921e66248771195121be0fa8ba3172e071c5d3486d96fa)) (q (ReplayFast.packedGroup 6 0x78e098846903de078c7b383bb1eed07be12d90d3218a0ed412d8259215a386c17482e1106e22c41938a8e83c709640f190c1077642c20f1c05f086a10cc36a801f00521b9c37b8035123a43d41dc906903ca07bc0f8808f109a48c43c8826b24c2449c1c281e309861f2a48ec03500be007c014872707760f0c82c81e503de07c42fe808f1096499c26f8fef21d121be01d8a8724c11b6e36d8e711ff20c647f4484580d24c3c892930722350b2e23782cb1aa10e661f283710731209650f82f514e10f461e88a4c8fef11443fb47ef8bc612da3c1c233021221123a8c82d15bd1a4e0c48ce08c271ef42db402184c6124c01080c78d4618fc3098965018d184e00b802904b218fc31981af0bc1031e06380170052097c12c86331006337a2f6c3ab10060e8a2f0c7fd0fea0ea22dbc5c30bc10eb623583ac8aef358c7db82e51f750ffe34c921a871b0d2424b430f8372180a129c253061e21bc842430f87862d748a94253a2c62d7484342338d3237d20f1c7711605071627b93d2835b1a1c349412f8042537409780210c7e1b5400b801f00521b9c0e2845f035a18cc31d87cb016608cc269857703c602342f641e3802e009407a8029035a27544c989cf1a6a3c6c4f441c58c7e005c014863303c606cca56412f838a52a409741c5804211740e281e3805218fc00b81ad0042524c36a801f0dce18cc314863b0f9608cc0f584d301664a0c2bb81e3011a27b20f1c63f134e264c1c6899c838b5374010c63f004218cc4ee8a950daa005c01486e70f9606cc0e28ad2804318fc37186d5002e00a4373825903c61a2401086330f9606cc8d9846504a623d43c0830f07fe16dc3b889d3031a29b22dbc9e5031a2bea1ffd0bb072e4482187d02920561ef46a4877114d9094e00b80290c7e18cc0d986d50dce1f2c01081e30206264c4dc85b7031a0904187402183c6040c31f89a7295218cc52f86e30daa005c01486e70f9606cc54f88f5153a13543c08771004240a20f1c63f0daa005c01486e7035a18cc3e58253154a078c0c68189142d078e00f802920561ef40f187e507fe079455d891d148517b64d38997137206244a345db84b6007c014825f03ce33540f545b78d12005c014863f0c6606cc8d984650c5229c455289c30d1246cc21288f51302290c51f8a470ee220022bbc2591ed23cf43c18f750bb62a7a119c017005206cc36a86e70f96277c54c8aed038b06344a341038262040c097c6a10d1218a410f863f002e00a437386330d7606cc8ed85d5236610b423280bb0cd9040e09786330c7e0ffc12985770466098c081412f826204bc014863f002e06b436e86d5003e1b9c31986290c761f2c12984e70166134c2bb8233038a40ac3de8a988aef078c569412f8c7e04c400b801f004a1a8c2bb86bb0c761a1c05980f71cca07b409745778c7e1a8c31986d50dce2024014801702621b8c12e801f04b200942d985b703da1de407b80b3079a3b8c1b6830d084a10ac1a188230baa15f435c866c84a718fc12989e887ff007c01486a514f90f464e18109151d0e364de89970d06380423e847513961f944d441e390522c4a099c7d31a61040e2eb81f1152a282c099867d0f7a21ec491951315ae078c557810306e23c2a0f1c25b04be12240f187e907c10c3e3de830f0ea2096c81981f1003e00a43f281e5146640640e083c3148e1f8c828430f8f7a19ec2378b970c522c5a131c8291651094e4ea89cf13ba1ef4693882913b21f944f942338316063450141dd8d3a06fc5dd41c584b207140c681dd204613bc81041dd9e8a3d0c79f84ed1e9220143ff8f4107263d320e2c9a71406023476f4137811a080a099ca0b1e062b4a081c10307ce0f944ee410393aa0fa454a40c7802e00a412f8259074a0e8c3e481ae807b04c437186d504b6005c00f825f04b200941d7803d0802031c3da8133026e0f5c08183a515520ea422d80f5040a3edc7dc80b30df613a43bd8fc714e20b947dd82bb06da3f14188871d0bd9040e0818aa4826f040c0998085018e1ed4200803d04b211fc2458489090e442454a8aab145e04dc53b8a5f069e379442341038262096401e8401018e07140998103004a005c07c85b101ea1a3c37186d50a421deca6241c59f6e0e4c7de4103826604c400b925f0802096c12f81330262005c00f80b31286031c36e825304b20f5c96c847f079a077411981090206296453d9359069e139c545830f0726098c862905921d207144c7430f84b20c3a119c2590802031c098825b04be4b641eb847f08d228a451c8a2d168e08cc1c9830f86da42ba119d0b11c4e0e3450041dd9fda0e4c7f34133880204c412c825b057e0b1412f81dd06da121c09941dd84b6097c23f81338ff20f62063c4010262096c12c813308fe121c0ee82330802031c098825b002e1fd492f83dc846704c4099847f090e10043aa836d1e4d07761b682be8267031c12d840104be1fd41ec40c7880200f4098801704ba007c12f8259004a3f2472490f31c9642fc07a80c7155207748718133088608cc815839114be0d3c54a413384b643442448487079a04cc7fd41dd804a005c200801f026200f47e480f51552392c06390f306da096485f8e4b1c92097412f8487088608cc8158391154904de517810914ed04ce4cf831714f5031e10f8d38807b077453880c9019a) (q (ReplayFast.packedGroup 6 0x50e0c38ffd0dfa010c0dd8f77001a44347278e51026215dc88b81431f9601142cd83130112448c16c92c30a7a15b42ad8757224a1c8c0e2911f0c224f8a3abc1871ffa003432cc5952219166e0c38ffd001a443444691d30b3617262ca91248b37061c7fe81bb1eee0034886872306324c3c1418069075e4ba48344577830e3ff415ec00d0327161488641878086003488681bb1eee01d41a3826104fe0c5c03282bd1f9601140c38131027a445c2888583224a1c8c987889b113a48c44b183130112448c16c856501061bfc3ab877c830f0c5c0218577222e324c88f859b030e064c044418785b20b940c391228b37003488681bb1eee145c03a93e30d4e1cbc0328101224a166c9a78539014a0b6417291230dfe1e022bbc1bb1eee0af47e5804500ca0034886858302be4494391930f113648c4189808922460b642b280f9016a1e4a15ec0650dfa003488682e328e204d405b888d10de474c2a2930f0a4506ee006910d057a44042bb84f9222e16140dd8ffc8aef15dc88f82bd22021bf402f800d221a06ec7fe8585222e05144ef87991686449429e854305b24d848914577857a440437e803500be003488684fb236209dc291c0d522490af602f800d221a0af488f871d0a464c3c93e91250a5316547fe4523806a226c8e9923113d250c418984e91f96492489142bd801a443428487030e5e017c15e8ffd0b0a165488b9125028a4c3c450891723fe214c81686f520d10af6006910d0a121cbc01a91ff20d22e740e1c80521e906ee18b81c30376447a0e1c71d09f6278c32c41bb810a0d1c130827f037503562c19116818b160c892400d84c2070c0068805068e09fc15f400d818a070c394806d001a440402184eb222e0af487a80d511360d5e918833f8f22172206ad30f16f244942c58ffc801b031427481c30e5201b40258ab50e06134c29e85d7067e04c4984932f224e40b401f8293111a22448e9885911762de49c48ffd02a23f2c17180d5001a2fc415e90f507d20d5a19fc1c30e060314274804b09a6175c92f82bd26124cbc83490f5224e40b401f817303ea2fc2062c1c3068e09844788f770a46445c29480c5220222dca029123061215dc62c40c5838623c47bb84d7018a0cfa478c03513e6445c4788fcb027e4cda4f9c03512f3051499b48f1806a070ca0291010dfa228c44688f1062649845b6912305b214f436741c3a23e25e488f8729068e098413f84e909ea13c42768f77222e44040e189f30096020ca18806f111a3ff48e98b7893e7447c1a3826104fe3f2c4bc84e909ea13b47bb9101038601142b080831a222994a1c868d08ca17c48d949e98de6252c3a248fda4fa3ff2291c52312f2447a39dce5d1945148e9e88ffd0e763f2c02288a302a2223447892292202148c9249123057a1bdc18982e521ea00fc133902d07264fb4893473b873e44042918347057a273a0e1c72902be05647e58ffd05c600ec5bc808b2556226c29e910124622ad444b911e818b070c81680c50b931ffc89341c38e5201b42e4889b11fa4e240e192688417082c92f833fa21a0af439d9068841709fc15e90f51fde41a41ee83b916d6082c89285830b2a445c09e8ffc84170d1c13f87850632082c63891170b0a0cfa105d131221a277c7bb8723026204f40a18ffd1f96011410591012276447c15e90f51fde41a49d1889b241648c4914420b80ea0d1c130827f1c9e3944292850b223e02cc37991b10582082c034906893bf05144ef49e5806a08d47fe80b91c9e394412d8079005a06740bb8d75220213e463585932219277e41e92930f0d277638b814509fa31aca0b8745221a01744a9906910a6025c0f886172179276638b84f7205e253490586f1038a2db4000803721823ddc156829b21ca46c486949d5a05a17244a649d3963640b24e7d0f521ca129424a8cda8b97172c0c849cb849609243298b06937b1344269855d0aaa26e62f1866c935319b430886b70c85269e2f88d74933f005400881ea933b0d9ca5843cd8f0a0f32063c0c7025d131e35884c681df1a3c077422b8cfa08aa44fc45b113d19a627b86688fe7017c93a4487890e1fca4cbc6991a49264e22e8efa87e711fc1f9406789e2019a16ac43105a9263e0038be892fb11cc70e423188aa08c2333c4730ccd23b673c8dc28cd723b4335472180be516a20bc4170e4125962318ab88fe70d843f94947888e3c1a4a1c4571a75247601d946291632d2c7fa481b8dfe394a3f5c47f0fd51e0e23a8e3885ab10fc16a44e58b6a130c83882250446139406d802d099649921e6c5330b6a34a2199c48506850ca61a5878284bb1f343b4402984ba097c40484850885007e00f802903c6122c56286e30dba1b543738adf105a22c46d490f1025e00841f494fd13d900a600f8483090253741e683d11ff1007e00f86e30dba1214958401f805210944588f2717862b7c37186dd0daa007c3738755105a36a40108689236652749ae41e384c62b7a014c6e30dba0ccc3d084850922122c40d8ac5068e22c401483cd151e29341e88fed06523ff2014c8b1158a1b8c36a836700521dec0f18a7091631b8c36e86d50dce2b7c4168da903df102c097402994e21b8c36a877b158a007c01482591e2e02b40ae81e515be27b452683e9037a3bdc7da41e3868e0aec15c825b03c6433487783bb2245) (ReplayFast.packedGroup 6 0x391487a83af01a644347048b3f0bce41a489381f507d9034e37987ce8187016488f8039218240b401f8313112a214c00690d30dea50ac8348b3f221902de01c90c1001a434c02c911f205a00fc040831b224a1cdc18886f3068e1c249248fcb026a02dca1882e310de225429e885309a2004402592231eee0b2437a83cf20d1023e2c1910c81031b147e592490102448c886831305ca224491888bb129a0d4c09e91170b06022e3db912481031c6c37992492246451c189403980b2447c8168711010200e40198fcb1eee0a6c869831724fa227445091d312c6240c4a5808b221a019c88b851d12d902060408f77053602047bb871100b2447c869831724fa226c44e88a123a6215c4b189031296022c8868067222e147445b878b12da448c29e8fcb026a02dc591408b80b2447c3888e4f1ca226c439a922122490206388805700b2447c8168e4f1ca204e403681f921ea0a64869927d1142214c2ec84bd222e13a427a89bd0b024432036c06d09d20204886850504fa445a040c06d09d251b4425926700b64e0a036d46d1096499c57b90d30272393c728941b0f1601b4886895900ce448c2af911680db130c5594059a05a393c72880591ffa01b4872808b221a14947bb80330102434c00690c102ae01fc8348b9d056643d2040ce511c9e14947bb8033010213240ab805121823f2c17182a721ea03945c8888f28d9022e03690e500b23ff4816808f222e501428d8fcb0072022c86980d30f16030c86040d38116434ca028fcb016e04d429e855f22462c8c42d8895053a09a4860408ba80a3f2c28d8729001a430469f878b224614f4173808a811f01b4872808f0552434c00682b52181023e816806d21ca01647fe813d1eee00cc279933721a6201487a812b0286213435e9231054e0a7487a93bf218101b6069902d00b201b488b8ffd027600cc02d82b9055e0a8c87a90c121a603941c8808f109a0724918906904d63fbc35e910d028713cc4ca406da80a20147e590f500720aec7bb80e5055e0a8c860839100d9034e15d8f7680db434c7fe805b280a3f2c2f9884d109648c48e9826504d609a416c86bd22460a1489586e080b340b4036807700de01ec03c90691eee443486981432182061c02c851f2636449c0e18033072a0a1c0e2911680db40b47278e5101a6430414e90d302ae4434036851f283617bc89382af21ca0ad41598f7721ea00cc0728395038a445c0dd8abe838b0394a028fcb027e023c0ddc851218e0fc20c3c2af21c9055e02b850925f2500c261941a81a740b406990d3054643940ab9117280a16147e5910d01870b8c01f82a91eee04fc03082a721ea03940614157a05a034c86982a321ca00fc38181570a3e0aa47bb8145054e43d40728391030e17bc26684d30a7a01447e582e304ca224444a885910a6498a0c3d02d21ea0e447bb8261224e0ea468b8b3300c2085c0c2cfef2219055e15181310b464394728851f05523ddc0b7805124921324891910d0dee0b9429740d3801a4394069910d0a124be42ca85fd224a1c8c15c90f525d6185c83440d3801a439415d8f7700be00fc12a87031c9e3944255872901a6445c0ad94050a363f2c2c59125100a43d40ab91230dee0bac134875916ee22348e783af0772499c3d190690b1215fc26f89bd0bfa267c0c284cd096e0d620c2c4cb0c6a16fa0abc51b0abe503400540d38e52003487282bb1eee034c27994508287003487282bb1eee00d4381801100ee41a428f932f2636134c81691270bae07cc0b98bf081a7003487280a5223e0aec7bb82b921ea034c27484f3221a4be42ca932f0c2e17f4892902d197641a2069c0a5223e003487282bb1eee0ae487a80e5006a017c04a884d109648c43c8912701a640b49f685090225034e052911f001a439415c90f505763ddc01a805f01ca025442890c7109a48c41c88b9104d60b6435e92270622034a089c8a3221903960fc932f2059029600690e502263f2c028815302863ddc05284e9056e4c2492f8a5701ca43d2052c06f001a43940a980510e3a1bcc3a2894d129648c48e988a3221a142c05982b721ea49549d180a48287044c7e5800d21ca054c05c8b7b2246014438e86f3020239347278e5100be00d427e89f11a26061487a894d1296254c188923123a6214c44b826b2712025416c82e905c20dc423992c311b620dca2b85590ad22324473828d1a62125c88681b9038201ec12684990a0e184466c41138202003472681131eee017c27e81411346271a089c00d21ca01bc0ab85210096003487282b721ea4c2492f935d01cb449c8348b7520590296816820520d1020e9468592801b393c728800d221a06ec7bb80a52202149488f81131ffa16548928319010604c40a880e51f95020e052910103763ddc006910d1ca2393c292804b0a1601d41a3826104fe020a089c1bb1eee3944006910d1c9e02948808525223e044c88b850b062e49f4362813d113a3f2c45d924906a60b94891411383763ddc728800d221a393c05291010a4a447c38e86f3057a044c7fe40a5814a15dc88b40a5830e3ff4006910d0b92061c7fe81bb1eee00348868723014a0e7c7e5804502a244ec88f8517041502960a181871ffa003488681bb1eee393c72884e909ee447c39793e323fe182c834859300d2029416c82e505c6448c7e5856d25f9)))) (q (q (ReplayFast.packedGroup 6 0xe49f69127007e1bbc02a85f1054220cca0d94b521ca14f4860912305ca0e4c1338891246225744a687730d861d0a01dc03927da449c01f86ef21a617c4a0d90c10076300c4f890691eee081402c403b807217c4a0d90c121a600fc9f6912700763ddc27a8035221a1e444a4888d20d2474c3a5403ba1a600e42f8803f04220164834874b113648c401d405980aa134c36a817500e202dc016403b8072084486985f12836430400690e500aa52d48918833007e4fb4893826900763f2c0598561011500ee156815d21823f2c01d8790807f00e401f8957218100fe87a803927da449c377805500b200fc869829f054a43947bb80350be220cca5a853d22460c4c1728891246225744a687730d861d1205bc0551066015e06f924e807f43d400690e5056e3ddc02f871d00b200e402a8e4f1ca2084c2f88833296a448c02b803f0ac215542ae817702ea3f2c4d4906904d2259c88685ad1119016601c8e4f1ca20164869800d21ca0adc7bb84f509fa443488b82130be200fc41981770aaa15744d440598072393c72882a51eee13d427e910d222e17c47048ab30c1616142c183cb1065015e7bb805f0e3a00d401c93ed224e1bbc88b80a515e2505a01fc0550be2234c41981af073615842ae823c8073034c8868057016e41a4072803f21ea00e48728059223e40b4088912728662dd405d8f768223015c069910d007e43d402c911f205a4c242f78f77283613d40958b672181015e069910d007e43d402c911f205a13a42908f7700c2015a05bc0b701cb016488f86f30dde43041ef9126816f034c886803f21ea016488f902d01ca430492a889510a602dc89393091eee13d409540b7807e43d402c911f205a0394860925524622534069910d016e00e487294331fc63ddc278804b24be058c88b40e581a6443401f90f50072439402c911f205a50cc1568f7681a702dc01f90f50072439402c911f205a393c728850701a6430414b941b21a617bc2f585e3224e1bbc5ba906923fe1cd42c986e11ffa019483640d3816e00fc87a8059223e452c81640bb8542434a05bc03f21ea00e48728059223e40b438d871d0e2e443486991250a0e0a5c59f8ab305420cc486090690bfa3ddc90a925500ba07cc0b983af022100fe01c90e500b2447c041803921ca020481680b72182034c0728f7700be00fc0288fcb1006449c149888d112a214c0049385222e3ff44518192807f02dc8608059223e034c0728f7700be40b401f80391c9a04d47e580bb224e1c342f784d30a0e146488691170156050c39080088177017c8168293111a22544298009222e146405d8112826b02dc8608059223e034c0728f770de640b409a9127246e0a4a09ac059223e40b401f870d0bde135426985610a0e445c88680a502863ff2072c039056e4392069c0b7218200e487280d3056e3dda069c4e900b2447c13f805f09ea13f48869117017601442c18fcb01ca22348e980d305090396816829304d2449c1489122817700e48728e4f1ca225fc89180e505b20bac7e5896d0ac20584366943914ca02ec2f5861109cd039602c911f205a00fc13f8897111a474c142858301a7161437040b780720aac872408b80ea445c278910c81071c74040c29f21a5015e9c3812a8073020c886808b0102430402b80391ffa016488f902d0a424c2489380d3222e13c405b40d382b20ac414d925f21ea434c5ba9068816f016488f808b2612449c3778083221a1c6c3a2894b011602048608083016e4432061d29f21a502de14d88a321a5020e0458081218200e47fe8e510e22393c937850b0f161a2c041408b8102430401c8ffd00b240b47278e511eee00cc04580b7221a030c274941b0bd6178c2c940c38b0a3ddc869805f223e445c0a280931096474c13985c8816f3ddc04590d300b2447c816803309ea02dc4bc9116816f016488f902d0066020486080b72246256409f80c2816f015c751408b80b2447c81680330102430405b9123011644344ac8145027e445c061d44f1f95022e02c911f01a6449438b80b722461bb404090c100723ff481680c30b0a1d1488b895310a6022a069c0b72246016488f8081218200e47fe902d053243d432c84f50e3605ac09540b780b2447c04090c1016e214c4a980d32886445a069c1711a7d02de02c911f0102430402b902d01163a8c88b408b89fa051404b81f9053243d2040c0391ffa016488f902d007e003437990d301023ddc06991230e12022c4a692312862225c92a8fcb05b243d4028856b1582026488b89dd2249022e7bb911f016e022c88640b79eee447c0618595016d034e7bb800d21a6447c01f8261068e0c4c44a923110a62534045910d018644e4440871720d24494a9e945c818713f42c29116811713d41074081a23e0204918894d0186022c069910c8117448c88f85950115030e00690d30de6393c7288709116e445c651910d0e7a26c2040d431112e0c4c7e582d9224615ac97e403980b2447c01c90c10de602040618f770a161474886911700ce4c4465140c3810213a401c90c100b2447c816803f00b604e44d69459018621344298fcb224648c44a987090ad6225c16c8099016f4dec89240818072430400690d300b2447c816803f01020c4418d9125016e448c1899231129a03947bb813901850396816803f00b2447c7278e51054a) (ReplayFast.packedGroup 6 0x8d40d840998072447c01891010e2e4df489d894b129e3ff44b088bb123204f418d878f06aa20ac2d7407380d2439402b90d3053643040458fcb054a43d40398039223e00c4880858302be44949ae937d0fa240b2045c039223e00c48809421073e148a044c0390e92447a034c0bb00af015c86082ad21ca01a4886808927a23ff2044c039223e00c488086f100ae430415690e500d244349b5912500da162c88b406d8072447c01891010de21cea034c05721820ab4872806d00d23ff2036c031220200e488f86f11926019488b91b1018901a602b90c1055a439401c911f0e3a00c488086f10b2a44948d8937d063201a44a5906923a60a0c1d792e880af00e488f8057129a014a02bc0312202010c01c911f241648c43f688970a7a0b6402b86cf2245015e01c911f006244043788043246209ac44b920b0a261fb400690e50e3a095c04284a920021dbc2a486f9222e17141b987a702c6219c0a78b7e80a700c489a9100807f00c48808039226e447a01dc20d114900e601f8f77007200ec869403f807e43d402982b32181014e01c90d3007e43d400682b921c900fe01c90d300be00c48808037007e014c4508853120602540fb90691fde02aa01fc03f218200c488080370072434c27784f9221a445c7f78585055e41a48728b9d1ff9014e01f90c10072434c0189101006e015c7fe805320d22e740c3405380a6061202bc053221a00fc860803921a616548928787030d014e01f90c104b200e4869805f0062440401b892716ca4b8c8348311075e01b4482885500ae0254049902d03e204c40298175011229443d44089807e43047fe8139030d01b601c80c2807f00e4869805f0062440401b86fd007e0ecc816806d109a212c905923124ce0224135879105b20e1c1c7808b222e02642c280aba53e443204cd1270e020b64018910116da14f4289926723a600e486986fd04ae12a47268ffd014a026489182e10ed6160c886872916ca49a48e783210b8623843d340a5a1a6449437093f0811700c48808b6d0a7a00e4869800d21ca017c01b886d020e3f2c891804d26c209e489293e11ff901b60189101007e00dc26e90691fde443401c90d326160cfa01fc03921a6017c0189101006e13bc27c910d222e3fbc2c290690ffe0ee48938791111a474c14085830dc100e6018910105520a7415182a71eee430487290f5006e00e427784f9221a445c7f7858520d23ff40fb946d06ae213201cc06d205a00c4880829d21821bf41548f77006e0a9c87a82a321ca096c01c910d00c224747e580a5109a482c9188b6d06260224045853d22460b6401f936118d64492052c031220200dc4d684dd01a5022e0189101053a430437e82a321ca0aa47bb8039221a018448e8fcb006e0c4c044912305b215943674039806244041548f77006e0a9c87a82a321ca0a74860808b109a213c905923111762db418980890a7a448c16c9361224a125401c850f139d00e615190e5053a4304018910128e23f2c036902d05523ddc88b803f00720c6c1aa408b80da40b4018910105523ddc01b82a721ea0a8c872829d2182096c4d684dd1ffa41a42c28b1b222e0e7c7e5406d806244041548f77006e0a9c87a82a321ca0a7486081f903962254429946d1ffa015c8868585222e00fc27c821880af13bc095403fa22e3ddc0a282a321c900e60189101006e1bf493082d909f212fc29e810722464d84892804d1ffa48a405c813113ca03f2018c0311eee00e488f803f0552434a01fc039223e00c47bb803b85760ad4872800d218100e601d80310a423dda01ac29b21a500c601c8031265e447a018c03121a600fc886803b09d202140369117006a430402b829900f201f487a8ffd15e241a403392770d8d00d601890d3007e443438d803502863ff403c808b14ba4392036c519007500c601d85190076029429e806d109e246401884e9222e02ac86082ab09824392055c06d10a6254c38e803b09d244e2052c06d10a6254c01d84e900720a2430a912680db00ec274808500da430441e8519222e0294578406d806200ec27480390e220e7415590e50fe63f2c03684c50ac2348c88b81f128d101b601c85f1285d00c638e803b09d200e487a803113e2439486080ab00da3f2c17d8a5b224e3f8c4a5926709d24a7c283910c81571c7401d84e90072212c42991d312a61d2c7f19069224e05d41448a5b23760fba036c05f09d2002405b4031a1ea1d04042834701563f2c1638031007613a401f910d00c25164860805700f201f47fe906903ee01b2055c0d5007e02aa06ac3470e82021416340d3a0d22c6c7fe40aba21a43d4069805700fa02aa069c3470e821cfa05bc519222d015e04590e5007e443438d825b007613a414c90f500ae3f2c018813f24f5015e8868057015741a40fb871b007613a401c8519134e445c891816b157d015e01c805502ea00b42f8820900ae50ba045c03f221a1c6c12d803b09d200e4727808b224a1cdc1988297218200d428c911702863ff4055813102823f2c58d824d052a4b1a055c0352a65022e01f910d00c200ec01c85f10a32445c68780ab0dda3f2c6ba9122807f141c01dc03900aa4fb4893803f00763ddc04590c1006a1e44918894d016e52d489187b7224a1d2427a84fd01aa443205bc5f10071022e4ab803880b30a6c860403b8076)) (q (ReplayFast.packedGroup 6 0x1afa027c0091445010600486e8805b00240164029846e08e421280218ca63fc2004c0210052002412d825f04b204bc0f78463074a1ffc1604029808200a2010c009257200a40108ade80871a14a4e404180124ae201fc46310d500f622382ca807310cc3308822806f04947df400980120dac0f1802929c6031a014c6e30dba1b5437387511b5100960688de11501007e2da80e91b81005e19c81250a8d00360de83e917f50026004844d08ae2b7c1b28a708013270c1a38037163e002456f80210d1200348d9817f15be040ca7e89ed002e2b143f28262802f11ac1f4849711d2186c09b863b15e500360108463025d002601b8b1f0012116c09740098dc61b7436a86e700120884219801706b60bdc1e8800c802f087c37186d5002e0964012877b01ea29c45088d56801300dc58f80291652007c00484a0803f270c1a386e30dba1b5412d86e7093211fc2418481003e2b1417b8a4d07a22a3c10e88471fd23fb418f8666806f20b456f8039006e00f201cc82d15be00e41b28a1f1386005c01280f514e203246ab8029007b209c5944039943e086c4168adf13861b8c36a825b002e0964012849b08b61174552877b01ea00f45388825158a032443b83711f8e3edc7de8fb905c20edc46b4037843e117c01440358fea0e92018c4b70cd900366c38d8923e10026203812e800300e488f80312202000427b911709da443403986f112aa00e488f80312202000427d8f7709ee445c276910d0012430415690e50b06003430b9069108a00d2006c039223e00c4880800109ee445c276910d09d22acc869858511f9002600690f5000213a401891010072447c27b911709da443403984fb1eee12a47278e5104aa010c01b820d042241a4816817324aa0e44446889323a621a49d1804121a6089c55982a10b0a15ec8728ffd0c2200240318fcb105e01140af8563016a03da01bc00d21ea00042748031220200e488f84f7222e13b4886807309f63ddc03a87051f96002487282a102c6434c9ae80b3205a005492a888d23a64e8c83486170b0a4c12004c039223e00c4880800109ee445c276910d0b0644943788008801b00e488f80312202000427d8f7709ee445c276910d0b06449403a84e90de2085415b870521ca3f2c15890c100134f0c1718891117630f404040018072447c818804f21ea00e4018800100ae01642959117001a43948808f77006e447c37885d907aa3ff4834800900be434c12d803f052e4494860871713b215143a28fcb129a2c6c91892552059002601c80570062000402c852b1eee013c87a9101223e0f548348617006e445c2ec8ffd012a00240f881f91f96176c4e9404f807200c40008059222e003487291011eee00dc88f806900d6016c4a689532416214c3f682fd1982024c29e91231f96013c578405b807200c400690e500d24404817911e80b3015c2868031220200047bb80390176447a006c031220200047bb80370072447c044894b12a6499c42989ad1ffa00342c58585224a443438b8b60801b00047bb8031220200dc044895310a626b47fe894d24160034869825b00ae00e488f86f1222e14ac0a28cc10b2a024c04b8fcb224a01744ee906921ea2c6c04c40538f723fc201fc05b0a510036018910100023ddc01b8039223e1bc402f82772362445c892808f1cba00e4029911e8003015c0008527222d00060009123007e439402c90d3001a430402482590072447c38e80312202316c0368c931f9644347fe81510172106c181807525fa4b7c2b68964800300e488f805921a61c7401f90e500ae00c488086f10e8a4a844a6894b1ffa482c451910d0a22445c80080012362172202cc039223e015c02c871b0a2a443202cc05900ae00c48808039223e1bc43a293d3129614f49338083222e150c62d91231f96145488680671ffa44ec97e83032181016601891010086016201fc2a121a600fc02b85150155020e29380578072447c3a480b7221a022c018910100ae3ddc01b8039223e1bc44a689532416214c3f6853d01863f2c0419117200217648918ffd0b2a449438b804f21ca09dc4ee90d2809f00c48808039223e1bc4035804f04f20cec860804d15f240b2041c0571eee252c8e980b7221a022c04190e500d616142c1829f0149020e4a98853016e443401880832201030e01c911f0062440402b8f77129a482c4a98853016e443466093850102445a05bc0312202015c7bb80392012447a045c0571eee00e488f8031220202dc04580bba012443205bc0392062447a045c08b222e43d4018910100ae3ddc01b8039223e1bc42ec83d51ffa41a42ca91250e2e17e47e580571eee00e488f80312202185c8ff8ab30dba434c58d8b2d013307e4816408ba1ea00c488080571eee00e488f808b1296254c0be91d3221a214c1ea90690b0616147fe805b014a185c559408b8062440401c911f0de24b9c3a380732219020e02b8f77006e26b4040c5851ff901ce01c911f0e2e0312035c05f010101a601c8083223d015e01c911f00d2443438d805721a600c4880829b054a430487a806b1062483c4ea406ba0d201ac01c911f006231cc880406980d2439402b90d3156600e488f8e4f1ca20a6c15290c121ea022c7e58073222e0264892858d0c223f340189101008600e488f86f1241648c4289925504d6175c81683850422) (q (ReplayFast.packedGroup 6 0x7045038489080500660818113003206fc0e08089105a06e451d8ab102d712248a1415980422912044c1b9037e12a42558a4f090609249918ff10ca64ff409f808900f617c487b413f904e2c52097c8271399044e081813f025e044c5278143104e2caa09fc103022604fa0abc417078d04fe4168695095212ac51d8675104e041c5738e331c5a141c09f41418ee2154202cc059262d04be089812f105a2832097c9f90cea209c51386b1095612bc34a86031266233c71e9287140e1f34097841f1a62227c50241138d2a087433a810681bf19fc58040378cba00da02cc11b00b1006606380df0226056450e8a4b02ae00640b589c08033031c0b88b010cf60064329865702822a8c4008771105229bc45a8ada8283175ca1784a9095e118c0d392b50282247c2ef817f075608dc217843701ae39e454841418bfa05040d740198cf6031c25484af095a2d44537877110022a8c2318d33047a05fc06085df003215420b8c0c702d62704a68882915b505ae33d85d70bfa031c25484af028200bc0d78aa3123e06342ef415782ae17f42eb80c7095212ac87b8f690a2a190a0abc1130cf6175c2fe81410d3612a425781af020e247c0ab4159904e044a0abc1f30bbd052e03a915124dd050606384a9095638cc0a08e2c8043120c01093fc8287227c137411381be2cac0898a4e8283141c32141138cf612a425784ab128a1f34081882d193a24b449085df031a2b8444f8aa68207031c59040d583724c8a063c0d5018e044c0a1817d0206289c344920127fa03040bf8193095212bc25681588207050c602848502061ff4a6a4103944203560dd80c701aa1a74081814b028206fc4fa41418286031c06a81030d3a052c0e38acb08fe06e40be867d04360fec926842702820f6a0a5c17d0cfa086c08341038d3a05f433e821b0286050460240d5949e031c089814302fa120c08180d5035a129ca798b0b139a2ab4065815728fe30da081c143166a18ec2a9813f0b16044c255910281ab05f408189f4818f050c0be84a9095e06ec34d80d5043619f40d7891f018e05c409785df0bba06e43e9817f031e1ed49418a3506ee28c2063c1bb0d3605f406a867d0436031c44281af10ee050c31d847d1342052c4f08d511e062adca6b8a9a8297035423e81bb0d3605f433e821b018e22144d081af123e241c1138113028612a425784ab09fe05c409785df010a06e40e387cd02fe052c209821681ab06b406a81bb0d36050c0be817314261a24048816b1482037c4f3417381aa06ec34d814302fa12a425781c3043a05cc485890f1256248c0e2868927fa05fc2ef41c5828612bc25589f9061e4a0a0b9c113028612a42568172838703540dd8113028612a425681af121605ce2a580c12402288206ac1bb0d36050c0be8679035a284c0488a4108fa035431f89e68227044c3378c56822718ec57a85a30226485a0b5c14302fa12a425784ab27fa117c0bf924d0bbe247c49581af0c0208743e98a34822705cc089414b828605f44e889db031e1b4c4eb41418f9a04ba089c6870376044c34481410286070c5858c050f9a052c09789b50d3a05aa0e1c6870376044c34481410b4e050c0be81c3139a129c52a80df0c7e27d20e1c143180a12143e689c51302293c34e812e837718a458c417382261a243438141028618a40dd869b0d3e2bfc52485a702e506ee0a1817d0c5212a425784ad0ca2248c2ef81bb03724a0c0e18a1b13f218fc0df89d0838705f425784a9095a194449185dd0f6a177c0bf81430316063c0e1812f0fa618fc4eb837713b5070e314863f13d506ee0be862902e2286c31f818b13d5050610d8a130b4e05020d7c4af095a1a6c46f419d8cf6177a0c9c1ad161504be25784ab025d061e35b868927fa087c40485530afa17920c2c689242d03560df8245110e210c06a417d8c662c3a0b9c4a7137d05c634d810682d7129c52041598cf2152c00c85de82af12a425680cb0d02152a0a5c5a71609050e0898ae08283086c10e8999141a129c4fc4107895e12ac083413fa62e165479a4059822a016447a413d8922019a09dc833287248ca089c11310522caa097c0c72875044e097863f0c66044a097c6890d4620243148b191cbe18fc4f7812f149e03fc24880e50afa23b2089c113144104e626784cd0022454209bd35b0bbd044e4f78113161d04d61fb94bc825f1a7406a8835238104ae3e68efe824f112c1f5938d17a504960e08946812f1a2423291b9012e46ca089c4a9095e044633e818b0c3e3aa2083c0c7125a180a081c683095212bc0c580fd8c3e29aa07ac8651d19039635286890d75037e34e821d095e12b464a892d01a9036ea45865081ab12bc25581bf0c05034e5e98e631a61031e25684af11b903162d9932a818701ec97c4037811e3f5c05f4017802e00da05dc04d203606ba039c6a500e63fc205bc74f04da46fc40d893905a61f0c02040b5843e155c33640ab819a0b341a5814b1285029635085b3272502863ae85a081331bbc3df40098012139204bc0091635025600480a0812700245be40918012313a047c009024d022e00480da81130024220408380120242040c0090f8101ce00481e080db0024409406b80121e72034c00910bd019e0048a7480c70024528405f80121cc202ec009146d016e0048a6080b300240ce40578012) (ReplayFast.packedGroup 6 0x339a0ecd3a703cd06462f18190829b02340a640f582b206b407a419991fe52d491540f581ea2ff40cc8cf9170e3a3443b91c703da30c46858e2f102e33420ccc48102b22e1c44f86332946076406580c918b903d65c38bfd02b207840cc8c311a1603d46454199970e1a0c24286a3180a397c3e681e31906309c6628479021206f412180d3110a329c43291c306ca06620f1c6a32196154c0498b871d1a21dc4628c050f9a1a8c72f875320ea1b3c0f781e3186107be3e382f904ea18cc31d871283c732bc3c18cd083c32e1c5fe81590906227c31981d9019633e20ecc1b120fe1b3c07d8fc71f5e062443c4017802e0ce207ac847110a03d467c41cf8312062c65541c98cf61ef440841c586960b344a141c3837a06ee0c58f5e834f46d449b4149834e339c0ac8649170e18ec0a441af86ca1faa0a4c137240203046188689242e168c6858cf11916023408482511ef605220d3c1590122339a0d1c68317a50566684882d02b2339a0cfc0c10972152a0c9c419065505666848193049e05620cccd471d1a31720c9c159027e050c5de8e3d191633445fe8459113e2ff410d8473030e32bc43b837111ae0b3483a8c62830f32bc2e98bfc82b334240ac817d905a339a0accd0902b205ce0f6813e82b32e1c09f8c3102b2322c83a8b8704662224459888508f2042422f821f043a12144048c6308ae0d2c4cb82cd19f220dc195920306de1e14060844306520b5c2d186ad0efd05665de8c8b0cea08cc5fe888510ca0bd45e98c63195e11740a0c48529bd04fe4138d0a826f5214344821f10121a8c2a98c0526ca15f40c394e90cd902e636991b707e501ce344947323660134244807301724ee2097c885110e20dc46490c880d31ab4034411b8eda486a034c8210fb601a2081c40d115503561ad935080c71c3426640218f920dda00cc103104e2cac08d802102062b841998b190d2a04bc3e68063149e035400c406382061a5425784ab00c504be010876915c1046ea888ac682271fa43694107822a472a06fc5331ab5006600c8683043612bc25584ad125d036e27085330b6239aa063c68f0b76087c29986a7030203bc3368119023e174401640898b6235aa031c1c71aa220d430440198032209c081403788ca5282014c87103fd006600c8b2b00422c641998ae08043031c4168b208033288400c803700520084081882d15c100860638b2100c64a5c57580db0112271406d8b050d2a4a5c06084a9095e12ac25685a90a96242c487892b11be248c577821d0bba06e43da87bd0042101451840898d2a030425484af095612b44dd8afd0b52152c485892b11be180c10e81b902b1018e03180c7026e068c0d0817f01b61a540b9817d095212bc25585df123e24ac64e87cd105a209c51d894515cd018e0d081a302fe031c044806316022bf434a8113104e0874585826f1481022606389c10ec604ba031c0c7014e036c25784ad0d2a16a40318089043a2a22044c827035d018e0cf8192805300dc00c802915d6487411d933d084e109407080d700c6022406dc0c70cea037a044c0c1018e12a425784ad01122c045258a6f043a1a743b888df12161542044c0c1095e12b434a81a7043a20b446f890b020d01b60e781d9011d018e0cc811500da0922014c019006e036c014866f0c8a192c33a91e100c500a60148195033e05fc25484af095a04fc2ef891f124a24a449589111092022406080e7023629040a08a2a8237039c06b80c1018e045403693f9034e041c08d8b00811306840ca819f02fe031c0dd8a4b154602240b887bd1586081c1cc898d15b506ee0ca819f09562bbc0dc8171105a209c51d81af8ec629520b8c115139504fe0638b0d148a045498b813e8053031c0148b0d148a05c494b817d905a2b520b8c0e101ae05c40d34029818e00a45808a4b02fa038406b811b02e22b6a0bec0c7095212bca758237154611943de8a6f024317744c48b548237031c25484ad0182038406b80e700da29bc0908771151a154469b9502805305f434a84af0956069ca7581af125a180c0dc8029023506be25484af124217743de882d152d069e07080d7023601b4091417d895212bc25584ad27fa4a5c32980c101c2035c0738171145629043b88551121624ac64e88270f9a4a1c52a417180da008206dc019006e1a7410e80c7095212bc25680db23c253ac4db866f0182237c485840f020e20b453781411601041e25484ad14c6050456840db8d3a0874031867502e6041c22f81c702e2036ca498a9282e3117c9268abc80c7031c58680db154500de00c80c70d1e05c44d994d101d2478447a8421032a00dc0be8a4b00c62c34551821d01b505f60be811b905a28ea01bc23d084a04541248b1103a600dc036411582360452044d51b0112045608a802c82fb1a540b9c21d105a05ca0b8c0190c7205c40be81a7148a1084416819315a9069e0b8817d0d2a44fc210882d095212ac0d380db0f7a38b47198e470e1a51120d3ca971462064e241806682fb05c410e86950d1e19d408381c7227e20b40b9845f249a4ff455e817f022505ce56a80db152d05c60638137826e2702031c68f018e1a6c34e8b2714964c5c2998421098e018a09bc0c7014d036e25484af095a19ec3de80da822712a425784ad0ce204da00cc01913dd022608d95188033044c0df801913f2))))) (q (q (q (ReplayFast.packedGroup 6 0xae63b890628557117ca44426fa9ba00320f7c1ed18d9061e0c180ab030e05f461081bf03de1b3c629877120c654440f441ef8156060c0c3817d037e1a643398bef0556169466d951103de221431b826e85571a644048acd130e11e423a8c9f18fa32f45648e5e830f41d405581870d2a19cc15582b910ee21ec4328923127e1ad42d28c25179a0ecc31b8c2c8557061c19f81410b4a06fc34a86730d5a544494381ef0f9a2214443886510860aac574811b195a18dc652433f8ce61a5435a9511067d0c0e33986b5127e21944c38a8118910aae4c78bd3192d07be90d89a108f22f620c3c4851862061c1c78877238e54440f74187986200341b49133238607bc99a818683df1a6490d8cd08253062409441838d660bdc0c185a929ba08620c1c6b305ee060c22f8239015604fc0df8673159a11e423e8ed3191d060e055813f0d2e060c0f78201104e0e1c7778c6683df08e435982f703de0a9622d94928517115c1a941ef837e19cc0f785a50b520a3410c82010516209c6598969191d07be33986b5159a24fc23e8865060630020c1c239015604fc0df86b305ee1a5c339913303de03540c185a904320da410086b305ee470c23489a1110a26144328431085e101c22e81bf0ce60c2a0c1c6b305ee117411c8183054a0da410c41ef847207bc100c827180107be413835483072b342348e0523862b3423e82aa80c30eac746403383fe0804019818300c207bc26d43d59262193c30243d1838206fc60b43cf83821f4c8f443cba40a47a21dcc7d317450ede23c8b968767086c2a043ab8b5249021d2c7bd21650e7e49f8865073b36e41cdc17f11310e660e0839387ce1a4a155c6b5159a0aac23a8bea854f0a9c795405788ca039c02b41cf839e2f840c68bf680af4c8c98b899f00ae08da0cfc68d047e067c2fd438f97fa2a0463142ab927e21945e982ab18290e1e66b8d511871027e08f809f02d10e0e53982f6815702ac0f686b305ee3c8c0554373904e319a1adc7711811047659c80d11689045e08b811d00590a2e2008361051602bc644435982fe52f21abc699141d0cfe49e893f238e219490d830e86072f4c5408c4a855724f449f91c710ca486c5e98c9881570aac19980ab020b209c64740ab85560ccc4138cff067e03b441382ab060608640828c390d5602ac6334105932e319a055c10501550d5634c8cb319ae062491c435395020344430433fa9ba0aaa185c4591ebe24dc0bf80c1074e3f54185433b843621fc8c543398b4a2b32198c6d303610ca606689a486431b3c00b431f87b6109c250431b86d63b1204ec09d02d90c6608f9222862748b4182430f931e2a04626430596822a045ac43038b522e2a082c10102090ae66048a8117990aae41682b8817f286405f40b7881602da153c2ab02620a9a13cc45104f10bf623094c685f7202c2e5413388ee04ca17bc2730ec90bae076800c8297142c0a5414188b60502174c49112f90b9e1f2929485cb11243354133838204ca171c45518150b8633b86b485af1c7c3c442d388d626aa15cccdd057218b4165c5a519b50af60c48f5e83df07bc48242b9905a09cc33a82b9175e30841a18469245e2e9c0de8acc857329cc13942b38316326a155cc7d0696314a020c5cf0f8e0102153cc47069e310214bc2c1058e0124059400380060a5c21e4235870608d2152c1a918f22b3214fc75d0e561e8214dc70707550a661c9925c852f1d9c5b84295896247b2148c80f1ee90a364138cf48513209c683428783ee3cf2142c6cd20150a0ea3c830883531a640d48232850352d492b427d8372044a132c30b0e160c12076c0ed25720992076c36504c902fe01680ed017d09e61b881891e2509961328277905a2dca139c82d04ed0996416827714e618b433a826503da09ca13bc82719d509ce61082730d3206a2139cc7d04663082137c86504d32fbc6718a6b175d099e65c8cb7097632d2132c5ab19b5098e3aa8d2e84bf097c13184ed11a9098e88284fb1ed5097e87b90fb09ea3da212dc465236509661a68ba084ab1ddc3ba804084a322f4550424d9f4619a45ad9180849711c423d8c6e83b71b343e541d183b60742076c0dd01d9092603a87b2847702cc92f806f049507460e8802c8473209c61c42359432110a10cc8271715085618283090dfe51da109c827178106ce00e80110365084611981091bc9083e29b94c4841b007427340ed81da00b2105c7db00d507363d6817b0ba9014e0e6819500a50826228822e840f1b449a1417383c2339a006c1730c7e00320b9cd09105a05ca0f1c46523b905ce0f181731a11078e6738d0903c6003409f8413170e12143b180a717fa484461886991916318c6fa8205a66a0bd20f1cd09001a04fc0c9c413090637344bd80692292019a0abc15704861f3444491c70e3222cc47287850325055e23783e9037a090c4448887238e22cc46488e502ad03d607286a509223694411400d977a003407a81ed03c100663c6896303c5003600681ad02b1003e00c800e83df006441f41e380321b2a0a4c0191075003607a8b8702b200342268cf91916362c236834d10ca20a44738d0b092e1f941f48cd0801b05242268c31191611e40848829069a342c3f2800d131d05260a481e19052342a0a4c7e517fa124440486a50d120394476857f262d03d65de814901ea) (ReplayFast.packedGroup 6 0x4f2189c2b50751090e10e81bd025e090c18b8315118d07ee0fd91f4860b11bc19a42fb9c7a0bda05ec2211012124407f8945262e02f499142e586e211cc8028578824f1a0c093411586d6045216fcb9905ed095662882fb04a9045608a8ce885bb14cc345924325a2495a16dc5b50a7609ec0b3411599620bdc1a3836706c2045499180ff128a38f40dc87850f9a31d46328c8d19a60b3447788cb11663032063c68f018d045617b951106ce0d8408a40bd817a0f4a168c07f03cd045608a8c3482a7054c98b429b8d360f3a14ac4271a850a0e34d81330fa607041e5425985ba0b7c16d8fbd21de106c85840c7818e23da0e9c4cb0ae1063e08088d882e3536497240c78d4e03a410f85330b6a031c2594115843a063a05fc0e7022a05c40e980be822f11940f180e7046e09640ca811684f7047c016418f991a3194658818f19a502de2068367015a02da12fc465015a078c0738237047e0654016811f06ce059205bc0b71a550966056836102c9065e0cb81a50059091e1b3826d08120a5211fc2d10a7505263f28304813b047c04e410b88c634cc0cd808f0479033e10e818f0ee20d24166844d08da221444588a7130a20dc1728ed71db62d541ba810d0216033c37d8149112a09aa0e2c8471c1e07120d3c0d11d962a020c7c46d07ca0dc4387806082772e3c5d6818f174902ce5df8bb7016604ec3678b9f0ee2091c59b80cd047e2e6c0d3868908be36547fb81090c922e82123cb9f0ee218ec3198bb5177212ec87e94e3287249447e341a781f63f1c0d380cd01962e320d3cb2f01a22cc209dcbb729ba117459b81a70d124804a428091026e528c5cd8bc117420424a498629000e2ef40f487d3038e00047f092170c7618cc2c28bb50276295c3fc825e834f537459b845d172a032c1238b9b09062cd408084a3068e069c2d3863b1769091ea6e8b37172a3a3443b91c708ba091c5e088471da62e82123cb37180a528c5d08d5f0fc62ef211fc0911bb904de60286a30aa6202410f8689026e4d942be860c81670b0c5df8baf176e1f9411f8b9b060a2e545cc8b371b1621f445480b3173e07140f68ba081671f941828b95176e2e6459b8d8b10ca239c2488bab08d611344d7825912f6125c1f183e5175201a413d875311560b146b780470c7602ca11fcbb7047e1b3c5cf87710fca18a41208bab06722ef211fc7e5175611ac5db867f05062cdc0f68259174204243148bbd0d3a354401e88851752219449084611b162e54344863b176a169c12380c1047e35940bf829b17710a0e3f28bab176e19fc22694a9172a0cfc5d08313043a11ac44291c710ca2394117822d018205fc1a9849705062ea41b88f03025e2ee40e3862517790d4e1f2828317510cfea548b950fca2eac351848f059e0d74a8394ff0f2e20845de805f0f9a3544696888517522194230827b20de08ba19cc1e9038e418a14dc5c30976177a141c46106ce09b48f68621050610dc14d43139aa20c4a182c0ff14e61a2418243138c522ef2161cbc110522eba12ec129030e00cc13882c3198e09740a08ca884bb09c40a18c290d32097408d430f88be524a182c6b10922202498b859111d904a6019812904e320b466e412984e20c1435980ab29ba056433a8187006638f46548cc707ce07040944305830e050435980ab29ba056433a80330586067c18280330586331a182cca907ce04a60948bf486070f9c09442c3aa22061a094c12917a509c60a08186833f07040df8c1a830f00cc0c1c82719fd027e23e83b8806720b4019408187d6111c24b4061889211b41c640338066018404f8187015605f4040818318a5061e35982f70b522e6413b41838ee2089c35982f71c7a263c0e089450f9a1a5407f86b11012088433986b5127a24fc495890d23d21814671864d0b821a342a7866d018216445884081815601840be809f044e1acc17b80331c7a263c0e080ff128a1ccc3e686950d622024110867300ae119413b85a90d6a24f449f89411256243430d91e90c0a338c32685c10d1a19b43b0859100be0204392875304e2067c0bf896b068207fc1f182c4813f018433980ab02fa1a545f7809f18a62a0443b887b10ca248c49f86b50b4a336c1d9863719c5027e01980610d660bdc4a287cd015605f471e8bef197a070404f826919c621dc4958ae8813f1acc17b8e3d197a05f40e08393193e1a5433987c9073e1ad42d280998c6e336a030c0331de6018401986730156027c0c18695013216a4253830524a62d0443b887b12460ecc31b8b84813338f434a89450f9a03fc3588809044219cc35986b5127a24fc4958865121a0c3c0e086070c0a2ba432685c10b8e129c07d83130a96104404c85bf0afa19b431b869081333f6459d87f507ce3f6c7ee883112e202620c1c4a70019027e83a80618066060c055813f0d2a0804030809e830716a42538218813f227c1814061840202ac09f8695006619cc45a8061043100ce0c18187066e308410e80ab02fa06fc34a867315ba027c62984572a2232f46a88475110a221c19c861b1086336c0f6863718fa338c16685c323d22bbc41b8c950faa0ed42988032813f060c0c38337184202ac0be81bf0d2a19cc2329511197a11d419c8acd19b6168c2d4827703da1f84073875506ce02bc04f9223058e0b0c1f18c9f036e0d5c0bf8d8119c5)) (q (ReplayFast.packedGroup 6 0x40c64f87c504f5040e7af817f081a040c230806914d210bc18540778d660b7a036c6b305ee544400f86b305ee01b41c68ba7038e068433b8475159a168c22c8d51110a2194116817f04aa1fec0608077043620b463e82cd106e0dbc1b88c9f081a1f8405682f902d201a408f842524460e9c3ff82c680ef1acc17b951104aa007c35982f700da2e9c1558353059a0e340d084590cee35444428865045a05fc3fd80c1238e24f444488b308ea097c13880ad082a0d1c34a86b50b46059c10b810100ee0cac35687e10a6630cc96d42ab803e0e340d083470f8a00f413dc63919c5097e1c686b305ee2a0443b91c71aa254445d34255905a314a0d0c82d17dd057e09d80c705650566130941b1e1e0bba063c189031a2fb205ecd51038e0874223803d07ca0dc4097408b83820c0a036c067070a02f200fc6b300da03a4a6882f7003e031c045401f803e01b4a6880ed0d660bdc13d80390bfa05641c68675105a31f464f8ce3031a1ef41db4159a64638f447a810f933e4b22036c01f066a007c019848506d6484a019c271006603b200fc01f081e09ca00fc01f0ec609ec12f94eb169601b44db81a10c8205642069007105a1b3c1388ce318a6095466d8771097646340aa816102be1f848069169042e0c5c087915884bf18e4320882d193e336c155825f18a50aae1388ce30b8619cc25d81218f7a048213dc1ed055609ca12ac2cb19b9092e1bc802c818f1ab407585b50d16314406389c90eea0b7402f934f0f36024c12a84390659065e1258c7f08e632fa0cac0230812065c17e416582ca065406cc0d904f5069e338835c80af11540d34037806e015a194c0ed177d0b86204835485b719f474f423f8cf60e92063c68b018d00e61c2803881570e14055418783e2061a019c53d0065036606c823e825307c4094412f88e604ba06bc5191379022e35685330d1616d4063808b01ad02561b8898e803f21ac21488f5032a108407489b30b6a14ec16d8095003d0b762da808a851f0dc46f88d5084630b34118428786e211cc19d4193849e064a063c2230b9a031a102c2051abd01b61fa806c85031d4c6a5427d86522f1c60341a58b560692134c385007206dc0f68272811314cc04441a5834a0b8212ec28f0e9e0b1a117c7ff0751074e0fa8286836f116ca704039836e084c0a0803883a31b4436687f0836f019c01c83530156050412e84070d2a08e423c81bf036e534410081d10f9208ba045c68b0a66047c08c808b03a600b2117c40708b60dac8e1842f074e08ae0bf8f5e83a306fc33b8acd0b4626844438843110a2484432825d0bfa1acc14485c317462bbc74f818b04561f3426b87b50bbe030440384b90c861d3489792e10ae506de0a081b70471070e4138cd6836f086408484791342471c49e888710862224459888510ca06fc3ee8373059a0d2c17a8325040206dc0e182891aca18dc060828d011a08420e1c21d0d2a19c4577835d264e0f046aa41b7837e11e45d188390512191c31b82e30519031e40486ad0b3d00e6055835300ce00e4076838d08f220b41c689a1110a21940df825d018e2fbc13487c90739031e490838d043a1a545a580f30d1e0dec33a817f159a168c67185c3192a177c29694b8807302ac1a9806701da031c1c68479037e26844428865105a09cc404838d04ba2fbc33a8459045a08bc566817f0182168c13487c90cc61ab416e80390321031e07680c704e503b64168bae819f033c6a840c7871a118c5a59511105a06fc12e85fd03d2031c1b682a720ad031e0df84791342222c10e82270d2a23dc0bf81b7131e338c629845717460b341da84228157031c055800d08b6209c6858407090a0dac24f40d785ba167204dc183227e0802047c379034253ac06b80e1011e074404d8216815718bc063828101da0d4c3128333051202ac23c83330426534434c88270402070c0c58cd704fa3d7a076c0c701da0d4a0a6c34b25c903b619980ed015611e434c8213043237d4084837311120b341a588b306561e1406d828d0b560532140c0c700ce0ccc11c401f8d1e007c074828085c716ac0d440c786a6019c0be82e3105a09cc1c68699068610cc40484c308d248bc65e8ce3018e2fbc0e1838e818f0e34063838f8c5e2eba063c2730686202447c922f197a1e1423483ff111222cc06380ed16e60a9c629810925c90e364168c20818f118c063438781d647b21aec5ab0d690d5605694be80db0684a75806d11c50d4e6368159817e0504082406780ce31b40338105028205620d2d20705e902fe4168c7c80cf019c253815880cf02fc033882d0672064c64f40cb8196032462240bf817e0d4c83a815980ce04f64168c9e817f019c5b480671752019c416835306aa12441a186b3025207540ac8be3189219dc34a81a501920bd43b3887d10f621944318923127e04f435a85a3194a02fc2998d6b19590d560a18c9e86a7019c19cc827196504f609e863083ab0d2c624413d8b562da2033c339092226040338339027a0d4a033c33906a64a2c1a9833906da07544bd84910f5e019a1a9c33909221ac473c932300d247240ba82f8867f0a6c5c24339913e09ca19ac18704250c561a581a4829f02342d5814e817f062c4079512817b119c05e4037806e2d440f181950caa02fa171c62f0155069616682e2827b12440348103034a) (q (ReplayFast.packedGroup 6 0x2f8c0be8caf0cfa528c624918b10ee471c6a88817192d05f600f8cb102d218ac5d441698d3e01dc5f18169195a062c6dc8877238e18f429a8e2f1bea32bc0dc8c970eb631b20a3d201290a03040bf8147068e12941f1820280ef007c658862900ee32cc0be81839052327a0bec01f029e2ea403b8cb308fa32bc4d08887108632c422f9493192e0a6c3198cac82e318a4657415787d206f4237834d0212055a03bc01f19621a2403b949d16d101de00f8cb1026e327c0a78ba90fca325c1f481bd089a11bc03b8caf2a0e31b41a6810917f501de00f8169195a32c409b8c9f029e2ea43f28c9707d211342378077174631b43e6812882d3007c3198cb082cf007c3148cb0829f007c31f8cb0828720a467a413f9d824b5209ec5df1ace1772096c44b271a3aa2082c1050253123ca294105841653fa081c07509cd03be098809481db1a2469940db8b6a036a06fc01f0c7e2ffc6848639003e32c43098d0481b702b44ce40d5897643f205fc561287100be00f802e8163007c65840ab905230e2053c01f1869026e00f8c8c813318fc04440958c7e022e00f84448113007c5c44077869a11b46bc8d5e80db007c0534067803e341201ec01f19d100ce1e2801f807a09cc00f803d0066019c1c6401f807a09cc416806d007a00cc09e8269003e16ac03b401f807a007c13b406d803e00f413b80330cea06a4044403d807a01b4045889f0471022e01e806d080e007c10c803304d2022c06a83530cea0b8c146836504c5022e01e806d06e606dc00f803d00da0864134803301560d4c1028997013501b60a0803d807a00cc19c8c1300cf03fc3cf8066807b00cc19c907500660ce40448033067201b401e81d510e6022a044c1ed06a501b60198c48807b00cc00f8b68806700cc139803d0066084c0c3806d0822263411c869901120dcc1bd81af02fe48e40e14089806601b4208898d0472007c10c845f1da6041411988870c3622244598479021200f410981870d1e0e1416c82cd0696022c192878504fe02242d185ab051a14cc06d875501de04fc1c581bf058a02141088c3f03f90226019806d0822263411c845f1da6041400f80ed043101b6019803d042608040368239011204141af8ed3085219dc01989fb025a06e44af830303850226019801f0432080401e821325760dcc06485d310f6248c43e8863030e0c541a58767029e0a340448289003e08fc316800c80db00f401982130402174c43b91c7003e086411983ff020a10740e1403d8066007c10c8413007a2baca7b898d0512120411c81050d3208cc8e3893d034e1904146403d896a00cca4f83470402114433b801f0432104c082806d0906075c74b813f08ba0dcc16680c905ea21dc43e88651cb61abc45788a9127e070c8e582ed007a11cc0808261051a0c9413f80b080db00cc11c86990cee007c10c81051bea22148e38865127a1fdc17a82091e06060c1b980c105120bac01e80df0519014e8af8e66807b1a541ae403383da007c03686b300660e0c00689450f9a38f401e832904ee02fc029834d024a31a2029c06d017e1acc036803d0652007c0198383001a25143e68e3d04ee32f41b881c107ce11cc0b38d3119c6233443a90c3013100ce0f6806d017e01b41c6821d0d66007c01e8329006609dc1198479110a222c43285d3034246ec12a844f059a108ca888371174d00f61c28809007a02543588945092238f4081822108ca39e40f180530469040e036801f007a0bac0d0882d0c2609ea04ac1ed00da0e3400f82770cea20b463e82e300ef190466d403d83da00f471e806d18d20dc407f878504aa113c00f836d054e20b463e8473059a4c5c710818e807b01b41c69511174e07b40368255003e09dc153803d001a23e43c2808b017d00f623a8371043a01b46a8803d110a401463e406da0ea07b404a806d128a1f3471e81430666007c00681690d2a05c40948077020611cc1cc81c107ce34c45eb82e507aa233203bc695189a263c63b83150c2606943b380770112330a0b8cb95173e2e8410b8baa82d3007c5a08b3707322dba04ac19300db41d40f6806c811708cc084847902e101b60458333003e01b40068763044e08b44c78411066607a434a86ad250e1f340b4811b174202545cf41699736302460781c107ce37e4172408b861e01b683a81ed00da007c199800d045a19d4a88808b02d22f32045c08b17ae02545ed408b811625a41028b9e80db07b400f8333001a08b433a84532a2201b460e8bcd181205f4607406d8c7209c404a806d17b509c66268c610f8a2f5a04ac233110a11e410e8205012a401212fc07103cd08b683a81ed003e2d8c5a78333170e2d641668479089e08b4a888b6e845b0874147421788a2086c17a82cd203905f6166828681db19d40d4401fa9ba007c35982f702fa541c07680ab027903b641686b3003e05f41c1838d05ee48bc5d3821701da0d5c3128ce2842f007c317817c803f537400f827282d32e6c1cc8c1c82cf52cc574401f83da537400f410397420e645ed408b8cee2e8463b808b06a501de33b8bb901163332036cc0f18ee0d4c3e28c868073109c8f9401f803e0684036803901da19dc359882d18fa327c0458969197a0bec1c6406d8d660bdca888077071a2e9c0e3801f034219dc23a8d51110a2614432806d0d660bdc34a882d06ce) (ReplayFast.packedGroup 6 0x3bcc5fa81130166068c43d89230c6633dc3de823f019233e4a8e8cc6835706ac0e180428393129c01041c3822a33740c781c3250606e409b8bf50d06044c05981c90606331a0e4ce3d0387063c08a8cdd026e2fd460287cd022602cc61481ab0086068c43b88c50f061f9466341ab822a050466e41158392070c642811517ea044c05981b70042063c0a487e5035630a20e1c1c9037633e408a8bf5043e044c05981b70042063c404848f089a04a43e687e50292331c61483e91dfe34b4182836f00860d3c8f280768357055c66341158376044c059818f19f2070c614846f022a06aa0e1c1c3039320a467f41c399f2044c059818f0fca251466387cd08d607040e1804301a71a0c06941c3831e1f9466381b70042044c05983e9075a317c2258cf903824a4467b87c9073633820dbc18f035606dc4148cff022602cc7548877238e06ec67c91c1173230a20ddc629031d06de5fa882919fe53040c741ab8c6633da089c63f031d02f63148cf8813316e40104091808606345fc4021811206b40448021169e02445b98829171629cc5c38633170a170c5c180f5168218ec5bf863f0976044459b4091817a010c04c8b3700422d3c0448633170a02445b794932a3a11745c38b59100206b494d4091817a010c0448021169e18cc5c287bd1de62d0404c8b3704f22304489823f012102f6010889f169d00860108099166d00860108089036e2e1c0898b7310522e2c3f28b6f1a5a02f43e6812916c5044e0db8b870d3a00840448113171630143e6811b0375044e0db8b87004211f40898b410d063802089c1b7170e0084044845f29262dbc14181c88173090c0ca40218112010c31f8020812318a45c34021836e2cdc5c3802116e611bc044882917161f943198b6f170a0fa408a8b4101220772010c113011218fc59b81b9080e09040a081c3036e2e2c5c381e90a6a11fc05c837700422214a6a87b5170a248416d8b40822705045c5847d0d3e101c0448099166e044c29a81b7110e2e1c42181d516825354a42847f03560cfc5b741d581123d7c0c581c98c662e12089c1bd037e2dbc0898b8683871f34044863f037209040a08b8b08fa1a7c2038b37036e2e1c0f48ba308fe2e14a6a802104562d020ddc7e516dd06de3148088833b18fc05940c986e2356433e819d036e527c1a3949b019a01dc23980c9046106de781887b117e09e42db8bbc833b18a4036409fa9fa052203bcc63032618fc31d8633173e316463081b7181206ec5eb8193013e05fc0c680ed00ed027e34e81bf0b8606ec5eb809f18a6470444388430c06186c442892103fa13bc0ce409f8326117c09b949318ce027c62641bb822a11f423c8c6703da31020dbc1930c7e318c0db8bd71de6314c414814918cd06de0c9863318c2170c31d8c590c7e2e7c33e818b1b7221ec30d89230bbe12ec62f81b716b202340fe81b903824a0c6268c530fca20a463341b798f6064a0d7c69f08fa39f41224195837a0b9a0c1c45529a60bca0b8c35f019a026a0b2c5b30d0e083c47f413da2be4fa406241218d9a3152066c36b06ca0d7c1a38b63188206b4642816502e200342088633190e033431d8c80819b170c33f80cd0a9a12ec48789150242248c456804305e2098409e4171835a321406686230c4e321c640854d122a2444456898b05e22d540e482610f6a010c208924a82cf1a1ca62416598821dc46424155810e3d3c0fc9012829f319c3b88cfe81c70d6c61440db97ae1dc45fa40d9837e070460e40b79b7a347c0f98dea814343bc7b881f9205102763178367029e037c1b380ad0c5e059420a80db08c219041368d2b0a7e206c5598215016e038c3bc809d02aa028435682f6813b05b404e819501b1059620a83690949053e0f180ad01ce11940b28236829b00cc17b40b5884e39a2058c8150e3e02c43eb86c90d8225cc16b40b18e3e25dc49a896312a24eac16b409182fe03b2021c0b10c6632b405a8cb30086304c058814d0122060a0a6ccad016a32cc0a78ba902ce32bc058804318261a945f1818b029a2da4535887710f618ec495861b194a0a6c0468c9703fa122471a414d8086304c05a8cb31052053205ac043182605c40988043182602c407f8e3d092220240a78ba902ce1a949918e79239205d405a8be3031618ec01d8ca5011a3cf205ac6a50d1203942be80b482e32e645b4414d894e327a08ac69d037e06ea021c0b102e2045464f8043105232ca021c69d00862da408a8c9f00ee2f8c05886a3029a22144328d8b19524ec403b8be3110a21946c58ca90b6602c20a6c04316d237d40f74043822a327c237807717c602c40a68ba902ce32bc4d0888510ca3aa40218cac829b01dc058862b01bd045603b8be3029a2da408a8c49035e12941a3836318da0b3462480b1035a32a443c828a835f06dc0d78cb2836f02c43fe8c04835f02c431487fd07fa32bc00087d3192d04560a68b6906d24ae200fc01f022902ce00f80b28353007c4c841a7803e2c720d2c01f1a11068600f8bbe8327007c632418f803e33f20c3c01f17fd05f600f8cd282d3007c679414d803e32c40b48cb30aa61e140a690751891053603b8be30d06462c43b88af03da31b423c8109029905a600f8cb102d22ea431a8cad030e05f4636418780ee2f8c0b48ba9108e221443289fd293631220beccad00ee)))) (q (q (ReplayFast.packedGroup 6 0x1f943148c1903d2007ca5481b70d9e0ae403b4025804a18a400687e5198625148dd809f0f9a010c8f78124804b1134314800d184a1f9466183e909260c143968347020a47bc07982cf08ca099200fc0f5003e07b4640401f8fca330c61281570041003e03291d302bd002601982f7001207b404d4009807a0024053801f05ed00260078447029a05f4235800903420f9c1b880b8803f007c0a6817d007a11ac0078009034200941a68021070625140d280370f9a07040698186804b00f400f8089011605340be846b001e00240d08037024e061a00fc14d02fa00f4235800f070a00240d0819306920654053801f05ee01b40108383024e061c99188f500b2043a00fc03d03260d24007838500da00840d486cf0391003e02180c90086003c01e801f034a0bdc0a6817d001206840e083e9004a0dbc217803f005201a43e38027014e07a477f90910f9a203c0fd908e804f064c0a6817d001206840d281c107d211ac35889450f9a0f1c01388c9013623a40304029829a05f400481a1007a0fa400f81a505ee00941b7842f007e10dc21381c1005200ba01fc14d02fa03fc40f812b014d00be017802106ce10dc49d838726ed00a6017802106ce00240d082651156039c0bf8ce1030d009617b8025091e196c01f806b117a00a201fc03d003e069417b814d02fa00240d081c107d203fc7674029807a007c0d282f7004a123c32d814d02fa00240d081c107d201ac3e38029128a07ec0f4908f101e4242014c03d003e069417b814d02fa00240d081c107d220647678027805e009a012c03d003e069417b8809029a05f400481a107d2026c01288e5238e22bc46291c1014e088424880ff128a196c399825103260d241744025813605340be80090342007c0d281c1007a0fa4030819317a2118413687b50f920e8c033817f0cf600a4a89401f805e008401e844d029a05f400481a107d211ac17b801f092e541c1a3834311f2026c217843100c2064c45e826d23da46fc0759376803f0bdc354803d089a05340be800903420fa447288e711d2219430d8089014e06f4a83809b063a0dbc2e787e30c4a019c754818708c607fc0bf8e5501262072007c40b0085002620a805700da00840048361013500260a6817d00be00f4036802100ae0d9c0c9801f03c6069c5cc80a70012061c01f808f017a033c0d24009843601b4010805700be0d9c1888193059a05340be803d08d6115c00f8385068e078c0f881a70012009402088770c5e06940e38d51110a199c41b810d06ea0ed475a800e804b064c05e81a9004901060a6817d11ae0ec408b4009859a05340be846b08ae202453f8497036e239447385b5238e0efc43288a71aa204046dc8937034a453c00481810f7605fc060879b02b201041d4405f80ae01b4010801f0282078a02bc06d03c6008406f804300ae123c056828100d1015ea4f803d004203540c3809d015a038415f826101be010c170819301360b3402b81b703c605340be85330b6a04bc05682c70e5e1ab415f82750f5e322402f859d0232047c12580c280bf1e54049805f0b9e4584129412f8042527c01e80d5030e027405680e1057e098406f804305c2064c04d82cd00ae06dc2da853303c61ab413a87af0b32165c08c811f0f2a024c016805f0f860e02070c021293e00f406a818701c202b405380df008605340be81e3050204bc43b91c71aa2069447c85cf012504be0a68db9126e05fc0608247032603440db92150d5a14cc2da87e10632166208bc09b029a05f48e388af077e35441938101079a0692070cb9903c502760f18b9903c6027424780e1293e029c06f8043029a05f401e846b015a0974140865b2a0e01ac16a81a518460cf40e38d4f0f9a0f2204ed49f013a00f2070d49f092a00f204ec09b0692027206ac0df008626dc5a5803f29d6019c05e81a90d9e03843208169099e035206fd49f03c62e6405380df029a05f4a4f803d07ca435206fc0df030e00f40a6817d07ca0dc41c2844d08d6045c0e381aa822f05340be81171aa206aa08bce27029a05f4442812f106e026c12c811681bf0e14113862f01bd078e045840f05ed027604e8192835718bc0d24027804e00820a6c1ef080201b4010801f029a38f425282f6829b053405381ef00da008400f80430802122c91781a50d3a06ac0f188eb14f2026c0d0818708f206fc15e41ef854a06aa08bc1170325068e82e81f32045067e0d1819f1989078e1fc848106c61274214848683131a1c29986ea82bf1c8c9c540c782be031c5ee40918086062404841dd8d0a4b1204bc689012e36620ebd16f22ee13bc7c441d5a07e07d484a408980da022425383828393007c86f41338266093433485868377418c0dd8f7083872d7c05b41bb83e640a20dcd06103e6409a0d5d51105ed068e0cf81bd184d063e1cb80428267093409984f909d63e72099cf9309e6460a08ac65520ed044e3438ae317961974a5b40c980da246c01040bd831e044c059811519ba06ac67f80bd08b606ec67c80c9185211f4a498cc70fa618cc5d18cf68193045466e889f017b063c08980b30192045466e81b9250630a40df80bc819306ac67f80c918521a7c23e8043022a337408980b3031e0af45fa845f0a6a221c46480bd035633fc08a8cdd022602cc0999493198d0326021811519ba07240c7811519ba) (q (ReplayFast.packedGroup 6 0x39c7c5415da2de3e24079917a822f3e1406591708217443c0dc80df0c2e4412076c0eb21f5021e84f80eb212d01de344810a806f0024043803700ee036e34493b702c2485a01bc0db001218ec3198367010e025c36780af006e06fc2fe809f01da07c4831802b1a36493c05040ed815e07c404f800901da22c40cd906305a204b206dc0090c7618cc1b38087012e1b3c0ae816311064edc03b911121fa039c15d911880ef025c01b85fd015e0d9c0be80db238201dc4428865150202f2074c805045d021e012836b068e02bc01b800901d218cc0438bee81d3113418283eb0085021e1b580af010e06fc34e80091ebe36e423e847510f603a4491823f19ca1f9465c40e9815e0dac1b3800917ba310c65084550fca024c6488c9b24364cd47534037806e027c5e68367013e045c07480e3015e010c4008093185903a60748008822f027c1b58c21006e027c0048bcd0d124edc0b09365015500de08b80af06d6116404f80090c6630b401b80ab0fca2e9a0a3c0d52135045e04f836b18410296343811711fe02940cc40e98b7a23d40748146815f02bc00440a58242004427380a481a303448cd8fa501aa463a0a9c19d0011046e08d917c825b3dc487e80d5220d046e7c680eb22e503ee37b86fd23190346068918701be3e5a068c0eb0259027e004809f015f18fc0a2409f801216e46178187017a046c00483470c66027c06882d314fe02bc1f481531052335a068c11b030e02f40688681049e0dac1a38c7d19c605f416680fa815f02bc4cd409f86ce027a057c0090c66061c05e8367015e220c190418798f6002204fc09f0011046e5cc811b18020dac4148bee8237002408d80e4830718ec004418181c23db20bec36b06ce314c3b880bc825704ac7b64175a33247fc8504169884a48f20b2d439110605ba0afc8d126d20fca0a4c14902be43ec067910482bf039c06e90f682b71a240044159a1d2439c06990ec82af45ec8b780d322ed05363d588068293440c87c80d3221d051e34386bb022a2f2c46180550219051601f8008828754344e4927102dd04f61c8904c827706f461641339f32033c7d0412fa322467406a8fa68257443c07990f8824f049c095412d9f3e033c7d2409d858e0b24559809c82573da47b780d31ed502d602280490169047e9d2811e82533d3c2ff8f6a824f049c87d80d52209049e07080f321ed04962d98008823f2acc1ee411d8c5e04e208dc0090d121a940b0815b162104668788f7303ee419208bcd0d273d043e3508008821b18cc31d94b4820b00ac8af81d882031cd48b040fb8316060a014c0fb005103fe06e80d3231d007e280801e81eb140c00f40f389f6007a077c5a7003d03ae27c801e81cf13dc00f40e189ea007a06fc4f3003d0376278801e81ab13bc00f40d389da007a067c4eb003d033626c801e819713f400f40c9810e04ea063c06502bd02e68fe8196815b18740e640a78d124ecc02391da80c330c40208bfd19a20184673409da83601b204dcfff1b390186004809b0c66018204dc00907d206f41d781f10482541c09481e90f9a026c02183030c8a046a04dc40b20b10186225800907d211d40308305025a026a030c44b00120fa40de8475014e321c04e80610486010c1b7840b08c209b41d1817f1ebe1a7404d40a787d206f4504409d801202741a4809f8c5201da04ec00908960fa423a8305025a024c04dc6291a01025e0d68008812718cc004408f8c661ae435b9422811b3bcc314830f03d100ce046801e80531b3c01480e31f8d00be017803280f701ec00f408b984206fc6734017802e02f2044c70924e1021e0f880c680f7075ca8b8f8509e645b2036c52b0266007a035c4bb003d01861b8846f07d6111c05c401f803e01b4035806117e6021c5358cee80db18cc0b4406b810e01ec652816910ee471c035806d113e3092035c06b04dd01b66a8863d00d9021e02b8bb480f705a4035805700c22fcc03d8bb30c66184c5d8407b90f6248c0b4863300d633c411f8cee80db330c3f28cf480d718a40b44061801206b403040698242081c3f8406180c2007e00f8cda80c30094779800908be1a246128b7f00c201a416c8d9512b6521c640406998b201a4a518c8080d300249008c5901ba01840128b7f1de6309409b8cf5290a117c00f88470212222444388630c3638140778cc3176a06f40a3810900d20c44344821f010a05140358dd91fc236240ba81e903ca398436d857d0c1d01ae963809700f601e482f905d20aa162c1a8906480d33fac04b905680c301841b28c5880c30024676813719ea3bcc612802516fe07140664025a9c6002200fc01f17e6112c00481430fca330c03086330c5218fc677800d006e2ed200fc143001218fc030801f004a2ed200fc143001218fc00f80b280c30024319800900d201840a180090fca330c03594a90c7e052462c8bb5184a11241f4830480d7050c67780090fca330c5f9844b006e01b2030c061001232041a4844d18b218cca548cef00d601b631f8bb480d72fcc004882919ea1f94661803700d318a467840678b720022030c1ed0285017e311800880b316cc0b2939f027a28f202bc63f001101063148008807f06b4059403d900e0abc925403783820fa49484033967a48b45ef402f81962d4a014c27d023a2d32013c08703a6055200fc0f50c7e) (ReplayFast.packedGroup 6 0x435a052c0a5019e039c8bc409d80ce00dc04e40a5a2e203748b640a182a206a204cc099019e03ac7c040999efe037c8b24083a04a07e4875400b80163dc4041809880bf001403980bf281e01542f885610aaa035c0e486d100be05dc05285d48133441c07091188107020c005812c81074cbc02b88050142051203fc703024a1332031c073017e19b40eb87ef0da2133202fc05502ee476c867403580e601fc0f181fb03e205ea005cf71001612e400780350066054a01ac0351ee2002c0759110801f017409294c4801739040ba800f001604940b38533021e01740c886110239002e0ba800b001f3c5476c87030105002e0ba8e41001615ec87e819d1c82018c3c585850b062acc09c80c10376031a005c00b001e05d48c98fef2132015c05981f7100a046a005c10f001e05d4720805f0132069c419800b021602e204cce41027202644dc405f8f1605d42c7858d00be2acc09c80c10bde503c063d14d202246ac8ae91ad209e031c8ea829280bf003c0ba84e323fe017ca0780b90016413c0f990a682eb05d4007c00f1f29018e031810f0af6491a0ddc10f0af617a2007c00f0c2e0794a0781bb01710796007860b1a8239040c4400f9a8239040f28ab31efa3504720878b281e04e47bc8f4b013217bc2f1810f0b263eac3368f3905261634446800f1f5105d672080cb21fa07b40f78ab303d61e2ca078139013217bc2f181fb209607cc0ba41fb821e15ec0e441758196135c7208f0522b642dc8d481750b260a4c39a900f111a469c8e98b8083d739040f541ef83da032c30b81ef024a44420f7d40f037507b60658e410172049478281ed0c1606220f6ce41017207ae0928f0503cb04742f18188823b005c0c4805109a61b44366820d0ba902e605980b90239078e03980bf25ea15ec09281c9016602e425b41e18a42220a027c075009d077e0ef80dd01ce40f20efd047019e41020aec15d1e8d04ce0198020825f04bc09980eb01be46220eec06b0221076607080dd1e8d06f65c981bd17cd075e04c80bf0bc607220e9c4b70391034e0699026839b125486e40d3a046034c81041c98cda001621680048387417c0e1905c837b07040de8bc8838f01ac60d41c3819e416a083c1c30165011e5ab8341008e12240ef8106836f06dc87f40ff81fe071c07380cf2341071e8c380dd2329071687590ed01ce439a0dbd11501ce44720d5c1ab209106be84980dd212d06b67ab8f5301ce3d6207fd1a501fe466a053c2490e0a0054053417b82f6161491a930483574114069903e82db00dc9f180c302d90636a49847f238904f614c813c80130634004416782ce0022030c061001104360868008811b023400440a7814e0022047c08f001106a69478008834f0774004418983120022089c1130011045608a80088333066400440e581ca0022062c0c500110696246800883435214004419da53a00220cdca3d0011065e9008008828752740044121a7660022078d22b001102fe35b8008817318d400440a58c56002204cc68500110256352800880ef1aec00440738d72002202ec687001101661dd8266809f00242de8195009e48ac02c815127d228f202cc0090d0e54340a880c4809f00242de8687006e1a8402780c502a203c40c88142809f002435080750296016c0c8404d801214cc2d986870d42029402c915f1a1a04846d6401791fe0022009c573002d00160048005002618fc31984351bfa06c440482c3012236fa01ac099001100160048013000a10d421d94df0bda16e4004863f0c663b0431d88091e5e008416180331a41004e0048435002653f40a294df001253f432b91b3033618a402e863b047a01344048173009e02ac03b81bf1bda00243148005086a10ec03e8d1b03d200d44c1405d8012197c21a80731fe239e40f5404f901200840558033009e497c6904013801218cc004863b0025013e0df8dec8027002432f84350cae08f48d9804d00ce02549648ff10366004c0bf8005101a10fc405843b0c5200340278ab325f24fa427385850b660d143668739050a366405987cb00ba201c18383e3017200fe01f80208173202405580b910b9013e32b823d017e46cc033809503663cbc093880d0876199402741958dca00220c9d4ad0011061690b800882e306140044137a12a426c069909e815702ac6104131a3720022084c7df06fd030697c8011120101a60678f54807f0d1c0c98131001248040608041001a00fc0848170807f002402b818300820d9401f8131001a480409b819308be3bcca49808d000e01a40d690e080d303640ca87f500d23d744078f5a832b3a1461c4109821237946af4193801204c40c98095007d064e31d80328223170c088409f813e00820c6c629086a10cc2be808e83173b049ae4187837e06ba0bec8051ecd05be83080d320b5058e73387e682bf2acc0af405d80ba0f8206dc03702dd02f605e80db233e033c8d140db81ce034c8cc40bda326461406e918c813f03bc05e4081a2ce3e0c06a916a80c3537467394c103c100de0048633006e01041b58ce700c2010401b809f18610186004806101b6010c0578163031a0fac1a3846f010223a430d81ff037a010401b800919a21f940f04163808200dc6804061813e010401b80af06d600240b987e500c105867b480e71edd05767a480dd1e89045e0ae811701d6))) (q (ReplayFast.packedGroup 6 0x11e02080570306019c92f802b044200549cb803b091201cc05f8093055204242bf81d2805f015c059800f0306010403e8071008e497c01d86191cce01240158489024201a40a487ff0ff20aec03c82a9013e0f6485b807f016a04f40178fb280ff015c0598093012101a60c1800f0126026404680790121011e03e804100d22d5c04a804680d300dc03e8057001e00240c1809300d2026415a807f01d2048404680c921d21f6406790ea811b40ec81b80cf207101a601b807d011a436c00780090306015c0498149204a0ad403f80e9024201a2046c07d001e00240c180570126052405c82b500fe03a409084950192408c067902080ff0454050407d80fa003c036811520d6055a03ec183001e01b43ff80d1101e002a03cc7f90ffe03a409a829d02d101a624a80c880c703747aa405381ae4274065909a806304f48bf400f801e060c02080570126014c02f8063006204940598883004d00c60028073017e00ac26984cf0da21554018406380a6001403980bf001e060c020809300d212247f8930300f2018c2aa815280c700142bf806280f3060c049807e80d3014c0c1809300fe015c0c1805300ce02fc034804b047501a602981830126506c0208057058a0b24034807927ca267c95f815c80f323cc056880680d30cbc0d2405180a201540904065a4f20312029c05700a6060c032804b00aa0432032c1830126025c267405b828a06fc05540538306024c01b816500ba0612007c00f00ae0bfc0c180932836010401e403f806e0b0201ec22103d210ac21c83a31bd636f470b80a91c51003e11182210306024ca0d804100ae003c015825f03ce371c03e82c4801f015c17f800f0306024c93f803d00b602dc0a2403d802201e406284ce801f010404981831566052ca0d800f25f20b12007c1830126506c020814b156600446e382c48013060c0208093290200fc0298ab3001e3fcc0079481007e00f4004818300ca021a007c053290200fc01e800900ae01040a2818301261fe406192f90ed2003c0b88ec0801f52040d08d15001e027a032d481007a44f402b8041028a003406c81830082014c5599481007e00f40048057028a024c23f830f02be0f741eb927f036210ec1be8d1529ce062404f4053a90200fc01e913d0012015c02081450306024c032806d0ff204bc006805300d20364187833080d301a484a81471ead01a603480df01d6424a029c07b1a2a014c04681f900d1014e0fb805280cb520401f803d227a002402b8041028a060c049941b00ca1fe499780e9034234540068091011a036423f831e811b405406f8f3a80cb060c049941b290200fc01e800900ae01040a280c100aa4fb4269880700ca0c3c19b81d080cb06c494c845b1c45003e0088dc7290206640cd800f22be264c14f40538bfe07d47a2403f807e1292026c07527c62acc14b403f8306015c0048041028a024c1b282bb007e01340298065011a4e9408188070db2076a032c183012607840258198809b056c0b1403f801205c4020800d070a00f489e818300ae0d7c0bc8009055a028c15d8365054200fc0a2809300a6062c2f082f901361da493881031f62013438a8bd5013e03ec13580d9111a422c85290811fca474c03292a6813700f40048057028a060c04982f924e203cc04c81f502ce04dc07380cf213900fe01e803e811b06c404880f2807f1294150817a807b002402b80410306024c01e803f012a120c2528077094200dc02e84270076220c90482bb029100fe01581e90636497a01ec057011a00240c1804101260454252803d006e06c4041805d00ee02540f4949308ba041407880a50ae900a6810902301aa3cf2004c4a506be015c00480930082060c0148035094a00fc95f82a3100e026c056c1251429026e0c18126807f0494004800500e602fc0208057012600fc8018483018e15fc25b80ad06fe23b201fc09300ae01040c18009005200d401581e9099e06343fc8126807b010402b889f054a07a2014c4a500ce0a840ba4009894a019c02b8183012e0024156836521c2065c014803d02fe116c2f6842f071100f6033809300ae060c0a28097001212941b290e1032e02440144009894a019c01f81830126015c0208145012e009c0028067017606c422d8141094210bc2188433032200f404d83a10f86002404781190a7200043bc8815061a053c005403d8322015c0a28027012606c401e84a48323015c0a28027012606c422d84a1086610bc0c18097106601cc3fc87f51d26433c0fd812682c7068422f81b302c500a625280670306015c1b28093031601040068057227a05140929013037e00a20bdc295292505d603980bf24be00ec015818d015a031a01ac00516be00d20b3c0f303aa07d40d740c18182046a0aed1d7100d03060608d1503e607e406f908881bb3d6406e8f568183046c0608d1503ea3d6406e8f548237057408d904701be4122086c097010702cc04f80831ed9029608685670149055e087859682a719b4096c5f7015a201a08dc15d03b2032c822410b967e4bd409c81b5033612dc02e81950b2503ce0ef81aa810f06b404380f301964252034c0691ea503b609580cb01d9035e06f80e1213d031e11090030afe0722060cf891f0e03747c540a58056025403b4099814a055a040c067006e026404040b980ce00dc86d90d9019e) (q (ReplayFast.packedGroup 6 0x95c39386ed0f4a1d641918018801b00143fe800f0b0635cc02b8183006a16149f281250166024c020802500ce0f8c00686cf0016053c68c80e30066061a001c067012601040c180bf00e6003c00181250036008c02b8005004a00540fd8177005203dc2c280208037060c039800f0126015c0208005004a049405f8003002a07ec2c280671b42006c013802901ee008677180208053096c07c8120804f0104049818300e6003c02b8005017e000c47d4015844a087c11181071d8200b2001c57b024a019c00a80111b42139c0e486cd0dae3a24001877c804b01cc03382b70206092436c80150452007e2ea81fa801f019c00288050306015c0078009024e0bfc02f4009800a060c02b809308160022007c0050ffa000403388030082003c00f840b0562003401285ff2046442c0c790b4804b404c833818f20a5007e00780050ffa000403388050306010402b800d025205140d180e10371003e0338005100a060c02080570126003c093801f00e602fc4cf81e909a6133c11086d10aaa074a00fc4010009003e00281830082100401d400983664d72002c0970009001e03a804f1cce03c2002c00f0012060c0208057012602cc0038ab3004a007c00280730072009c9d280750206047c40393e90db21b343e5802f038a07d40149020805f4d741d0803e805307d400083bd04ce00a407380b1222500a6813935d006e0732013c11703ee05847b64005800a009400f800700ae02cc00481830082024c0c28029007a00bc01340298166019c00681c1037e01d408f80a70b0a4f94616819f07a207745e24027830a009400f800700ae02cc0138029007b38a40fb8d1e8063016c0b94005800a0652012c0250306001c7f7804123fe024c0218bd5007a00c404e809e8087001c0c191ff0d9a4bd404993691fde201c3e58041156609b41428031058900f60c18057000e00d47f791ff001e2f54095803183060104003810100ae00d42fa800f1172004a012c0570306001c01a8184803f001c02b80b303060104049801f004a4f8c97c8039007a00c410f8ec102a900f60028e0701d6347201cc1830082001c97c93e300ae024c0ad80731d8205b40414031804a043c03b802f800e060c02092f900364f8c3ff80570166024c03380270af607ec76081b3011e1ec423194a51b31009600380570166003c0c18025010e009c6f58029800a01cc05f8041012615ec0fd808f02ee539c0a64025800e060c0208057012601d408f802500ce01cc7978249009a0ab400a803d1b4207ea012c183000e010403a93e9023e4e9400f8ab3004a422c073908c804b35cc0c18093004a039c84190ab21520eec40a8ccf00d63322012d09f2102428c85283bb0161007e007905a800f060c014802f000e003c0e1400780b21fe43ff802f0052015c059800f0012060c0208093004a001c00f80310086003401b8047010a01841ee81bd007206c415a91092a1e05ca01cc44b007201a40fa8495206901a68ab8a830786332a030c183001e010400682a9008f01ec24a80808087024c0df81c1185a04445e2951110522f3a018c02900620104038401f8052010400f800d0246010400f802500ae02cc0c1809300865444023806b105233ea023c8291a05010e0cf806b0276332a00fc0570166060c04981bf0382007c01881c7185900c602c8183001e015c059802f0ff20094018807b025e07dc24a85ff0102027c7cd403180b2015c00387ff005e00a40c18093056a048c0c5809f062642dc0188042803f015c05981bf004a00a40b580570166060c0208093003e30b2003c025005e015c05981830082024c0728061037e30b4003801f80d6011a003c059005e039404980570166010403081bf185a1fe4014800f0306001c0cf867b003d001e00787f9008201840728093037e30b40e081830cf2007c0034039a2ea07d4821401f8b861d041ee803900d2177c4928909055201ec09781f70bfe007a034c17f0325009602c87f90ffe1d04017802900ae02cc00481830082024c03480e500c206fc1e88c2d183e00e42e1806b0cf20094492823f0bbe0d646084025921200945a480ef006603d2030c061001901a6014804100d201bc038c123001901be02b8183016600a4017805900d201c4004809300dd01c63ff800f0012060c02b809302fe07d4064831300f501be05981c1012a15bc1338cb9196e2f942e1867901f901a602b80b3001201040454059805e003c024c1830291011e0cf9511105230aa017c0090082019c006802900ae02cc0078183005e06fc023812702b207d40698f2f00de4f94055951101b1011e0208067001a015c059802f038200a40c180930ff200042ff90e903ea07dc8118f6b0552062c1ee8006805f00a400780090306024c82d905d20b203540b78f4f0ff2000415d82a920ae41541ee849500b100a60498057008200a4034800f030600bc02381270ffe019c059804900160084019829080d3088410f813e8093001402086ff0dbe1de43af808e8053012402b8183001e02cc0178047024e1ffc0208067001a00a40fc8f751ed63da406687f900021e941ca936f12ea21044b791d300ae02cc0fc81cb254a3d8414e8f628093060c007802f008e049c87390e901aa05f2023c0670306010402b925f002a00ac9cb8221008e15fc0028073017e0104049812d0391) (ReplayFast.packedGroup 4 0x8005100a060c02080570126000c004800b296a001c09580ed02c1001e08180070509002e0c180410022139c04b82848013000c0578001000a20140c18093001201b4a5a856700a201dc04a800103060014402806d00aa046c049941b10061ff402080570056002c006840707fa03640e7400d812200c4775950e8017014c03140098006000400288050306024c0448148800700040c180930006002c0068009001e004c08981e080270014402800300020122007c005100a000c00580010306012c0a44009800a060c0008803100a002402580ff101e02f2004c00503060adc02b82b10612102c004800110062014020809324f2028c00b8883017a003c43c400d801600144028183000600040498045001a01740a1818300ae0192007c0ff072e03ca006c8830291002e0008003000a201403681830126025ca1c80db013e440c0c0910e800702bc0008005100620140c1804100ae024c0ca800d001604e4001811d05fe02da005c00b101e06da006c14b00ea004c9f481851cce05442fa40038202042a000c09300ae01040c18005001e009403981250006003400083010dbe0a1409884e71d820074083801e8003060c04980570082001400780250016019c40187fd0b06049405985851566201400081331ec63dbc7ba8f731e6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38104 : (runProg 6 (evenMask 217) (s38104,get4 s38104 0) p38104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3093 124),Z7084,(R u1 Z3 1)⟩,⟨(R (R Z590 u16 16) u44 44),Z4136,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5189 u56 56) u120 120),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2210 u44 44),Z6258,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u65 Z130 65),Z3458,Z7324,(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z4384,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3647,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨Z1137,Z4603,Z1137,Z1137⟩,⟨(R Z1842 u44 44),(R (R Z5839 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2550 113),Z6608,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3866,Z7733,Z460⟩,⟨(R u93 Z1299 93),Z4867,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2008 103),Z6102,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2785 u126 126),Z6820,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3260 u128 128),(R (R Z7192 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4175 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R Z6301 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z176,Z3505,Z7372,Z176⟩,⟨(R u84 Z1021 84),Z4448,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5607,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6472,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z334,Z3708,(R (R Z7480 u16 16) u80 80),Z334⟩,⟨Z1165,(R (R Z4695 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u108 Z1859 108),(R (R Z5972 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2587 49),Z6668,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z497,Z3991,Z7784,Z497⟩,⟨Z1353,(R (R Z4975 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z6138,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2835 u120 120),Z6854,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7251,(R u1 Z44 1)⟩,⟨Z724,Z4219,Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6330 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z247,Z3569,(R (R Z7409 u16 16) u80 80),Z247⟩,⟨(R u84 Z1037 84),Z4492,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1736,Z5666,Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6518,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z366,Z3760,Z7528,Z366⟩,⟨Z1198,(R (R Z4764 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1930,Z6012,Z1930,Z1930⟩,⟨Z2628,Z6753,Z2628,Z2628⟩⟩,⟨⟨Z522,Z4031,Z522,Z522⟩,⟨Z1375,(R (R Z5053 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u124 Z2975 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R (R Z7301 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z883,Z4319,Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6380,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z284,Z3596,(R (R Z7430 u16 16) u80 80),Z284⟩,⟨Z1102,(R (R Z4539 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u103 Z1796 103),Z5733,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z395,Z3818,Z7640,Z395⟩,⟨(R u84 Z1233 84),Z4817,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1963,Z6058,Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,⟨Z1412,Z5121,Z1412,Z1412⟩,⟨(R Z2159 u44 44),Z6218,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3030 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u109 (R u93 Z3147 93) 109),Z7092,(R u1 Z10 1)⟩,⟨(R u108 Z595 108),Z4144,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1453 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2215,Z6270,Z2215,Z2215⟩⟩,⟨⟨Z148,Z3464,Z7344,Z148⟩,⟨Z962,Z4388,Z962,Z962⟩,⟨(R u93 Z1591 93),Z5572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z6438,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z308,Z3656,(R (R Z7457 u16 16) u80 80),Z308⟩,⟨Z1144,Z4618,Z1144,Z1144⟩,⟨Z1847,(R (R Z5853 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3876,Z7739,Z471⟩,⟨Z1310,(R (R Z4894 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u103 Z2012 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6831,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u62 Z3268 62) 64),(R (R Z7197 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),Z4194,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z182,Z3531,Z7384,Z182⟩,⟨(R u84 Z1025 84),(R (R Z4456 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6482,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3715,Z7489,(R u103 Z344 103)⟩,⟨Z1171,(R (R Z4718 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1863,Z5982,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z503,Z4002,Z7809,Z503⟩,⟨Z1357,(R (R Z4987 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2045,Z6150,Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z6874,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7266,(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z4231,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z261,Z3575,(R (R Z7414 u16 16) u80 80),Z261⟩,⟨(R u84 Z1041 84),(R (R Z4500 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1753,Z5679,Z1753,Z1753⟩,⟨(R u49 Z2499 49),Z6528,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3769,Z7536,(R Z375 u16 16)⟩,⟨Z1203,Z4773,Z1203,Z1203⟩,⟨Z1943,Z6020,Z1943,Z1943⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6758,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z533,Z4045,Z533,Z533⟩,⟨Z1384,Z5067,Z1384,Z1384⟩,⟨(R u109 Z2110 109),Z6188,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2988 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z7305 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4334,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z288,Z3616,(R (R Z7435 u16 16) u80 80),Z288⟩,⟨Z1113,Z4553,Z1113,Z1113⟩,⟨Z1818,(R (R Z5743 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z402,Z3825,Z7647,Z402⟩,⟨Z1241,(R (R Z4834 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨(R u62 Z2742 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z561,Z4094,Z561,Z561⟩,⟨Z1419,(R (R Z5134 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2171,Z6228,Z2171,Z2171⟩,⟨(R u124 Z3035 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R Z3183 u61 61) 62),Z7158,(R u65 Z19 65)⟩,⟨(R u108 Z606 108),Z4154,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5236,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2220 108),Z6280,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z163,Z3491,Z7350,Z163⟩,⟨(R u84 Z970 84),(R (R Z4408 u56 56) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1595 93),Z5587,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2381 u126 126),Z6452,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z322 u39 39),Z3675,(R (R Z7463 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1148,(R (R Z4660 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6624,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z480,Z3922,Z7746,Z480⟩,⟨Z1321,Z4911,Z1321,Z1321⟩,⟨(R u103 Z2019 103),Z6122,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6840,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z7206,(R u1 Z36 1)⟩,⟨Z696,Z4203,Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2279 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3538,(R (R Z7400 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5643 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6494,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z353,Z3722,Z7495,Z353⟩,⟨Z1181,Z4736,Z1181,Z1181⟩,⟨(R u45 Z1880 45),Z5992,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z508,Z4012,Z508,Z508⟩,⟨Z1362,Z5014,Z1362,Z1362⟩,⟨(R u103 Z2057 103),Z6158,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z6907,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,Z7290,(R u65 Z68 65)⟩,⟨Z776,(R (R Z4240 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1506 29),Z5459,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6344 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z267,Z3581,(R (R Z7420 u16 16) u80 80),Z267⟩,⟨(R u93 Z1076 93),Z4519,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,(R (R Z5694 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6540,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3797,Z7555,Z380⟩,⟨(R (R Z1223 u20 20) u56 56),Z4799,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1949,Z6034,Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z6766,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,⟨Z1396,Z5089,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6198,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z6949,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,Z7310,(R u65 Z116 65)⟩,⟨(R u84 Z922 84),(R (R Z4354 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),Z5522,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z292,Z3632,(R (R Z7440 u16 16) u80 80),Z292⟩,⟨Z1118,Z4568,Z1118,Z1118⟩,⟨Z1824,(R (R Z5775 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3843,Z7691,Z406⟩,⟨(R u29 Z1255 29),Z4849,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z6080,Z1972,Z1972⟩,⟨(R u62 Z2754 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z565,(R (R Z4108 u56 56) u120 120),Z565,Z565⟩,⟨(R (R Z1439 u20 20) u60 60),Z5148,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2177 108),Z6242,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3051,(R (R Z7073 u16 16) u80 80),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3254,Z7185,(R u65 Z23 65)⟩,⟨Z618,Z4164,Z618,Z618⟩,⟨(R u29 Z1470 29),Z5248,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2225 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3498,Z7357,(R Z167 u20 20)⟩,⟨(R u84 Z1017 84),Z4430,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,Z5597,Z1637,Z1637⟩,⟨(R u45 Z2386 45),Z6460,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3691,(R (R Z7474 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1155,(R (R Z4679 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u108 Z1855 108),Z5964,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z489,Z3979,Z7771,Z489⟩,⟨Z1330,Z4932,Z1330,Z1330⟩,⟨(R u103 Z2025 103),Z6130,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2829 103),Z6846,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,Z7239,(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4210,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6318 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R (R Z7405 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z1033 84),Z4476,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u108 Z2472 108),Z6502,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z359,Z3737,Z7513,Z359⟩,⟨Z1193,Z4751,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6000,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2615 113),Z6743,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,⟨Z1368,(R (R Z5038 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u103 Z2065 103),Z6170,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 Z2953 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R Z7296 u16 16) u80 80),Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5469 u56 56) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2317 109),Z6362,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z276,Z3591,(R (R Z7425 u16 16) u80 80),Z276⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨Z1774,Z5711,Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3810,Z7592,Z386⟩,⟨(R u84 Z1228 84),(R (R Z4809 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6773,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨Z2153,Z6210,Z2153,Z2153⟩,⟨(R Z3023 u60 60),Z6984,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7317,(R u65 Z126 65)⟩,⟨Z926,Z4376,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6418,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z296,Z3641,(R (R Z7445 u16 16) u80 80),Z296⟩,⟨Z1127,Z4588,Z1127,Z1127⟩,⟨Z1831,(R (R Z5803 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7699,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z4861,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6090,Z1976,Z1976⟩,⟨(R (R Z2781 u120 120) u126 126),Z6801,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,⟨(R u84 Z1444 84),(R (R Z5174 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2182,Z6249,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u108 Z3094 108) 124),Z7085,(R u1 Z4 1)⟩,⟨(R (R Z591 u16 16) u44 44),Z4138,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u84 Z1450 84),Z5208,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2211 u44 44),Z6260,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z139,Z3460,Z7326,Z139⟩,⟨(R Z958 u20 20),Z4385,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5553,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6432,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z302,Z3649,(R (R Z7453 u16 16) u80 80),Z302⟩,⟨Z1140,(R (R Z4606 u56 56) u120 120),Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z5842,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2551 113),Z6610,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z463,Z3868,Z7735,Z463⟩,⟨Z1304,(R (R Z4872 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u103 Z2009 103),Z6106,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6821,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3261 u128 128),(R (R Z7193 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4176 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5271,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2269 108),(R (R Z6302 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3506,Z7373,(R u84 Z177 84)⟩,⟨(R u84 Z1022 84),Z4451,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5608,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2411 109),Z6474,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R (R Z7481 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1167,(R (R Z4696 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z498,Z3992,Z7803,Z498⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨Z2893,Z6857,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,Z7255,(R u1 Z45 1)⟩,⟨(R Z745 u16 16),Z4226,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5432,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2290 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z255,Z3570,(R (R Z7411 u16 16) u80 80),Z255⟩,⟨(R u84 Z1038 84),Z4495,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1737,(R (R Z5668 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2495 49),Z6520,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z369,Z3763,Z7529,Z369⟩,⟨Z1199,Z4767,Z1199,Z1199⟩,⟨Z1936,Z6014,Z1936,Z1936⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6754,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z524,(R (R Z4034 u56 56) u120 120),Z524,Z524⟩,⟨Z1380,Z5058,Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R (R Z7302 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z900,Z4327,Z900,Z900⟩,⟨(R u93 Z1532 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z285,Z3613,(R (R Z7431 u16 16) u80 80),Z285⟩,⟨Z1107,(R (R Z4540 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u103 Z1808 103),(R (R Z5734 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),Z6562,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z398,Z3821,Z7641,Z398⟩,⟨Z1235,(R (R Z4822 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,⟨Z1413,(R (R Z5123 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u108 Z2164 108),Z6220,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3031 124),Z7054,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3150 93) 109),Z7093,(R u1 Z11 1)⟩,⟨Z599,Z4146,Z599,Z599⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5224,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u108 Z2217 108),Z6272,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z150,Z3465,Z7345,Z150⟩,⟨(R u84 Z967 84),Z4398,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z6440,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z314,Z3671,(R (R Z7458 u16 16) u80 80),Z314⟩,⟨Z1145,Z4619,Z1145,Z1145⟩,⟨Z1848,(R (R Z5859 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6618,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3877,Z7742,Z472⟩,⟨Z1315,(R (R Z4900 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u103 Z2013 103),Z6114,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2809 u56 56),Z6833,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3274 64),(R (R Z7199 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),Z4195,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z5284,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2275 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3533,Z7386,(R u84 Z183 84)⟩,⟨(R u84 Z1026 84),Z4466,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5632,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6484,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3716,Z7490,(R u103 Z345 103)⟩,⟨Z1172,(R (R Z4719 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1867,Z5986,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6690,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z504,Z4004,Z7833,Z504⟩,⟨Z1358,(R (R Z4998 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2048,Z6152,Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z6875,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7267,(R u65 Z65 65)⟩,⟨(R Z772 u80 80),Z4235,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5442,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z262,Z3577,(R (R Z7415 u16 16) u80 80),Z262⟩,⟨Z1042,Z4511,Z1042,Z1042⟩,⟨Z1756,Z5687,Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6534,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3793,Z7537,(R Z377 u16 16)⟩,⟨Z1204,Z4774,Z1204,Z1204⟩,⟨Z1946,Z6022,Z1946,Z1946⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6759,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z536,Z4046,Z536,Z536⟩,⟨Z1385,Z5068,Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z6192,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,Z7307,(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z4336,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5512,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6402,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z289,Z3617,(R (R Z7436 u16 16) u80 80),Z289⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1819,(R (R Z5749 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2522,Z6578,Z2522,Z2522⟩⟩,⟨⟨(R Z403 u80 80),Z3830,Z7652,(R Z403 u80 80)⟩,⟨(R u84 Z1244 84),Z4839,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨Z2744,(R (R Z6784 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,⟨Z1425,Z5137,Z1425,Z1425⟩,⟨(R u108 Z2173 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3037,(R (R Z7070 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R (R Z7173 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u108 Z607 108),Z4155,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1458 124),(R (R Z5243 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2222 108),Z6284,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3493,Z7353,(R Z164 u20 20)⟩,⟨(R u84 Z972 84),Z4423,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨Z2382,Z6454,Z2382,Z2382⟩⟩,⟨⟨(R Z323 u39 39),Z3677,(R (R Z7464 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1149,Z4670,Z1149,Z1149⟩,⟨(R u108 Z1852 108),Z5958,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2574,Z6654,Z2574,Z2574⟩⟩,⟨⟨Z483,Z3974,Z7754,Z483⟩,⟨Z1322,Z4915,Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z6124,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2813 u39 39),Z6842,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z7224,(R u1 Z37 1)⟩,⟨Z714,Z4206,Z714,Z714⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6313 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z189,Z3540,(R (R Z7401 u16 16) u80 80),Z189⟩,⟨(R u84 Z1030 84),Z4472,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6496,Z2435,Z2435⟩⟩,⟨⟨Z354,Z3724,Z7503,Z354⟩,⟨Z1183,Z4738,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5994,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z4013,Z509,Z509⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨(R u103 Z2058 103),Z6160,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z6909,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R (R Z7293 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z830,Z4250,Z830,Z830⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5460 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z268,Z3582,(R (R Z7421 u16 16) u80 80),Z268⟩,⟨(R u93 Z1077 93),Z4526,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,(R (R Z5698 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6546,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z382,Z3799,Z7567,Z382⟩,⟨(R (R Z1224 u20 20) u56 56),Z4800,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1950,Z6036,Z1950,Z1950⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6769,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,⟨Z1402,Z5092,Z1402,Z1402⟩,⟨(R u109 Z2128 109),Z6200,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,Z6950,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,Z7311,(R u65 Z117 65)⟩,⟨(R u84 Z923 84),(R (R Z4355 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z293,Z3633,(R (R Z7441 u16 16) u80 80),Z293⟩,⟨Z1119,(R (R Z4574 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1825,(R (R Z5779 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,Z7692,(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z4855 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z6082,Z1973,Z1973⟩,⟨(R Z2757 u56 56),(R (R Z6789 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,⟨Z1440,(R (R Z5153 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u108 Z2178 108),Z6244,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3080 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3255,(R (R Z7188 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4167,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5249,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R (R Z6297 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z172,Z3500,Z7362,Z172⟩,⟨(R u84 Z1018 84),Z4431,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R u45 Z2394 45),Z6462,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z331,Z3694,(R (R Z7475 u16 16) u80 80),Z331⟩,⟨Z1158,(R (R Z4680 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1856,Z5966,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6662,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z3980,Z7773,Z491⟩,⟨Z1345,(R (R Z4933 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u103 Z2026 103),Z6132,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2830 103),Z6848,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z7240,(R u1 Z41 1)⟩,⟨(R Z720 u80 80),Z4211,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),Z5418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6320 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,(R (R Z7406 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u84 Z1034 84),Z4486,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u128 128),Z6504,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z360,Z3756,Z7516,Z360⟩,⟨Z1195,Z4753,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6006,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),Z6748,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z513,Z4023,Z513,Z513⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨Z2069,Z6172,Z2069,Z2069⟩,⟨Z2956,(R (R Z6934 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R (R Z7297 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4315,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5474,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6366,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z277,Z3593,(R (R Z7426 u16 16) u80 80),Z277⟩,⟨Z1096,Z4535,Z1096,Z1096⟩,⟨(R Z1788 u39 39),(R (R Z5713 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z6554,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z389,Z3811,Z7607,Z389⟩,⟨Z1229,Z4814,Z1229,Z1229⟩,⟨Z1960,Z6050,Z1960,Z1960⟩,⟨(R Z2705 u61 61),Z6774,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z547,Z4075,Z547,Z547⟩,⟨Z1409,(R (R Z5111 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2156,Z6212,Z2156,Z2156⟩,⟨(R u124 Z3026 124),Z7010,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7318,(R u65 Z127 65)⟩,⟨Z927,Z4378,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6420,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z297,Z3642,(R (R Z7447 u16 16) u80 80),Z297⟩,⟨Z1133,Z4594,Z1133,Z1133⟩,⟨Z1834,Z5806,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6594,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,Z7706,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z4862,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2004 103),Z6092,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6809,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4130,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1445,Z5178,Z1445,Z1445⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R (R Z7079 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3098 108) 124),Z7086,(R u1 Z5 1)⟩,⟨Z593,Z4139,Z593,Z593⟩,⟨Z1451,Z5211,Z1451,Z1451⟩,⟨(R Z2212 u44 44),Z6262,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z141,Z3462,Z7332,Z141⟩,⟨(R Z959 u20 20),Z4386,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z303,Z3651,(R (R Z7455 u16 16) u80 80),Z303⟩,⟨Z1142,(R (R Z4607 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1845,(R (R Z5843 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6612,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z465,Z3874,Z7736,Z465⟩,⟨Z1307,(R (R Z4885 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u103 Z2010 103),Z6108,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,Z6829,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,(R (R Z7194 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4186,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6304 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3527,Z7375,(R u84 Z179 84)⟩,⟨(R u84 Z1023 84),(R (R Z4454 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5613 u56 56) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2412 109),Z6476,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3712,(R (R Z7484 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1169,Z4706,Z1169,Z1169⟩,⟨(R u108 Z1861 108),Z5978,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2589 49),Z6676,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z499,Z3994,Z7805,Z499⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨Z2041,Z6146,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6860,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7257,(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4227,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,Z5434,Z1500,Z1500⟩,⟨(R u45 Z2297 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z256,Z3572,(R (R Z7412 u16 16) u80 80),Z256⟩,⟨(R u84 Z1039 84),(R (R Z4498 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1749,Z5674,Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z6522,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z372,Z3765,Z7533,Z372⟩,⟨Z1200,Z4769,Z1200,Z1200⟩,⟨Z1937,Z6016,Z1937,Z1937⟩,⟨(R (R Z2651 u20 20) u56 56),Z6755,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z525,(R (R Z4035 u56 56) u120 120),Z525,Z525⟩,⟨Z1381,Z5061,Z1381,Z1381⟩,⟨(R u45 Z2089 45),Z6184,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2986 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,(R (R Z7303 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z904 u20 20),Z4330,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z286,Z3614,(R (R Z7432 u16 16) u80 80),Z286⟩,⟨Z1108,Z4550,Z1108,Z1108⟩,⟨(R u103 Z1809 103),Z5737,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3823,Z7643,(R Z400 u80 80)⟩,⟨(R u84 Z1238 84),Z4828,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨Z2731,(R (R Z6781 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,⟨Z1414,Z5127,Z1414,Z1414⟩,⟨(R u108 Z2166 108),Z6222,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3032 124),Z7060,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),Z7132,(R u1 Z12 1)⟩,⟨(R u108 Z600 108),Z4147,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1455 124),Z5230,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2218 108),Z6276,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z159,Z3488,Z7347,Z159⟩,⟨(R u84 Z968 84),Z4403,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6442,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z317,Z3672,(R (R Z7459 u16 16) u80 80),Z317⟩,⟨Z1146,Z4655,Z1146,Z1146⟩,⟨(R u108 Z1849 108),(R (R Z5865 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3881,Z7743,Z475⟩,⟨Z1316,Z4906,Z1316,Z1316⟩,⟨(R u103 Z2015 103),Z6118,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6834,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u62 Z3280 62) 64),(R (R Z7200 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z4198,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6309 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨(R u84 Z184 84),Z3534,(R (R Z7398 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z1027 84),Z4467,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5634 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6486,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3718,Z7491,(R u103 Z346 103)⟩,⟨Z1173,(R (R Z4720 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6692,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z506,Z4008,Z7834,Z506⟩,⟨Z1359,Z5005,Z1359,Z1359⟩,⟨(R (R Z2053 u39 39) u56 56),Z6154,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z7269,(R u65 Z66 65)⟩,⟨(R Z773 u80 80),(R (R Z4238 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5450 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2306 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z263,Z3578,(R (R Z7418 u16 16) u80 80),Z263⟩,⟨(R u29 Z1044 29),Z4516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,(R (R Z5689 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6536,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3794,Z7552,(R Z378 u16 16)⟩,⟨Z1209,Z4775,Z1209,Z1209⟩,⟨Z1947,Z6024,Z1947,Z1947⟩,⟨(R u124 Z2662 124),Z6761,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z539,Z4047,Z539,Z539⟩,⟨Z1386,(R (R Z5069 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u109 Z2116 109),Z6194,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6946,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,Z7308,(R u1 Z104 1)⟩,⟨(R u84 Z920 84),Z4342,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z290,Z3618,(R (R Z7438 u16 16) u80 80),Z290⟩,⟨Z1116,Z4562,Z1116,Z1116⟩,⟨Z1821,(R (R Z5757 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6580,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3841,Z7688,(R Z404 u80 80)⟩,⟨(R Z1251 u120 120),Z4840,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1970,Z6072,Z1970,Z1970⟩,⟨(R u62 Z2752 62),(R (R Z6785 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z563,(R (R Z4106 u56 56) u120 120),Z563,Z563⟩,⟨(R (R Z1437 u20 20) u60 60),Z5141,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2175 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3038,(R (R Z7071 u16 16) u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3216 64),Z7179,(R u65 Z21 65)⟩,⟨(R u108 Z611 108),Z4156,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5246,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2223 108),Z6288,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3495,Z7354,(R Z165 u20 20)⟩,⟨Z988,Z4426,Z988,Z988⟩,⟨(R u64 Z1624 64),Z5592,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2383 45),Z6456,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z328,Z3679,(R (R Z7465 u16 16) u80 80),Z328⟩,⟨Z1151,Z4671,Z1151,Z1151⟩,⟨(R u108 Z1853 108),Z5960,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨Z486,Z3976,Z7756,Z486⟩,⟨Z1323,(R (R Z4917 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),Z6843,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z7228,(R u1 Z38 1)⟩,⟨Z715,Z4207,Z715,Z715⟩,⟨(R u93 Z1492 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2281 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z194,Z3542,(R (R Z7402 u16 16) u80 80),Z194⟩,⟨(R u84 Z1031 84),Z4474,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6498,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z356,Z3733,Z7506,Z356⟩,⟨Z1184,Z4741,Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5996,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z510,Z4015,Z510,Z510⟩,⟨Z1364,(R (R Z5017 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u103 Z2060 103),Z6162,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2946,Z6921,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R (R Z7294 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4251,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5464,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3585,(R (R Z7423 u16 16) u80 80),Z270⟩,⟨(R u93 Z1083 93),Z4527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5701,Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6548,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z383,Z3800,Z7576,Z383⟩,⟨(R (R Z1226 u20 20) u56 56),Z4803,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1951,Z6038,Z1951,Z1951⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6770,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z544,Z4070,Z544,Z544⟩,⟨Z1406,Z5093,Z1406,Z1406⟩,⟨Z2133,Z6202,Z2133,Z2133⟩,⟨Z3019,Z6951,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7314,(R u65 Z118 65)⟩,⟨(R u84 Z924 84),(R (R Z4356 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z5527,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6414,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z294,Z3635,(R (R Z7442 u16 16) u80 80),Z294⟩,⟨Z1121,(R (R Z4575 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1828,(R (R Z5785 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,Z7695,(R u65 Z434 65)⟩,⟨(R u29 Z1266 29),Z4858,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z6086,Z1974,Z1974⟩,⟨Z2770,(R (R Z6790 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z568,Z4119,Z568,Z568⟩,⟨Z1442,(R (R Z5161 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2179,Z6246,Z2179,Z2179⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7076 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),(R (R Z7190 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4171,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,(R (R Z6298 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u84 Z173 84),Z3501,Z7364,(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z4434,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1653 u80 80),Z5603,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2395 45),Z6464,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z332,Z3696,(R (R Z7476 u16 16) u80 80),Z332⟩,⟨Z1160,(R (R Z4693 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1857,Z5968,Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,Z3982,Z7774,Z492⟩,⟨Z1347,Z4957,Z1347,Z1347⟩,⟨(R u103 Z2027 103),Z6134,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2831,Z6850,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z7248,(R u1 Z42 1)⟩,⟨(R Z721 u80 80),Z4214,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2286 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3550,(R (R Z7407 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u84 Z1035 84),Z4487,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1734,(R (R Z5659 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z363,Z3758,Z7518,Z363⟩,⟨Z1196,Z4755,Z1196,Z1196⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z518,Z4026,Z518,Z518⟩,⟨Z1370,(R (R Z5043 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2071,(R (R Z6174 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u62 Z2965 62),(R (R Z6935 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R (R Z7298 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5475,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6368,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3594,(R (R Z7428 u16 16) u80 80),Z281⟩,⟨Z1098,(R (R Z4537 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1789,(R (R Z5721 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z391,Z3813,Z7618,Z391⟩,⟨Z1230,Z4815,Z1230,Z1230⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z6776,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z4078,Z548,Z548⟩,⟨Z1410,Z5116,Z1410,Z1410⟩,⟨(R Z2157 u44 44),Z6214,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3028 124),Z7013,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,Z7320,(R u65 Z128 65)⟩,⟨Z934,Z4380,Z934,Z934⟩,⟨(R u29 Z1569 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z298,Z3644,(R (R Z7448 u16 16) u80 80),Z298⟩,⟨Z1134,Z4595,Z1134,Z1134⟩,⟨Z1837,(R (R Z5807 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6596,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3857,Z7707,Z455⟩,⟨(R u93 Z1292 93),Z4863,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2006 103),Z6094,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2783 u120 120),Z6813,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4132,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u124 Z1446 124),(R (R Z5179 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7080 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u124 Z3100 124) u128 128),Z7089,(R u1 Z8 1)⟩,⟨Z594,Z4143,Z594,Z594⟩,⟨(R u124 Z1452 124),Z5213,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2214 u44 44),Z6264,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z146,Z3463,Z7341,Z146⟩,⟨(R Z960 u20 20),Z4387,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),Z6436,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z306,Z3652,(R (R Z7456 u16 16) u80 80),Z306⟩,⟨Z1143,(R (R Z4608 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u108 Z1846 108),(R (R Z5849 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,Z3875,Z7738,Z466⟩,⟨Z1309,(R (R Z4890 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u103 Z2011 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2805,Z6830,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u62 Z3267 62) 64),(R (R Z7196 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z671,Z4187,Z671,Z671⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2273 108),(R (R Z6305 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3528,Z7383,(R u84 Z181 84)⟩,⟨(R u84 Z1024 84),(R (R Z4455 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5619,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6478,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3713,(R (R Z7486 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1170,Z4707,Z1170,Z1170⟩,⟨(R u108 Z1862 108),Z5980,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2590 49),Z6678,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z502,Z3998,Z7808,Z502⟩,⟨Z1356,Z4985,Z1356,Z1356⟩,⟨Z2043,Z6148,Z2043,Z2043⟩,⟨(R Z2916 u61 61),Z6861,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7259,(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4230,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5436,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),(R (R Z6337 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z259,Z3574,(R (R Z7413 u16 16) u80 80),Z259⟩,⟨(R u84 Z1040 84),(R (R Z4499 u56 56) u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1751,(R (R Z5676 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2497 49),Z6524,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3767,Z7535,(R Z374 u16 16)⟩,⟨Z1201,Z4770,Z1201,Z1201⟩,⟨Z1940,Z6018,Z1940,Z1940⟩,⟨(R (R Z2652 u20 20) u60 60),Z6756,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z531,(R (R Z4036 u56 56) u120 120),Z531,Z531⟩,⟨Z1383,Z5064,Z1383,Z1383⟩,⟨(R u45 Z2095 45),Z6186,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2987 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,(R (R Z7304 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),Z4332,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1552 u126 126),(R (R Z5505 u56 56) u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z287,Z3615,(R (R Z7434 u16 16) u80 80),Z287⟩,⟨Z1111,Z4551,Z1111,Z1111⟩,⟨Z1815,(R (R Z5739 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6570,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3824,Z7644,(R Z401 u80 80)⟩,⟨(R u84 Z1239 84),Z4829,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1967,Z6066,Z1967,Z1967⟩,⟨Z2734,(R (R Z6782 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z560,Z4087,Z560,Z560⟩,⟨Z1416,Z5132,Z1416,Z1416⟩,⟨Z2170,Z6224,Z2170,Z2170⟩,⟨(R u124 Z3034 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u62 Z3169 62) 64),Z7147,(R u1 Z18 1)⟩,⟨(R u108 Z601 108),Z4152,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1456 84),(R (R Z5231 u56 56) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2219 108),Z6278,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R Z162 u20 20),Z3489,Z7348,(R Z162 u20 20)⟩,⟨(R u84 Z969 84),(R (R Z4406 u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1594 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6444,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z321,Z3674,(R (R Z7462 u16 16) u80 80),Z321⟩,⟨Z1147,(R (R Z4659 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6622,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z3885,Z7745,Z478⟩,⟨Z1318,Z4910,Z1318,Z1318⟩,⟨(R u103 Z2016 103),Z6120,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6839,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7204,Z35⟩,⟨(R Z695 u16 16),Z4202,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨(R u84 Z186 84),Z3536,(R (R Z7399 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),Z4470,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6488,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z347,Z3719,Z7492,Z347⟩,⟨Z1180,Z4733,Z1180,Z1180⟩,⟨(R u45 Z1879 45),Z5990,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z507,Z4010,Z507,Z507⟩,⟨Z1360,(R (R Z5008 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R Z2055 u39 39) u56 56),Z6156,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2934 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,Z7278,(R u65 Z67 65)⟩,⟨(R Z774 u80 80),(R (R Z4239 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5454,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2308 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z266,Z3579,(R (R Z7419 u16 16) u80 80),Z266⟩,⟨(R u93 Z1070 93),Z4518,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5692,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6538,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3795,Z7553,(R Z379 u16 16)⟩,⟨Z1215,(R (R Z4780 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z541,Z4050,Z541,Z541⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z6196,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,Z6948,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3430,Z7309,(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z4351,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z5521,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩⟩,⟨⟨Z291,Z3620,(R (R Z7439 u16 16) u80 80),Z291⟩,⟨Z1117,Z4564,Z1117,Z1117⟩,⟨Z1822,(R (R Z5770 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3842,Z7689,(R Z405 u80 80)⟩,⟨Z1254,(R (R Z4845 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨Z2753,(R (R Z6787 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z564,(R (R Z4107 u56 56) u120 120),Z564,Z564⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5144 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2176 108),Z6238,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3044,(R (R Z7072 u16 16) u80 80),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u61 61),Z7180,(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4162,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),Z5247,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2224 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3496,Z7356,(R Z166 u20 20)⟩,⟨(R u84 Z1016 84),Z4427,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),(R (R Z5594 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2385 45),Z6458,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z329,Z3689,(R (R Z7466 u16 16) u80 80),Z329⟩,⟨Z1154,(R (R Z4678 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1854,Z5962,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z3978,Z7770,Z488⟩,⟨Z1327,Z4924,Z1327,Z1327⟩,⟨(R u103 Z2024 103),Z6128,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2828,Z6845,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,Z7238,(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4208,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6316 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R (R Z7403 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1032 84),Z4475,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5654,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2466 108),Z6500,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z357,Z3735,Z7512,Z357⟩,⟨Z1190,(R (R Z4747 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z5998,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z511,Z4016,Z511,Z511⟩,⟨Z1365,(R (R Z5025 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u103 Z2061 103),Z6164,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2952 62),(R (R Z6932 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,(R (R Z7295 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4313,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5466,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z275,Z3589,(R (R Z7424 u16 16) u80 80),Z275⟩,⟨Z1091,Z4530,Z1091,Z1091⟩,⟨Z1765,(R (R Z5704 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z385,Z3808,Z7578,Z385⟩,⟨(R (R Z1227 u20 20) u56 56),Z4804,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1954,(R (R Z6042 u16 16) u80 80),Z1954,Z1954⟩,⟨Z2681,Z6771,Z2681,Z2681⟩⟩,⟨⟨Z545,Z4071,Z545,Z545⟩,⟨Z1407,(R (R Z5098 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R Z3021 u60 60),Z6953,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,Z7316,(R u65 Z125 65)⟩,⟨(R u84 Z925 84),Z4370,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1566 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),Z6416,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z295,Z3639,(R (R Z7444 u16 16) u80 80),Z295⟩,⟨Z1124,(R (R Z4576 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1830,(R (R Z5798 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6590,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3853,Z7697,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z4859,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨Z2779,(R (R Z6791 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z573,Z4122,Z573,Z573⟩,⟨(R u124 Z1443 124),Z5172,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2180,Z6248,Z2180,Z2180⟩,⟨(R u124 Z3082 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3259 u128 128),(R (R Z7191 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4174 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),Z5259,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,(R (R Z6300 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z174,Z3503,Z7371,Z174⟩,⟨(R u84 Z1020 84),Z4442,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1654 u128 128),(R (R Z5604 u56 56) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2398 45),Z6470,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3707,(R (R Z7477 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1161,(R (R Z4694 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u108 Z1858 108),(R (R Z5970 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2586 49),Z6666,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z496,Z3990,Z7782,Z496⟩,⟨Z1348,(R (R Z4962 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2028 103),Z6136,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2833 103),Z6853,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z7249,(R u1 Z43 1)⟩,⟨Z722,Z4218,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6328 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z244,Z3566,(R (R Z7408 u16 16) u80 80),Z244⟩,⟨(R u84 Z1036 84),Z4488,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z365,Z3759,Z7522,Z365⟩,⟨Z1197,Z4758,Z1197,Z1197⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z2626,Z6750,Z2626,Z2626⟩⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,⟨Z1374,(R (R Z5047 u56 56) u120 120),Z1374,Z1374⟩,⟨(R Z2082 u120 120),(R (R Z6176 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2970 u60 60),(R (R Z6936 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R (R Z7299 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z282,Z3595,(R (R Z7429 u16 16) u80 80),Z282⟩,⟨Z1099,(R (R Z4538 u56 56) u120 120),Z1099,Z1099⟩,⟨(R Z1791 u39 39),Z5724,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3816,Z7638,Z392⟩,⟨(R u84 Z1232 84),Z4816,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z6054,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6777,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z550,Z4082,Z550,Z550⟩,⟨Z1411,Z5118,Z1411,Z1411⟩,⟨(R Z2158 u44 44),Z6216,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3029 124),Z7039,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,Z7323,(R u65 Z129 65)⟩,⟨Z936,Z4382,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5541,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6428,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z299,Z3645,(R (R Z7450 u16 16) u80 80),Z299⟩,⟨Z1135,Z4599,Z1135,Z1135⟩,⟨(R Z1840 u44 44),(R (R Z5813 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3861,Z7709,Z459⟩,⟨(R u93 Z1293 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2007 103),Z6096,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6819,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4134,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u84 Z1447 84),(R (R Z5183 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2209,Z6256,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7082,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38104 ok38104)
