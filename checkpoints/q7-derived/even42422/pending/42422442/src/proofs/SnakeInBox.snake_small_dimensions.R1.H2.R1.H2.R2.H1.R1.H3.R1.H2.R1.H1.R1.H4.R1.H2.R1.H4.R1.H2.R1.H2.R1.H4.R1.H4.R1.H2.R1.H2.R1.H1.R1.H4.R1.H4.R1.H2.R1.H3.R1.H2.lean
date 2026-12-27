import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s17147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16845438984) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 140751984918616) (lf 12282405043) (lf 12282405043)) (lf 6510321749) (lf 3522875)) (node (node (lf 7453250302387237781643) (lf 1130534358420930582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 9445705852119044259910) (lf 1564843) (lf 1564843)) (lf 7986815079) (lf 3187075)) (node (node (lf 47832447049751) (lf 1130537660177088582) (lf 47832447049751) (lf 47832447049751)) (lf 57729796874309) (lf 16577880275) (lf 1008922871206674499)) (node (node (lf 8191210140077751713934) (lf 9445669789237164769288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 134704738771141) (lf 3318163) (lf 12080021544))) (node (node (node (lf 7158066364012550996100) (lf 1130485979237498892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 9445561718239270469668) (lf 134702322458773) (lf 134702322458773)) (lf 15101321431) (lf 3457359)) (node (node (lf 10671480967) (lf 16846340214) (lf 10671480967) (lf 10671480967)) (lf 4228309039) (lf 15503777959) (lf 10201096216)) (node (node (lf 7895918115861830975622) (lf 1130534363923857512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 42336231399437) (lf 7986667575) (lf 810731500642664472)) (node (node (lf 1026919682161262724) (lf 91268994875406) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12617969311018801217558) (lf 3375389) (lf 376876))) (node (node (node (lf 11074183301) (lf 1130494775464869902) (lf 11074183301) (lf 11074183301)) (node (lf 93696104703966975552176150) (lf 9076626837863919976486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 942187) (lf 3391835)) (node (node (lf 15944596496403) (lf 1130522264866586662) (lf 15944596496403) (lf 15944596496403)) (lf 1613893) (lf 7315497005) (lf 4832387112)) (node (node (lf 119307280507017) (lf 101164197019656) (lf 119307280507017) (lf 119307280507017)) (lf 5436432455) (lf 16577667257) (lf 10469359644)) (node (node (lf 31338833174565) (lf 140747555733526) (lf 31338833174565) (lf 31338833174565)) (lf 53332287348761) (lf 3326245) (lf 14362001454))) (node (node (node (lf 13355786375) (lf 1130512368053829652) (lf 13355786375) (lf 13355786375)) (node (lf 101717107974297) (lf 9445777902016500924472) (lf 101717107974297) (lf 101717107974297)) (lf 7852630117) (lf 3342691)) (node (node (lf 99516071190661) (lf 1153059505665212472) (lf 99516071190661) (lf 99516071190661)) (lf 126458200121538) (lf 1958097) (lf 1008905279020490804)) (node (node (lf 1286173) (lf 9445561702846107680776) (lf 1286173) (lf 1286173)) (lf 1712333) (lf 2056427) (lf 10603577374)) (node (node (lf 59926403915789) (lf 140748629475366) (lf 59926403915789) (lf 59926403915789)) (lf 761883) (lf 3375413) (lf 14227767368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130511267736879112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 135255768875116) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3195205)) (node (node (lf 42334217805837) (lf 16845684774) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056363) (lf 8560262142076933308496) (lf 2056363) (lf 2056363)) (lf 7449927719) (lf 3416479)) (node (node (lf 118207768879251) (lf 1130533262801600592) (lf 118207768879251) (lf 118207768879251)) (lf 57729259970569) (lf 7852564565) (lf 8264843990133075312664)) (node (node (lf 417827) (lf 9445777875628221857800) (lf 417827) (lf 417827)) (lf 8117540287063797563540) (lf 3482023) (lf 918834384642424872))) (node (node (node (lf 4630585349) (lf 1130511268005314572) (lf 4630585349) (lf 4630585349)) (node (lf 9002839869819446395028) (lf 8707755005684329529380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12987084341976316444752) (lf 3391829)) (node (node (lf 14026924173) (lf 1130504672546062372) (lf 14026924173) (lf 14026924173)) (lf 516143) (lf 13282128667113555558440) (lf 13087506460)) (node (node (lf 31337759301653) (lf 1130534364192292972) (lf 31337759301653) (lf 31337759301653)) (lf 59928551661581) (lf 16577781975) (lf 116558433779736)) (node (node (lf 25841275035655) (lf 9445471634152094990350) (lf 25841275035655) (lf 25841275035655)) (lf 135804250415255) (lf 3490077) (lf 13690830892))) (node (node (node (lf 1105927) (lf 1130517865209397262) (lf 1105927) (lf 1105927)) (node (lf 135801968320663) (lf 9445624769733565399078) (lf 135801968320663) (lf 135801968320663)) (lf 1876163) (lf 3539291)) (node (node (lf 46732801155093) (lf 1130534359494672422) (lf 46732801155093) (lf 46732801155093)) (lf 97926681115943860034904130) (lf 130307833233612) (lf 10939121708)) (node (node (lf 119309428007049) (lf 140746616209416) (lf 119309428007049) (lf 119309428007049)) (lf 7449698375) (lf 16443580633) (lf 7527091322972686172188)) (node (node (lf 57728185999399) (lf 91270471270436) (lf 57728185999399) (lf 57728185999399)) (lf 53332287234073) (lf 3408169) (lf 112162266251316))) (node (node (node (lf 11208417415) (lf 1130533258775068692) (lf 11208417415) (lf 11208417415)) (node (lf 101717040857240) (lf 9445624786226239815748) (lf 101717040857240) (lf 101717040857240)) (lf 7852564517) (lf 3309929)) (node (node (lf 117108525670533) (lf 1130522266879852612) (lf 117108525670533) (lf 117108525670533)) (lf 1035945575395639430) (lf 2105581) (lf 1597512)) (node (node (lf 846763051944411276) (lf 8560172030501967134728) (lf 846763051944411276) (lf 846763051944411276)) (lf 14430150867) (lf 1711431637323710524) (lf 112160789856286)) (node (node (lf 90673421238057828838834188) (lf 114362363281476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1827037) (lf 3359031) (lf 117661435084876)))) (node (node (node (node (lf 1335429) (lf 1130531058946473992) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 140753998184566) (lf 64325255864341) (lf 64325255864341)) (lf 6241755165) (lf 3162439)) (node (node (lf 10537246853) (lf 13288128539) (lf 10537246853) (lf 10537246853)) (node (lf 4094074925) (lf 9445795929609149972560) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 3359103)) (node (node (lf 100615582834823) (lf 1153059507275825232) (lf 100615582834823) (lf 100615582834823)) (lf 57730333745161) (lf 16443662517) (lf 819738698689347608)) (node (node (lf 1351717) (lf 9445831918823750402056) (lf 1351717) (lf 1351717)) (lf 9003002018649834291348) (lf 3211529) (lf 14227767336))) (node (node (node (lf 4630683653) (lf 1130522263121756172) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 8707908128071660404772) (lf 31339772698647) (lf 31339772698647)) (lf 9445746397716005191888) (lf 3359063)) (node (node (lf 14026907785) (lf 1062939679260966939) (lf 14026907785) (lf 14026907785)) (lf 565315) (lf 1908967) (lf 13087522846)) (node (node (lf 31337759285257) (lf 1130538762775740532) (lf 31337759285257) (lf 31337759285257)) (lf 130306155323589) (lf 17249001717) (lf 86871887822876)) (node (node (lf 88859811084653856798556166) (lf 9445669792535699652622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076798002144061571222) (lf 3440927) (lf 12080021550))) (node (node (node (lf 1543626759) (lf 1130537656418992142) (lf 1543626759) (lf 1543626759)) (node (lf 9076626847213796245654) (lf 8707908129171172032550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925315) (lf 3440993)) (node (node (lf 99516071190675) (lf 1130512370469748792) (lf 99516071190675) (lf 99516071190675)) (lf 117111747289221) (lf 909359) (lf 112163272884268)) (node (node (lf 7969822186296669536392) (lf 8707601867903835865096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1504262754050588686) (lf 17248886969) (lf 116558702215196)) (node (node (lf 57727112224777) (lf 127554355527716) (lf 57727112224777) (lf 57727112224777)) (lf 119311441764505) (lf 3457325) (lf 12214403126))) (node (node (node (lf 9740205152082650513412) (lf 16845553686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417835) (lf 8560262135479863541828) (lf 417835) (lf 417835)) (lf 16443613413) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 1130537660042870852) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 40136939708425) (lf 1908945) (lf 14228676692)) (node (node (lf 8117414155484147122316) (lf 7969885227341442498568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 64327403610195) (lf 210015311740990) (lf 98959536521256)) (node (node (lf 11142328850567594852366) (lf 114362497499206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827027) (lf 3522871) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 1130538755527983112) (lf 1335431) (lf 1335431)) (node (lf 93091568025196665124454420) (lf 9445480653445977653284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15101304989) (lf 3457357)) (node (node (lf 918820095354028164) (lf 16846225512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499757) (lf 9445804941206451241048) (lf 499757) (lf 499757)) (lf 16040911047) (lf 3473791)) (node (node (lf 118208171532435) (lf 1130537661385048152) (lf 118208171532435) (lf 118208171532435)) (lf 13758980235) (lf 7986896983) (lf 954846689523761176)) (node (node (lf 88255274414891845003001860) (lf 9445624755439914237964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 48934106488855) (lf 3277079) (lf 116553870278696))) (node (node (node (lf 13221568645) (lf 1130537656284774412) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258007) (lf 9445804912619148918820) (lf 65424633258007) (lf 65424633258007)) (lf 1153045214564909264) (lf 3539287)) (node (node (lf 3422724115) (lf 1130538757407031332) (lf 3422724115) (lf 3422724115)) (lf 1614019) (lf 1941613) (lf 2953117731)) (node (node (lf 10330573028832560988180) (lf 9445399573259522048008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8707800064226900869260) (lf 17249001689) (lf 10469343260)) (node (node (lf 126456052375714) (lf 82473304375316) (lf 126456052375714) (lf 126456052375714)) (lf 53332287348821) (lf 3178789) (lf 918834384642424878))) (node (node (node (lf 4765048839) (lf 1130493676355878932) (lf 4765048839) (lf 4765048839)) (node (lf 31339772813337) (lf 9445795906519405789222) (lf 31339772813337) (lf 31339772813337)) (lf 7315726437) (lf 3162467)) (node (node (lf 117110136283283) (lf 1130533261190987832) (lf 117110136283283) (lf 117110136283283)) (lf 1026937276495052932) (lf 16040927441) (lf 548910)) (node (node (lf 1286299) (lf 8707610875103090622472) (lf 1286299) (lf 1286299)) (lf 6510223433) (lf 1108019664322756792) (lf 10603528222)) (node (node (lf 3154485291) (lf 101166210285606) (lf 3154485291) (lf 3154485291)) (lf 14564368537) (lf 3457327) (lf 123157516910646))) (node (node (node (lf 83572078723204) (lf 1130517865746268182) (lf 83572078723204) (lf 83572078723204)) (node (lf 1548467) (lf 8560226107782356140102) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 3211639)) (node (node (lf 30238650343447) (lf 1130522267014070342) (lf 30238650343447) (lf 30238650343447)) (lf 57730333745223) (lf 7986913395) (lf 15033720928)) (node (node (lf 855771350710796430) (lf 9445624753240890982408) (lf 855771350710796430) (lf 855771350710796430)) (lf 64327135043605) (lf 2105569) (lf 116553870049320)) (node (node (lf 7717953587) (lf 118761215164496) (lf 7717953587) (lf 7717953587)) (lf 2056403) (lf 3359035) (lf 1130480481410842632))))) (node (node (node (node (node (lf 286725) (lf 1130493675550572552) (lf 286725) (lf 286725)) (node (lf 12148170899) (lf 130857453863016) (lf 12148170899) (lf 12148170899)) (lf 6510321741) (lf 3350935)) (node (node (lf 1155085) (lf 1130537656955863062) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 9445795924111591833670) (lf 2056383) (lf 2056383)) (lf 7047274567) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 1130538759688732742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 44535120437257) (lf 2007157) (lf 85772107743256)) (node (node (lf 303139) (lf 8560262102494514708488) (lf 303139) (lf 303139)) (lf 119311307415701) (lf 3350935) (lf 98960878764072))) (node (node (node (lf 872488965) (lf 16845471756) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 7305793448880598712356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101321375) (lf 3539279)) (node (node (lf 86871016292486) (lf 17181925504) (lf 86871016292486) (lf 86871016292486)) (lf 4228309023) (lf 1908841) (lf 13087473688)) (node (node (lf 7896026202252887867526) (lf 1130537662458789992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 59928820162629) (lf 13798700558169410289718) (lf 100065759117336)) (node (node (lf 1026919682161262724) (lf 127552879132686) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12618104419557713788950) (lf 3391773) (lf 12080021548))) (node (node (node (lf 13221666949) (lf 1130504671069667342) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 9445561719338782097446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 106994141370981130044981282) (lf 3440987)) (node (node (lf 15944596496389) (lf 1130531060959739942) (lf 15944596496389) (lf 15944596496389)) (lf 46734412161093) (lf 13429720636300764741676) (lf 13086818344)) (node (node (lf 119309428007063) (lf 107761266884616) (lf 119309428007063) (lf 119309428007063)) (lf 7449747527) (lf 17248985321) (lf 963856087935991836)) (node (node (lf 22542605918217) (lf 8707745990788493377558) (lf 22542605918217) (lf 22542605918217)) (lf 48934106505241) (lf 3162407) (lf 15033172014))) (node (node (node (lf 10134610055) (lf 1130517865612050452) (lf 10134610055) (lf 10134610055)) (node (lf 12416639157) (lf 7674737355146901635140) (lf 12416639157) (lf 12416639157)) (lf 7315693637) (lf 3178857)) (node (node (lf 117108257235077) (lf 1130512371275055172) (lf 117108257235077) (lf 117108257235077)) (lf 117661100425350) (lf 15906709713) (lf 12214362166)) (node (node (lf 10478164998020038606868) (lf 7305793433487435923464) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1843409) (lf 8658002029) (lf 98966650126366)) (node (node (lf 11068316684945203691532) (lf 127555697705016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 680011) (lf 3424565) (lf 14362001480)))) (node (node (node (node (lf 1106053) (lf 1130512367248523272) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 140753327095916) (lf 64324987412501) (lf 64324987412501)) (lf 761941) (lf 3260741)) (node (node (lf 10537246859) (lf 16845832248) (lf 10537246859) (lf 10537246859)) (node (lf 2056347) (lf 8707836094666878156880) (lf 2056347) (lf 2056347)) (lf 7986798663) (lf 3441021)) (node (node (lf 87421443301511) (lf 1130534362313244752) (lf 87421443301511) (lf 87421443301511)) (lf 57730333810761) (lf 7852564533) (lf 6641539518842936737816)) (node (node (lf 1351843) (lf 8781713103371979554824) (lf 1351843) (lf 1351843)) (lf 9003002018649834406036) (lf 3514795) (lf 954863182198259752))) (node (node (node (lf 2483134469) (lf 1130512367516958732) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 8781541981979301953572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1585337444088905816) (lf 3424597)) (node (node (lf 1171593) (lf 891802896575283236) (lf 1171593) (lf 1171593)) (lf 516127) (lf 13282128667113555558440) (lf 85766739353628)) (node (node (lf 31337759301641) (lf 1130537662727225452) (lf 31337759301641) (lf 31337759301641)) (lf 100344237589254090412032012) (lf 16577781943) (lf 117657945423896)) (node (node (lf 56628003282983) (lf 8707691943194918322190) (lf 56628003282983) (lf 56628003282983)) (lf 135804116066455) (lf 3522845) (lf 14227767340))) (node (node (node (lf 1006706695) (lf 1130531059349127182) (lf 1006706695) (lf 1006706695)) (node (lf 7010591510958326464662) (lf 8707800042780114944038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925351) (lf 3318163)) (node (node (lf 46732801187861) (lf 1130537658029604902) (lf 46732801187861) (lf 46732801187861)) (lf 97926681079912863791333380) (lf 7449960495) (lf 548908)) (node (node (lf 828746454143238280) (lf 6125057697579801018376) (lf 828746454143238280) (lf 828746454143238280)) (lf 7449698319) (lf 16443580601) (lf 7896026204447548293148)) (node (node (lf 57727112241161) (lf 101166076067876) (lf 57727112241161) (lf 57727112241161)) (lf 12691760790363645214744) (lf 3457321) (lf 116560312827956))) (node (node (node (lf 13355901063) (lf 1130534358286712852) (lf 13355901063) (lf 13355901063)) (node (lf 499739) (lf 7969930296323065118788) (lf 499739) (lf 499739)) (lf 6778560549) (lf 3342697)) (node (node (lf 117110136348821) (lf 1130531062973005892) (lf 117110136348821) (lf 117110136348821)) (lf 44535120453701) (lf 1941713) (lf 13690830915)) (node (node (lf 990878240020267148) (lf 8707745983091911983112) (lf 990878240020267148) (lf 990878240020267148)) (lf 14295916691) (lf 8658018415) (lf 116558836432926)) (node (node (lf 61026049777679) (lf 118760409858116) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 3408183) (lf 123158993305676)))) (node (node (node (node (lf 1597573) (lf 1130533257969762312) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 6789149506826970382372) (lf 64324987297813) (lf 64324987297813)) (lf 761885) (lf 3260743)) (node (node (lf 13758472325) (lf 16845946950) (lf 13758472325) (lf 13758472325)) (node (lf 4094074909) (lf 9445804936808404729936) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 3383707)) (node (node (lf 118207768879239) (lf 1130531064315183192) (lf 118207768879239) (lf 118207768879239)) (lf 630859) (lf 16443416757) (lf 10200875032)) (node (node (lf 29140078370853) (lf 108861046964236) (lf 29140078370853) (lf 29140078370853)) (lf 1761367) (lf 3293449) (lf 14362001448))) (node (node (node (lf 4630814725) (lf 1130531059214909452) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 9445777891021384646692) (lf 65424767508519) (lf 65424767508519)) (lf 1013431976714764496) (lf 3408215)) (node (node (lf 1712265) (lf 1130533259848810532) (lf 1712265) (lf 1712265)) (lf 581699) (lf 1908965) (lf 86866250981406)) (node (node (lf 48929945329673) (lf 1153059509691744372) (lf 48929945329673) (lf 48929945329673)) (lf 114912724033677) (lf 16577896681) (lf 10469310492)) (node (node (lf 88859811120682653817520134) (lf 8707908115977032499214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076770979996205891734) (lf 3473695) (lf 98960878764078))) (node (node (node (lf 2617368583) (lf 1130538755930636302) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 9076843010646034153510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925283) (lf 3490145)) (node (node (lf 117108257235091) (lf 1130517868027969592) (lf 117108257235091) (lf 117108257235091)) (lf 1026937276964839618) (lf 16040935654) (lf 123151745310764)) (node (node (lf 972878684850667656) (lf 9445471630853560107016) (lf 972878684850667656) (lf 972878684850667656)) (lf 1712209) (lf 17248755897) (lf 117658213859356)) (node (node (lf 57728185999369) (lf 130852890460196) (lf 57728185999369) (lf 57728185999369)) (lf 15101272279) (lf 3506477) (lf 112162400469046))) (node (node (node (lf 79791760605869319544422404) (lf 1130493676490096662) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 417819) (lf 8781623064364780814404) (lf 417819) (lf 417819)) (lf 15906676933) (lf 3277173)) (node (node (lf 7822230218758660702340) (lf 1130538759554515012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 48933703852103) (lf 2105553) (lf 14362001475)) (node (node (lf 1288063580369010710) (lf 8560181037701221892104) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 64327403610181) (lf 210014640652350) (lf 360488)) (node (node (lf 1466419) (lf 118760544075846) (lf 1466419) (lf 1466419)) (lf 1827019) (lf 3178809) (lf 954875276826345544)))) (node (node (node (node (lf 1597575) (lf 1153059502443986952) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593222676) (lf 8560118002699601379364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832804045) (lf 3490125)) (node (node (lf 1171471) (lf 16846258284) (lf 1171471) (lf 1171471)) (node (lf 499741) (lf 9445831962804215513176) (lf 499741) (lf 499741)) (lf 16040911015) (lf 3506559)) (node (node (lf 100615985488007) (lf 1130538760896692312) (lf 100615985488007) (lf 100615985488007)) (lf 1053954476615417994) (lf 7986896951) (lf 963853888912719896)) (node (node (lf 98967120789636) (lf 7969930265536739541004) (lf 98967120789636) (lf 98967120789636)) (lf 65426781003799) (lf 3326231) (lf 117653516124200))) (node (node (node (lf 10000375941) (lf 1130538755796418572) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 8560118003799113007142) (lf 65424633159703) (lf 65424633159703)) (lf 1153045214430691536) (lf 3211609)) (node (node (lf 10134659219) (lf 1130504672680280102) (lf 10134659219) (lf 10134659219)) (lf 1630403) (lf 7315742797) (lf 98966985670696)) (node (node (lf 10330573028832560988168) (lf 9445408580458776805384) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8707854109071898132620) (lf 17249001657) (lf 85766739165212)) (node (node (lf 126455045701766) (lf 8707601874500905631764) (lf 126455045701766) (lf 126455045701766)) (lf 48934106603593) (lf 3195173) (lf 589870))) (node (node (node (lf 9597689991) (lf 1130494775867523092) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 9445804913718660546598) (lf 31339772715033) (lf 31339772715033)) (lf 7852597349) (lf 3195235)) (node (node (lf 86321931657349) (lf 1130534360702631992) (lf 86321931657349) (lf 86321931657349)) (lf 1630279) (lf 1958121) (lf 1597486)) (node (node (lf 1302683) (lf 9445480638052814864392) (lf 1302683) (lf 1302683)) (lf 53331750395977) (lf 1153056760108089528) (lf 86866250760222)) (node (node (lf 7181033515) (lf 114360350015526) (lf 7181033515) (lf 7181033515)) (lf 15101272217) (lf 3506479) (lf 918834384642572342))) (node (node (node (lf 9597722763) (lf 1130522263792844822) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 9445669823322025230406) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 3277175)) (node (node (lf 47830836387863) (lf 1130531063107223622) (lf 47830836387863) (lf 47830836387863)) (lf 48933166964745) (lf 7852679251) (lf 15033172035)) (node (node (lf 999886538786652302) (lf 7969930263337716285448) (lf 999886538786652302) (lf 999886538786652302)) (lf 102762974726248130400632900) (lf 3187075) (lf 376872)) (node (node (lf 3691405331) (lf 127557308317776) (lf 3691405331) (lf 3691405331)) (lf 2056395) (lf 3391803) (lf 1130481580922486792))))) (node (node (node (node (node (lf 155655) (lf 1130494775062216712) (lf 155655) (lf 155655)) (node (lf 12282388627) (lf 140753058660456) (lf 12282388627) (lf 12282388627)) (lf 794717) (lf 3547567)) (node (node (lf 24740957888523) (lf 1130538756467507222) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466539) (lf 9445804931310846591046) (lf 1466539) (lf 1466539)) (lf 7047274535) (lf 3375485)) (node (node (lf 87421443301523) (lf 1130522267685158992) (lf 87421443301523) (lf 87421443301523)) (lf 57730333745221) (lf 7852679253) (lf 7526974227183351070744)) (node (node (lf 319523) (lf 9445705818034183798792) (lf 319523) (lf 319523)) (lf 134704470204565) (lf 3416479) (lf 918833285130780712))) (node (node (node (lf 1409359877) (lf 1130494775330652172) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 7969876235535350530084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967038111) (lf 3293523)) (node (node (lf 9597722761) (lf 747687700647411739) (lf 9597722761) (lf 9597722761)) (lf 516151) (lf 1621353597059760200) (lf 85766403637276)) (node (node (lf 1253401) (lf 1130538761970434152) (lf 1253401) (lf 1253401)) (lf 44535388872717) (lf 16577880279) (lf 10201137176)) (node (node (lf 1368103) (lf 140747018862606) (lf 1368103) (lf 1368103)) (lf 135804250415303) (lf 3440925) (lf 12214255660))) (node (node (node (lf 13221798021) (lf 1130511268139532302) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 8707745999584586399782) (lf 101717107859607) (lf 101717107859607)) (lf 1892581) (lf 3473755)) (node (node (lf 29139004497941) (lf 1062940778772611099) (lf 29139004497941) (lf 29139004497941)) (lf 55531042086981) (lf 15906726093) (lf 112155286634531)) (node (node (lf 101715094446217) (lf 108860778528776) (lf 101715094446217) (lf 101715094446217)) (lf 5436399631) (lf 17248985305) (lf 98966515908636)) (node (node (lf 57727112241189) (lf 9445669796933746163734) (lf 57727112241189) (lf 57727112241189)) (lf 53332287332425) (lf 3260711) (lf 100067638165556))) (node (node (node (lf 11208351879) (lf 1130522263658627092) (lf 11208351879) (lf 11208351879)) (node (lf 12416639129) (lf 7969885260326791331908) (lf 12416639129) (lf 12416639129)) (lf 7315693605) (lf 3211625)) (node (node (lf 117110136316053) (lf 936856480001851419) (lf 117110136316053) (lf 117110136316053)) (lf 126457193447558) (lf 1941737) (lf 954863182198366262)) (node (node (lf 10478164998020038606860) (lf 7674728314962298044424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 5839167571) (lf 1711438234930348092) (lf 100066161770526)) (node (node (lf 11068532865973856059428) (lf 140749837434936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 614427) (lf 3473717) (lf 15033172040)))) (node (node (node (node (lf 1138821) (lf 1130517864806744072) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 140753461313646) (lf 31339638464533) (lf 31339638464533)) (lf 6241820701) (lf 3293509)) (node (node (lf 13758472331) (lf 13153894427) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150015983770) (lf 8781623070961850581072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986798631) (lf 3473789)) (node (node (lf 100615985504407) (lf 1130537660848177232) (lf 100615985504407) (lf 100615985504407)) (lf 48933703852041) (lf 7852433461) (lf 86871619387416)) (node (node (lf 1368227) (lf 9445795890026731372552) (lf 1368227) (lf 1368227)) (lf 9002984002601856041108) (lf 3547567) (lf 589864))) (node (node (node (lf 4630618117) (lf 1130517865075179532) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 9445624768634053771300) (lf 1499191) (lf 1499191)) (lf 1585337444088905808) (lf 3473749)) (node (node (lf 14026924169) (lf 1130512369127571492) (lf 14026924169) (lf 14026924169)) (lf 12819292319) (lf 1621353597059530792) (lf 810734798842003486)) (node (node (lf 48929945346057) (lf 1130537662861443182) (lf 48929945346057) (lf 48929945346057)) (lf 100344827939109294114947084) (lf 16577650871) (lf 123155503644696)) (node (node (lf 30239724199943) (lf 9445624756539425865742) (lf 30239724199943) (lf 30239724199943)) (lf 9076798002144061571270) (lf 3359007) (lf 14362001452))) (node (node (node (lf 2617319431) (lf 1130533258372415502) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 9445669805729839185958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892515) (lf 3375457)) (node (node (lf 83418980840614172431630340) (lf 1153059504457252902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 97926681115941660810297348) (lf 909415) (lf 1597484)) (node (node (lf 972861642219094152) (lf 6789140484234552836104) (lf 972861642219094152) (lf 972861642219094152)) (lf 7449665551) (lf 16443449529) (lf 10469572636)) (node (node (lf 31338833158153) (lf 108862657576996) (lf 31338833158153) (lf 31338833158153)) (lf 123709622509781) (lf 3375405) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 1130537656821645332) (lf 13356032135) (lf 13356032135)) (node (lf 516147) (lf 8560226106682844512324) (lf 516147) (lf 516147)) (lf 15638241477) (lf 3178861)) (node (node (lf 6641530511650192507012) (lf 1130533261996294212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 48933166964805) (lf 17248886993) (lf 13691805772)) (node (node (lf 990895282651873428) (lf 9445615746041636225032) (lf 990895282651873428) (lf 990895282651873428)) (lf 14430134419) (lf 210015311806574) (lf 117658348077086)) (node (node (lf 11142112669538808283150) (lf 127556503011396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1810635) (lf 3424567) (lf 117661971955796)))) (node (node (node (node (lf 1138823) (lf 1130534357481406472) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 8560036937906308562980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101305045) (lf 3293511)) (node (node (lf 13758603405) (lf 16846028880) (lf 13758603405) (lf 13758603405)) (node (lf 499765) (lf 9445831958406169002064) (lf 499765) (lf 499765)) (lf 15638257831) (lf 3408255)) (node (node (lf 118209782161559) (lf 1130533263338471512) (lf 118209782161559) (lf 118209782161559)) (lf 876619) (lf 1103514964915290292) (lf 918817891967893528)) (node (node (lf 55528357437477) (lf 114358605185036) (lf 55528357437477) (lf 55528357437477)) (lf 48934106587207) (lf 3326217) (lf 15033172008))) (node (node (node (lf 10000343173) (lf 1130533258238197772) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 8781713118765142343716) (lf 65424767508503) (lf 65424767508503)) (lf 1153045214564942040) (lf 3424599)) (node (node (lf 114358739894408) (lf 1130534359360454692) (lf 114358739894408) (lf 114358739894408)) (lf 614467) (lf 7449976939) (lf 954849988058832926)) (node (node (lf 48932092846101) (lf 76974940848136) (lf 48932092846101) (lf 48932092846101)) (lf 8707854109071898132676) (lf 16577896633) (lf 918820090991149084)) (node (node (lf 88859811120685952352403462) (lf 9445795893325266255886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9076798002144061472918) (lf 3490079) (lf 12214255662))) (node (node (node (lf 2617434119) (lf 1130485979774369812) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 9445777892120896274470) (lf 1515577) (lf 1515577)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 99516339626131) (lf 1130522266074546232) (lf 99516339626131) (lf 99516339626131)) (lf 954875284410613892) (lf 16040960233) (lf 123158389325868)) (node (node (lf 237595) (lf 6789149491433807593480) (lf 237595) (lf 237595)) (lf 5436448841) (lf 15638143161) (lf 123155772080156)) (node (node (lf 10920724715757726105608) (lf 134151425392676) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14564384921) (lf 3359023) (lf 116560447045686))) (node (node (node (lf 10268778631) (lf 1130504671606538262) (lf 10268778631) (lf 10268778631)) (node (lf 11584834534455200006170) (lf 9445705851019532632132) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15906676901) (lf 3309941)) (node (node (lf 7822230220957885309060) (lf 1153059506470518852) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 57729796874311) (lf 1153052362330144976) (lf 14362894422)) (node (node (lf 1288063580369010702) (lf 8707754990291166740488) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 48933972254741) (lf 2105473) (lf 4832198696)) (node (node (lf 3691421747) (lf 127556637229126) (lf 3691421747) (lf 3691421747)) (lf 2056415) (lf 3211577) (lf 138004682096667)))) (node (node (node (node (lf 1204363) (lf 1130481581190922252) (lf 1204363) (lf 1204363)) (node (lf 101716973625493) (lf 8707691955289546227748) (lf 101716973625493) (lf 101716973625493)) (lf 14832803997) (lf 3359055)) (node (node (lf 3154370575) (lf 16846274670) (lf 3154370575) (lf 3154370575)) (node (lf 12685058205) (lf 9445804952201567518828) (lf 12685058205) (lf 12685058205)) (lf 16577781959) (lf 3539327)) (node (node (lf 118208171532423) (lf 1153059507812696152) (lf 118208171532423) (lf 118208171532423)) (lf 1679437) (lf 7986798679) (lf 10200924184)) (node (node (lf 125356406513826) (lf 9445669791436188024844) (lf 125356406513826) (lf 125356406513826)) (lf 65426780905495) (lf 3424537) (lf 123151745351720))) (node (node (node (lf 11074117765) (lf 16845488142) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 8707691956389057855526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 843877) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 1130511269750145062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1663171) (lf 7315742765) (lf 1335336)) (node (node (lf 84122774184073) (lf 90169080578056) (lf 84122774184073) (lf 84122774184073)) (lf 8707854107422429315212) (lf 16577798361) (lf 963856087935975452)) (node (node (lf 1035927981061849222) (lf 7305793440084505690132) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48934106603545) (lf 3260709) (lf 13690830894))) (node (node (node (lf 10134560903) (lf 1130504671472320532) (lf 10134560903) (lf 10134560903)) (node (lf 31339638497305) (lf 9445669815625443835960) (lf 31339638497305) (lf 31339638497305)) (lf 7047258181) (lf 3260771)) (node (node (lf 99516339658901) (lf 1130537659237564472) (lf 99516339658901) (lf 99516339658901)) (lf 5839069255) (lf 17248936145) (lf 12080144436)) (node (node (lf 1269907) (lf 8560117987306438590472) (lf 1269907) (lf 1269907)) (lf 15101206733) (lf 1153055660596461752) (lf 10603560990)) (node (node (lf 128654337392778) (lf 127554489745446) (lf 128654337392778) (lf 128654337392778)) (lf 1008925627905638552) (lf 3522863) (lf 7896125297933001785398))) (node (node (node (lf 13624254603) (lf 1130531059885998102) (lf 13624254603) (lf 13624254603)) (node (lf 2056381) (lf 8560262136579375169606) (lf 2056381) (lf 2056381)) (lf 1892455) (lf 3342711)) (node (node (lf 47832447000599) (lf 1130533262130511942) (lf 47832447000599) (lf 47832447000599)) (lf 57729259986953) (lf 7852679219) (lf 15033983072)) (node (node (lf 999903581552459926) (lf 8560226073697495678984) (lf 999903581552459926) (lf 999903581552459926)) (lf 102762089264516544363790356) (lf 3285391) (lf 4832215080)) (node (node (lf 7717969971) (lf 129756331606096) (lf 7717969971) (lf 7717969971)) (lf 9224371956932425629850) (lf 3440955) (lf 1130484879457419272))))) (node (node (node (node (node (lf 286739) (lf 1130504670667014152) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 130857722298476) (lf 1482805) (lf 1482805)) (lf 6510321693) (lf 3178821)) (node (node (lf 24740957888517) (lf 16845668388) (lf 24740957888517) (lf 24740957888517)) (node (lf 2056371) (lf 9445831952908610863174) (lf 2056371) (lf 2056371)) (lf 7986864231) (lf 3391869)) (node (node (lf 100615582834835) (lf 1130531063778312272) (lf 100615582834835) (lf 100615582834835)) (lf 48933166948361) (lf 7852679221) (lf 7895909108658213191704)) (node (node (lf 352291) (lf 8707908112678497615880) (lf 352291) (lf 352291)) (lf 9003002018649834406084) (lf 3449251) (lf 100060390408232))) (node (node (node (lf 2483101701) (lf 1130504670935449612) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 7969885242734605287460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3375445)) (node (node (lf 1171597) (lf 1130494776941264932) (lf 1171597) (lf 1171597)) (lf 4228243487) (lf 1621353597059760168) (lf 10469531676)) (node (node (lf 13745439023113) (lf 1153059508886437992) (lf 13745439023113) (lf 13745439023113)) (lf 59928820162573) (lf 16577880247) (lf 112160387203096)) (node (node (lf 30239724216359) (lf 8707601871202370748430) (lf 30239724216359) (lf 30239724216359)) (lf 119311441649815) (lf 3473693) (lf 963870381587218476))) (node (node (node (lf 7231862348606289805445) (lf 1130512367651176462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802102669479) (lf 8707755006783841157158) (lf 135802102669479) (lf 135802102669479)) (lf 1990885) (lf 3490139)) (node (node (lf 46731190542357) (lf 1130533259983028262) (lf 46731190542357) (lf 46731190542357)) (lf 46734412128261) (lf 15906676941) (lf 112163272884264)) (node (node (lf 119307280490633) (lf 127552476479496) (lf 119307280490633) (lf 119307280490633)) (lf 7449747471) (lf 17248985273) (lf 100066027552796)) (node (node (lf 31338833174537) (lf 9445705825730765193238) (lf 31338833174537) (lf 31338833174537)) (lf 53332287332377) (lf 3326247) (lf 12080185396))) (node (node (node (lf 13355835527) (lf 1130531059751780372) (lf 13355835527) (lf 13355835527)) (node (lf 12416622745) (lf 8560181070686570725444) (lf 12416622745) (lf 12416622745)) (lf 7852564549) (lf 3260777)) (node (node (lf 99516339626117) (lf 1130517868833275972) (lf 99516339626117) (lf 99516339626117)) (lf 1035945575395639430) (lf 17248919761) (lf 589891)) (node (node (lf 85837127663780156267462668) (lf 7969876220142187741192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 102158438002440724053245970) (lf 1711438234393477180) (lf 10603790366)) (node (node (lf 11068532865973856059404) (lf 108864805060676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1558296054108602394) (lf 3522869) (lf 116561923440716)))) (node (node (node (node (lf 1204357) (lf 1130522262853320712) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 140753863966836) (lf 64325255864357) (lf 64325255864357)) (lf 761933) (lf 3342661)) (node (node (lf 112710479093899) (lf 16845930564) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548349) (lf 9445705857616602398800) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 3506557)) (node (node (lf 118208171548823) (lf 1130538760359821392) (lf 118208171548823) (lf 118208171548823)) (lf 57729796874249) (lf 13724904574675183108148) (lf 810731499300388888)) (node (node (lf 1400995) (lf 9445804897225986129928) (lf 1400995) (lf 1400995)) (lf 9003002017000365523092) (lf 3178761) (lf 13690830888))) (node (node (node (lf 2483200005) (lf 972862741059141644) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508531) (lf 9445705833427346587684) (lf 65424767508531) (lf 65424767508531)) (lf 1585337444088873040) (lf 3539285)) (node (node (lf 1155209) (lf 1130522264732368932) (lf 1155209) (lf 1155209)) (lf 1597507) (lf 1621353596925313064) (lf 10603749406)) (node (node (lf 48932092846103) (lf 1130538762373087342) (lf 48932092846103) (lf 48932092846103)) (lf 100344827939107644646129676) (lf 1112522164304265398) (lf 954846689523990552)) (node (node (lf 56628540203047) (lf 7969930266636251168782) (lf 56628540203047) (lf 56628540203047)) (lf 8191327264458147414166) (lf 3408159) (lf 15033172012))) (node (node (node (lf 4764803079) (lf 1130534357884059662) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 9445705834526858215462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990891) (lf 3408225)) (node (node (lf 86321931657363) (lf 1130511270958104632) (lf 86321931657363) (lf 86321931657363)) (lf 125908377247941) (lf 7449927727) (lf 10939334700)) (node (node (lf 972878684850667668) (lf 8560027915313891016712) (lf 972878684850667668) (lf 972878684850667668)) (lf 1504262754050588742) (lf 17248887001) (lf 112160655638556)) (node (node (lf 57728185999397) (lf 114360215797796) (lf 57728185999397) (lf 57728185999397)) (lf 14564384981) (lf 3391789) (lf 123157382692916))) (node (node (node (lf 40134926082057) (lf 1130538756333289492) (lf 40134926082057) (lf 40134926082057)) (node (lf 516123) (lf 9445669822222513602628) (lf 516123) (lf 516123)) (lf 15638241445) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 1130534361507938372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 57729259987013) (lf 2105577) (lf 14227767363)) (node (node (lf 990895282651873420) (lf 7674737322161552801800) (lf 990895282651873420) (lf 990895282651873420)) (lf 1744981) (lf 210015311806526) (lf 123155906297886)) (node (node (lf 11142328850567594852390) (lf 140750642741316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 2056413) (lf 3506487) (lf 123159530176596)))) (node (node (node (node (lf 1204359) (lf 1130537656016338952) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 8707610890496253411364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101305037) (lf 3375437)) (node (node (lf 112710479093893) (lf 16846094424) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009373) (lf 8781713147352444665944) (lf 4094009373) (lf 4094009373)) (lf 16577847527) (lf 3441023)) (node (node (lf 100615985488019) (lf 1130534362850115672) (lf 100615985488019) (lf 100615985488019)) (lf 15772262603) (lf 2023543) (lf 10200907800)) (node (node (lf 88255274378863047984037892) (lf 7969876222341210996748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 65426915254343) (lf 3195157) (lf 112155286896680))) (node (node (node (lf 11074084997) (lf 1130534357749841932) (lf 11074084997) (lf 11074084997)) (node (lf 65424633258023) (lf 9445795905419894161444) (lf 65424633258023) (lf 65424633258023)) (lf 1153045214564942032) (lf 3490135)) (node (node (lf 1543675923) (lf 1130537657895387172) (lf 1543675923) (lf 1543675923)) (lf 680003) (lf 9224444023324234301610) (lf 1008893184392585246)) (node (node (lf 48932092846089) (lf 8707502788712033533960) (lf 48932092846089) (lf 48932092846089)) (lf 8117504253868195217548) (lf 17249001705) (lf 819740897712635932)) (node (node (lf 100066766635142) (lf 9445804900524521013262) (lf 100066766635142) (lf 100066766635142)) (lf 1777753) (lf 3522847) (lf 100060390408238))) (node (node (node (lf 4764917767) (lf 16845537300) (lf 4764917767) (lf 4764917767)) (node (lf 31339772813353) (lf 8781713119864653971494) (lf 31339772813353) (lf 31339772813353)) (lf 1876069) (lf 3539297)) (node (node (lf 117108525670547) (lf 1130531062167699512) (lf 117108525670547) (lf 117108525670547)) (lf 1026932878448541828) (lf 1958125) (lf 376867)) (node (node (lf 253979) (lf 8560036922513145774088) (lf 253979) (lf 253979)) (lf 6510223437) (lf 1153056760913526968) (lf 7896125283639350624284)) (node (node (lf 10920940896786378440740) (lf 140748495257636) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 15101272277) (lf 3408175) (lf 117659958689846))) (node (node (node (lf 10268778629) (lf 1130511268676403222) (lf 10268778629) (lf 10268778629)) (node (lf 1564861) (lf 7969930297422576746566) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 3162487)) (node (node (lf 1237015) (lf 1130517868967493702) (lf 1237015) (lf 1237015)) (lf 44535120453641) (lf 1990771) (lf 15033172003)) (node (node (lf 10551816850382935736334) (lf 8781541966586139164680) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 64327403610133) (lf 1056865) (lf 112155286667304)) (node (node (lf 3557187603) (lf 140750776959046) (lf 3557187603) (lf 3557187603)) (lf 1728715) (lf 3277113) (lf 138005219033115)))) (node (node (node (node (lf 1597587) (lf 1130484879725854732) (lf 1597587) (lf 1597587)) (node (lf 134702591025317) (lf 8781478931584518651940) (lf 134702591025317) (lf 134702591025317)) (lf 14832738461) (lf 3408207)) (node (node (lf 10671480971) (lf 16846323828) (lf 10671480971) (lf 10671480971)) (lf 12685050012) (lf 16577781927) (lf 10200834072)) (node (node (lf 118209782210711) (lf 1130533264412213352) (lf 118209782210711) (lf 118209782210711)) (lf 59928551710789) (lf 7986798647) (lf 98966247473176)) (node (node (lf 125355399856260) (lf 90169483231246) (lf 125355399856260) (lf 125355399856260)) (lf 12618104419557713788998) (lf 3490073) (lf 954875276826345512))) (node (node (node (lf 13221601413) (lf 1130493675953225742) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 8781478932684030279718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 942183) (lf 3359067)) (node (node (lf 1220629) (lf 1130517866820010022) (lf 1220629) (lf 1220629)) (lf 1728707) (lf 7315693613) (lf 4832165923)) (node (node (lf 101715094462601) (lf 91268592222216) (lf 101715094462601) (lf 101715094462601)) (lf 8707854109071898083468) (lf 16577798329) (lf 819740897712652316)) (node (node (lf 1035927981061849222) (lf 9445705824631253565460) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53332287348809) (lf 3309861) (lf 14227767342))) (node (node (node (lf 11208302727) (lf 1130511268542185492) (lf 11208302727) (lf 11208302727)) (node (lf 11511025036863824265240) (lf 8707908139066776682552) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7047258149) (lf 3309923)) (node (node (lf 117108525703317) (lf 1130538758749208632) (lf 117108525703317) (lf 117108525703317)) (lf 98531217821732469624815622) (lf 2105583) (lf 98960878886964)) (node (node (lf 1269899) (lf 8707691939896383438856) (lf 1269899) (lf 1269899)) (lf 15101206733) (lf 2056435) (lf 954849988058644510)) (node (node (lf 59926403964941) (lf 130853024677926) (lf 59926403964941) (lf 59926403964941)) (lf 761939) (lf 3277107) (lf 13690830920))) (node (node (node (lf 13624270987) (lf 1130533258909286422) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 8707836089169320017990) (lf 1564851) (lf 1564851)) (lf 7449944167) (lf 3449251)) (node (node (lf 47830836371475) (lf 1130534361642156102) (lf 47830836371475) (lf 47830836371475)) (lf 48933703852101) (lf 7986896947) (lf 1008918473160097859)) (node (node (lf 999903581552459918) (lf 8707800026287440527368) (lf 999903581552459918) (lf 999903581552459918)) (lf 102762974726248130400632852) (lf 3293443) (lf 819754091852234792)) (node (node (lf 92487031301390908245950482) (lf 140751448047696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810525) (lf 3473723) (lf 1130485978969063432))))))
set_option maxRecDepth 524288 in
private def p17147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c42e545e38cfe178a2fdc6890bf515fe344857e8bff1a4c2ff45e98d2617a20ffc66f03fd1916337867a8887198422146438cbe110a320c65d08850f9e32483e68c7f190c1f346258c8a0f9a2ffc63f07cd17f632383e68bf719041f343678c4a0d9a13ac5fd04e9177e2ff82748aff17ec13a41ff8bbe07fa004c57f001119d60ac8b3888cb0164594431b85f62cd2115c2bb0455068e0c581a2832f11940cb402f839e00ba0eec2b915bd033603580cc82bb01ac33a40bd82ba02f20c7c18f03b906e60c681b8857b0af418d416982b205a20b5c15902d505c60ac81708343062c0d0419d831606720cfc18b033d06de0c681b685ab0ae416a44b78ac212da0cdc18b033505ee0ad817a8303056c0c0417982b605e2559c29b15650b5e15c82d685a70ae416945978572165a199c33305ad2d3e0828020969b027c0104b4b860a2d0a0d9c485030a2bec0d94b498a5a1562171c2bb07260b8a584c03116112d1e030863c84a70aec1d28252968b081c07945c78c06171a562c1c915892d060a3803516812c8601c82e68c1b2c843064b4380622bb45618b088b3307242cc4b4180be01e259bc1c916062bee57d84aa837706340dd408f883e023a0dec18d03792cae27c85230cf619bc33384a6963b193c314c6890c512c26158845d163919f6159867c8c7701b431d42cd85620b32565c18503652b160c28485166d1a0e034818d04922b2a33cc18d0cf119f61cc82de8cf30914562407d80fa0ff232dc45b161d06f624f81bc8b37165458484a8890f051459540b780aa02da172c49302070aec03082e4800f121c25a85230cf219f434186030cb6166c221800702052cfe23383790a1d17ce0e382330be62c0a59ec147165700d403c446d88da0e0c59545f98d2617e413a4b3b831a2b12128c52d04a10e4609e8078871b0e341f5839085b30ae416c4b39883a05aa59bc23103652c0e0c28b02966b013c59346818d06196c22145818b02183233bc6810ced2cce0c2804d1607123458141bd848e06f2598c2b100520b32595c2b916552cbe2d185ae965b00a41da4b2b80860b62594c185091e06ca593c2b309160e5c16f466b8cd6171a2ccc231042217cc2cc46158c2a2c8659084a4964b0fcc19a4b23892e14bc22784d29643192c3344b1f8c22198a1dac2b108ce0dcc16643b387660fc41da4ac980da2b2258ec37505990e0623b83810d0d2abe15c8aae8cd7180c33584a69637122c1ce82de8b8b2c3c027866900e6164e325859285cf050402e807884a7127403082e684a3094413f8252805f060c0174599830a121402a81b285c30aec17040b7830a02dc09482310366040c2e2866f0b3108ae03382e4845308ac13c8228958b01b45624b19821e10941d84b1781be10741c54b1585321e8a4f1cb15162e27440e689e2962f07440e989ca962b251c4a081cf12792c4e0c5803d0335023e00e808f15692c4634685d18ce21742587c48309552c360ec81f0834711ec0d14b0b81760482556caad03e12c26301866a832f060c01581e1032d2c1e05d80f2887713443e1443988760fa421c460184ea18143004b05847e1a5c2f6c67f0bd905be0ac816e960708cc0d94b018032115257fc2b300b20b7a339c66f0ce52bf60c6849b08a9163e32c858e95f719643314af9861e0bd44054af791ba08344364af586f61a2c315c67f0c551a1e15c803905b1140622a855f0a020ff22c2c6870b0a193c21542cb85620b2a308c6810c212bce119878695e3060c0cb4aef8562117418082ca805f083422f802f03312bb622e8305095517ce12f85c38b861a042f94aeb817603ba558c2ad15612ba60ab82a301f205ca573c157054e02740ba4ae5853213042b3417d82b605f2571c401078a10a207ac15508560ddc0b140f181e2003c07a4ae1831600dc23c821f03412b7e02182d485d301ac1744add885a2b6e2b8859d8b5219321d5c67f0b390ba615d83ab093a0ba256cc18d048a06f2397c45f032d19d615d872e8c7b126456645f7808603ca2fac5bb0be915f62be863d07950e9e33785f6819b0aec1d34005800a000406645818b0219d256bc5bb0cc9165e23d804505ad03360668597079516ee34185ba874f0e9c1714ad589262b32397c3a705cd17061ba872e8b07160c2e0415f804202060af808095a719bc31e4ad185760b8a566c2bb05c92b2615d8acc8b5b2b242d64acf8b1216ca566c4a105c92b2e24f81bc837f06340df4ac98d261932074c0e901ae0082071c0d301c600820b6c41d02d92b1e15d82e88c770aec25082e88c3b1a4c30e45e7882e0cda2cbc63b0b2d16362c685e68c131a0c3044ac5894206f2318c6930c6118862d1864e8b13162431045cf8d12173a31bcaa30c9d18d632a86368b0f161c31a45bf8c1a192c2df463b8d0618ea561c6090d061992560c5e30cfe1a2a55fc58b0d1d2af62d486848b471a242d142bf857a0afc1fe4abb86ca0e8a55cc1550826058a55bc29d01ba2a7a55ac16f02d60a740794ab388261592558c15b021a05f2557c47705b1196634085c28bbb16342ee457b8af619642214aad955215c2555c1f115531a642ecc6710bb1175634985d4954f02ec010417f82b605fa552c36907152a8e344868695431a4c2d646918d3616d632a85b48b531a4c348458b8b1616a20b6c15901be05b254fc15902d9) (ReplayFast.packedGroup 6 0x10aa417c831105e0ff2628c0fb02e5313e215859d0add3136189840907cd2efe2898bbe98970434156824a9893104c0b24c47883e05ba2e2c03717d1090e014845d0b8a120c22e8b0f0052199433186090c220b341de8c2e8483090c1368240988b009c22f85c4867f013419f4c4388ba18345964b458c1216ec5a24afb95f606c2620c23103652bc6019846b15e12c0600d8b008b8304cc2e04c3f88ba0b2a198c3310b2d30f601e8be8987701045f44b3f814602d22c0c581167d30e62aa8226986f11640e584a8986b104c14d8566837b06f41d84c2b88e600e46154c3385de1952512c48305ea2892618c611072630ba227c44f0991166e027859a985f013c16f4c2d890212aa5a8cb5100e130ae19882d6984f013c0e68c269853071c613c13700e5309622584c8984708cc3bf4c2186520c241654c1f874a093a11bc573046e07ba2bec3970afa2c9a60ec21f0339131e0448164898b1314263845480ff107403f807b07fa09f40b74c1b880e2b0208ec119023a008260cc155080e17ea196c4030659305e1568425023e05f260ac2ad021a05e2609c425021e05ea608c425021e05f2607c2a909a22ab2606c2ad023605e2605c1750b5b16b42154bfb87a22fea53cca6d12fa0bc453c4c0987a62f02603c42107a610ca602c365077a0dfa601c9511462072c50b4c0181be19d25f5c29d17d52b962018bb515c92ffe0ec81e697fb0d942ff4bfb81be0e225fcc419156d2fde34b856e83e3027426881f097eb02540b54aab89a22aac2b94bf3893e06e25f8c3eb076105de155852102ed2f565ea868a97df0aac2b84bed8bc608525f5c0dd02d12fa623a819e8bbb07c42ee835082ef04042b9869102ed2f9e2fc85cd03c92f962da81f08bb711d40ce45b58b6a176a5f1c1a703d90826104816697c3174c2c5816697bf1304207856897bb103c5724bdb8a1a085a5ecc0bf06f90cb6189832c97af0f6c21c4bd58c560dfa5e9c0090c852f461eb8bc0979f0a542868564874718d41d14bcd815602025e5c3db17812f261f9833a978f0cdc5e2c47305b12f0e1c583f706752f062bc8bb6977f03941c54217852a085c2b24bbd88ee0b5a5ddc36b01791636317858d04352ee60d3823c976f0d8c21c4b1b96360cea5dac68f0c3610a25d9c09d02ed2b3e56783509763108c5584baf962207922efc1f5034e177c311c5d903dd0b8624e82e08c3f027426883510c3e188c2c485fb0b6e1a640bb839b0ae52eb62688570958303140b142179582085a5d5c0eb153d17f62fe869a975318ac1bd443588420f4c21a4ba78a4215ba2eec5dd0c4518d631a869a8c07180c3474ba588f206725d1c04103352e86237819c973f06740cd8445001606ea5cec06b15a12e6e23785f5806e067a2dfcb77041e17d21dac03316ee16fc1da4aa780c62a9a5ccc48f03612d462c9866916a12e5e242804d067e2b2c0fa82a1172b15fc2eb81f096730de459c4b9386a216243124b9180ca197a5c7c48509552e362fc85cd03cd2e2e01e819e970711ec5c14b898b2601c25a2c46b16892b660348ad88443010423c822103412e1e319839e85ab00fc16a402588b6009409885c48b37120c17e802708be166a5c2c02900e503ce05d821d01e52e0e02282d88b37166c0384b8183d60cfa1c2c04307090cce01f833296ff18643124b7d843a06825bdc06d15a92dde1078b7696f311ac1654b7788d2066225bc317096d17d62fa825e8b1f122402681eb00e2163c0d84b75806e0b9a5b9c47903412dae01982ef16d606625b8c44515992dbe08480bc827f017409f807896db11bc0cf4b6b8b7619945874583806611ac5b5820d0c1e160c0cc4b6b86ea0b325b4c47b033d184e33e83990afb15f43094b67806e066a5b2c02f16c716ec33284a696c3037414e841f153d2d3622f84aa968b00cc166819906de2d1219fc485039606c219cc33907da0cfa585c0bb169a2c2a512ca250e5d2d5e22e8b568cfb015c33e4b5f885617ec3274b5d893e06ea5adc32315dd1a4e349899e96b309ec0b74b5588b21292349c69316aa267a5abc60d0e5d2b1602a8ac496ab01844e78347158e12644e94b538cca129221ec6090cca10f206cc0d901792d4622d84aa8e5f00b43974b3988ce0b3259bc3f3086d2cd610180bc96530fdc19b4b1b87e610ca257c05f0cbd057e0bd83f102bd12b616b82d508ee0e2a21ec4af087a12b2584c42302f51a4e34989ce95bf198c2524385870a2aba55ac06115a1057e0bc817b04fe0a041f980bd02bd289e18c8080915722ac45683fc944b2b0c4e64a23939a117401886650c120b324e6c45d09511cbe1928aee8d270d144e646898116008233fc2ad0cf7108c0bf467188320a740b7466f845a14ba330c41902d5197e24d81ba8cbb197451382eb1449197617f82f31445195622e8b0e8ca7116425340f5880e03d22e2c2fd0b89192e0ac8ab48c93121459b45f3809a17ca199c2b90665191e1598b1a8307060c397416382aa058a0bac15702e906660c1819882cb05540b2416782aa059a164c2b1059105de0ab817682e7055c0b941b5830a06d216fc2b305bd06c60c281b08c0b0c1458445f18c0a17c22dbc6050b6d16ae30285aa8bfb19542fe461b8caa194a301c6550c35167e32a859e8b2b180c2ca43678c960d9a004c64b0011186633886188b97)) (q (ReplayFast.packedGroup 6 0x2dec5b489c5149a2e5c4e781c70b7d01564ec85330a6e26444bc8b7b05d2256c49d812f00aa08c426d898f16d212244a9820f0382097c2e18aca85c30b8417982fb09e22602170c98505ee2b52015c53d0a6e00ac17084f1062f0c5c53a82eb151d0c5e16d82f313950b9604a833885c300ac29e853705c229a454082ff09e2272a170c491020500ae25982d905ae106c29280af06c200ac27282e0805714dc2998a870966124416b836105b20ae44ec8b9b05ca00ac0e08a4900be2d72015c20f08d22664015841b06de2ddc2de86730a1e13dc35d80e500f2006458084c5062e0cea35dc6bb0ee213140f08a8285cb0b9451645258a7a14dc29284f1151e136c1a18a9895ab13c454745258a6e0bcc27889fe85c312cc248833b05c22b5418b852516010f2e09683990795276629b853f13c9123e2478afe939729bc1768a7a9283272c4ec81c31281285e54082e91676271c1188a4e87e30fc421841cd839a25444af81c112b1073665481cd038e285a654ca1d038628f252ec9cf152a083c52e4ca78c7614b459d4ca5882610a431b8ab2965f31fc597817295832b045978c50876707d41d94bd5979e14345ea4c458552313a60dc1d118892dae0138b6a811f0564047410581a604125d6c2a917590a4e1498c1a972f009c4e74b0b83962e5a2efc2a10bbd187e155861e80c7018c5854ca399461f841e3872499470f241e2872899430a943da4adb95b610aa64fc9670602260a612c2990ac9059614b8164929f2f7439c40e584ce0392068c0d1129d2dbe327842c94fb128422a4a3b8f4a04043d6436b8d060eb206cc36b01b1286e1848a6a93b7276c53882f114f928564ed896705de25c24edc2fd061229924aec4750991253e1b6894e85a7165c16981dd08ee08a2227c44f0e520f043f6444f878e0ee43954447888e113a101c7690eba131c39840938126008206cc20301b11dee153877a929f080c5b7494d888a309201dc03b13b516b62d681729297253c4ae894d038a07444a5495d929e074c0e4894a929b25340e58a12929f253c4ae81c1039a252a4aeca3b038625724a7ca1b142a071c4a74c47812a311a64ec4c118cd326e1538c0a97730a845dc4c9987d602f200ec2990f41005600a801c992f1c5c5ee8726992b07640f74c9396d2176c648cb130671323e34980b497db16842d18bed0bf132360fa8ab8970310745c04c87990e1e5204bc41f01b6025a49fc2a5127d025e04b816a8a0312742804c4b819230125f6c6950bae06962b9851703492ae60ec82910afd011e1688046842f143420580c9042d255655c8ab3017e255255fcc89157e2f3a0d2c27103e606921d9c0fd0765082e34285a105262ae41058ab2960b2fb413a4493892611520c0c2ad030125562818aa4834b09340d281ee87670a942908b05174d094660a810d12aa312a08ac52d022a094456483b2991712e419c4c8985261034065816297b7104c0658bda990f1f6412b87ce990b0aac0b94c69855605d21fbc41b067a0fdc1c74b118b5618e22f7cb11006e088a12dc7d90e5a096c3ca45438a86278a2cfc8170ac6204a1e1c3c30fe104ee2f7859f02752c461118c69033d07a658881e8927f14842b9411b8236045c010493d88362a9211cc2a518ae08e40b943ab928e24fc0e2893c827316c41d5813895bf0ab456f40eb8a2610740754c6f98d22e2c1114c69844611e41134c678532079c2b4cb110ad103ae0758aa497a7319c0f341ad835e06b45e941e398d2078a635c1d903c52a961e78aa498d302fc634495798de14ba0c0c425023e06024aacc6b049d252e4aa894b039e255a1c4c3f907de0e22641c40d018e058a640c0c7180931fe14d8ab887670f541d94c7d85de25ba4c4c98912b531ae24f8065037504061558ba7020231aa63dcc7b039a071c4e44c7b927e070449e4c7387aa31ca63cca4312b6073450c4c7780ba048a63ac5ed04812aee1de8aba8bd317542f481ef0ad608f256fc52d023e093a28fc51b0a3e15ec56f4c7397e62cec0db8069076526264a981c5131131c607e852104812f0e20d8bc298df0f542ae4c6d96d208a2072c51301ca08a2635c69102e531a60c8822897930fa45e44b4f82162d3a082c10517752c5e1e88369162d271652689c504622972633c5d10b4d3196041833a989b0d946264a2386f2288a5f2caa115cd276e06880208b03160459c49a395ce0a9c5f2418f862e0c640c749a193f6273c0e289da933f26844cf81c513452db601e8b6c803b00740914c6380be06da03dc41d00f5318604d817e97570a745d5438d81ca0e32282c5050d01310e14e8a9e84870bbc1214c378622310a2e0c3070b8130a62428c3680ff056403f4c27809a30a25b5c2fb184d11ae2358b6a811f00340474c5f88fe2d525fdc45b18592e061b48bfa865b0d5c1964ac185262b022cdc1d10b3516660268b8086cf0adc1b341ff831207fa094c1290b31131e14b84c6974f0a945d34c49853631225bcc03316f12e6602c8b98983b11e460e4bcf88162f3a62ec30716592ce60188b3897bf0a645ef4bab883a2eaa323c0570c8d2da60228b68834701140d14c5b85562a842d48c5998ae05cc28b80f70761131e20884c680f72a7c0b7807b01d1315e155856e8a57102c063829b02c5149e293852b09893156289838a98a702546004831880e) (ReplayFast.packedGroup 6 0x1e6c33185210cb211943c38245118117d61fd83f507de0fe40e588c115b213ac222846d922a2e2c236405b8a2e13c402d84f30ab5016e02d85c686930d242ff45c789e2226202dc5c70bea117424580490d76074c25286630c22191c31e84f309c2016c40d46bb89e623842b584e111b518f65ba88708beb01243c645f38aee1e522e3c4f311ea15ac2dec4e111dd140601b88e908ba122c02483ef07f22b841c38919094a199433186090c222724323886510f6087435d44a780822df2246c8d903a6204a23dc1c7166511b6194882e871723d448e8b2d12650a2644e834d1079016e2b588148093016c1c5859700920a2423682f705e2239a236c80d05d62022144c4f10511012602d838b0b2e0124144880b11c60c0c27888f687170a2423d81a31706016c024838b08da224c40082fb112d11ee144833507f60fbc2758b6d06790cd61fd83ef066e30f419a438b84fa0fbc14383f90a2630e41c542899132012402d889305fa2002035caf9101a0bf447b405b80d6016c02480b308f62da414484db091a0bac424834d12151236422834d11dd0a2649d828888f702cc02485f508de11ec49d88fa836b211c1a388fe83430d0c42740b789e223ea035c037009201e40da82b908920684059827d050e02dc49d806b0a920e0647d828991d60bac48341b5806e01e414483fb04fa0a1c0da848d0a02129c1c081a28a030fec1448037036a123403c804904fa0a1c05b8b3d02921404637819a8a030fec1448bcd0369123605880ad010106d601b828707f2062c010848d0369129e01b807900920fbc1fc80b703462efc5c1449386160bcc47d433191f2244c17a85bc836b01241fd83ef0b8a02cc057833b0b2e02de05b81b511f20bac48241b585fe0bb447b40b791c6239c17988e880930a241fd83ef050e0fe40c582bb009206d405b803700c20cc42e280b3015e02ac19d80810b2e00844ad848d85ce2cf405e4381870201aa198c12b066106d60da812b00920cc65b488ea836b01241878311036a03340e58b69159222f2145c06d0c7903365b488e9051623c406688bd167601b431d822d0c7a0e4c1d288ef11e611fc59540cd890a013425386630cb22b2c11680cd132221dc11d88f285170aec16d85610abe062c23c854d145a11544df88cf117a11f444241b5809211640da88e709d623b20dac1a31706144c19840b780922da44044049816e0c240c58049060217d42af85610576115424c881507ea0fbc1fd828b0a0220640da880c888713ac40941b58ad604a6279881a80d72cf40a48226809302dc180830506120b04141828708f20124406895b121a00dc030807905ce2cf40a4887910c6293c4698129117d012623c8475088a11741588283050e08ac5b8804900d601b403087ff100a203c40988170ff612142708815096a07ac0da88190a82092c4c841b5830a13e411d84430b8e06d205bc12b016e20440308b71025602dc2fa88108257062c2378492816f0c1c1818907122602dc2a0892509c22484279856b124d02de06688d705060a1c43e812b149e230c12581c704622644492848d016e071c38885f307b2081c3c58b730a1a248a4c8c55f093a2642527cb3b183e18ea524cac3167128be0148b5a945b15842af82bb14f90ea61d48248942f12ec001868093b330cc297cac3138909262af849f049214ba079c04101e5272e21e8c5c93930bbc59c49c7901a0c2c40749c588ba0c24598433188b2116c495833112191b262b086c8892715842af82bb092526fe2b083fb05160fd41f788f311c60aec2804025925a0094435455d89e61572442c66b1665008e011845918410b8e19482ca816f002c020886705c602da324c04d0c9119ce1848b848b23013415d85610abe062c339845508ae11e44df8591110a14bc1d289c4910b310444249c5890a013462084ab10ee220c43d89c50cc916464df855f10fa24944758923025614bc0148073074a164448989c58c1231724dfc55f137e2494475852f060e0e9448949bf8abe0c4418488f311d226461d2852e930b244c17e880e92b7256c4748301120925e646a82f911a125b61d88ab492b70c1418588e692a7225c1858894927724ec17a830111c524ee47b82ef11cd24e649c82ef05f223a249cc8f9060a238a387cc2b12551b2624c84d28d7704f458346738ac2157c0c582b908f611522e1c46106e60c8c16445bf91fa30ac47b45bd922a30ac482453f88ba116c478453788362ca41c74525843a2c4a287c48515f513de1d581d103962722262c5a31546186c07ac0f515650e46014846305990c5e02e8035072101560f081eb0d9100ae248802b001606ec29b853d13b200ac02a8043007214cc29f80450016124417084f1062e08a423482db05d22b1c0a8852d0e1e1c4452e8a17061a2644107895288d311a42628a8105ee2a3a262c2fb061a29ea234c98513020bcc4bc4317862e261409a8938862f04dc09889be85c331e40e381c112a50156015800b092214f429b84f1159a0c5c53d8a6905fe2a02015c5370a7a00ac02a84f105c225b44c282ff13010b86170830d060e29ba170ca7506062a3a02ac5370a7a14cc4ec802b05c201544c28a9b15022dec1748a4f138e071c095823116d228bc01385be80ab14dc29e89d900560b8402a830d026e276429f85330a6e13c453d8a9505d2))) (q (q (ReplayFast.packedGroup 6 0x16641980a7068a212a020c057008200140248561068a04cc26f815101e6247c493884b1186118c09a80590c0e18442698497124a2c9c48981710a9a158c49141719186235c0e380ab102103ce020804901e5054624d84d28267008c098c33500b503ce2418b5680af0d0c44e40418046239c020805709b623aa02dc56112b9015e01188e7000a0d0c1a288ef108a2e4445e81cb01562022027c4d311dd00160118005066a158410f895d11d901061a188ee800b008c19a804900ae0b1402d846f00ae118c0208031017e008c02480f3000a0dbc1c482cd0a9a181c30788d30c221654027880d006e0b9c29e88790c8e243a027c04f026100162af85150a9214cc2a58207120a243c4698375000903ce05f83ef07f20e3c119890c80b7015c0208031017e008c19a804907de0fe402d8479071e03cc241813314462432099cb5b15861952079c90712460c8c1bc879e80b7015c020803100460cd40248b8b00b60b14483405b88c6120c25486650c122d6c09a882c80af008c19a856100ae25744844057808202fc024818b00ae0e2402d847901e604cc1ba8798826715842af891309621b0c22a40f387f60fd41f783f909062d2c5128915187a20ba02dc041017e015c1c480490f320dd41bc891880af010401183350092015c02d813301e60b6c1bc879881e702fc13e83ef01060c940b8879f0e6a0de406580c712461e1438a826701e504ce0208023066a016c0248a251866292416d405b88f2152402d8a2502662e2c41a41338ac2132202dc5610992247a02bc023066a01243cb804906ae0f5c3ce404180460cd4024825f00820c943cb404184be016c0208023066a0124162846504420b6c0a882c706de015c099881313b2247a099c049187a1fe4099883285b724ac61e8838858f1174233892282a3054402482c586461e5a12fc05b004630ec12f41338a5e196a020c05b0082008c19a804902660b14416879706522fa448442c5804630f412fc21f121108ce3cc83730ac624142a78910843f008c19a80490f2e06c62608774828b09f41f7821d028a03c4057816e826b00b4171413380b604cc1918325026a05462378b8b106a13541a18836826b0c941918049026a1e6416282c700ae054441987f9009e30cc5c4866880af012418b805702a330f444d4057904e20cc410805718820d0c0a88825172220da0a8c345103904d61108049094e087423a83dd125504ce011812f866a01243cb40f391ba1b1c2b0855f05060a1c0c5846f08aa1254248824d119624c4119878880b7008c19a804910c61e5c191832510d230f440f40238092016c07985c70906008c110888f08ba2bb45a586630cb2184433e8855025e21bc341885b00b206cc0d8848f045a0e4c59184d110d504be1db82db07ea0fe428b839701630eb43cd40238b8e120c079805b076e01242af83ef07f2062c1c3853f004623c425586630cce18441d3867d10ee04bc1bb885f016220241ee831b185e081c10e88f307260ef4467846d04be1114337412f876e0fe41f78387025d008e01185c6825f01243cc40f380b60edc27880490abe02cc09788eb1022013c079847904420e2443385150b8204cc1ba821f02a215f446b8925038e1a0c46140f389e204bc47580b3102200a402d804912460dcc62e86070c16183c3088ad30b2a0c6c1e5892510fa1a0c4618c2711ae14ec079412f890602cc02d8049025e20240e588bd09c213ac47788ed18be198c308831b0cfa23cc3418876825f04bc241805b076e02cc2af8135004611e41108443843e0e2428a402389d6016c24180b3004624ac61b8812804702cc02d84e1004604a62cf812880470124221892d18be19943048023069a123641c80a710a1110e2418c36826b201c275848d026a30dc46e4135876e01241fd83ef08f208845c5838910ba0cf409a8826825f120c278805b076e02cc02483fb07de074c0e48809100a110c275812f08f208845c583890ffa0cf43fc813586ea0ca43f9412f901209541db881706e604bc3ff86830ab1001609a8397000a15f2058c03704fa0fbc09e8aeb016205ba280c8890392222a097c12f0c25016e2e3805b0092222c3c681d301662002098c13100e511b632c85610abe1b0c22a849f092e22f447784d11731050e1fd83f507de0fe4275846c80b7016c450854100b613c4489891b090614d448c88e9122601240a1886508cb08745d143dd8f3214343c1414388ba1aea079c9270ac613ac48f405b80b61194447854d09e214040a183dd06de03cc2fa889e8c7b012425245f586f2215a1eec5f508ba13c4280814316ea153424582b300920fbc1fc863d094e0e3c1ee88170ffa1aee3068b3887bb2cc41ee8c310c0d18f622e8049088a11d456c863d102e24ac4658b31158630a231ec45d09f212943328609138a0b341648a17102517d6278850102862dd42a6848b056601241f783f91246204423384f90bea181c3088c2f07260f741c784a7088a11d456c891f118606142bd84b51242137430ac563124d0f761b183dc8beb119c0248b391662219c1b780f28a032264024848b08ba129433186110c8e21c2232c48b09e2012448988e908ba119443d86150c8d119647484f11226016c280880f0052117402484650bea0b2c27584e10c12245448b866518bd11961fa82db0a2e0fe41d6848b139a) (ReplayFast.packedGroup 6 0x15e17f82ed12dd012e183804a809f061c0c4857e80970aec15c830d05f6298a024c2bb15162a5c1a18a7e807b012c1878070806f1054219403180660b32016c49f0ab100a633e887480470d140d0400591f60d0c490400396d204cc5648005026604ac0018023009200b447588c30052118c1918185009a0b2c303860f0b2a01c40e388d7007a248c0278921006e1224018404f89be185201bc84b068e2482018c8eb08c60ac403386c9124212d42bd84f9124a1274566402d800a000c01180490ac200b445e81cb1852198c32c8031064e20a45c580a7088a21142cc804e8063008c1a9812e805b008c0028003009228bc3048665185200b40e988bb007a2d5423f8031119100b60248003000a008c21e8a2e800b04cc09582bb000601242b0855f03160294476891f00520014494849908aa11e4495802d118e12140e5804d16a100b60528133000a0a2c4944005814a04cc00280a5004600b44768325106a04cc095891f000600a402481cb0b1e029c426402d826604ac001802306a60cd4024879700b6247c0e580059592231a001c003000a04ac5cd880a80070014449802306a60cd4001802d006e016c4094037814a00dc0578834806f015c0368037014a1174011872f0c1219940308049094a121402c88c6814b008c1a9813080db0aec2b0855f031623b447784750932115202bc02306a60cd402b805b11d9015e024847f0046117425286650c121cbc1a9833500b620d40528347109900de01b802306a60cd40248283050e094c05b805705ce2cec19288710fb6222411d88a080af226c61e8822805b000c0118353066a016c48f400380ae000c44c888f006e0a0c143802d167601b405bc06104a601e41738149049d01b6016806100b3062c5168479167612845638b4907ea0fe433c81bc805b2274011832308b200b444440319196137c2b188cc805b008c1a983350092121401681c90f2d00b60c5855f0ac20aec24c845508f2008c024802d0c1a2bba016c049006200b402c860d00920b241b7806d06e602bc41c406d91aa0514432405980c22cf4057881e8007015c15d802306a60cd402485610abe062c40888151012116424c82b10646115423c8817016e1fe402c8b550cca198c304867716b6170c59c82c90006203c3fe8505088201b44028b13043a201c0e480f280db126459d806d045a2b1c1c983a50a46206202cc059102102de22c872f0c1219942528059890a0a2c40240578046012402b8811101211fc05b87f900b21cba05bc023014e0d1c3fd40598c1219945aa4057806e067c0308b708047015c0118005016e015c095889880af008c02c85bd00b2008c02b8005019a04a4270881482532d1c44e405780b2008c02b8005019b138447f405780b2008c02b8049019a00f4270892d00520ac422c81291192061424281cb009a30a461b86650cc6245c30486590a8230fc565892f0976147a094cb3b045a091c497848109f2129433186770a460e4c31d40cd80b2008c02b8459019a1384251804905060a1c46d81d302520574527824b110223243c382350b21033602c802309c2236c0e982bb019904a6250849d1192192449740cd922e01242b0855f0316033423c822108aa21ac23e8b42819b245c4e5892c80b3008c0b88133016611fc02b8459009204a410f8609046601641db888b03a6033401481b1187d016602b8459000a01240c5825f03a612a433186690cb2164c02c88f108f228b44df847b1179016622c8049005204d461f8059123211e40a14059809200a40e981370c0a309c339804b091a062c23c822100b1097e46788d511ba1814110885c8467008c0b882330a06128c2ae42338046015c099817108fe02cc094821f0c1212d422c8049076e222c0e980cd0d7e1b042828390843f11fc22c804916a504a602b845900922d4c404805708b212e40248609026a1fe45c58479025105c609980b308fe015c22c804902e2199433186090cb200f4564821f1012205c09a8b390ff214943fe421f807a182402b84590092087c2cc88bd119604d459c88250a4a216a10fc0570c1200f422c80490466097c0c281cb043d097e45e8841026a029c412423388b208ca01ec55f08f2088401e423391e2214409a80a71071087e304847f096a140c10f85410a76158c1c5421f8c12116410f84f90d821a0210fc8f310a604d4053883a82e3015c22c863c826700144494059945a216a02bc4eb113500f62a684428047239c00288f70256241c22e8335009209f4143818b004620b402d8909026a1824332803d121a11e41108c1d174a28b42f788bf1852203201ec8e708ba04d430486650562140c01e88d318be242c02c81d30392203425788be807b239c22e81350c1219942b189110a76243c24084a48047001447b812b120e239c024803d1626067c1038479121a008c10e805710c5008e00288f70256241c01e819f08f2243461e890911ce117415883350092008c02cc0590ac624440998539121d04ce5fd84f90902198c079c0f30eee1ae425d857a81e712f426086c50af5016648688e707de0fe4482838706e61e7c260877880af117459c85810c1210fc5a9402391a6074c057880c800b0014011889480830d34424400580ae136c0208057000a15840a88059068a03cc0538825039602ac3fc40f3908220740e580af0ff5)) (q (ReplayFast.packedGroup 6 0x8c43bf402780060a1c13e8503044a140418882fd115e23e4013812d16ee01342dc82e90cb22b1443d4183827e0014280878c8293228c279813f12a6001409f850107ea0a0c055817f043904fe45184ef113104b646a820f123101ce445820f113d0196480820f11a101361438283049a2354460804d1235018640c80031006201c1418287100a0934026c1c1184500f6001803d115222dc1088858807b2bdc107821310b900e600188b9041a21ba002c8a309e6228c03080050a8e0102002c0651146001401c8061036604fc444804d04aa000c01e8b8f0cca198c33485bb0cb2164c19f82a10a7622e43fb80270332060c03981f5157217ac11f812d0aa6246a01ec061000a00e403281b3111205240dd81b500c200144448485030a16ec01e8680837700e437341b5800a018403281b30a3604fa01ec8a3000a137c01c806100ca06cc4448485000612ac33186690cb2164c19f84cb03b6242c45a87f5004e06640c1803d05222c2a0d9c00303960744453413f80ca018401c88a3000a137c001813f116a232422f804d036504fe03280610072228c00181bb009a06d409f853b117106ee0028888836b11fc001804d159619643318bfb027e151c45b413f88be06ca032c13f00c200e4451800509be000c40288151006121422f81c5169a19942dd80650ff6029c00188030ff2065c2748812827f018401c800500060fd414180ab1112221c0bf81c5043901960f580530a1d018611d88988073228c11d80390aa6241c1fd83ef12260bfc186849311d601844084039914601941fa83f90a76154c011895b120a00e417c813f12da23da032c8a307f60fbc17a830b0aa6008c4ad88f900c300e4030848709d202bc12340418006117c22d88b68047271c18783111209001645184df04762b2400288a304762b2403280030046273c47b890b036a074440680ab0081008e451823b1592019401182450375094e00188b503a22052122c003068622d42cd88148377000c1fd83f507de0fe440588ab11fe07440dac4d10ef9008e0558023036901960328ac9014724ec1c0406589d22b2403281bb015e00e405141bb80d6241c40882f711f5028e1fd83ef067602d416b805f088a06ea032c3fb07ea0a0c1f780a700ca0cec0dd81b7088a091416b817d001a028a123c33b07de0fe42564005800a241a11dc551114508d623b8a2c843b1df4024875a829319945c7414585060a1c28b824d15e5024e142827b04450236003808d0125050e00380910d1103b604580ec80af113c3f787f1077a1cb2024cbad0d222b9a00fc34b16bd001e00386e900920f6c37e83d90de2007c1ac8ae30c9a16a45d686da80970d9420084290c9a16a4318856f0ada0e7c1378348803f001c0a4821c80371934009c5a91759001e00986fd0aee001a009c01b0846056c374804907ae1144224801f00260ae435180570832192c15f86cd012a1bb402584c9098223b202bc04907ae1bc4211815b07a60aec02b86a9018e05140258417057e050c430414585760ae40a189bc80371ba402483d707a6007c00d81210d461bd437886b101f608d402b81450d5108d635186e900920f4c37a86b101f6007c00d812107ae114422480130572106432586cd012a1bb402584c90982270a119c57717b9088614b8c82843f26240e181d114a902b605689d6843b15dc37e41bd8b0a159a0d8c981038629320d0c289112503be17a830f12c5015e02b801f00260f6c1eb80ee83132af45ee41878af210da0b8c40b06ca03245ea415d855a05f20a4c3db00ad012e02586e8828b031c4dc41438dea0b74374413785fa2592099c2dd069d04c61ab842c825f144c1ec838c82570cf427583368253076404e89a281e7107c5fa40cd86ae2b9205bc621085d02b64a481c313c1029663d894080e3193c036caa3179d016e2ce842880af1ba4024c06d0092015c15d82ed05fe27c202bc2bb057201244f482f313cd012e37682c30de101260098449033e0aec4f9804b05720124059805a8093012c15c804900da02ac05784db09ca2f0419c80570daa1b441ad80a480db02cc0254049809602cc02582b900da02bc26d84e500e2078402440a5869a26ba038c99b05d6265a036c2bb057219744e7405b80b629ac1778a8880b70bd41758a7080af2a341758a7280a32c741be404b8572014402b82fb05da012c17c84f112d1015e028804b00ae0aec15c8311060e13c4533405785760ae4028804b12c60c14278897280a3014402b82b9057613c44ed405785760ae450a898309e2014615d82b900a2259c4b882eb12f5014615d82b900a20bdc1818a6480a30aec15c8a6b05e229da015c5310759001e37482bb0572015c003802b13ce27a44f682fd0166250a015c6e900ae001c01582ef05e2251c05989fa80571ba415d805713e2001c4fa830901662512003c2bb000e27c427689f6800f016c157801b00260bc4176806d13fe28044a4802b0a9215545088a0f13ca119c27c84d909c601e41738a0d141602b409289c1134a014411a839d000d01b602d82ed0a9e13b44fc405b857227bc27689e880af1ba415d82b900ae016c2a7806d13ce0bcc4f5406d85fe0bac4f9405b85760ae402d89e705ea27b202dc2eb060227d202bc2bb057227bc17589f68097012c15d82b900ad01661848c7c80af015c4b182f312c9) (q (ReplayFast.packedGroup 6 0x134404e817682a32ae40a4c695175905160c6818b027904fe20b8b1a827b13dc1d589dd0386274209cc41507ae10c209ac12f0b2e0392096c20104c2089a093c40b0bf5047607d83c10b59046e1e0842a81db004c5e740e9878220c2071c341068617ec34a856c80f7301403d8c508177168c55189548163134456e40a3827205ca03dc62b0b6101ce0bf806b84ee05ba034cb690b8a0ce2032c22916d20fda031c06715a10186200842a80bf0d941d04053882e0d7c21b404d820e04440464007800e2a9a01dc00700750106003811a807b001c5a74039800e01ea01ac0070a4d00ce003811c8063001c071402f800e03a2016c00700c500a6003815e804b001c22a4021800e0082002cacd08960af2000c001005204fc45184f3112a0c3c05588008003001409f80250002228c2a280410a721404444888b107a228424280530cd62c0a014c005027e009428080011146222444581450a722282013c405037900965648025095e02ac0d04025800a00b401488a3027e0004564854500060a1c13e8223007a1ecc01383a900d2009432f84d104a5009e001828704fa088c0a588710e4220040938856804b000c01288d1115a2404481886103062fea012c04100062c3c33285bb004a200c403802f0ff900962688027004a236a016c8a3000a0004001827d050e2d040168545044900b64518005027e000401685451592128c00189e31126221c447807308d500b65648283050e010c1c182d9088a00b42fb8017017606fc29c824e805b000c0928893110e306c40040299146001409f80011592128c01484f300d500a6141828700be00b459080b30145009e2b081508047102c5ea4001800e00040188029004e008c0c6813f0946001445185610abe00d42ac849f0d06329c22a803908e6120c26f803310ea236c46c867d163e317a01ac007031a15842af8477145a2bf401a8039800623440e788ac806b000c01988a911b6074440380ab069a210a019c003039e074c45a880301560d3441f402d96ba093c0db400180462b240038031004e008c0c6813f000615841fd855f07ea0fbc1fc80011156120c016849f08aa115c58786630c2219f43418872805b0fe41fd800307ea0fbc45580b100060e4c1cb8399117209244394001800a00a4013800304fa0a1c000838504461e0c00380050046009c2af8561031a00a4000847708aa0e141fc83f5093e0eb4018802d00660e5c3cd401380261a12019c8d1041a2182016c03911bd0006003813f000a008c014818d094615842af800108e600b422a4001800a04fc22f80230062009c251803311b223f44958483161e083c33286630b7618442ac81990cfa000443f82df07260922019c003050e09f40028225027e117c01180310052009c0198065007a120c58780430cca198c33485bb0c22164c0cb867d1116001c0c6820f16d620e4441881700d202ec09e80ed004100ce001828704fa001411280270f8d00c60148027027e0014001827d050e22bc46a845f039e013447c8b0f0cca16ec0178865070a089409687828053009c011813f000a228c01488e91592000c457803311aa073c22f855f11f211ac5878207025a1994304803106de1454238891516b613cc4824029804e04fc00288a3009a018422f8029119e238c0e78483161e199433186690b7618442c9802f0cfa2dac42f8877062e2022014c45f026a2344241802903a2201c25284830cca198c30486110c0a19f442e831710e900a6241845f04862c3c5a588070cca198c42e80350c2200a209ac45f039e0ed409a81b3048624040a4803308be157c30485bb006206641b782070a2a11c447e8b5b09e623da0d9c45f0abe202c40b846b161e081c33286090b7600c45bc8af106de145423884c1102504d609a8892829319946168531120504d60e78583076a117c241846b161e081c33286630c121844018867d06de05240578134829300d443841358abe21b440f8515026a11c44344035817604f401a8b4480c3000c443404d9592008a013c023027e05244518005027e008c02680270006116c03088af039e2b2425188f9090626141988b6311f2128c4c28003115e0fec1fa83ef07f2065c057882e80c30134001831105f20c2c56488ad101623dc0e78c2b11fa137447f847f0ca619942dd8197015e20aa026cac912f1009e0c6802711aa25e446e8305145a11dc4674027809a009c0c6806105f20c2c18281b5036606ec0f58a2d0b7e24e20f5c47708e223b20ddc90d0e1e23c20dac30506160be40c681b5145a06ec23b890d09c224b20ddc5bd12b506d600385610abe24e448088ff08ee2bf20d9c06105f2000c23f8ac9127224044568385039e2184329818395ae00ba030c91900c20526564893880c3001c00188af039e117c0c685610abe11dc1c2845510ca11f45b2404d831a0c4417e8309123223e411a88e8804f0634407881705f20c1440582351011008e09f80051146000c13e82870a0205240c18023009a018401381b51006203c40b8305101211dc1c284e70666088c3fe881303661fe20dac00307f609f41fa83ef050e0fe41888309115e24644748477070a139c199822310ca245441781b3841a07843b8406191aa0c44403404d900a0c44460402780060a1c13e8503044a140414180271006203c10782f900c2202c174824b0ffe) (ReplayFast.packedGroup 6 0x4662bb8405056e0ad42ff8685179e1b7a06dc0dd01a22fac094811300ea0532052c0a51826036c067824e8223014435083c90dcd01f62128369083a05640bd817f00e600cc141807c80bf076400c405180be1a9c028821c814b043c6088c13014a09fc13b80a1153e326409440518aee04440e6836f080a0adc15a8b5f00a202fc36e829d0562311c44682d502d10446377841d080a15dc12086f3056e0ad45af826b004e1abc21281110dd602540e8807282231304365405185620adc200805100c1018e1b6811901aa2cd202fc6a7044e018c02f816d180209e413b809101160414088815d080a103c37f41118106057415882b7056a097c37f86b70da6055c26085ff0c2e0cba083c107022204a2082c105049e00f40bc405f80c6089c125805f07fe0f842028ab70315017e13780cf01b602fc15882b702860df4313862d0c62186402f80830485017e0ae86fb01ba033c06d80bf0566017c07b806b0aee0932035c24f00d5050e0ae87010d6a094c37285770a42050a137c6ef02ba1bec15b82b304be2fac1378633074203dc05286ae84df0ac415b862906f6143436e425f81061bac36582b1056a130419786190d1a08ca125c22700c6055c15b82b504962adc5f583ff010617fc30b824385620ad436582430dd5062e0ae870103161b82113c063083e314c04a8ab701e6025c067810b04961aba085c16f04ee093c0bc80730216089c01e424f8142093a129cc15048e093e04f8020849b0adc35a80230d59092e0ab86ef03161b720e6c40b0399062e15882b7056a102c286818a80c7018c350413d848e0ab420e817902fe045c1f98129027a08aa123c0a11819090615b82b502ae2d7a0a1c2b705660e7c0a1858704de2fda031c393043a090407d80fd01ee1abc37182ad02f215dc20282b705660ad45af80631121090612082458aee0872121c4c1065d090610e82b3056e0e842c3865104771014215422b805e19d2113c3f30279074605081d0828b07640a2421d82ba1bea10bc1a7048105ae0ec85dc82bb085c60486f302ba1a9c0aa821d081a031c15886e707760adc1be8627056a17fa0aec21d18121bcc37383bb05620adc113815d0c6618a4205837c82bb3024379821d0dce0eec15b82b302d60e8435780f701fa108c0ae42278832087405f80c918861b720a1c2b70566050a10ecbd10ddd05760ae86e2842f2f2c350421397de0d1c63441d1813e00bc0794103812e040a01bc3d7006d070e1b181c283670adc15a81b2839b0ac415b8bcf0a1a2bd20e2cb19075e14a4115414382862e1a0e1c579036107061008ade836717f45d64187882e061a0d8c423083210da0c6cb7f0655062e5d4863e82d70adc15980fb074105161508be282870ad415b85fa827f2f3c347861b02ed04f60948b59010102de29583c7016d00460088212809b004402641298022050a046c0110119001e00880068077004401d40418022010201ec011007900e60088038806b004401a4033802200ca018c011006100be008802e805b00440164029802200a2012c0110049008600880208207105c21983f318a602545e3813e814b05a40b5827707d205f202ac4d1025100661548aac80231af400880190156135c27284eb00a9006600884e50289004608180a50022114c226818d09a6006452b4103802202cc278813c80330294008844d031a00645258343159a291a052c0110316026c08180b308a6113426980a4831700440c6818b0366073409e84ef09e206c411d41b38022114c226818b016602ac4d381c1038a134c4d589b309de091c0d8c2170aaa10e2081c011027a136c27881030362070c49b8347131506c60c589a7068e28d209ec18d031602b2081c18d0316292c4e781c312fd02b660180ad14a2070c4c340ad83a207144ac40a593fa0d1c5034055831a062c02a4011802213bc27984df0aea06340c580ad00ab26840d98347133d00460088055031a062c0528555027901565db821700a9004602a8011003201e45e5821680ab015408184db0485040e11380b301562a4c4db834502062a1202ac18d036202cc05580af043a09144d8899d00aa2932122c0ab068e0d0c08189ac843b062c4e78347135106c60c6818b043a13c40d88245068e02b44d442458316063410e824509e206c4278844d00322b342aa84690d9e0d1c1a181e11332029c4d64249853a311a0d8c18d031606c44e7424795222a741a389b482071134081424585c2290c51081c312c1090e0c6818b13ae28140e289e0847706340c58a59146e070c4c6423583822952118ca61148607145104227831a062c52d8a390386263a10fc29917ba13045d7421d843e262450c81cb146502b605580ac842f15dc37c41a1880a2ed45e740ad831a062c0d080ac830f108c1ae8186842710740178aa484232cec1b540cb881a032c1bf420f881e0c4c1f3406b82f605e41f4806a8247003c0058122841b0a4c31080e883d70d84172405f8772017a02cc30100b106b612c83b2830710540c14003800622ca0c2c185035906fe15285e8837b055c30f41bb85522aaa097c3d9177d03960728b69025d06d65f2864c836706340c589df13a60714501411584ca04520d0c18d031604f42a880a483332fc4218413f86be04fa0cbc1f5042d060e21083cd086105de1e3806082e710142bb8c2482bf))))) (q (q (q (ReplayFast.packedGroup 6 0x75a056c795015a2e8427887cf0f5e1fac0c9824f0fc902b6056827f0f9d02b60e487cf0f5e0a443f580ad04aa321c17182ad02e21f0c60a8ab104a2076415484c1014e0fa40f9827902de0b32056c7eb0f5e02b405985db16ce2e7c26081c681671fac3d784c1015a1ebc3e78193143a135c21d8a1e815b1fac3e787af039202b40d185db033a066c5b38b9f088a002c26087cf0f5e0a4405987c30fb20aa40ec81a7118a09d2059c26502e21f94566806f12ea261c177896a815b1fac3d784c105aa1ebc0c981cb03a602cc05687e483a70b543d7819303a602ac60b86928397064c45882910f861f6415481ca815b254451880ad05fa2b2451441d3832615d44e784f503a602b45648b9114520d144d342d58f5e0a440c984b9129a0ba413281710fd61f0c0ec81e50ba617442c5868d17be14343f7802f0eaa031416a42e98522064c0dc87c30fb20aa40ec81a7114a09d213fc7af03261ebc13f87ea85cf0a1c17341d389821faa0e5c1d904e907263d787c300aa1dba0e3c1cb038e07240e98958838f29440e38986850f0ba414382b285d30bfc185830d12d1072e52f895f039628f2173cc9f12f50b8e0bd879484ff1f0c0ec821e801b00340058b3e849f0d544e7417b84ba1f3a05ec0390c6a24fa050c3c30fc900f660980d1049d00ee01e83eb07d205f40bd827f0142093c01d80bc85c317bc0a542df955207b216dc1a31921034e10280d317750b5e04682c685ab1d5415e841102cd07c615481f085a30b2464742cd8f5e1d5415e815517190b2e3118698846f13442d485d5046e17e2164c1a30bb60cf2163c33906760b4418c8020838b0714609427583ea177c13a856b0bda2ee20b6c16d1829053e1ec8c0101be041c0a742c580ea008215fc08317d50af63d780890ea905ae268809d02d50ade0ec81cd89a20732008c4250021083e2db820e81ab0a7462180d5037b04a40b741718e4e1cb438b817117820f4c1b185790362108c01b87290e061cac1b28155098e16ac10741718e3a1c5c20782990982076438681bd02e21c0a0dec579083210d4395872506260d540de42b394da2a24183897c84570a542bf87bd03b21ea2073c0e7049d04f61e082a50a4204f41ef8c4e80ff101403f413d974e03f4159407f8aee01fc00087e9023619342d48bad0f7901061548c450c02146428e82b6807303f42908aba805f091c09e809f007208ac0178279012204a40208bba85771434625407f8aee01fa15ac2b50d1d06d60da81108573027464d42b783fe090215ac61b02210ace29083a285630d5c02d42af86ae14840254245974e2eb439f407f8806000403f83c1085619342d48357175a0912141c3c105050a2e155811c80ff100c03f87c085032f7439b41fd954608ca0f6c2a1034e32520e6c09d003106de26885dc83172f742608089031505c6263808917a5014602881ee82b313441ac8adc80c30ee40304131877a05c205dc29b0175012e1dc804a804f15dc013400180020d5c1ac87de81631da4054c577009102060ec8085097a15fc0f781fd00a100ce0f7834703d900ae1ab8726800315dc12280010162100c0248768800b130414c84c70112169c2e88bfe80031014000802b0f7900062bb80a9080a00cc0408001000a27fa054c405006600ac05440b1855202c205bc64d0b5215dc5d640a9880a0e4c3de86d70e820c4c0aa8577026202dc326864f0b5218742ff85a31546073463f8ab3186a030427d846109760d9c121407f803604c2019c7270e3a100c015c2a909a215dc56e4011806605f2002c42506d201f403f80a1015208aa000c575084a05641b4841d079e00041fe807d013e0284002802b002101f620e842500fa0244039408180c602045d686950d362a8c30d823308520f1c3d540818f7e1ec41e381a080d706dc4a54063884a018c03580910116093c019817a80d7109403180e700d600cc127808080b7016c5d640e7853a039c0b442458f4209143de408182fe0a04040807285130454639423587d22c92118c231046a07240e78a18846b08d451940f58b5e2a842d18aa30c9a03d2143c311060a2592142cbad05361a54262869a8507006c215427d82ee1884295426f8faa1f4c16187d084d7101c2008750838b043c21281c48383098c0e0425f97022ef458b413794f2016409b8a6282270aa4650408187da0202084c113021109663f38bcf0f9104be1b4841b025d04260848020849b0d5c0d0419784b2065a125cc750d2d0916202842d0c6e2f720c2c5230c8a0902028c0510309090e028864284830144320423980a215ea004c0510011089e57387c0843b031c59741dd85aa077433041cd899a15b4245834e83670aa4646405f89a2017a0c5c603065905b604d8c0e82bb0d5c1898ae7013a13445674143880a2f7431b813082330aac0ab8aa10b5208e42fc4111880604c2028c21d048a0144203815503661b62028c15d0df610142bb805102220d643554111885a19342d48051175a1a92028c05102220462082c16d180209e413b80910116041208cc6f3077e1b9a085c0f3012a107c04b80cf021504460888577080a0adc15a811902da2c5c13b828f0a0630442b286850bfe055c35741198222014437780a5078a0edc08c8ab707d20fac3598577080a0adc15a8157055617ec34a85af18b1046608c81570d65) (ReplayFast.packedGroup 6 0x2e9c281812d0ec90076103801101b6006c022801d0082038e1df876680830104398401b81b6081c0228011003a024400d80e50ebd006e00d806081b7081c024801c811f098404740d785021d2200fc1570856193455082ab15b6313c634801f19090096259802481a300043f4810f0e0d02461038090806b139401a40cd880e100c38240b3815e01a2058c20f011902462bb805101220044386804501660efc3924091808a01442bb84050505022e06880dd17d6022c0488129021201d40a540258962136c27284b7004901961ac805a808b0144008804500ca1db40ae87e880cb011402880110aee02c40da800100ca04d4398876b02aa100c1ab8313175a016c34a8aa3024e0dc455940c395ce0a6c07a40458aee014402480448177012402840b3880a0ae2022c57700221db400880b301d604bc38687310ece0f2402240b3802201443b580b3050a1cc2059c0650e1a006c0bb40458eba0d8414d840508560d643278ca50b462a8c2818c4918fe159c04180bf03c214dc4e782cf008a067a039c07f0e5501463d8801d8aee01cc00e8050811f080414e80dd17d6041c170401d803a03943df401d855600743d08157080a023c3e083b900c20d9456d8c0b0c9a0d2c2ff408f87aa036c08a87410f6a023c1e287ba811f1014013842b0c9a193c08c85a303be3122039c0110ec101961ea80da803f0e6c00f4011802201943d8857701e21ed405987c100761d042038073174e1a6c30d8429010b0d643dd407381661f041df87ba80cb0044028c7b10aee1c7403f80510f8204f43da871d04921d0420387c10236193c551827d15661efc281826300c901462bb82490e82101c13e87bf08361eec1ac842d009702ec32740118aee004402587a3009601443a2829702aa076415484d10ae21a542bf81f300e61f14156826504a101ce15484d10ae21a642ec81ed0f01014608587c9023e2eb2008c57700961c7c008807e805b00bc0e880d702f231dc05a401186c21c7c5d680110d2a1a6c3e68aa30c3603a43a28c4701e6025420f8277051e10142b384b9179207ac039817d008600b2008c2a9175a134434a85a315461e8c1b0871f162a10140b985670a0612e400887451906059456d8c7f0f96020c1db80bf1785004662380f303d601f4047827700860042025c0510aee033404280f1080e03945d6869b0c36012c3ea83b908520d643e8404b975a1a642ec86970b0e1344290804b0f5607b43c8404b880e05541b283b90186012a066c577175a1a642ec84d1016603c43eb87ad03da1e4a042c0f100761d1c01d80b30ea6134449f86990bb200ec04240c381c60e7a043c359077e10a2028c0510aee021c3818bab04921c9c213806300ae033438b40878aee101403f8249010e1d4c1e08bad0d36186c21480c186b21d32043c07f049207043a384d1175a1a642ec80858e7207b439940518aee0142040c31301090146203808109a22eb434a86990d36162430d805100021c9c3958357062610a4042cc19072a0d3a028c0810e2e0a6c2038bad0d2a2a8c2b285670d36186c34c85d90b461a7426882a902aa0764300805106b21c92028c4fd097a076423084b90536101c213842901821ca402b83770382059c3918087010a07ec02840c186c21c4c20d81ed0e46036412382d68103101c0aa842700fe0aa42688bad15b61a5434c83c707820f242d18aa30bb2053402b81c10536312463f85670aca1f5406180c108c202043d5414d883602ec3f140659546168c14d8c4918fe159c04180bf0972019205ccba70e45010615481d9052e101c0aa883115b63114013864d0c9e195c2658521097e17e42d1804f008202e40b1411f83fa1a52087c4c70e3503c6156820104c2094206cc11701b103165d681890ead02ce1ea80b280772adc5f58091011600ea059c03d01c200f40878077029902b6289893c8067104c148808900662f74342868f0bf2162c104408d854e2eca01ac0350aad013602680d3011900ce260808903d22f7200cc361192500262b481e4800f2c4c16440038f9e02b41b081c90f5e1f0c3ca8193000605bc00482ad03361cb400383e9083605f43f7811f02621fc2003c0ad06c207243d787c30f2a064c001816f0012066c39680070eaa031420982ad03b20a445d684d10d2a00642d1809b02ce06040bf808307e60b42004c003039202b464387d903ea00243f7819717b61cb4085875480131f0c3ca87d9034e321c05683610f5e064c001816f05b6273c0e480090e5a09a40d68a130fe22fcc2128369079e08441d84009834e064c085875502aa06cc2e481d703aa0c3c3f240038f5e1e540c987c303b20aa414886f70392056c056836103460b6c4e7819d055a066c396800702f60a7c3aa8155082603140018563097a12fc10d8b050bc217940fc81f70baa172c2e880b318d6090c0438085001206a4019400382aa000c0f28be71376174c0f980f10b160a3420d8167031e31920cec2a90f2a321c3ec819d03ea09d42f082150ac622c20d1c7af0f2a064c3e181d90522072425c84d70bb607942e6819d182e091c3f887e515a2134416e8a2a833b1e5464387d9034e067203ec1d100f9001e1568006833b07d40df4007812a00bc17280f31792023c021817d000e05fa0cdcab1182a029c5e4416f89ae13a42ed84d1147102ce0d581ef08fe)) (q (ReplayFast.packedGroup 6 0x13e000872c808f000437b403f80021faa019c0010e1100ae00087ae804f00043ca402380021d52010c0010f85007e0f18166803b15cc34b86990b0e162400f839e80070004001401985ce00fc00c82b3060629c200cc30f1435004e00087e4802315d4011400783b206ea000c019000e000400980110aee1d0420382930b46193c042842c80330064003801d024a000400987c100fa016a003c007004100662bb801880431c74000c0010026004401080b70aee009c1e48bad0d2a168c149874c8043000400e8125002600840008125016e328c013c577047500060008577000e1c0c20380330e49001e2bb80068003004c0088577000e000400c872b175a01f434a806d0e51008603e83610041004e0098761002610142bb8046802715dc0548051080a00ac00980a90e8215dc00080a9009e00ac04a806106c20da40288295080a15dc3dd83cf0792009c21584b900be1932030c0a90aee1014155802b023a1f02027c5770056013c028402b8aee00aa02fcbc918b5004e009829280b701442bb871d009f04fc3df404982ae02c2022c09d028900be5688b9d00ce05e2016c1911706322c0f2401f87c60d3a00cc019005a00bc202801f05161d8a017c011005b0e4c00c8131080a00bc016828b008900b614a802c805f101400c83c1085619342d4820d01c500b60008c4704ee02542028361000e00843d587bf05522eb426886950d322a8c2ec856709722c345e48c608043311c13b80f3012a00b200cc007003202ec03040198042001c0488001003200ac389819313ae137c26889d28057001c38e4021800e1c5a000c007003a0004024871c80030004003801d0e190006003801d009e0084000802f00be02e2000c007003a00040304021800e0074032802b003a0084216864f0b460344393805b0e05019600e871c8003001c00e8001084e1c9c02b8007003a0d5c0d08ae50e31017e55e8c9680b7134402d805f1759018604880110e15017e34a86990b120202022c7670ec201143b640418a420102027c00100e5013620d82c680971034640403f876e0a1a018c40b0575008600e80cc803f0494048401d824a01fa00dc35f0205001e01f801f0f52006c3d1801d000e00c43d582b5179d001e01f80070eba006c3d1801d0f5a01843d58021147500fe0a1801b003e1f240038769003a00fc3f480610fce008408087d2807f00fc08a87d2807f00c40ab82a30f9207d414882590d0a17e40ec87bc8063037c5c08675007e097a010c265029d007e00e80070036314c00f875d0f461eac5e7868515422b9c3d0401f803a314c0038c4704f60a3c07980cf017e025c04a801b06c2007c00c809b0042012c018850d179e1a143458aa10bc605d4136877b03260862025c76b0eb214340c989d50156275c2a38542804302ec3b1401f944e0b1405a40138b42168c0098b6e803b001c00f801d0042012c024818b0f79012e3a0815d0e9d007600e8768804301243d0401f809e001c010804d080e106c02487bb06b2007c216804b0f81013e003804d00921d02026c7310ec2101c023c76700670aa40ac401f877e007a00ec01d022100860268021006301243df4021809a008455f8046804300841e2874c80430134135842b0c9a2a84019804d04d610ac32785a30c9a2a840188c89004100c61358030809b001c00d87310ec62afc3b5404781860142018c42b0c9a2a84018403395ce1efa018cae70e810086573805080272a842d48212800f00cc01880070026011c08283d900421f743d3818b0e9500ce0198031000e004c1ec80210fa6062c3d240338062001c009810507b2008406b86850b520912018c013008e001c0188105009a1eb4152815500221fa401981d90f81013639e80c50e8500c60088ba70d2a2a8c0fa82a5009e2f740098105000e013434c8589080a00c43d0404f8022004c0828007154601340aa822a809b253c3a7404787a20192018c0a509a20d5c040402184ca017a003c01b0026001c008810b07b2008403280310552011c3d3874b175a055434a85a904162ae2023c0310216004c008802107b201943d681f505521d4c0aa81508063004c1ec80650f82008600d8013000e1014008810b004200c402287d080630aa414a8405063a07d42908ba70d2a1a5c55185ed0ace159428585070062011c0aa804f0afe076c261866d047206bc11e82570ee5011e022873a80632e9c34c85890d2a06cc1f2815501821d3426881328043004c1ec801b000e0d8401087b7077e0d644fc4021880a2e9c34d861b010e1eea003c41b15623054123810d07e6027c02680d3000e00840188077008d01961b481c4808b0efc032401380e21eac02280710f7e042c00982330fcd029615887a880e30114008807101da02943e04071802203b41dc804500e2004408580db049a1ee206dc04502160abc3de40719562091c156826507d2094413c82050379017e15680dc808b011402f87bf01b61eaa022c05f00e2055400880450f7d01c63a8805f80be2afc008405f80e21d4c609809b0e72017c3a0407180220186038806081c72eb43a040dd821a054c1288077040a094a022c0450291036e0ec816c808b1eac0d987d48083092c5d3401b880a006a00ec64f0b46080a00dc2070022036c00d8091008a007414e80dd0082038c21540418c9a193c2d48aa3184a) (ReplayFast.packedGroup 6 0x42bc800106c600545eb806c802b0004211801f014e05fc1568b0906c606c40928021002a048c04c40219812000200fc01f00020d8c0d880b501361d043a781d905520c4c00981b6803f00041b18439084602ac0148b0902fe003c1568c0918ed002e20b8437010e10e45e485e70086002a006c41706be179c19d84730019006614c819304ba0324286858d0061002e1eb8bc4801303ec001c1d9011a16d40f84001800600640058009000200fc01580270042102c03184c117ba0764342868b0d1a087c04f85a90c5617440c88035053a023c054806d00a2055c15385f9008e08041168263044a088c28180bf17de315c26584cf180a13fc0c2401980160004001801900c600fc015805109822f7434680210ba207640f38067007600ca00cc02b0042002c000803f00c2009c5ee80450d09002e004800b009e00642d5804b0a56008a00cc0010d3a2eb4010400b8042000c00580e1000200ac0ec801f00b600f400c401f803e009c03e80610056076426885210141007e01581d90006000407880188017000c000802b00160184078804080330734028400b80560764013800316c2008c116806306c20024205836f0002099c00f869500162da401280b3003100962728b6d0671006600c83d5174e016a005c00304ce0d84004836f012608a4288802500162abc0168ac918c60162016c3610002252c11884e90099002e005807700d5007e2e78aa31566140c114801f010600b2026c00906de000c057806900ee0ce455782288097092400140358042019c5ff400980120004001804b0382009c015802100c22eb426882de801300040018009006a0154131802b0042017c01180630826076428980d9048e2eb434a8aa3003e30d4041806709720d84026405580560084020c2b700a100d60018bab00bd00260008003004e018402f805b00fa0394032804f01fa0102000c5f300ea00d4031800300fa00ac030802103b20024000826716c2008c0aa80a5004215d428b856b0a4207bc02d85d707aa0a242bf855b045e136c51f4001800600d40008061009e0024010802b00c60154124802280ab07640aa805504410026010802b03b200d403085f30002102c001803f09820024032804f00f200cc02880f915d216cc2d885d90bda015a004c02b007e130401081d9006a01842f9807d0002102c1b7807500c615d4001826701160024040850300920b4c5f98a4509ca25342238956810300ac01f84c101020afc6334009941213944a685570372140c5208a53039e0022045c02b03b215ac29081ef00b6175c04585cf00ce079a03cc02b0046019c002c0c700fd00062f9803500c6000c03e802b00c2008402f81d9175603940118065009e0004002405783da15ac10b400182aa000405f8c7f00ab01e42d04001815a016c037800101fa04ec6384035806a000c054804a806b00d4025c051004201540154035800608041318adf00b602c41b2836f055a000c078826304022b7c2ba80230826055403a806300560084027805703b2031c26880b70b42189c0b3804b06fa020c033850305820d8401a83388163000c031826300ea008c02f8513004200ac0ec82ad02aa134405b85a1000a31fc6248361016102de2d485d5034a17e2058c083017e31b429b40a9855a091c06a83e902fa05fc08b80a701cd0206015803f00ce3272022c5d500890016015803f000a0082009c355002501ee17b801280f30a8411b405d855205aa004c2990011005e02e8c770cfe0482007c00f002e01e200cc019002501ce16e801280df01bc009405980b2004a024c2c30025007e2e785a3003d006e1b28b928027004c3b380490fc6006c3e882a500f5004e009842306c601cc01b87e080e7004c3dd80490fc6006c3e88bcb00e61c92024cc090025006e02487670556004c00d874d06c62f2c2bc807b0e4a1f8c29683d30152060c07b821d0fc101ee1c9801b0e9a104c0098363179615e43928081158201c405f87c701621f82024c01300361d340aa8bb108460ab460b872502fe1eec1b187e30136134414d8413178215e40c38139076e1f7c3f08313018e02dc1b28bfd0c4a16ac313858902ce0df419283508037006c05e87e0803702e43b3801300920d7c20f8c0705561f8c07980bf04921f1c205850d00f602ec00d8724817b2f4400940bb80260f5c1ed87e10e4a102c03d40b98092061c009404980260d8c3dd87df181215e45e08bcb07ae1f8c0d8806d0fc20d943b380fb009102de3ef8c4d0fc502c620a83d718aa0fac1f840a988420662052c4d101430aa41658572813f065428484bf0011019e033803e8067018403180650065018e14c802a8067092401f806317560584019805b053a103c07e805f0056015c1b284c1054a00e429086330c72173c31485f1047e09c413981e7024e020c1908bd902d101d61548020806701d401940818fc602043a640918e3e1434394400d87ae1a1c00682d880b3024409b805901dd025e3f387d3017a1fa2048c13701220c0c1758972812325a417b8a66810f0fb459b408597f201d6124806c805301d403b8141028e02bc0558028810303ec597407f852e2f840f3407d8042069c030407389a202f2038c0fb0439000600080a080db00040b8406780020af2032c00104b5018600087d880bf00043f7405b80021fc2028c0010edd))) (q (q (ReplayFast.packedGroup 4 0x1c0c2068717052e0f4c3958365000a1c3415581570d3e1c4c38e809d02be07642688003000e2e540f8809f01fe147428c81ff0bae090418a85fa8023003c3818001002a0f4c39583d70e520d9438b80050e1a0edc38f80910196189c2ea871d03b207c2007c001002a0f4c39583d70e520d941db800f010a03cc005871f017e0042005c35f01e60254005401597820002007c001179601b2002c01f002a000421183630af22f2c6048037086e0ffc0028083001e026c00b801d0f1d005e0aa80890035003e58480b5001e005a00ec001003e2f2c036806f08460d8c60480370f521ef43f487e709a201cc00c80970f920ab4131867b005e0b4c055805909b625da002c00500020d8c2118579086e0ffc604801f179601b400a829b006e05543d487bd0f1e1fa43f382a903b2134400c80c7012e1f240b382ad04c62fb2002c00106c6108c2bc843707fe30245e083b7003e2f2c0368037002a0014156867b005e02ac053802280371e843d687ab0626004c268801a800b0a6c08980050f4a0a6c00e87ac800b044c2608025003a1f0400287ec803b148401387bf00261344039801c804f031c01c8b1102cd00960aa87d704de1f54189801306ca0632002c1d90009008e4c9899500f624d200fc18700010056000801503861ce200ac001030e) (ReplayFast.packedGroup 3 0x2f44000401180061ec2006c005000200345e8876a801b00143ae876103b2001c1de8365001a1da420480110e62055414b80c7011201fc00c816680230014006876900021d64189840906c60d941b780110ce2020c0ee8049002623940c6400d800a1d64006801b0e61003600287610002001c2bc8053082e0d8c043843906ca0ef43ae81d9052e1034063801d05820df431785ab02ce020c006401d846a04ac25c808300fd006e1248010803316842d285ff0c560c7c1be40178e72000c3a040158f9609743c84011800e00143ae80190ec5001e000801507b6001a007c2b70f81001e0088207002a00041eb8729001e)) (q (ReplayFast.packedGroup 2 0x89a001c00117820edc00c8007001a03ec0ab8c850b6e000c00880090f7e31343de4011800e003407d8c850b5e18a4155801901e6092405f8011014600c400a4009800e003407d8c850b6e00640ab80090f5231343d54003800e003407d8017000e003407d82ab003201c43d580030f7d004600887a28033) (q (ReplayFast.packedGroup 1 0x843d68005001e1db2003c001000600843d680050eda001c2ba800b0fd20c4c009805d0f81001e0028007000600843b687ad0fda1d4c11085a11542) (ReplayFast.packedGroup 0 0x45e880070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17147 : (runProg 6 (evenMask 217) (s17147,get4 s17147 0) p17147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h62 h63 h72 h80 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s17147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5972 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),(R (R Z7473 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2330 45),Z3596⟩,⟨⟨Z244,Z6280,Z244,Z244⟩,⟨(R u93 Z1490 93),Z7781,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2577 49),Z3866⟩,⟨⟨Z531,Z6592,Z531,Z531⟩,Z1830,(R u113 Z2933 113),Z4655⟩,⟨⟨Z776,Z6862,Z776,Z776⟩,Z2176,Z3326,(R (R (R Z5341 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,Z7521,Z1353,Z1353⟩,(R u109 Z2409 109),Z3684⟩,⟨⟨(R u72 Z331 72),(R (R Z6344 u16 16) u80 80),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u29 Z1564 29),(R u113 Z2617 113),(R (R Z4079 u32 32) u96 96)⟩,⟨⟨Z560,Z6660,Z560,Z560⟩,Z1931,(R u63 Z3018 63),(R Z4981 u100 100)⟩,⟨⟨(R Z933 u84 84),(R (R Z7069 u16 16) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z2211 u47 47),Z3451,(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6120,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,Z7586,Z1384,Z1384⟩,(R u49 Z2499 49),Z3735⟩,⟨⟨Z460,Z6424,Z460,Z460⟩,Z1712,(R u62 Z2754 62),(R (R Z4275 u84 84) u100 100)⟩,⟨⟨Z600,(R (R Z6782 u16 16) u80 80),Z600,Z600⟩,(R u39 Z1978 39),(R u124 Z3088 124),(R (R (R Z5104 u32 32) u87 87) u96 96)⟩,⟨⟨Z991,(R (R Z7306 u16 16) u80 80),Z991,Z991⟩,Z2249,Z3496,(R (R (R Z5536 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1442,Z7722,Z1442,Z1442⟩,(R u49 Z2527 49),Z3774⟩,⟨⟨Z499,Z6532,Z499,Z499⟩,(R (R Z1812 u100 100) u103 103),(R u120 (R u88 Z2876 88) 120),Z4451⟩,⟨⟨Z671,Z6838,Z671,Z671⟩,(R u120 (R u72 Z2072 72) 120),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5224 u32 32) u87 87) u96 96)⟩,⟨⟨Z1114,(R (R Z7422 u16 16) u80 80),Z1114,Z1114⟩,(R u45 Z2301 45),Z3563,(R (R (R Z5710 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5992,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1315,(R (R Z7481 u16 16) u80 80),Z1315,Z1315⟩,(R u45 Z2334 45),Z3633⟩,⟨⟨Z267,(R (R Z6300 u16 16) u80 80),Z267,Z267⟩,⟨(R u93 Z1497 93),Z7797,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨Z542,Z6612,Z542,Z542⟩,Z1834,(R u62 Z2963 62),Z4916⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6873,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2184,Z3335,(R Z5354 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1357,Z7534,Z1357,Z1357⟩,(R Z2456 u47 47),Z3708⟩,⟨⟨(R u72 Z383 72),Z6360,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u63 (R u29 Z1568 29) 63),(R Z2651 u56 56),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z568,Z6676,Z568,Z568⟩,Z1943,(R u124 Z3033 124),(R (R Z5005 u32 32) u96 96)⟩,⟨⟨Z942,Z7094,Z942,Z942⟩,Z2225,Z3456,(R (R (R Z5455 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨Z88,Z6140,Z88,Z88⟩,⟨Z1406,Z7604,Z1406,Z1406⟩,(R u113 Z2509 113),Z3741⟩,⟨⟨Z475,Z6436,Z475,Z475⟩,Z1733,(R (R Z2785 u86 86) u126 126),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z611,(R (R Z6792 u16 16) u80 80),Z611,Z611⟩,(R u39 Z1989 39),(R u124 Z3092 124),Z5129⟩,⟨⟨Z998,(R (R Z7398 u16 16) u80 80),Z998,Z998⟩,Z2260,Z3509,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6216,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1460 u84 84) u96 96),Z7740,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u49 Z2531 49),Z3799⟩,⟨⟨Z503,Z6544,Z503,Z503⟩,(R Z1817 u103 103),(R u120 (R u88 Z2881 88) 120),(R (R (R Z4516 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z718 u80 80),Z6842,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u109 Z2110 109),(R u62 (R Z3183 u61 61) 62),(R (R Z5259 u32 32) u96 96)⟩,⟨⟨Z1120,(R (R Z7445 u16 16) u80 80),Z1120,Z1120⟩,(R u109 Z2313 109),Z3572,(R (R Z5719 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,(R (R Z7488 u16 16) u80 80),Z1323,Z1323⟩,(R u45 Z2338 45),Z3642⟩,⟨⟨(R u72 Z284 72),(R (R Z6313 u16 16) u80 80),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1505 29),Z7811,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨Z546,Z6628,Z546,Z546⟩,Z1838,(R u124 Z2976 124),(R Z4940 u84 84)⟩,⟨⟨Z883,Z6882,Z883,Z883⟩,Z2188,Z3352,(R (R (R Z5366 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,Z7552,Z1368,Z1368⟩,Z2482,Z3716⟩,⟨⟨(R u72 Z392 72),Z6381,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 (R u120 Z2659 120) 124),(R (R Z4212 u32 32) u96 96)⟩,⟨⟨Z579,Z6704,Z579,Z579⟩,Z1962,(R u124 Z3079 124),(R (R Z5062 u32 32) u96 96)⟩,⟨⟨Z959,Z7151,Z959,Z959⟩,Z2238,Z3463,(R (R (R Z5510 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6160,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1410,Z7618,Z1410,Z1410⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨Z488,Z6500,Z488,Z488⟩,Z1756,(R u63 (R u39 Z2807 39) 63),(R Z4336 u86 86)⟩,⟨⟨Z615,Z6801,Z615,Z615⟩,(R (R u39 Z2001 39) u47 47),(R u124 Z3096 124),(R (R Z5141 u32 32) u96 96)⟩,⟨⟨Z1005,(R (R Z7405 u16 16) u80 80),Z1005,Z1005⟩,Z2272,Z3531,(R (R (R Z5653 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6236 u16 16) u80 80),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1477 29),Z7748,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨Z508,Z6560,Z508,Z508⟩,Z1822,(R u120 (R u88 Z2885 88) 120),(R (R Z4528 u32 32) u96 96)⟩,⟨⟨Z722,Z6849,Z722,Z722⟩,Z2139,(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R Z5314 u84 84) u86 86)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7453 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2318 109),Z3579,(R (R Z5738 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6024,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1332,Z7500,Z1332,Z1332⟩,(R u109 Z2359 109),Z3675⟩,⟨⟨(R Z298 u86 86),(R (R Z6328 u16 16) u80 80),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7829,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨Z551,Z6644,Z551,Z551⟩,(R u109 Z1906 109),(R u63 Z3011 63),(R Z4959 u86 86)⟩,⟨⟨Z907,Z7008,Z907,Z907⟩,Z2198,Z3427,(R (R Z5375 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6092,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,Z7563,Z1376,Z1376⟩,(R Z2486 u80 80),Z3724⟩,⟨⟨(R u1 Z414 1),Z6396,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1695 65) 113),Z2734,(R (R Z4253 u84 84) u86 86)⟩,⟨⟨(R Z588 u16 16),Z6763,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1973,(R u124 Z3084 124),(R (R (R Z5091 u32 32) u86 86) u96 96)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z7173 u16 16) u80 80),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z2243,Z3488,(R Z5523 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6180,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1416,Z7626,Z1416,Z1416⟩,(R u49 Z2523 49),Z3765⟩,⟨⟨Z495,Z6516,Z495,Z495⟩,(R Z1762 u100 100),(R u120 Z2872 120),(R (R (R Z4379 u32 32) u87 87) u96 96)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6813,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u39 Z2035 39),(R u124 Z3102 124),(R (R (R Z5197 u32 32) u84 84) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u124 Z2284 124),Z3540,(R (R Z5658 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z6264,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1485 93),Z7770,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),Z3852⟩,⟨⟨Z518,Z6576,Z518,Z518⟩,Z1826,(R u49 Z2895 49),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R Z771 u80 80),Z6855,(R Z771 u80 80),(R Z771 u80 80)⟩,Z2156,(R u124 (R u120 Z3307 120) 124),(R (R Z5320 u84 84) u86 86)⟩,⟨⟨(R u29 Z1261 29),(R (R Z7461 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2323 109),Z3589,Z5956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5976,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2331 45),Z3613⟩,⟨⟨Z247,Z6284,Z247,Z247⟩,⟨(R u93 Z1492 93),Z7790,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2578 49),Z3868⟩,⟨⟨Z536,Z6596,Z536,Z536⟩,Z1831,Z2946,(R (R Z4910 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6863,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2177,Z3328,(R (R Z5342 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6044 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,Z7522,Z1354,Z1354⟩,(R u109 Z2412 109),Z3688⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z6348 u16 16) u80 80),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u29 Z1565 29),Z2628,(R (R Z4080 u32 32) u96 96)⟩,⟨⟨Z562,Z6664,Z562,Z562⟩,Z1936,(R Z3023 u60 60),(R (R Z4991 u32 32) u96 96)⟩,⟨⟨(R Z934 u86 86),(R (R Z7076 u16 16) u80 80),(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2212 u47 47),Z3452,(R (R (R Z5432 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6128,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,Z7587,Z1385,Z1385⟩,(R u49 Z2505 49),Z3737⟩,⟨⟨Z470,Z6428,Z470,Z470⟩,Z1723,(R Z2757 u56 56),(R (R Z4276 u84 84) u100 100)⟩,⟨⟨Z601,(R (R Z6783 u16 16) u80 80),Z601,Z601⟩,(R u39 Z1983 39),(R u124 Z3089 124),(R Z5109 u87 87)⟩,⟨⟨Z992,Z7357,Z992,Z992⟩,Z2251,Z3498,(R (R (R Z5537 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6204,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1443 124),Z7733,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2528 49),Z3793⟩,⟨⟨Z500,Z6536,Z500,Z500⟩,(R (R Z1813 u100 100) u103 103),(R u120 Z2878 120),(R (R Z4471 u32 32) u96 96)⟩,⟨⟨(R Z694 u16 16),Z6839,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u120 (R u72 Z2076 72) 120),(R u62 Z3169 62),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R Z1116 u24 24),(R (R Z7438 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u45 Z2306 45),Z3566,(R (R (R Z5711 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5996,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R (R Z7482 u16 16) u80 80),Z1317,Z1317⟩,(R u62 (R u45 Z2335 45) 62),Z3637⟩,⟨⟨(R u72 Z275 72),(R (R Z6308 u16 16) u80 80),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1498 93),Z7798,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2589 49),Z3876⟩,⟨⟨Z543,Z6616,Z543,Z543⟩,Z1835,(R u62 Z2964 62),Z4924⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6874,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2185,Z3337,(R Z5356 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6068,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,Z7535,Z1359,Z1359⟩,(R (R Z2458 u16 16) u47 47),Z3710⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6366,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u63 (R u29 Z1569 29) 63),(R Z2652 u60 60),(R Z4151 u100 100)⟩,⟨⟨Z573,Z6680,Z573,Z573⟩,Z1946,(R u124 Z3034 124),(R (R Z5006 u32 32) u96 96)⟩,⟨⟨Z943,Z7123,Z943,Z943⟩,Z2235,Z3458,(R (R (R Z5457 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6148,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1407,Z7607,Z1407,Z1407⟩,(R u113 Z2511 113),Z3756⟩,⟨⟨Z478,Z6440,Z478,Z478⟩,Z1735,(R u63 Z2802 63),(R (R (R Z4327 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z612 u80 80),Z6793,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u39 Z1993 39),(R u124 Z3093 124),Z5132⟩,⟨⟨Z999,(R (R Z7400 u16 16) u80 80),Z999,Z999⟩,(R Z2266 u60 60),Z3512,(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1471 29),Z7741,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2532 49),Z3800⟩,⟨⟨Z504,Z6548,Z504,Z504⟩,Z1819,(R u120 (R u88 Z2882 88) 120),(R (R Z4519 u32 32) u96 96)⟩,⟨⟨(R Z719 u80 80),Z6843,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u109 Z2116 109),(R u63 Z3216 63),(R (R Z5261 u32 32) u96 96)⟩,⟨⟨Z1167,(R (R Z7446 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2314 109),Z3574,(R (R Z5720 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,Z7490,Z1327,Z1327⟩,(R u62 (R u45 Z2339 45) 62),Z3647⟩,⟨⟨(R u72 Z286 72),(R (R Z6316 u16 16) u80 80),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1506 29),Z7814,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨Z547,Z6632,Z547,Z547⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z2988 124),(R (R (R Z4941 u32 32) u84 84) u96 96)⟩,⟨⟨Z894,(R (R Z6937 u16 16) u80 80),Z894,Z894⟩,Z2189,Z3357,(R (R (R Z5367 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,Z7556,Z1369,Z1369⟩,(R Z2483 u80 80),Z3718⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6384,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 (R u120 Z2665 120) 124),(R Z4215 u100 100)⟩,⟨⟨Z580,Z6708,Z580,Z580⟩,Z1963,(R u124 Z3080 124),(R (R (R Z5077 u32 32) u84 84) u96 96)⟩,⟨⟨Z960,Z7158,Z960,Z960⟩,Z2239,Z3464,(R (R Z5511 u87 87) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6164,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,Z7621,Z1411,Z1411⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z489,Z6504,Z489,Z489⟩,(R Z1759 u100 100),(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z4351 u86 86)⟩,⟨⟨(R Z616 u80 80),Z6805,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2030,(R u124 Z3097 124),(R (R Z5142 u32 32) u96 96)⟩,⟨⟨Z1009,(R (R Z7407 u16 16) u80 80),Z1009,Z1009⟩,(R u124 Z2274 124),Z3533,(R (R Z5654 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,Z6240,Z165,Z165⟩,⟨(R u29 Z1478 29),Z7750,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u113 Z2554 113),Z3847⟩,⟨⟨Z509,Z6564,Z509,Z509⟩,Z1823,(R u120 (R u88 Z2886 88) 120),(R (R Z4531 u32 32) u96 96)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6850,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2150,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R (R Z5316 u32 32) u84 84) u86 86) u96 96)⟩,⟨⟨Z1254,(R (R Z7454 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2319 109),Z3581,(R Z5754 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6028,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1333,Z7516,Z1333,Z1333⟩,(R u109 Z2360 109),Z3677⟩,⟨⟨Z300,(R (R Z6332 u16 16) u80 80),Z300,Z300⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7831,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨Z555,Z6648,Z555,Z555⟩,(R Z1920 u103 103),(R u63 Z3012 63),(R Z4960 u86 86)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z7009,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,Z2205,Z3430,(R (R Z5376 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,Z7582,Z1380,Z1380⟩,(R Z2487 u80 80),Z3726⟩,⟨⟨(R u65 Z434 65),Z6408,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u62 Z2742 62),(R Z4262 u84 84)⟩,⟨⟨(R Z590 u16 16),Z6778,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1974,(R u124 Z3085 124),(R (R Z5092 u86 86) u100 100)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7210,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2244,Z3489,(R (R (R (R Z5532 u32 32) u87 87) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1421,Z7629,Z1421,Z1421⟩,(R u49 Z2524 49),Z3767⟩,⟨⟨Z496,Z6520,Z496,Z496⟩,Z1765,(R u120 (R u88 Z2873 88) 120),(R (R (R Z4380 u32 32) u87 87) u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6817,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2041,(R u124 Z3103 124),(R (R Z5198 u84 84) u100 100)⟩,⟨⟨(R u29 Z1057 29),(R (R Z7415 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u124 Z2287 124),Z3542,(R Z5663 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6268,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),Z7775,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),Z3855⟩,⟨⟨Z519,Z6580,Z519,Z519⟩,Z1827,(R u49 Z2901 49),(R (R Z4535 u32 32) u96 96)⟩,⟨⟨(R Z772 u80 80),Z6856,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2157,Z3318,(R (R (R (R Z5329 u32 32) u84 84) u87 87) u96 96)⟩,⟨⟨(R u29 Z1266 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2325 109),Z3591,Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5980,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1292 93),(R (R Z7478 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u62 (R u45 Z2332 45) 62),Z3620⟩,⟨⟨Z255,Z6288,Z255,Z255⟩,⟨(R u93 Z1493 93),Z7793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2579 49),Z3873⟩,⟨⟨Z539,Z6604,Z539,Z539⟩,Z1832,(R u62 Z2952 62),Z4912⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2182,Z3331,(R Z5343 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6052,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,Z7524,Z1355,Z1355⟩,(R u109 Z2421 109),Z3704⟩,⟨⟨(R u72 Z380 72),Z6349,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u63 (R u29 Z1566 29) 63),(R (R Z2649 u56 56) u60 60),(R Z4135 u87 87)⟩,⟨⟨Z565,Z6668,Z565,Z565⟩,Z1937,(R u124 Z3028 124),(R (R (R Z5002 u32 32) u96 96) u100 100)⟩,⟨⟨Z936,(R (R Z7081 u16 16) u80 80),Z936,Z936⟩,Z2223,Z3454,(R (R (R Z5443 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,Z7592,Z1394,Z1394⟩,(R u113 Z2506 113),Z3738⟩,⟨⟨Z471,Z6429,Z471,Z471⟩,Z1729,(R u120 Z2763 120),(R Z4277 u84 84)⟩,⟨⟨Z605,(R (R Z6784 u16 16) u80 80),Z605,Z605⟩,(R u39 Z1984 39),(R u124 Z3090 124),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z993,Z7376,Z993,Z993⟩,Z2253,Z3503,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1449 124),Z7734,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨Z501,Z6537,Z501,Z501⟩,(R (R Z1814 u100 100) u103 103),(R u120 (R u88 Z2879 88) 120),Z4487⟩,⟨⟨(R Z695 u16 16),Z6840,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u45 Z2084 45),(R u62 (R Z3181 u61 61) 62),(R (R Z5247 u32 32) u96 96)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7443 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u45 Z2310 45),Z3568,(R (R (R Z5712 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R (R Z7485 u16 16) u80 80),Z1321,Z1321⟩,(R u45 Z2336 45),Z3639⟩,⟨⟨(R u72 Z277 72),(R (R Z6309 u16 16) u80 80),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1499 93),Z7799,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2590 49),Z3877⟩,⟨⟨Z544,Z6620,Z544,Z544⟩,Z1836,(R u62 Z2965 62),(R (R Z4926 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6877,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2186,Z3339,(R (R (R (R Z5363 u32 32) u84 84) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z7538,Z1360,Z1360⟩,(R (R Z2459 u16 16) u47 47),Z3712⟩,⟨⟨(R u72 Z386 72),Z6368,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u93 Z1591 93),(R (R Z2653 u56 56) u60 60),Z4203⟩,⟨⟨Z574,Z6692,Z574,Z574⟩,Z1948,(R u124 Z3035 124),(R (R Z5007 u32 32) u96 96)⟩,⟨⟨Z953,Z7144,Z953,Z953⟩,Z2236,Z3460,(R (R (R Z5458 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6152,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,Z7611,Z1408,Z1408⟩,(R u113 Z2514 113),Z3758⟩,⟨⟨Z483,Z6448,Z483,Z483⟩,Z1736,(R u63 (R u39 Z2804 39) 63),(R (R (R Z4328 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z613 u80 80),Z6795,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u39 Z1996 39),(R u124 Z3094 124),(R (R (R Z5138 u32 32) u96 96) u100 100)⟩,⟨⟨Z1003,(R (R Z7402 u16 16) u80 80),Z1003,Z1003⟩,Z2269,Z3527,(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1473 29),Z7742,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2551 113),Z3810⟩,⟨⟨Z506,Z6552,Z506,Z506⟩,Z1820,(R u120 Z2883 120),(R (R Z4520 u32 32) u96 96)⟩,⟨⟨(R Z720 u80 80),Z6847,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u109 Z2122 109),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z5262 u32 32) u96 96)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7447 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2315 109),Z3575,(R (R Z5732 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6016,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,Z7495,Z1329,Z1329⟩,(R u109 Z2356 109),Z3649⟩,⟨⟨(R u72 Z288 72),(R (R Z6320 u16 16) u80 80),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7816,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z548,Z6636,Z548,Z548⟩,(R u45 (R u39 Z1885 39) 45),(R Z2997 u126 126),(R Z4943 u84 84)⟩,⟨⟨Z896,(R (R Z6938 u16 16) u80 80),Z896,Z896⟩,Z2191,Z3359,(R (R (R Z5368 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6084,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,Z7557,Z1370,Z1370⟩,(R Z2484 u80 80),Z3719⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z6388,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2682 49),Z4227⟩,⟨⟨Z581,(R (R Z6716 u16 16) u80 80),Z581,Z581⟩,Z1971,(R u124 Z3082 124),(R Z5079 u84 84)⟩,⟨⟨Z962,Z7166,Z962,Z962⟩,Z2240,Z3465,(R (R (R Z5521 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6172,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1413,Z7622,Z1413,Z1413⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨Z491,Z6508,Z491,Z491⟩,(R Z1760 u100 100),(R u120 Z2867 120),(R Z4352 u86 86)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6807,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u39 Z2031 39),(R u124 Z3098 124),(R (R Z5143 u32 32) u96 96)⟩,⟨⟨(R Z1010 u24 24),(R (R Z7408 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u124 Z2278 124),Z3536,(R (R Z5656 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6252,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7753,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2555 113),Z3848⟩,⟨⟨Z511,Z6568,Z511,Z511⟩,Z1824,(R u120 Z2887 120),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6851,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2151,Z3264,(R (R (R Z5317 u84 84) u86 86) u100 100)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2320 109),Z3582,Z5938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1347,Z7517,Z1347,Z1347⟩,(R u109 Z2362 109),Z3680⟩,⟨⟨(R u39 Z320 39),(R (R Z6336 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1532 93),Z7845,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2615 113),Z3886⟩,⟨⟨Z556,Z6652,Z556,Z556⟩,Z1924,(R u63 Z3016 63),(R (R (R Z4968 u32 32) u87 87) u96 96)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z7015,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2209,Z3434,(R (R Z5377 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6112 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,Z7583,Z1382,Z1382⟩,(R u49 Z2490 49),Z3729⟩,⟨⟨Z455,Z6412,Z455,Z455⟩,(R u113 (R u65 Z1704 65) 113),(R u62 Z2743 62),(R (R (R Z4270 u32 32) u84 84) u96 96)⟩,⟨⟨Z593,(R (R Z6779 u16 16) u80 80),Z593,Z593⟩,Z1975,(R u124 Z3086 124),(R Z5096 u86 86)⟩,⟨⟨(R Z986 u84 84),Z7248,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2246,Z3493,(R (R (R Z5533 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6192,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1427,Z7711,Z1427,Z1427⟩,(R u49 Z2525 49),Z3771⟩,⟨⟨Z497,Z6524,Z497,Z497⟩,(R u39 Z1770 39),(R u120 Z2874 120),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6833,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u120 Z2070 120),(R u124 Z3104 124),(R (R (R Z5211 u32 32) u86 86) u96 96)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z7417 u16 16) u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R Z2290 u100 100),Z3543,Z5674⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6272,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1488 93),Z7776,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2575,Z3857⟩,⟨⟨Z522,Z6584,Z522,Z522⟩,Z1828,(R u49 Z2902 49),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R Z773 u80 80),Z6857,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2158,Z3324,(R (R (R Z5330 u84 84) u87 87) u100 100)⟩,⟨⟨(R u29 Z1267 29),(R (R Z7463 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2328 109),Z3593,Z5964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5988,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,(R (R Z7479 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2333 45),Z3632⟩,⟨⟨Z264,(R (R Z6296 u16 16) u80 80),Z264,Z264⟩,⟨(R u93 Z1495 93),Z7795,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2586 49),Z3874⟩,⟨⟨Z541,Z6608,Z541,Z541⟩,Z1833,(R u62 Z2953 62),Z4915⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6869,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2183,Z3333,(R (R Z5353 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6060,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,Z7532,Z1356,Z1356⟩,Z2435,Z3707⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6352,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R u29 Z1567 29),(R (R Z2650 u56 56) u60 60),(R (R Z4147 u32 32) u96 96)⟩,⟨⟨Z567,Z6672,Z567,Z567⟩,Z1940,(R u124 Z3029 124),(R (R Z5003 u32 32) u96 96)⟩,⟨⟨Z941,Z7090,Z941,Z941⟩,Z2224,Z3455,(R Z5448 u86 86)⟩⟩,⟨⟨⟨Z87,Z6136,Z87,Z87⟩,⟨Z1395,Z7600,Z1395,Z1395⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨Z472,Z6432,Z472,Z472⟩,Z1730,(R u120 Z2772 120),(R Z4280 u84 84)⟩,⟨⟨Z606,(R (R Z6787 u16 16) u80 80),Z606,Z606⟩,(R u39 Z1987 39),(R u124 Z3091 124),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨Z997,Z7382,Z997,Z997⟩,Z2255,Z3506,(R (R (R Z5598 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6212,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 Z1455 124),Z7735,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2530 49),Z3797⟩,⟨⟨Z502,Z6540,Z502,Z502⟩,(R Z1815 u100 100),(R u120 Z2880 120),(R (R (R Z4515 u32 32) u96 96) u100 100)⟩,⟨⟨Z696,Z6841,Z696,Z696⟩,Z2107,(R u62 (R Z3182 u61 61) 62),(R (R (R Z5258 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7444 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3570,(R (R Z5718 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R (R Z7487 u16 16) u80 80),Z1322,Z1322⟩,(R u62 (R u45 Z2337 45) 62),Z3641⟩,⟨⟨Z282,(R (R Z6312 u16 16) u80 80),Z282,Z282⟩,⟨Z1500,Z7802,Z1500,Z1500⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z545,Z6624,Z545,Z545⟩,Z1837,(R Z2970 u60 60),(R Z4939 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6880,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2187,Z3351,(R (R (R Z5364 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,Z7551,Z1364,Z1364⟩,(R (R Z2460 u16 16) u47 47),Z3715⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z6376,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,Z1659,(R (R Z2654 u56 56) u60 60),(R (R Z4211 u32 32) u96 96)⟩,⟨⟨Z575,Z6696,Z575,Z575⟩,Z1949,(R Z3051 u127 127),(R Z5014 u100 100)⟩,⟨⟨Z954,Z7145,Z954,Z954⟩,Z2237,Z3462,(R (R (R Z5459 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,Z7617,Z1409,Z1409⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨Z486,Z6496,Z486,Z486⟩,Z1755,(R u63 Z2805 63),(R (R Z4330 u86 86) u100 100)⟩,⟨⟨(R Z614 u80 80),Z6800,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R u39 Z1998 39) u47 47),(R u124 Z3095 124),(R (R Z5139 u32 32) u96 96)⟩,⟨⟨Z1004,(R (R Z7403 u16 16) u80 80),Z1004,Z1004⟩,(R u124 Z2271 124),Z3528,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,Z6228,Z161,Z161⟩,⟨(R u29 Z1475 29),Z7747,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨Z507,Z6556,Z507,Z507⟩,Z1821,(R u120 (R u88 Z2884 88) 120),(R (R Z4527 u32 32) u96 96)⟩,⟨⟨(R Z721 u80 80),Z6848,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2136,(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R Z5263 u32 32) u96 96)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7452 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 Z2316 109),Z3578,(R (R Z5733 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6020,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,Z7496,Z1330,Z1330⟩,(R u109 Z2357 109),Z3671⟩,⟨⟨Z291,(R (R Z6324 u16 16) u80 80),Z291,Z291⟩,⟨(R u29 Z1508 29),Z7823,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2612 113),Z3883⟩,⟨⟨Z550,Z6640,Z550,Z550⟩,(R u109 Z1905 109),Z2999,(R (R (R Z4955 u32 32) u86 86) u96 96)⟩,⟨⟨Z906,Z6994,Z906,Z906⟩,Z2197,Z3413,(R (R Z5373 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6088,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,Z7560,Z1375,Z1375⟩,(R Z2485 u80 80),Z3722⟩,⟨⟨(R u1 Z408 1),Z6392,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1679 1) 49),Z2731,Z4235⟩,⟨⟨Z585,Z6743,Z585,Z585⟩,Z1972,(R u124 Z3083 124),(R Z5090 u86 86)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z7169,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2242,Z3467,(R (R Z5522 u87 87) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6176 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1415,Z7623,Z1415,Z1415⟩,Z2522,Z3764⟩,⟨⟨Z492,Z6512,Z492,Z492⟩,(R Z1761 u100 100),(R u120 (R u88 Z2870 88) 120),(R (R (R Z4377 u32 32) u87 87) u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6812,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u39 Z2032 39),(R u124 Z3100 124),Z5159⟩,⟨⟨(R Z1011 u24 24),(R (R Z7410 u16 16) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u124 Z2280 124),Z3538,(R (R Z5657 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6256,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1484 93),Z7769,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),Z3850⟩,⟨⟨Z512,Z6572,Z512,Z512⟩,Z1825,Z2893,(R (R Z4533 u32 32) u96 96)⟩,⟨⟨(R Z750 u47 47),Z6852,(R Z750 u47 47),(R Z750 u47 47)⟩,Z2152,(R u63 (R u62 Z3267 62) 63),(R (R Z5318 u84 84) u86 86)⟩,⟨⟨(R u29 Z1260 29),(R (R Z7460 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2322 109),Z3585,Z5946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1348,Z7518,Z1348,Z1348⟩,(R u109 Z2364 109),Z3682⟩,⟨⟨(R u72 Z328 72),(R (R Z6340 u16 16) u80 80),(R u72 Z328 72),(R u72 Z328 72)⟩,(R (R (R Z1552 u86 86) u96 96) u126 126),(R u113 Z2616 113),(R (R Z4077 u32 32) u96 96)⟩,⟨⟨Z557,Z6656,Z557,Z557⟩,Z1930,(R u63 Z3017 63),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z7068 u16 16) u80 80),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R Z2210 u47 47),Z3437,(R Z5383 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,Z7584,Z1383,Z1383⟩,(R u49 Z2496 49),Z3733⟩,⟨⟨Z459,Z6420,Z459,Z459⟩,(R u113 (R u65 Z1705 65) 113),(R u62 Z2752 62),(R (R Z4273 u84 84) u100 100)⟩,⟨⟨Z599,(R (R Z6780 u16 16) u80 80),Z599,Z599⟩,Z1976,(R u124 Z3087 124),(R Z5103 u87 87)⟩,⟨⟨(R Z988 u87 87),Z7277,(R Z988 u87 87),(R Z988 u87 87)⟩,Z2247,Z3495,(R (R (R Z5535 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6196,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1437 u60 60),Z7718,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨Z498,Z6528,Z498,Z498⟩,Z1789,(R u120 (R u88 Z2875 88) 120),(R Z4431 u100 100)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6834,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u72 Z2071 72),(R u109 (R u93 Z3150 93) 109),(R Z5215 u86 86)⟩,⟨⟨Z1105,(R (R Z7419 u16 16) u80 80),Z1105,Z1105⟩,(R u45 Z2298 45),Z3559,(R (R (R Z5708 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6276,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),Z7777,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨Z525,Z6588,Z525,Z525⟩,Z1829,(R u49 Z2908 49),Z4603⟩,⟨⟨(R Z774 u80 80),Z6858,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2159,Z3325,(R Z5340 u84 84)⟩,⟨⟨Z1278,(R (R Z7467 u16 16) u80 80),Z1278,Z1278⟩,Z2329,Z3594,Z5968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17147 ok17147)
