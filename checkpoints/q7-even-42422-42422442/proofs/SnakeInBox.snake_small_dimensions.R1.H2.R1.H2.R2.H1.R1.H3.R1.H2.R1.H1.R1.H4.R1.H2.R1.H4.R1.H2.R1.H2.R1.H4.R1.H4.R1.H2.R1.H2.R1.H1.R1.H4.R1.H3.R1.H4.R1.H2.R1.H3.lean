import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s31139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 819734302790434832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878448541828) (lf 9298077846437966217268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735147) (lf 6789068428839538032652) (lf 8523735147) (lf 8523735147))) (node (node (lf 11342520455) (lf 1144021517400522768) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 810733699665920028) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054918) (lf 1135019264605585484) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17249001657) (lf 891813885987192880) (lf 17249001657) (lf 17249001657))) (node (node (lf 3288473613) (lf 864786790463569966) (lf 3288473613) (lf 3288473613)) (node (lf 65424633159703) (lf 864791195288076342) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 936830094608564244) (lf 8389369941) (lf 8389369941)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 6443155523) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 94563772039212) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 1153059506470518852) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 918813495263854608) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 100062001168438) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927441) (lf 9445624755439914237964) (lf 16040927441) (lf 16040927441))) (node (node (lf 42333143965709) (lf 85767678877724) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369121227842879504) (lf 864776895999770652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 137997836312584) (lf 14027432081) (lf 14027432081)) (node (lf 2089211) (lf 9002893914660080746552) (lf 2089211) (lf 2089211))) (node (node (lf 114358941221000) (lf 878307492667850806) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 11274993736) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 1130517866685792292) (lf 2089183) (lf 2089183)) (lf 3457291)) (node (node (lf 6510092317) (lf 6715317483540607893520) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 9297969756748374245422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040911015) (lf 1098992666072973339) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 819747501627588636) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 105558754000960) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 8560117993903508357140) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 105564391891008) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 85768350105628) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 1130512367248523272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 9445804930211334963268) (lf 2089087) (lf 2089087))) (node (node (lf 10537312389) (lf 107215269314624) (lf 10537312389) (lf 10537312389)) (node (lf 12416622761) (lf 7527055302971760164908) (lf 12416622761) (lf 12416622761)) (node (lf 1925349) (lf 138002668585008) (lf 1925349) (lf 1925349)) (lf 3293473)) (node (node (lf 10773348927599370608674) (lf 1144006673993547792) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 2089151) (lf 9371810776238875213870) (lf 2089151) (lf 2089151)) (node (lf 1925227) (lf 1130538762373087342) (lf 1925227) (lf 1925227)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 819734301515366416) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 774704903586414620) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1144019866924793920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 8781478931584518651940) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387275) (lf 139651064332414) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 94569275064364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 1130517865075179532) (lf 1827037) (lf 1827037)) (lf 70927023841345)) (node (node (lf 10134659209) (lf 112155958018115) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 819749696624312364) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 1130531062167699512) (lf 7047258181) (lf 7047258181)) (lf 3408175)) (node (node (lf 8412526040113556504708) (lf 783705505637187600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 1144009971320225838) (lf 614467) (lf 614467)) (node (lf 16980484331) (lf 1098953083654111240) (lf 16980484331) (lf 16980484331)) (lf 3473751)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 864770298124697616) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839052807) (lf 98962489655348) (lf 5839052807) (lf 5839052807)) (node (lf 13503584176538450182190) (lf 828739301008605196) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11342585993) (lf 878296495806578716) (lf 11342585993) (lf 11342585993)) (node (lf 131403384938639) (lf 810733701276532764) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 1135019264605683788) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17248985273) (lf 1044942872669356080) (lf 17248985273) (lf 17248985273))) (node (node (lf 5435957257) (lf 107214061355054) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 100066833203254) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 1153002877058244628) (lf 8389369885) (lf 8389369885)) (lf 3318163)) (node (node (lf 120958896808084) (lf 139646433148995) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107757) (lf 94564443144236) (lf 8389107757) (lf 8389107757)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535)) (lf 3178809))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 79171280338960) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 9371864823832450269238) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248919761) (lf 7674584203072756809742) (lf 17248919761) (lf 17248919761))) (node (node (lf 80999653353768227677749252) (lf 107212853477404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 138005084799003) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558125) (lf 9445624779629170049080) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 100061195821110) (lf 12013707411) (lf 12013707411)) (node (lf 171528109367350) (lf 112161461010508) (lf 171528109367350) (lf 171528109367350)) (node (lf 8657838173) (lf 1130517866820010022) (lf 8657838173) (lf 8657838173)) (lf 3375377)) (node (node (lf 158336117374992) (lf 702640712344371216) (lf 158336117374992) (lf 158336117374992)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 92369446404124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1144019866924679232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329415253) (lf 8707754996888236507156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835717) (lf 112161460944931) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 1134992876326535196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 1130534357481406472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457138711704186634747998) (lf 9445777909713082318918) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 810733704834072708) (lf 1135012667535679552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526441) (lf 9371729710346070769708) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 138004682096688) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 95119098552453) (lf 7084324422609508073488) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534705) (lf 918829987132964910) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906726091) (lf 1153059509825962102) (lf 15906726091) (lf 15906726091)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 918813493921603600) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 6641611578635998052380) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 112155823800392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975162423) (lf 8560226089090658467876) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745222795) (lf 864785690951942188) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 918829992770109486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 1098955282677194764) (lf 1827027) (lf 1827027)) (lf 17249067261)) (node (node (lf 1237129) (lf 112163273048140) (lf 1237129) (lf 1237129)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 1130537659237564472) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 10847144907794593103878) (lf 9371729694952907980816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 864790089333997620) (lf 1663171) (lf 1663171)) (node (lf 130307900154029) (lf 7305739390291907379208) (lf 130307900154029) (lf 130307900154029)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 864770299735310352) (lf 128104447402121) (lf 128104447402121)) (node (lf 126457193447558) (lf 864791188845625398) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 1044912086343614476) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7527091322972686172188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448785) (lf 138546787303508) (lf 5436448785) (lf 5436448785)) (node (lf 2105577) (lf 1107994367903711280) (lf 2105577) (lf 2105577))) (node (node (lf 79724190736521) (lf 864790088998453300) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418967) (lf 918839888374759488) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297830044) (lf 1130512368188047382) (lf 138553297830044) (lf 138553297830044)) (lf 3547567)) (node (node (lf 14966513807) (lf 139646433230915) (lf 14966513807) (lf 14966513807)) (node (lf 12953559197) (lf 1144008871808598060) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631)) (lf 3440955))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1134986279256768528) (lf 15772016811) (lf 15772016811)) (node (lf 614411) (lf 1144014369366638646) (lf 614411) (lf 614411)) (node (lf 140753462198480) (lf 9076861011850404134926) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 112709673787531) (lf 1144000075715338268) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 1134992876326420508) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 1130484879457419272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672121417788) (lf 7674737355146901635140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 1135007169977540662) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 11275075668) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 1130537658029604902) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 417827) (lf 9371648630159615164432) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 9297978763947629002798) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760200) (lf 1153059508886437992) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 1144006674798854172) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 9298077853035035983936) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13724936101522781798452) (lf 9076861015148939018260) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7527046280383705464964) (lf 11275075619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 9372080982320913285148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1007709) (lf 1153059502443986952) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 9445777915210640457808) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1252047976952643590) (lf 1144021520621748288) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 516147) (lf 810742496564248620) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 140746078683163) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 99517413499013) (lf 774698307187736592) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 9371864819434403758126) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 7305550239107557474312) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 79170608848912) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 7527055294175667142684) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747527) (lf 1144026463994478664) (lf 7449747527) (lf 7449747527)) (node (lf 17114783987) (lf 9076734923155465437220) (lf 17114783987) (lf 17114783987))) (node (node (lf 9346855575561) (lf 94563771899948) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 1135002774884286510) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395)) (lf 17249067201)) (node (node (lf 1515657) (lf 1144026468625399884) (lf 1515657) (lf 1515657)) (node (lf 2056371) (lf 9298023798844391161900) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 1130517868833275972) (lf 15638241477) (lf 15638241477)) (lf 3375413)) (node (node (lf 96218610196615) (lf 810727103401459728) (lf 96218610196615) (lf 96218610196615)) (node (lf 55531042086981) (lf 864790090944610356) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980484301) (lf 9445615746041636225032) (lf 16980484301) (lf 16980484301)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 79171280240656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 864791190456238134) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960233) (lf 7305793435686459179020) (lf 16040960233) (lf 16040960233))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 9297978754052024352796) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 138546787385430) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 1108015258624950320) (lf 2056315) (lf 2056315))) (node (node (lf 79724123619464) (lf 98962489499700) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 1135012670488936512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447)) (lf 3260681)) (node (node (lf 14899724430) (lf 756690508969115664) (lf 14899724430) (lf 14899724430)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 15638257863) (lf 1153059506604736582) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 9372080975723843518480) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 1135007169977778230) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 95668787241006) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 918820092333621276) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 74775045472264) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 9445669822222513602628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182836931262867980292) (lf 105564055699520) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639145) (lf 1144052855092527228) (lf 12416639145) (lf 12416639145)) (node (lf 843843) (lf 107756703318043) (lf 843843) (lf 843843)) (lf 3490077)) (node (node (lf 1466531) (lf 92368640999440) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 15638257833) (lf 1108015258960576620) (lf 15638257833) (lf 15638257833)) (lf 3375437))) (node (node (node (lf 2617434119) (lf 92369916657680) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 1135012667535818816) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980549861) (lf 7674593222366639472676) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 138549740724348) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 94569274867756) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 1130494775330652172) (lf 1007699) (lf 1007699)) (node (lf 9445881521099197104318) (lf 9076870070726705397868) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1499287) (lf 138551552344136) (lf 1499287) (lf 1499287)) (node (lf 417819) (lf 9371756731943835041836) (lf 417819) (lf 417819)) (node (lf 8929278100447367282850) (lf 1130511270958104632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 6715398548333900709904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922744) (lf 1144009971320127534) (lf 140750441922744) (lf 140750441922744)) (node (lf 59930162339885) (lf 882780298319101960) (lf 59930162339885) (lf 59930162339885)) (lf 3539285))) (node (node (node (lf 1188989884648439812) (lf 107212048171024) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957880799342247591950) (lf 9297942725255005323292) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5033746447) (lf 139646433230920) (lf 5033746447) (lf 5033746447)) (node (lf 16577781943) (lf 9445615762534310641702) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508519) (lf 918833291304992820) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 1153059502846640142) (lf 6510321741) (lf 6510321741)) (lf 17249050817)) (node (node (lf 221195) (lf 138546787287107) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 918828887621337132) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (lf 3506485)) (node (node (lf 100617059360903) (lf 9371756716550672252944) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017388738) (lf 98962489540660) (lf 125358017388738) (lf 125358017388738)) (node (lf 139104127590573) (lf 8560226073697495678984) (lf 139104127590573) (lf 139104127590573)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 819734303461523472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371864822732938641460) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 7674512144379207122956) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 92369916755996) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 7527082315773431414812) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322848423588385046542) (lf 1144026463994544204) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2023657) (lf 936849882931986480) (lf 2023657) (lf 2023657))) (node (node (lf 5435957261) (lf 878307492130979886) (lf 5435957261) (lf 5435957261)) (node (lf 93694038668630720082395158) (lf 100066833006646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 1130517865612050452) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 121506572181645) (lf 13087014998) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 94564443127852) (lf 4094074909) (lf 4094074909)) (node (lf 7449944167) (lf 936857579513495579) (lf 7449944167) (lf 7449944167)) (lf 3473719))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9298077826646756917264) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 918834385179476022) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936145) (lf 8560226075896518934540) (lf 17248936145) (lf 17248936145))) (node (node (lf 42334217707533) (lf 107212853395484) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369129474381430800) (lf 864776896133988380) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027423888) (lf 138001863180315) (lf 14027423888) (lf 14027423888)) (node (lf 2056435) (lf 9445615772429915291704) (lf 2056435) (lf 2056435))) (node (node (lf 1204243) (lf 107214598111286) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 11275075656) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338129) (lf 882796790993436699) (lf 6510338129) (lf 6510338129)) (lf 3490059)) (node (node (lf 6510092305) (lf 7084252365015470014480) (lf 6510092305) (lf 6510092305)) (node (lf 4362592311) (lf 9371756733043346669614) (lf 4362592311) (lf 4362592311)) (node (lf 16577781959) (lf 1130537660848177232) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 864783497901375516) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625468997) (lf 105558888218688) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 9002839851673342902292) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552868493) (lf 107215269986368) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 1134992876326518812) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 1130517864806744072) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70927023792239) (lf 9076897070334237114436) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 12147990677) (lf 105559559241763) (lf 12147990677) (lf 12147990677)) (node (lf 12416622761) (lf 783720898799976492) (lf 12416622761) (lf 12416622761)) (node (lf 1990885) (lf 138004279394352) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 6420241635954756255760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 918829986596061230) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1153059509289091182) (lf 7449976939) (lf 7449976939)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 774704904257503260) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 1135012667535917120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975260759) (lf 7674728330355460833316) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9731956871) (lf 783720897659125804) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460773) (lf 819750800967778350) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (lf 70927023611969)) (node (node (lf 12416376981) (lf 112163272966220) (lf 12416376981) (lf 12416376981)) (node (lf 1548467) (lf 9297978762848117375020) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 1062950674377408539) (lf 7047258149) (lf 7047258149)) (lf 3440943)) (node (node (lf 1368103) (lf 783705505771405328) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 9372080992216517935150) (lf 680003) (lf 680003)) (node (lf 15906726093) (lf 1107960283043069960) (lf 15906726093) (lf 15906726093)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7527136352371890192400) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 1135006070466150452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718443) (lf 882782497342357516) (lf 17114718443) (lf 17114718443))) (node (node (lf 756683911430455428) (lf 783712101566103580) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131404458745999) (lf 9371756723147742019612) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1144026463994642508) (lf 1712209) (lf 1712209)) (node (lf 2007273) (lf 1153029265336860720) (lf 2007273) (lf 2007273))) (node (node (lf 44533509398537) (lf 95663954616366) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 1135007172930797622) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353229) (lf 137998776008726) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 120958896808076) (lf 139651063988310) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389107741) (lf 1135001672419557420) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751)) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 1134986279256752144) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077023300) (lf 100061330178102) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17248886993) (lf 1098956382188994574) (lf 17248886993) (lf 17248886993))) (node (node (lf 81000834017446539126980612) (lf 1134992876326379548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 918820090991411228) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 140754333728795) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 9445669815625443835960) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 171528109367348) (lf 112161461108812) (lf 171528109367348) (lf 171528109367348)) (node (lf 8657838161) (lf 1130531060959739942) (lf 8657838161) (lf 8657838161)) (lf 3195157)) (node (node (lf 303139) (lf 702640712478588944) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 819750795330633774) (lf 8523341879) (lf 8523341879)) (node (lf 1621353597059760200) (lf 1130534363923857512) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 92369446420508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 918839882737614912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 64329148440629) (lf 9002902902068126203924) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 112711552966797) (lf 112163273637964) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 1144000075715493916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 1098953083653939208) (lf 778333) (lf 778333)) (node (lf 115457138711704186634747966) (lf 9076861042636729712710) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 7084360466799689891884) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 134148203610139) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 125905692598437) (lf 7527046280379342618640) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575993) (lf 918829987267182638) (lf 8657575993) (lf 8657575993)) (node (lf 16040943819) (lf 630578717843881992) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 6715398554930970476572) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 112155958018120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 8707800041680603316260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 95668786593838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 1130537656284774412) (lf 1827019) (lf 1827019)) (lf 17249067261)) (node (node (lf 1515671) (lf 1135019264605519939) (lf 1515671) (lf 1515671)) (node (lf 1564843) (lf 864785692092792876) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 891820483057057819) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 10847144912192639614982) (lf 6715425569931664982032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 8560117987306438590472) (lf 16980484325) (lf 16980484325)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 9298023783451228373008) (lf 128105521160357) (lf 128105521160357)) (node (lf 126457193447558) (lf 7527136373262611120182) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114718383) (lf 1107962482066325516) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 864776894858919964) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 819740899725983772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 138546787385428) (lf 6510223433) (lf 6510223433)) (node (lf 2105529) (lf 1153030364848504880) (lf 2105529) (lf 2105529))) (node (node (lf 114908697059469) (lf 878307492533633076) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 105564391243840) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1130531059885998102) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 12751913102) (lf 139651063988320) (lf 12751913102) (lf 12751913102)) (node (lf 16980123837) (lf 9372080991117006307372) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663)) (lf 3473723))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1143993478645727248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 100062001283126) (lf 15772262603) (lf 15772262603)) (node (lf 140753462165712) (lf 7305649324896429572116) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 95118293049483) (lf 1144021518205829148) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 1144000075715379228) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 1130485978969063432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 114852565098911132447113276) (lf 9002902928456405270596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190509587) (lf 107215269199936) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 11275075670) (lf 12953526455) (lf 12953526455)) (node (lf 827459) (lf 1130538757541249062) (lf 827459) (lf 827459)) (lf 3391773)) (node (node (lf 1351843) (lf 774711504548495376) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 9371765740242601426990) (lf 1581247) (lf 1581247)) (node (lf 197919140266056) (lf 1130534364192292972) (lf 197919140266056) (lf 197919140266056)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 3244417) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 6420241642551826022428) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9371864829330008408128) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724904574675183108148) (lf 7674584207470803320854) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046286980976582794) (lf 11275624544) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 783720904437121068) (lf 101716973740197) (lf 101716973740197)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 9076861048134287851600) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237139) (lf 112163272884296) (lf 1237139) (lf 1237139)) (node (lf 516139) (lf 810742496698466348) (lf 516139) (lf 516139)) (node (lf 1990851) (lf 140746079297584) (lf 1990851) (lf 1990851)) (lf 3375405)) (node (node (lf 125906229502117) (lf 9297933711458680799248) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 95663283666990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478797) (lf 9076437670186895654920) (lf 68726792478797) (lf 68726792478797)) (lf 3424597))) (node (node (node (lf 1122313) (lf 79170609111056) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 783712102706954268) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 6443139144) (lf 5436399631) (lf 5436399631)) (node (lf 16577880247) (lf 9445669804630327558180) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 94568939520044) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 1144009974139043886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967398977738) (lf 1130512367651176462) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 17249067201)) (node (node (lf 101165137297544) (lf 5772050499) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1044942872669356059) (lf 15638241445) (lf 15638241445)) (lf 3391797)) (node (node (lf 127005338443943) (lf 810727103535677456) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 9298023803242437673012) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980484269) (lf 7674737322161552801800) (lf 16980484269) (lf 16980484269)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 1143993478645612560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248936173) (lf 7674728317161321299980) (lf 17248936173) (lf 17248936173))) (node (node (lf 909820592747806859) (lf 918841536836894748) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 35737416622097) (lf 9371765730346996776988) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388905489) (lf 139646433230934) (lf 44535388905489) (lf 44535388905489)) (node (lf 1024123) (lf 1108016358136594480) (lf 1024123) (lf 1024123))) (node (node (lf 936828446616682632) (lf 107214464090164) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076626847213796245654) (lf 1144019869743693888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778327) (lf 1153003976569085974) (lf 778327) (lf 778327)) (lf 3293449)) (node (node (lf 122058542596238) (lf 6346382602065745772560) (lf 122058542596238) (lf 122058542596238)) (node (lf 12684992669) (lf 810743596075876398) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 1130531063778312272) (lf 15638257831) (lf 15638257831)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 774711505353801756) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 1144014369366736950) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 1107966880112836628) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743109) (lf 98967321215011) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 9298077833243826683932) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 137997836484616) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445872513900345000124) (lf 9445777908613570691140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981046450943836164) (lf 105558753960000) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 6641611587432091074604) (lf 1515703) (lf 1515703)) (node (lf 843811) (lf 107760394469424) (lf 843811) (lf 843811)) (lf 3522845)) (node (node (lf 1351717) (lf 92368641114128) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 864786791738638382) (lf 17114325175) (lf 17114325175)) (node (lf 1908965) (lf 1130538762238869612) (lf 1908965) (lf 1908965)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 774698305241579536) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 774704902646890524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 1144019866924777536) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549813) (lf 936838887815643172) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154255887) (lf 138551552704636) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447589) (lf 918828893258481708) (lf 103916265447589) (lf 103916265447589)) (node (lf 679963) (lf 137998104920076) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 9076897092324469669996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282159239) (lf 139651063988296) (lf 12282159239) (lf 12282159239)) (node (lf 352283) (lf 7084369473998944649260) (lf 352283) (lf 352283)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069)) (lf 3506477)) (node (node (lf 8412526040113757855906) (lf 7084333429808762830864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441906360) (lf 95663954772014) (lf 140750441906360) (lf 140750441906360)) (node (lf 68726792233005) (lf 891787497708060680) (lf 68726792233005) (lf 68726792233005)) (lf 3359063))) (node (node (node (lf 1188989885118226438) (lf 1134986279256612880) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 91277957943850287122169870) (lf 9371729701549977747484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698319) (lf 1144052852273938504) (lf 7449698319) (lf 7449698319)) (node (lf 1144050111280365750) (lf 9445669805729839185958) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3288473615) (lf 1135001672419401772) (lf 3288473615) (lf 3288473615)) (node (lf 65424767508503) (lf 98967321575476) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 1130494775867523092) (lf 8389402717) (lf 8389402717)) (lf 2105537)) (node (node (lf 1286173) (lf 138551552344148) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 918828888426643500) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 1098986069003108379) (lf 16443547845) (lf 16443547845)) (lf 3522869)) (node (node (lf 127005875364007) (lf 7084369458605781860368) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163408068740) (lf 918833285667848244) (lf 112163408068740) (lf 112163408068740)) (node (lf 139104127393965) (lf 9445669789237164769288) (lf 139104127393965) (lf 139104127393965)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3309923) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 9297978747454954586128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839069255) (lf 98962489638964) (lf 5839069255) (lf 5839069255)) (node (lf 69826438291503) (lf 7674584201973245181964) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 92918464454789) (lf 107213659275292) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 810733700471226396) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407054862) (lf 112156629188684) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2023609) (lf 1107986671322202160) (lf 2023609) (lf 2023609))) (node (node (lf 44533509398541) (lf 918829986596020270) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 918834390816620598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 103364630315148) (lf 138546787303491) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107765) (lf 1135001672419541036) (lf 8389107765) (lf 8389107765)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 9371864802941729341456) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 918834385984782390) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248919785) (lf 9076861010750892507148) (lf 17248919785) (lf 17248919785))) (node (node (lf 42334217674757) (lf 85768349704220) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369129474381414416) (lf 864776896805077020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839167571) (lf 138002668584987) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 8560181064089500958776) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 918834384642531382) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937331252) (lf 138549740404808) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8657838175) (lf 1130511269750145062) (lf 8657838175) (lf 8657838175)) (lf 3195149)) (node (node (lf 158333969596432) (lf 702640711539064848) (lf 158333969596432) (lf 158333969596432)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 1130538760359821392) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 92369446305820) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 105559559307328) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049477) (lf 11274879011) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 1144000075715477532) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1130531058946473992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975227999) (lf 8560226107782356140102) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12147925125) (lf 105559559266368) (lf 12147925125) (lf 12147925125)) (node (lf 1515701) (lf 783720898934194220) (lf 1515701) (lf 1515701)) (node (lf 1876163) (lf 129749620228123) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 10773348927598900822020) (lf 6641602564839673528336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8657575999) (lf 95663954657326) (lf 8657575999) (lf 8657575999)) (node (lf 7315742795) (lf 1130538762775740532) (lf 7315742795) (lf 7315742795)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 864770297789153296) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994343) (lf 9297933718055750565916) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1144019866924875840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975260727) (lf 7674737337554715590692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96216999387271) (lf 810742501865848876) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 864786797241565230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 1130533258238197772) (lf 1810635) (lf 1810635)) (lf 70926889394241)) (node (node (lf 1237141) (lf 112161125564492) (lf 1237141) (lf 1237141)) (node (lf 1548459) (lf 9371765739143089799212) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 1130534360702631992) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 30239724199943) (lf 783705506442493968) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 1152996279987863560) (lf 15906726061) (lf 15906726061)) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 864770298930003984) (lf 128104447402149) (lf 128104447402149)) (node (lf 15436669122) (lf 1144013269855109172) (lf 15436669122) (lf 15436669122)) (node (lf 16040943791) (lf 891789696731316236) (lf 16040943791) (lf 16040943791))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448841) (lf 9372081008709192351820) (lf 5436448841) (lf 5436448841)) (node (lf 16443580601) (lf 936857579513495600) (lf 16443580601) (lf 16443580601))) (node (node (lf 5436219409) (lf 107214061436974) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 1144014372185554998) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 1130504671606538262) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 990895282651824268) (lf 138546787385411) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 1144008871808516140) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3309943) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1143993478645710864) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 100062001266742) (lf 1663051) (lf 1663051)) (node (lf 140753462198504) (lf 1107963581577953294) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86321394720907) (lf 1135014318951071772) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 85767678918684) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 1130480481410842632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329366077) (lf 8781695115361749106744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 100062001127478) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 1135019267558703180) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695248) (lf 1130533259983028262) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162391)) (node (node (lf 319523) (lf 702640713149677584) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 819750795464851502) (lf 8523341871) (lf 8523341871)) (node (lf 197919140266084) (lf 1130537662458789992) (lf 197919140266084) (lf 197919140266084)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 92369446502428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 918839882871832640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329300565) (lf 9445624759837960749076) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6346382602072256233604) (lf 11275624532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 1134992876326617116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 1130537656016338952) (lf 761939) (lf 761939)) (node (lf 115457138711704186634616894) (lf 9445795924111591833670) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832446984211) (lf 1144019866924613667) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515689) (lf 810742495758942252) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 135247849455643) (lf 1892515) (lf 1892515)) (lf 3260711)) (node (node (lf 99517145063557) (lf 774698306382430224) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657575985) (lf 918829987938271278) (lf 8657575985) (lf 8657575985)) (node (lf 16040943787) (lf 7305541231908302716936) (lf 16040943787) (lf 16040943787)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 79170474893328) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 7084333436405832597532) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436432455) (lf 112156629106760) (lf 5436432455) (lf 5436432455)) (node (lf 13798732086116386390070) (lf 8781587017975575740452) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 783705509597364358) (lf 918828887084392492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 95668786610222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 1153059502712422412) (lf 2056415) (lf 2056415)) (lf 141304359002305)) (node (node (lf 1220745) (lf 1135019269370642508) (lf 1220745) (lf 1220745)) (node (lf 2056383) (lf 864785692227010604) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 891820486613844036) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 88859811120685952352403462) (lf 7084360451406527102992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 864790090139303988) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 9002839845076273135624) (lf 15906676941) (lf 15906676941)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 9371810759746200797200) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457193447558) (lf 864791189650931766) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773452463) (lf 7231952416195958210572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624254603) (lf 878307490923020316) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 819740899860201500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436416017) (lf 139646433230932) (lf 5436416017) (lf 5436416017)) (node (lf 1908921) (lf 1153035862406725680) (lf 1908921) (lf 1908921))) (node (node (lf 114908697059465) (lf 918833285130903604) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 105564391260224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 1130533258909286422) (lf 6510338135) (lf 6510338135)) (lf 3211529)) (node (node (lf 14899396750) (lf 1144052852273938499) (lf 14899396750) (lf 14899396750)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 1153030364848504859) (lf 16040927463) (lf 16040927463)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1134986279256850448) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1135007169977696310) (lf 13758980235) (lf 13758980235)) (node (lf 140753327947984) (lf 7674584206371291693076) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 112710479093899) (lf 94569274638371) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 918820091528314908) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1130494775062216712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664395965) (lf 9445624786226239815748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46731190509573) (lf 918839882200670272) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 138549740404832) (lf 12953526455) (lf 12953526455)) (node (lf 827427) (lf 1153059504457252902) (lf 827427) (lf 827427)) (lf 3440925)) (node (node (lf 1368227) (lf 783718703803252752) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 864786790799114286) (lf 17114341567) (lf 17114341567)) (node (lf 197919140249672) (lf 1130537662727225452) (lf 197919140249672) (lf 197919140249672)) (lf 3342663))) (node (node (node (lf 2617368583) (lf 702640711203520528) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 6641602571436743295004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 105558888316992) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980549875) (lf 9002893895968383074326) (lf 16980549875) (lf 16980549875))) (node (node (lf 7527046286980775231620) (lf 13087604832) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 810742502201393196) (lf 99517816152213) (lf 99517816152213)) (node (lf 778267) (lf 675616911731638284) (lf 778267) (lf 778267)) (node (lf 9445881521099734106302) (lf 9445795929609149972560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12282159251) (lf 13086933064) (lf 12282159251) (lf 12282159251)) (node (lf 516123) (lf 810742497369554988) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 140754333728816) (lf 1990819) (lf 1990819)) (lf 3391789)) (node (node (lf 125905692565637) (lf 9371720687753653223440) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 95663954755630) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478765) (lf 7674584199774221926408) (lf 68726792478765) (lf 68726792478765)) (lf 3473749))) (node (node (node (lf 1188959098322862084) (lf 107212048089104) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 91276186993368266130636814) (lf 783712102841171996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 6443155528) (lf 7449747471) (lf 7449747471)) (node (lf 17114783975) (lf 9076861023945032040484) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140973577) (lf 94564442988588) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508531) (lf 864790095776448564) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810525) (lf 1130517865209397262) (lf 1810525) (lf 1810525)) (lf 2105597)) (node (node (lf 237595) (lf 6443139139) (lf 237595) (lf 237595)) (node (lf 1126004373065187498) (lf 94564443029548) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 100616656707719) (lf 810727104206766096) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 9371810779537410097204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906480301) (lf 9076689871766028861448) (lf 15906480301) (lf 15906480301)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 918813494458548240) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 9371810780636921724982) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960209) (lf 9445615748240659480588) (lf 16040960209) (lf 16040960209))) (node (node (lf 1155085) (lf 85767544659996) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 864776895194464284) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 1144052852273938518) (lf 53331750395921) (lf 53331750395921)) (node (lf 1040507) (lf 7305793459875714990136) (lf 1040507) (lf 1040507))) (node (node (lf 114358941237388) (lf 1144021519816441908) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076653869361651826838) (lf 112161460944968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1153003976569872406) (lf 8523604055) (lf 8523604055)) (lf 3326217)) (node (node (lf 4362313745) (lf 6420169578360718196752) (lf 4362313745) (lf 4362313745)) (node (lf 16980091053) (lf 810743596210094126) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 1130533262801600592) (lf 16577847527) (lf 16577847527)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 783718704608559132) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 9372080996614564446262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787525) (lf 98967322124340) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 9371864809538799108124) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 1130504670667014152) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513899808129212) (lf 9076861041537218084932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312403) (lf 107215269298240) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 6715398563727063498796) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 138001863180336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211553)) (node (node (lf 55528894341157) (lf 92368641196048) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564847) (lf 864786792409727022) (lf 1564847) (lf 1564847)) (node (lf 15638241449) (lf 1153051255569743899) (lf 15638241449) (lf 15638241449)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 810727102260609040) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 105559559422016) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 1153011673150652452) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154239495) (lf 139649252048931) (lf 3154239495) (lf 3154239495)) (node (lf 101716973625493) (lf 94569274966060) (lf 101716973625493) (lf 101716973625493)) (node (lf 614427) (lf 1130511268005314572) (lf 614427) (lf 614427)) (node (lf 2105473) (lf 9445840980998586548332) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 112155823800387) (lf 12282159251) (lf 12282159251)) (node (lf 1007659) (lf 7527091331768779194412) (lf 1007659) (lf 1007659)) (node (lf 7315726437) (lf 1130517868027969592) (lf 7315726437) (lf 7315726437)) (lf 3522861)) (node (node (lf 8412490009117514285188) (lf 783705504831881232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 1135002771931185198) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 936823494652854280) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408215))) (node (node (node (lf 1188989885118226436) (lf 1135014318145765392) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 91277957943850287122137102) (lf 6715425576528734748700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862215) (lf 112155958083660) (lf 7449862215) (lf 7449862215)) (node (lf 2023669) (lf 9076861025044543668262) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 1144008871808360492) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1135006073419169844) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 1130511268542185492) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 1946329101) (lf 139646433132611) (lf 1946329101) (lf 1946329101)) (node (lf 4362575901) (lf 9298077842039919706156) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 127005338427527) (lf 7527091316375616405520) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878448541828) (lf 918833285802065972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298226494919463764140) (lf 9445777875628221857800) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9371765723749927010320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 1135006070466052148) (lf 6912925767) (lf 6912925767)) (node (lf 8523735087) (lf 747674507178983436) (lf 8523735087) (lf 8523735087))) (node (node (lf 11342520453) (lf 774708756574732316) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746023) (lf 810733700605444124) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879407022094) (lf 1135019264605601868) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 2105589) (lf 891820483057057840) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 95663149309998) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855638) (lf 100066833104950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1130538756333289492) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 120956816359564) (lf 138551552344150) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094009373) (lf 1144008871808499756) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 1044943973456347206) (lf 7047274567) (lf 7047274567)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3162487) (lf 1409359877) (lf 1409359877)) (node (lf 3154468875) (lf 79170609250320) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 9298077847537477845046) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709713) (lf 9076464695083194810382) (lf 15906709713) (lf 15906709713))) (node (node (lf 42334217805837) (lf 85768349966364) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 133055068520594) (lf 138004279394331) (lf 133055068520594) (lf 133055068520594)) (node (lf 2072701) (lf 9002902921859335503928) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 139649252048968) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510321745) (lf 1130512369261789222) (lf 6510321745) (lf 6510321745)) (lf 3244301)) (node (node (lf 158336117080080) (lf 7526974222785304559632) (lf 158336117080080) (lf 158336117080080)) (node (lf 8523358271) (lf 819750794525327406) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 1153059507275825232) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 918826693429919772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 1135012667535720512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093893) (lf 13087604808) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 85768350122012) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 1130533257969762312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975227967) (lf 9445669823322025230406) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 99516339626117) (lf 107215269396544) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526441) (lf 783720899605282860) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 138004547862576) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 99517413531813) (lf 6715389541134645952528) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 1135002771931070510) (lf 4362543153) (lf 4362543153)) (node (lf 16040960235) (lf 1153055653616377972) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 9371720694350722990108) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 9372081002112122585152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 65428660084791) (lf 9445624768634053771300) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745239183) (lf 810742495423397932) (lf 11745239183) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 95668786495534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413)) (lf 1729453183866994752)) (node (node (lf 12416376969) (lf 112156629106755) (lf 12416376969) (lf 12416376969)) (node (lf 2056381) (lf 864785691287486508) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 1098979471933243419) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 10846928735012479320070) (lf 9297942718657935556624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 819754094670823476) (lf 1630403) (lf 1630403)) (node (lf 139104127639757) (lf 7231952413996934955016) (lf 139104127639757) (lf 139104127639757)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 864770299064221712) (lf 128105521160359) (lf 128105521160359)) (node (lf 13356253318) (lf 9372080995515052818484) (lf 13356253318) (lf 13356253318)) (node (lf 17114718439) (lf 936825693676109836) (lf 17114718439) (lf 17114718439))) (node (node (lf 80396297311661228071944203) (lf 819740898585133084) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664260774) (lf 819740898920677404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223437) (lf 6443155540) (lf 6510223437) (lf 6510223437)) (node (lf 2007225) (lf 1044943972181000240) (lf 2007225) (lf 2007225))) (node (node (lf 82209907429028706310520840) (lf 1135002771931029550) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135802102669479) (lf 105564391145536) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 1130511268676403222) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 12819030159) (lf 138551552344160) (lf 12819030159) (lf 12819030159)) (node (lf 12953559213) (lf 1135001672419639340) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 1098987168514752539) (lf 7986798663) (lf 7986798663)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 79171280355344) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 1135007169977679926) (lf 630859) (lf 630859)) (node (lf 130857723298000) (lf 7305739393590442262542) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 95117487743115) (lf 1144000075715076124) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 85768350007324) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 1130481580922486792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672658288700) (lf 9076861034940148318264) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 945853788350218387) (lf 107214598307894) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639157) (lf 1144026466813460556) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877)) (lf 3277079)) (node (node (lf 352291) (lf 9297861653864642740240) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 819750796135940142) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760200) (lf 1130538761970434152) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 1134999475544096796) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 918839883542921280) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329169461) (lf 9003056024455457079316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7526974222789667537028) (lf 11275624534) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025196665124454420) (lf 1144000075715575836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761931) (lf 1130538755527983112) (lf 761931) (lf 761931)) (node (lf 115457138711704186097745982) (lf 9445831952908610863174) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252030384766599174) (lf 1144019866924638272) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 499739) (lf 7527082324569524437036) (lf 499739) (lf 499739)) (node (lf 1990891) (lf 138005219033136) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 125906229469349) (lf 774698306516647952) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9298077843139431333934) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9224444023324234301610) (lf 7674476113383164837896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 107212048072720) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 783712101901647900) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436432399) (lf 1135019264605519944) (lf 5436432399) (lf 5436432399)) (node (lf 13798700558169410289718) (lf 9002947946860493013028) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1187857) (lf 94563637682220) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 95668786692142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 1130485979371716622) (lf 2056403) (lf 2056403)) (lf 2105599)) (node (node (lf 1515669) (lf 1144026463994478659) (lf 1515669) (lf 1515669)) (node (lf 1466539) (lf 864785692898099244) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733)) (lf 3309873)) (node (node (lf 100617059377319) (lf 7527082309176361648144) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 864790090273521716) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 918813493921644560) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 864791189785149494) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712696983726) (lf 7674674273965792755724) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11476787339) (lf 107212853280796) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 819740900531290140) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 1144052852273938516) (lf 6510223377) (lf 6510223377)) (node (lf 1153056760913526968) (lf 1153049056546455600) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 114908697043081) (lf 98961818411060) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 105564391342144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 1130534358420930582) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 14899724438) (lf 1144052856904466556) (lf 14899724438) (lf 14899724438)) (node (lf 12685058205) (lf 7084360467899201519662) (lf 12685058205) (lf 12685058205)) (node (lf 16577798375) (lf 1153030364848939078) (lf 16577798375) (lf 16577798375)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1143993478645809168) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 1144014369366655030) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986913395) (lf 882786895388868628) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 94569275613228) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 918820091662532636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509764628) (lf 74770012135432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445872513900345131228) (lf 8560226106682844512324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46732801187861) (lf 918841539252813888) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 139649252048992) (lf 12416639145) (lf 12416639145)) (node (lf 942183) (lf 101163324604464) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 1400995) (lf 864783497096069136) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 7527136368864564609070) (lf 12819292335) (lf 12819292335)) (node (lf 1908967) (lf 1108015258624950299) (lf 1908967) (lf 1908967)) (lf 3457353))) (node (node (node (lf 4764852231) (lf 878287698908119056) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 6715389547731715719196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 105559559405632) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662517) (lf 9076861016248450646038) (lf 16443662517) (lf 16443662517))) (node (node (lf 7527046286980976582788) (lf 138549740404771) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573477) (lf 864785697729937452) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 1130485979237498892) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 9076861061328427384936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237127) (lf 13087014984) (lf 1237127) (lf 1237127)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 1597603) (lf 882806686598234139) (lf 1597603) (lf 1597603)) (lf 3440941)) (node (node (lf 125906229436549) (lf 6641611572038928285712) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 1135002771931168814) (lf 140750441922748) (lf 140750441922748)) (node (lf 59930564993069) (lf 828737101985349640) (lf 59930564993069) (lf 59930564993069)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 79171280199696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91277957943850287122169894) (lf 783712103512260636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 138546787385416) (lf 7449698375) (lf 7449698375)) (node (lf 17114783927) (lf 1107976775717486630) (lf 17114783927) (lf 17114783927))) (node (node (lf 26939175854089) (lf 107213927219244) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772698647) (lf 98967321378868) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749)) (lf 17249050817)) (node (node (lf 221203) (lf 13087014996) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 1135001672419442732) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933)) (lf 3473717)) (node (node (lf 127005875314855) (lf 9297969740255699828752) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 98961818452020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590605) (lf 9445624753240890982408) (lf 139104127590605) (lf 139104127590605)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 918813494592765968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 100061330079798) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936169) (lf 7674737324360576057356) (lf 17248936169) (lf 17248936169))) (node (node (lf 24740957921293) (lf 107212853379100) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369129474381430828) (lf 7527136358968959959068) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750363153) (lf 1144052852273938528) (lf 53331750363153) (lf 53331750363153)) (node (lf 2072827) (lf 8560172056890246201400) (lf 2072827) (lf 2072827))) (node (node (lf 114358941237384) (lf 864791188510081078) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 11274977352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 1153059503383511062) (lf 1040479) (lf 1040479)) (lf 3391755)) (node (node (lf 6509797393) (lf 6641530507245635469328) (lf 6509797393) (lf 6509797393)) (node (lf 16980091037) (lf 810743596881182766) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 1130534362313244752) (lf 16040911047) (lf 16040911047)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 810740302372831260) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 918839882200711232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 100066833752118) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 85767679016988) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 9445795923012080205892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12147925139) (lf 105558888177728) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 7084333445201925619756) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 138001997414448) (lf 1892581) (lf 1892581)) (lf 3244321)) (node (node (lf 10773132750418740527108) (lf 1134999474738790416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 9298023799943902789678) (lf 17114325167) (lf 17114325167)) (node (lf 1908905) (lf 1153059509154873452) (lf 1908905) (lf 1908905)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 878300893047848976) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 774704903452196892) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 1135012667535835200) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980596) (lf 7674674287159932289060) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956875) (lf 139649252352126) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 94569274982444) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023841377)) (node (node (lf 12282159239) (lf 112163272949836) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558540946620442) (lf 819749695819005996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852597349) (lf 1044936275599491099) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 8412526037914533249156) (lf 7527055287578597376016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1135002771931267118) (lf 581699) (lf 581699)) (node (lf 13429720636300764741676) (lf 1044909887320358920) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3424599))) (node (node (node (lf 9731907719) (lf 1143993478645571600) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943849737030778894) (lf 7084360458003596869660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449665551) (lf 112156629172300) (lf 7449665551) (lf 7449665551)) (node (lf 2105591) (lf 882806686598234160) (lf 2105591) (lf 2105591))) (node (node (lf 26939175837705) (lf 1144021519279570988) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307581975) (lf 1144013272673927220) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820749) (lf 1130512368053829652) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 4093878293) (lf 139651063988308) (lf 4093878293) (lf 4093878293)) (node (lf 8389140541) (lf 9371864818334892130348) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (lf 3408183)) (node (node (lf 6715398561535624495238) (lf 819734302656217104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125357547602052) (lf 918833286473154612) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p31139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ba401c835100614f2416c7f310591eb60da82048e131c243d645c19066209a2c8ce691eaa170203ec5911f4d01ee03d800100f9406e1ee802b07ed17067348e650b823964417c0531a421a0c34a80771ce2397c38d82f90fe61d3c7b345c18b8220bc734500f8d2a397a417c59b036a39940298d210d221a0c34580771ce639c4737871d0b1e18dc336c799105e406c33682f1201d406e36186191cd940661e38328a02f39cc1e48e5a9f2f0f9480b45c19cd23d542e047a99f2e1ea22e0ce6b1cd217047325017808e0ffa7b3c1ad0b2607aa410c59b1ecd194638f808e8b83014c69080770e3a1e643da8715106a20841ef85c11cb2166c3418e711fe6394c7b38e5f0d221a2c7398e6f0c6e1aa432882c502ca38d22e0c0531a4201dc34185c09a43008c01590168b8339c42c981ad07be348438a871d0e3620d43cc87f310061ed43a7840b03d607a433382610a7a17042e18e6d0b2a185c30f83c10a421b5a80bce63202b0f94809c57107fd3e6e0d682f71f3601ea808c26703d1403e2df8204a01b0f04805c521032d1cbe3978750a0130bdc16283271fc13bf600680191df93f7e0d682f7029e3f7c0f550078fe61d3a802c4eb08c1400e2ae85b0a003167433d8fff8a9e185a7fec5b11efa20227fdc26903d100f61f3803c9ff301c47a34ff78af63e1a7fac3e51df91ec61808fe08e5f1e6440985ac82a30f7c20581510e5e1ec27f9c58f097e102a7f8cfcb00a63fbe40880791fdb1fcc38d4feb8b460c76032841286370c6c1b4831c9fd300dc0888fb49eeb06ac7ba4fe1835a3f827f3c1ad05f207ac7c785b29fcb185c37786d69fc706b40f48f9900f13f862c4805903d510361f3840c9fbf1d34397c81b0e5d0bbe035841085db0bbc1b182ec9e7701c479d4fdd9fb62fcc1c48b4a9fb70dfc1bc837b16ad3f667ec86e50dc62ce27eccb350dc22cda7ebc4e709c20eec36b4f638cee3d8a7eac5850abe18dc2d588091066209c3364fd3836601040ec4fd18d3614140518f6f0bb63f3e1258fcd907e1d6640e87588ebb1e943ae4fcb8b0e16c27e4c22504f53f1e2bf81e09f8b02440664fc3876e0c527e0c7bb10761f1a779c27b0d3a3bca7dfcf6106553ef63cc88129f770d247dcc6fb07b13ede04880ec9f6b02440684f8386be3e0c41b4fb3836a081e2d282069f630d241ec4faf90a21e5e1af87a50f2d3eb6183884b0f0320c43c0440187ca15ec2004fab8122033a7d4c1b7045600827d3c2f903d53e961d883d0838700a40e14fa387be017420548238e8a206c4114fa185560dd27cfc1b50b4215627cec1ad060201d47cdc1eb1f333bec389412d825a129a0e1c1ab083e01440e1874380ee1d0c7cbc8350e293e56406876d90521db27c9c5af1f2307a47c7cefb10111dae419876a9f1b10a420e8cc09f1712b47c4c83d0fa720c43e94f8787ca00f601e83fe9f0b1564351864109e53e0e423878c9f030e941e74f7f8ed209fa1fac3dd07e93df641987ae9ef706ac0e14f7981fa04240838e0e8c7b1a8c31e4f7787ba158421183f48c7b18f42794f758582158c01881c4864f0c9c3a488330f113dce21784f90891035e29083c10db1034e069800f01ad3bfe1dc8efe9ee30ed435086710de21b5a7b7c3890bb61ac2228c7fb0ffa1e82225c44b099e11427b6c4f70a593dae1da86d88d7b142c35e43db8d3e1aec35e863b0aea15621ecc3db06c20f62381c04707f51c0600587030e01105603784149ed321143fa441587ce168c20a4f67836a0c3410782049ecb158c0e14f6387761b52382c5830b651bfe3c4878b0dfe1c14413880f0cde14c42d846db8d421b6a7b0c80f1ebf206c3c54f5d87ca06cc0248020904b0b5c171837488bb15dc22e83f88e5720d4395481990662062384c70910493d6e2bf804907f93d663f987ac9eaf20d43a14f558b323d227a9c12906e9103e1f3840e9de3072401047cb9de21f2a7a8c6a1040e16842d286da9e9f06d41034f4d886a026a7a5c22905253d261f384149e8f0f9c2d384149e8b06d42d382069e870e441eb4f418de21ba4631472790521c9a3e2c39307ad1dee42387c48e231c443bd48539052214a79fc69f0d793cf641a87a89e77169c1024f398fea1f6e42387da8e1b1c343e5475590761d5279bc8390fed3cd63ed8847106d1f8e3fe87e28e171c2c3ef4f338a1a3b8e1c8818a8e8f1eb43f987469dc3143477047a78a7a3b8c3d34f2d8a1e3cb236ac6a10da9001600280010ac20fd4798c5b11e5f1ea441a880a9e5b0e7c0c54f2b8eea20c441e4f2984520a3a793c845106d3c961a383d09e4703a409380eb00413c86063818a9e3f06dc0dc83749e3b08a412d4f018d363c02781c3a31e051cce41d87329e373c2c1e74f19838e0e5412a4f1781d606623b9c83b0ee53c561f483eb09e53c4e25284b09e2312942624f0f85563c36114839506e93c2e41c879c9e130e5c783c14303113c1613d8357060d3c0e15483069e0314243574eff82b2065a77ec57b07fd3bee41987489df3214477bc3cf0f471c443d14ef584f61da6388876890031bfc400853c9de73bb43674ef1903a2132777c27b1ddb21343b2c81d0ec91d7e423875e9dd7049c0104839907620e2422c84710893ba604e825a9dcf0e5412b4ee58a7a2024771c83310013b860658edf8736062a387c70f0e71) (ReplayFast.packedGroup 6 0x80a100c1b5040110de1f4843683c306cc0f041df8366077a0edc1b303b507760d981dc83ff06d40ff43fb87ca0fea2e7c6a50b9d1aee34f86ba8d731a7c35c46b78d3e1ada15bc1b9056d129e1f584a683b306cc0ec46bf8d3e1afa416c38b1e010ff61f283fc87f30f941fc482180da208206bc6a101ad206e0388f448dff0f947ad43ff88ae0ff20a8c6ff02a1097e0a9802084b3037c01041eb8b1206b410381ea83cf09641b2825e82a305441ff81e700c6394c02d8f471cc905461ff81e700c63d1c0a841e79ca6079c72c472f89be0d7c41687ee83cf0ffc02c815103ce16246ea8e710602206c3978fe09c530f241948f610b6938162cf8f489bab0f9c7f54c1f876e3c3a39cc73906be20b63fe879490370ffc0f3855f0ac239bc7fb8e628ea31e643a84815877a06620a8c15102da0ffa3efc1ad0e0a09a47c8478b835a09a47c946ff82d20ffa0a8c3ff02e205422b2c55f0b55054672f8e3503ce39941ff81510832398c7fb8e6f058a079c72f8e650b0e0ffc0f38ff71cde157c72d83c71f7e16b2209c4df0fbe131203ec07d040f3e3c2d8415187fe05440b48e5282a3397c71a8e6507fe081c72c806302a2397c0f38e5b078e15942098e708acb161c17d84bf0dfe0ca2209ce5f1cb60f1c587867f07b1081e0f385652012104c738415187fe022471a8e5f03ce39942d48e5b04320f1c40a8151029638a407d9025141105461ff8089024a20b40a882891cda081c73882fb097e307a103c3c703ce1c14407881b0f160cac162841282a306d40f38587040e39c425f8150905b07bc7db48159c6a38140be810120391f4641d87d0902716247f3463d8c7a04b4279478989560fde1ee83f68e9306b40f5445f835a162441640f181e201da1ffc3ff1cb5104e33e8e6e87ff37540f38e6908be0f9c1ff86850d1e3cec7388e6f0b0a157c2d6880910661d2481884130b4e167c72c8e6d0e3706b47fd43ff9cbe117c6ea83ff1c6a397c40983e70f121c6a409c1e70b52168c2d3859f1ce23964028881510251c6e0138e5f07ce079c2d48e53009e1c6c2138e631dfa104c2d3859f1cb24024409ce6f0d0e18ca38dc3e703ce01e438e871b0f321fcc409874f0e0a40c4736859f08250ffe22f83e71cd237540b28e53009e041c7ce9027004600ac0358e63082614fc1ff4f9d87ce041c03a871b0fe61d3c81884130b02168c2d38e711f3a3962818c1e700e201ac72c90131c513bf60f380711dfa39648048e6e9e77014479d81b51cb1405e26f87df8fbe20c43f54f3b80a2013c72c8e53061a3cea809c589202139ce2b087af8b0616ba22fcdd51cca1ebc22f8e529cd703fc03b445f83ce375473284210b0e39a473981650e3a38d43cc8027020e204c7f889b92006156c2b081211cd6117c73147af80a6079c21083df0f5e3fcc738867d1cde157c7e5900f90221fcc38d90289f7b157c7e5471f890a023c3e3883b0e3d39ce0f38421205139a60f385a9069a0882415c71d1f7a16ba3d7c1e708421ebc41987132051079e0f386951cd1207e1f3878980de104a18ec59907ce0c720f3c1e71cd216641f3831d103e396472f81e71cd23754415806f1ca60bdc7398e7100a201f43a488330f120ca434890169ce71a0c734482b83ce3d54734481f9cd2079c2cc841187ce01c4208420587920ca20f3ce69201e08140f38dd500c639640308e5305ee39942c9804b1cd21a0c3458e711cde12fc31b866f1056206c3a6902283cf081400680191cca079c734841b2026398a40ac2c5205d1e3641a8814840b39a434a8e5f1cca39a4348868b0f1a375472d8e690d2239cc3418e71103e39642cd8204903f0f2402e82f900fa1d2441987890651081673486831ce21a2c7378637036a0844102816d05e238d4162881f104e398c690c5711f0d209e2b484ab0ca5207e734868b1cde079c3418e710c6e163c40f8833104e1014337478d9cde39cc72f81e71cd2014c20d8d211cc615c44178e35058a1e3472d502f85f20c9c03e478d87920cac3c5881b0e3201d407f878d1c0940b61218567088a177a396c72d05411dae0d6876a9f2f1d244198789203120be2b88f968f1b0f9402183fe8a63211c3c6835e83cf39a4298882f0d2a01bc03280711cb2375472f804b00d638a472982f71cb606b407b826700f63e640f3502b876a1bcc1eb482f9cd214c434a882ea02306b48085029820e01ea5fbc3bd032520be732882f00c22fdc729482f9cca3754814806d00ce39644178e28a053397c1ef804b1ca61a0c3458e711cde163c25f82fb1fe618dc3d3482f81ea20ba813ce5b023e0f1c4db90258766064a811c2f71ecd053e092814e8a6339a47aa8530a04306d479d45318a623754734869502d2394c7328bf79cbe1a0c345816d1ce239bc1768e35097e0b145fb501f87ca0ffa80ec9a51412401e1c881848ed707a4151872d8ed61d2229ac8330e5914c629a8530905b0bdc0f5445f87ca010c22f47a78f6620b4337407d835a01f2336c26915e5177e2e185de8b23170c3d3456587be0c047f98f67200e1eca22fc45f07f914d60838e5a8a6339a42c885350a5e1a0c73885311cb2403c02882f903d61d2441987131a4201da298c59b0a623d24732453180a6166c0da86831ce2159473585310a5e348434880771ce619b438e4fa78ce215622b2c5650d16)) (q (ReplayFast.packedGroup 6 0x412476582111bfe014c7aa8dbb00d2416482b84711da54166024871aa0af15c41ff8e251d3208446ff8e75005201dc38a8f5703ce08fc01681bf15b215ac1078edb1d5e0b047288535808e3fd21ffc04307fd053e76c90491d96162c1088dff00a63d5474c8db71b7200ac03b847708fa11c438a87130e323cf47ab8efb1efa14d47af858d081639f40a78e750ada00b482ac3f707ea13fc829c4a520331134410c7bf0fcd053e034859b042237fc0298dbb0e36083402287ad1ca20bc4410814f1cad20862cd8069041a1eb4178882120323aba824d0491ea9402673a871b841a40222c6c58d0e353d567aa8e30a0a308446ff80230052009c73a8e51209f084c2b9904d85ba077a7aac2111bfe3d54823c02b004e3af44178e5085870b0c823504b842201d46ff4f55842237fc74c80f7009a3b6423f8ecb1eaa01c403a8e7d0e26163477d8806a093166417750478ad60712822cedb0d1a3aba219c4330b9d410e1558318a03b08446ff901d0836010c75e5015842237fc2128ebd0086405281dc1e31d5e395c18d82f716053e667cc81e8a06711c476c47898f123b6a813c5a7040540761088dff083e106c80e4feb88ea3b4a7e5c47f1c613dd616d90268e9b10742d74211842205c475743259c6a3b2a18ecf3107e908461088e7d1eea3b5c192859306390c963a68324805b00b411f8f7a8e9b156c3a68e750ad615b47f5474d9eea3b5c74c82111cfa00ec10a816903be395c15c82f720661d343488fca864b3dd476b8e99042239f40b48e5705ee40cc3a5874d1eae3d7c81d8e75007608542b981df0d220ae41928edca0773dd476b90431d7a3fdc4178edb1ca20b1481d50439eea3b5c01a81c5058640f63458edaa07700c40e2503380b20bdc3a44f759eea3c847654feb9d7a3fdc76d4f759eea3af41088feb1cf93dd61088e7d00ba158420c81eb05ee05a472b4d218962203e3e987e8842308440b68e508423203c1058e7504223b5c2b180631eea3d5c4058d210b5a161c8094d218b0216b2407c2111dae203c0b68e5120662bdc690853f0b4e3e1c76584191d7940ce16282c11db639d401d90318afa077a690c0630f5a080c1db8e99101e0c840b4831906c60f1c1e88af48423018c74c8dbb042240cc2cd816d1a4239d434587ad1ca23af42b680351db60bc416381c50d221d147e5cedd1ebe0c961e48324901f40f4407868b1dad203e81e8ff71d7a0ae41908561206239d481d8ecb08323f2c4078f5f1d3241061e3832aa06315840319031207d40f6190903d02da0bb281fcf471d9540c601a84192062071281ecedb05720c8474c8dbb20663b5c2af903b1d96161c1e3832b1ebe203c2d884191d7a15fc7c3503b8416018c2d3902102d2080c15583b7063140e61508f959f2a14ba81bc53f1e9140d61ca8f1ca067085401d8063201140c67ab880b1f95409e12881d8a047115c769501d9da63af42b883fea0273d24765501182023a62804c59b0ae61eb410181df183e07727fdc57f03bd1b2e7d786ca9fe715fc0ee431d863a3b2a7f8c4731d953fae7fb816d02d2395c72890091db511ae0a183970a1a0622232c46509ca11aa7f3c2891fc716847a74259824e0962732c2891cc93f861dc83189eef202c79e84911eed3dce2b08f729fbf19542ac4fd186660f427e3c7590e453efe2d282029f3b08c42ac4f9387660f5a7c8c43d1eed3e3e1b2818a9ee73cc4737445f80b2117a7b7c80b0b553dae1e08f678a4206627b2c8110a5d39be0178e6e9ec315a41fb4f5b8cfe18d27a8c39103113d16158812e98d314340c345b5895631a22d9c33b063514be2da852f0b653cee40485aa9e4301942074f17892626f2787c52103353c0e77e85610066202c79e83f680ab01548094f018b1207a277ec5610b5d39c60c480d49cdf10fc7bb4e6d8abe16d2734c0ad004139962d082029cc715847e54e5f8aba16b231ecf150c79211e2c48fde907701447f1483588423fc23c5c5890f151f7e2c487de80fb162403e483380a240ba418c3891fa120a60da8f5087ff0f941ff481d809a404a403c051202120161ef8ff28ffb017481147fb83563d923f9c69b1edd1fc62478f728fdf143479046b38d361aca0e0c1ab038106fe0d581be838b06ac0e2418182ea06023f6c3231e0507b60d681ec88170f7c20541e9835a07a23d2c3bd1e2d1b2e34e86ca8da31a7436846cd8d3a1b32364c69d0d911abe34d86ae8d631a6c35846cf8d3a1b3a3c3c7a50f0d1cee3d2873a8f271ff43c9408f8ffa023a3ebc7fd0ff51f063fe87d68f331ff43e0471d8f321c72383c7f30e0d1ece3f987b28e831fcc3a046fd903a1bf23dfc81d0f7d1ede40e87b68eeb20c43ba479190761e42390c83b0e41194641d86508f7720ec3dd4795908e1e523bec8470ef91cfe414873e8e4b20d4392400b9066002a29ec8070a791fae402853c89bf1fc426f47e98fd6137a3f3c7ed09bd1e563f384de8f271fbc26f47918fd2137a1afc79506bd1e3e3c8835e8e471e4c1af47218f1e0d7a047c723011d1bf6390808e80171bf400547078e0e002a72dc59f0819396602e8f6685df0f9c17743eb83663f1a096c3eb02591af634f86bc8e070f943814e538d423daa71ac06f081d11761f2845c8c8b1a8c3224233836e08ca369c6a10da51b5e35086d68db31a8436c4203836a) (ReplayFast.packedGroup 6 0x37fc718804d008e3af4015878900ee3fb440880f101f23bf476b40f98d2a03e2078c0f901e239f42c486951dad03e67578271042237fc718804d008e3af4015878900ee1c4c77d80f11cfa03e472b87fd1f363b2c2c0840c81f3059407c463f87220f42138c14f042237fc0238ebd084e3b5c2ca841b081a3b2a023c0f901e239f41088dff1c6201346db8db90e9638944178ed7008e39d401482710c7e01dc21490230e0509c62b180290b12013438a87131eae3bec3fd81c5103a3c043a482a9070209b4138830b8a621d4c125404781f2011c185474b91763b5c07c80471fea3b6c0788e7d0b1208446ff8e31203e15fc73a8e290e96201a714c2111bfe00947ab82c302de3aba403c8071d3122ee41780f88edf01040ee40f981f23b4c728814f0c421dba07cce51042237fc45d8eaf004e38c402680f900ea1c4c38b8efb0eda3a640788e7d1c62053c02a82671dae0a8c30f83c91db922ee72886950edf3b5c3b78e988f1318fc718476f81e239f41088dff004e38c402680f700aa1d3c7f680748e4b1884769463f842203d46ff453b9fda01da192c045209d076e31f82b681533cf41088dff004a0c3439281db03be08d402480a91d7a0f742b083f7026e04cc45d8700861b156c2bf857d0f123af216dc0450afa0b940ef42878fba1302092c04307f503c61088dff1c623a6407b804d01e2049416d82871d9608446ff804d10563fac73a430b8afe407a184c56300590b6e1088dff1d7a109c0158f64850f01c40a782838b423d22092c5bf1dad03c61088dff1c623a6407b814f0b4203c476b86210c3e3b4c76e81251d5e0c2c1018613050639d41438e2503ce046c11f89b2850f053c0928eaf0b420c2c101826120a208446ff80f7009a405403b87170eda0f3415142839b76053c2d087ad0612080c143828306ea3b4c1088dff1c623a6407b85730e36416416d80411d7a11940ed8e2502360e3c1ce843f144a288c3708a0a824b08446ff80f7009a0f24092830b80e23fc2092c2111bfe053c2d08dbb04060984151876f1fda412c0118029201103c61088dff01ee053c2d0804d01e20c2c0928fef1ce904960a785a10f5a0bc41088dff024a01040248e251d7a109c2b0807b1c521c5476e8f3d0c4639bc7694125829e16841018261042237fc0929012861708446ff80711d961084169c32500f50496210858700f61c5c7f6876d10220a842d782350ab60772078c2111bfe03dc0a785a1009a36ec7578125040240843d6828705063b2c00b800d105639d4078837505a60adc2a181de824b3abc1088dff01ee053c2d0804d1b760c3418583091cae3d1c14181f906ea3dd401190111cea010402480451c4a3af4728808d07ba109c2b0812500ee1c547f68701102214ec2d75011842237fc7f7c82b20253dd675782111bfe03dc07890129ecb0c9403b40f1842237fc026882b1cea3dd416d8e2503b208d4078482b8b0e10844154f4786120c2c0a785a1042237fc0268203002a00340388ecb0842161c7a38e75105700a42b1882a9e8f36ec7a3823501e238947ba903281e3161c1088dff0842009404680f10e2a3fb4392881101563bf42d784391d7a156c1fe4f4783b2077416d8541046708cc1ba4ed98b9a08ca23ec02b00f10c967f68f6481e3009402680f0829f053c1088dff064a012c0288053207e39f2192c325042237fc23e8e25004a03f403b414f864a3b640a790491dad20ae4158076864b0c947a38e569fd715fc7e5c049203d0c960a78ed7042237fc21083249e8f11f471282111bfe4044012804f00ea08446ff814f1dae108476587131df63f2c0a78ed71db201c40358f469f9708446ff814f1dae10842078eca9e8f39f47f78e3088fb053c76b82111bfe11f421484271da63af42c5c04308ae0fea23ecfcb042237fc23e8e31009a162c07a80768b1711f47188ed9029e3b5c2c18fed10223bf42d78ebd0ab60ffc7f5447d9f9611f4765814f1dae08446ff809100d641547a380790e263bec2c54f47842237fc0288f46a0ab3b640a78ed7042237fc077807b20933fb440887048b1701ac0768f4904c2169c2c55045820e3a627f7c2731e013f2e7e5847d1d9608446ff802b1d7a00a473a857f07fe3b4c76c84751c62024403580ed04c23fbc76c814f0e0a3b5a819c24f06e93fbe000814f1dae202477d8f011e8f3d1c73e4fcb9db2053c76b82111bfe00ac75e80291cea009c72880230b0603bc7e58edb0abe16bc4088fed00f53f2e2bf82e507fa030c0f0447d9db211f423f84711c62044c769447d842237fc0298ed9029e3b5c2c1847d0046010c75e8f558ac23fbc2d7458b9e0239f223eced91f9608446ff90331da6162c76c82111bfe014c0a78ed70b063d5423e8477081640cc769809d1b6e36e403c87151e7a3d5c8228ebd08ae3ed411a87fb1cea15fc1fe50458ac241527aad0331da608446ff80530f6a1c7403c82111bfe162e014802b1cea3af40dfc57f07fd053e1088dff1d32041c7aa8e991db208446ff8dbb20923b2c029814f203a106c7128ebd004a20bc72885710e2a1c4c7ab8efb0b1a39f403490591cea08fc01681bf0ad60b048224571842237fc712802500e9053e76c90491d96162c1088dff00a63a640a78ebd0ae2415c73e826908e207a4769874f1fda0ffc03b80251c49415e0a78ebd1db2))) (q (q (ReplayFast.packedGroup 6 0xbfe3c9884e85c71f4c256420f814e083a161cfaf0da10a2e1d883d68507147c202866b094a1302138c66b0d9909961548530841f0fbc131820f0895098e1c084ff014e08f609b81808427039c14942118ed21f32107c7bf0e6d06ae3f1884e83531e644204183907e1efc226417f817e062a0a7c04503b105363308318827307bc1464109875e02a619983d4811f15cc023c03b03b900b601f8149030613ca003c14f008e001c04780f91d9600b42c98e7d041e06a2016c213015204e4138814f008e03e47658109011e001c06c82111bfe36dc6dc817f1cae3a6401681a9041e39f403c81ab07be1c543898f571df63df47bd8e59081608f411b82ff05fa0534391870108621bf20d4c047042237fc08480a904e2084c09c8e99005a389404881bb011e001c0a78eaf042e01a4144807901da1c5c07781130e7e3b4c1e381a90c3e14ac76e417f829e011c0bf8e51027206ec003821102c605640c88216842705fc72881390ada15ac75e85351db505fe09c8271011e1a4434a868b1dba3abc76d82c105861d147af83cb065504e60a7804701f23b2c084808f000e08446ff8e7504263abc74c82831ca204e480e8e2501fe15c438c86910d163d7c76e8edb07920b141954139811e001c73a82131d5e08446ff82831ca2053c02380f91d96083473e85931d3209c40848db71b7204e441d87130e2e098c1328efb0e7e1db472c82f3020e0f1c0d2817d02fe1c8c3ac824d05490a0e0a7804701f23b2c0478007041a39f41098eaf04e204241088dff05063af420d81390e263bec3fe81651cad0a0e417808e84e3023c10890471bfd09460338eea849f164c0f442278f9e12d20e1c4a50e5d00b601680ff0e8504260a7808f0b2a08446ff804b00a6404a047c14f042237fc047804b00a2014c73e82831d95023e084808f1d95063e09482b6821308446ff818f004600ac01380251d7a3944712816f021239d40038047029e08446dd821f00d202442bf83e503660084094813f03c21bfc128824f01860dd414580ec832301a47f3418f9dae08446ff842102723fb440882111bfe10842974139842237fc82280768213001c023821103760424034821a82133b5c0478ecb021238941088dff00a6108474c802901fe1d0c1844109842237fc0478ecb00a606ec76b8007008e053c048821b051203b4077882a811f011c0358e05029d01ee07e807a801709ec3b28722800f053c02380f91d9602a40038e75029e042476b861f1d323b74005856b1db61a3475783c907b22c3a005c14f02123b5c74c804701e239f42c982111bfe014405480071cea00a409c8ed3021601dc3898efb03d2098c1328f7d0816396438a8f5708da187c1ef81ad01b236dc6dc81c3038a00b411e829705521e3c1af8b0f0f02023c1ec800b0642053418341398c42053a084c14f008e03c473e8593000e39d42b181091da604e40038e750ac602a41088dff0052053c02380f11cfa01442d78e99101620247ab8efb1ef60a647804109808e001c73a814f01e239f41088dff00a204244154139815208446ff80071cea00a40a7804701e239f402889b900ee044c38a8e991c4a3d5c01640a9808e053c1088dff01f23b2c21080a91dad03e60358e048153053c1088dff083e1c92003c14f042237fc07c80071c0a3b2c210841f0e4a3b5a003c0f9029e001c7028eca800f053c02380f11cfa08446ff80510152394401380790e2a3cf40038ed702723af4093903c827315cc7e5412789563d82054c0071dae15cc0a7859501f208446ff804701e239f40288045209e077c13882d505c2049c0548713044e01e2054c14f008e03c473e8593042237fc0288dbb1df607a4130818f03220dd42e68fe4800f08446ff8139000e394402282db05ba3b6c0ef855f0e95001e09c814f008e03c473e859307be08446ff8051004e01e438a87131df63df40f4840b04c2001c16f8edb0abe20d2003c51b042237fc0138f3d061a03e40a7804701e239f402880d90bfe36dc6dc81df001e012402080ed1d7a3894077856107ee39bc05484a5000e0c9a09cc14f008e03c473e859301f208446ff80511b7609c425e8e51004e01e438a8fed1e7a1cac408830d0aca3b6c3a785611d7a01240ef81dd05720b5c1718139031e1d3209cc2111bfe009c0238dbb1eba063c09183750272093c0be8e248e9f08446ff8271097a394401388348e9b003c04b882503bd12f607c8047042237fc16d81271db6157c41a82278056009475e8e2501223d7207cc04700ce01ac76582111bfe03e476b842104e2053c0788e7d044e3b4c25e82111bfe011c0358ecb01f23b5c00681df0ab61d2e2bf8ebd0e3f00ac41a44bd842237fc210859300a20b7416f8e511db6009c2af80791fda20443a64227842237fc023806b1d9603e476b8421044e038c4dc43279e7a01440d6802b0ac21c041fb83f5086213fc242870d0fcd089e0a7804701e239f40358ecb0b2608446ff805100ce395c07c8ed708421d2c3a781e91cb2122c1ef81ad01b217fc6db832700f21c543898f7d081612f40a687010862089c07e871e864f08441938dfe8e9708446ff8fed00f20c9e01580251d7a06fc7124271829e011c078903b1cf903e60a7804701e239f40358ecb00ce395c006857303be0ae434a8eaf0ffa0bdc19340f180d23992023c2710422) (ReplayFast.packedGroup 6 0x3ac87b510b9e8e44260d490d2a20f03647875105a026440e0cc80911ead09761ca85ef03a60972880c51109e543fe04b8f56a1fb1bbc87dc677214d434e28285db21a510d621a8f56905320a40348f669f3b0dbc1b28f9ca1f30dbc1b282e8a1ef03a401050f5827e0082879c2af0c891c263848126a1e30ba4175804503b923ce47988f70ab143be2828509157143b61568020a1d7197434b4faf9f5e1cc2874c299044a0e2428285db0146430c3ad87991da5439e14e8ae0a1c70a3c8718292a1c30624870818a9f3b3c7c7ce8374a1cb0a6c14e8b46a1bb0e9486e50e380d21eb2870c03f01a1437e0c58189007e3ed286ec3a3175d436e1578374a1b301b441450d79eae025c048825a9eaf065c0cc806701d907064058f570381435614d8aee8db714841e086daa1a7028c769c4911da5430e2ed90c2a1a308b421950cf8bfe035a866c6130c59432e1dc8374a1931d6482d50c78bfe09da862c6730cf21562861c0a3049543063cc875a9fc30aac7f050bf8c1a18b285ec397031142ee1ca81d3217308a412b460d8c1a18442ac48478b12400a11bc381046d016602c8846a0f31454788506d8b06400a7acc55f1eb10a560408294a0cf123c83c4eb78a3e41b2417c50b1d6d19461cb882e82f305e43284271875609c2811c399204540560329094849f01741274e578a02395a7b0c3932029049e0198126900b0e247b0417f873605fa3a3c05b1009094e2bc825285b30b643a34ff380923fca10ac50f20cd023e10a808e87d701241f550b7877e18540f98f28a16b062c84080d0a16707bc7e142718a3a09c2858c6730cf2178a857c0bf202542b60f986111e5142ae30990a98dde035a3e2c6f90f8904e61db8138a14f14841e086d689bf10bc27f84dea14b05641dc8314a047196c35c482b87260ecc8114571872a0d0c0e385711055428e286818a8bf717ec35e50a1877e184c36a509f89721e427d3c6751f4d42761e0852101ae1b5c3078fa6a0e3071c1104f0f87823c3a129c04104a607827bdc575211518262e186089e03146c252907109851d1e09481da840f014478041e9840e07a20f5c2f703d515b62b6803507ea1d1c7bd40f781ee01da84dc0510f15426621c90978ac20fd222ac4550dfd209e02090968e131c2441350978af2094c0ee5095822e00dc04550278a120e2c358472d80e2409a2c6c2690e5a1632849c5310fe9398e20c8e62a1231ba435d4f738b0e10747b9508f8caa191238ac71500e9423602e878a8817014c205508b8b8e3e7a844c11910b13d662c285b098e315dc22a83fc8a8f108c7b940f38d8631c2055c5470bf9023604680f30155205e40b8f5907e9421e3b683c7054909ae13580f3054142162cd82028bc7178c2f68558a1071bd41cf850f20ce3cfc32a9076a1033cb401f9046a0ff146434e817509fa1e4283ec22f052541ee1f283e908c141e627c8ed2a0ef17ac2f08558a0db089406d906ca0eb145428c8c6088033cb4287839f031200fc1fe84010bd61afa839c3b902b2064a838c48320df1c343f0506d853241ae1d686071de524e61cf81891e5a00fc09e8939127a312c05a8020a0d30ee40af81929d6f17c42344df99d6e37e420d8ec4a0cf0e7c35d50658a0a060c7b04f5d8a1e3d72823c50f208d416e1bd829720b5418e287839f0dea1aea830c0890241153e2a7865ea0bf143c1cf86f51e7d41762be81e0a097143c8254295866e07d410b4291852a0dac1485013872e404a3f9c4f90e961fca82dc225049541662f88460a0af12943ca505583de0c6a828c613077e1b62827c84b0d99412e0a19046a09303047965047873e0622822c60704f540fe06081869b731b846dc503d8c0e3bbc368503b813a0612418c225053220c2819c64f0599408e1a586f707a9407e1d88f249fcf0e347f341ff80d207fa80ec0a704953af675e883ca02b0ed437683d4a027050c0c250118af20772804c27b04221212421c38704c6193c39d88431ec13fc6112830a9fdf19042534fe7867e0f527f2c6770dad3f4615f81809e573cac1654fcb872204c40c24faf8ebe09ea7cdc57d0af21afa7bac5f10d793d9616687710ef214c43e084db09613d862ed85050d653d761cf8f3e9e8f14143f94ecb86f63b2c3ce83cf06a60d4412582cd0eea1d5a765c7550ee63b2a11bc357046e0b2a775c64f0d193b7637786131ec53b6e044834d0b7e088276bc131095d3b4e217844c9d97092c1ab82cc9d7b1f4c25841f983f23f0a2f2c5ef0bca1562757c3a70d993a6637d835e9cfb213c73ac7d71ccb123c2964e57870a193c3574e51838e0ab41734e318dee0f6205dc0bb015e0082714c2ab05d5389627584669bff1e4c4204dbb83ea0c526dcc3cf1e161ac26dbc42f0d6222ee0d48446907710bc223468d870a1a3435742018b42080241ac77b090920be0a182ea9057071c1744825817e3cb240ec0bf0309201e37d87888ffb10bc24247fb810208823c4c34b07b11da63b287828e9f17cc79f474d8df60f5a3a5c8410fae14b23a2c5f50186096a3a1c3af1fa11cbe3b2827685871a7433582a905851c962d1840c8e47147c21785cc8dfb181c367468d9e560b322e6c6cf0f9612122b8c36f04ad12f630382830cd606ac368435f867e0f62195c7db0f710c9e217851f094a405c141430d8f32213a184c65b0d75)) (q (ReplayFast.packedGroup 6 0x26d2569c29d05362b4a90cc37b06fe274a90bc515098141962ed838920c926ce14b89b2a42b022408f52138f020c12908cf270d61483e15491f09fa73f4c0a78184a41b15e40f0412b82560dd2905cb0915f60c8c58b5135868644d2904c3c10d420e7c78f83da9bbb0314188c141030904ae188812a9b9f3de46e781011bb9462e454819d128d003e007918aa40f0adc1ba45f98bf2196435c5205951206745f8412b8256190a901cacd033a318a3b1c341039a021c10b46438c860ada268c2a9070605d411283a904f6002c3b0876309a21ccc3aa87810302091c1608306a4031d5412351d18a3e036c8e842bb9d960aec185423d870608f28fbd047027a47dc839423d8a0608f28fcc0d920e506e683981b923d144860e391209df314340a091f88fdf3be413841b983721fba785c37f0646395c776cf0b1f011fbe1b182b10fde43da13cceed04f147fe0a48172a36b00dc0b942bd82ea46d415e8180a3fb3b845ff4fc387563f0a1d7c09d1e5902a61c983af015147ee1bc82cc847708ec16451f9818e061a8f6c2b123d947de84090f6a3eb0dfc3584f859e5a420485a8fb520f938c62d18f84886b13ac21a4347868e38c28f9c225053246128f8c22507021c827c9c3911f25474630391d08d670e1435951ef8a7e15e48c04fff8a923ffa8f6c339216517ee1ce85faa3d70e741ba51e983de0cdc85251e78396079a8f2c169032d478e0e58218a3c30d348efc5bf043d3f961ab82a71fca09d200bc01b002e03b226ac27b20121d8426a872084cb0ea413251dd8be646ac35c51db85520b2a8ecc67f0d0e19128ebc6a3056a0dd28eac01b0022033a7e1c51d1f8507260e491d3810e088237bc1b3036a0862054c6f701511d361d9874ca3a310bc24884849e4b0ecc79251cf85620c628e6c3b3071e0f5a8e5c5f10d6d47260a586610fd9471e1d183a7187547161f283e9234620ba2fbc50b0bed46de10c91b7043d17de2fb91c38cb21ada7efc50b0d7a1aec2f385f71fbd47062cc8558a37f19847e3c36306310af616082bd1f8e091a8dac38123690afe15f8246a37b1b747d851b9a37204e28ddc6f10dad46e61b790b29db30c8c61d4285850a3b628dac7310e6e14c43ac91b4a36f00ec82e51b586ae0aec1234fad875619ac7d68270a29b1bcc7834353a0e605648a690a484fb15cc0ef427984fa0d4c13c51b3826e40ca775c509026e3baa8d8c5310446096a8d7c153056d3fee0248ffaa35b017c07651ab84b6095c8d4c04120610c261cc830885cf010401f82e6a34f1bac78343b187621f12896c34122594696175804505d1468e00e80130199465e8cb803b05cd06a622581a91e8d468666686a9198d3d3611780b51e99467e7f98464a33b1b845c85109a21220122e6c5b70b99466e4a386e1132546660db81b5051d465e173918703b93f367e6824c9f8719ac368428185023f0a8cac48b0c5d057e0af815d0041464e8c7806d051944b6155912ca1b71a8c86d5191807e0104176518f85260a342d087aca1230e6432d9090a31b0f04881518b801a03b276cc0971db10f6e2878f5d07b6171c06b5189835613027f2c1e3062925964b2896900411dbe8c3876f05cd0eee1dd8fe4a30f0b9c2be82eaa30b0eb406d86070a3e12442179008a2f70e241258fcd0d6536ee1dc8dbaa1970aac86550e5a1ca45ec5de50f185d215e4878503d8a3e40f28c1c65106d23f9a8c0c2190442018c7a7517f844a45a28bec24b06161d6c26e8799089945e62859178a2f70a6c14c8b6ea2f317c435f5131828a44c28bbc225048d45d62cd8f4ea2e7146c3bd87db22e3121426b84c4a2df0ed43798fe6a2db08941d680db208945ae1d98198a2d30e244028fcd2185459e2df8634a29b453418c51658c1e1b528b1c5f30d7d45863e884b08b9b169434b41f98a3e17320adc15b03f10b5e1b782d704ad0f6e34f90a701ae14842ce83daa1ab435458b515f87660f52181c77d0605457627580b30135456e0a181729be710646f9515985560c528abc19700ce06628aac395028e03140c25153906e45464228270a29f3edc0c9426d85e609b28a6c5a500d2080a8a5c4a709e50b5616a83748d971df4398426d87520be413686ca90470eb4303851f10463bb43684fe380c63f8a6ddc15f1b753c361de8f0ca17717bc85d51498ebe1df413b86c30609208e30388229e77199433488011e75208e06d827c8ca7208c32948298a420f044144f058a42035c8538197033217fc330814b01b23c128a3c37f0d5d45161cc865b204617ac87851438732450637a8f74a27f0df41bd8a62a27b0da4881513b8b3a19ea89bc6f5226d44e62e8824aa26f17cc81151358cba073c17651338bea079a84ec0d70c1642721edcf1507b544c60e682eca25f17dc35f512d83de4292895c5ff0cc21b6a37ec51f0df944161e08521220944a60b58196a24f195c3285125885e101478051238b7e18b2876c1b921d93ca611483bf0c26428487185a51e513c1e30980d68f4b0e541de90131e0e02cc06284e109ce1e9488680209c4b1384712512186d20b9a88fc5f51f554476352822d06e9446e1ca81d30cba0ba212fc15704bd44660dd864705d9445e02f808a9f5f08947d74f67878203647b351158cba0bb2889c6ef1ec5444624a84050905443e2df81c7043144361568f0ca1ef) (ReplayFast.packedGroup 6 0xf9c74741bf804a477c9398ff9198100960df91df041a49cc0128cc50b0e3fac65f85611ffa477c104836706da0f440d986a30d4a081493991df041200941068cc5037e3fac1728cb30626333c3018559197632f41e389328c0732fc73188090ac2161c65d8cbd07be0d9c1b686a103e607dc2d08cc907a20f1c1948713129a30745e086670c062002389c66b0c0e2e92194cc610c0e2eea172c205037e477c93980251976082465e86a50d460d9c1b686a103661d1c66785a50cfe19ec2ac83d319a207bc1e4929112a2240c3038cc8840b477c1069273004a33147f58cbf037e161c35186a10a7e15e42be8ccd19ee202c1028cb30e8e333c33f867b03de4a4431642059e7a049c0b28cb0837f477c1069273004a331420c80279fd632fa012c40323be08349398025004e01e67f59262804f00948ef820d004e1a9435183e50afe3e7c6d58d430412358423890291b361c646388f5f05724102013d1df041a009410480531aea00ac01387130e323df47af8d431ac21a8c35080791a261d1c6d785a50cfe36c4936820480f3350c6b0836706da1a841e883c706520c4c9358dae804f477c1068d43020e01d2012c4210a5e477c01386a50d4615fc1f28f9f0842014c4088fed00f2352423880251a8101e6210900e804f49fc0df8d7d0842161c02992950f6a1ecc38e881100f201ec801802719ba35dc67e82e504a54a560df8d7d0842014c94a8d0f0a5e20447f68079004e059467e43138d461a842d283130cf54a563a38fbd8cfa35fa0dfc4210b0e06fc69e900f0ac906fe2108053037e3ef2949c4270d1e34c43428d331eb2202c79e812702de33ea948c6a50d42185a947c06b081d4a3620c812698e30fac024c04906e60d9c63852678d4a1a8493341bf90223fb423e4025804a06fc07e8cda804b01dc01281bf19b54a2e08582d2a5131a941b9836d0d42167c07c828d0c2d31c60df8c7104b54a1e72d8daaa3bf0d348ef5265846a49942bf80511a86167c6d5928719c60ffc6cd810b0b194a1e932859f1b5608d40288d4301fe16328e0c6a50d460f9c8e052858d4a13c427684e71afe35bc1f38e30a3bf49cc8ef5283888a0fd2940c00d081d11566948d2508aa34b268cc05100f911f6213847c83d701441f386a50d461a840d992650ab2156c94092830cf607ac68c52838d461a8494152818d461a8494092838cf636ba940c6a30d42109c33d8d7ea4ff158438f527d9b02106c668527b999e364c20d8d7e9f2f32d4693841b1a49117e6878d251ab234f422f82f71f2d108e93d841d084635ba93dcd85083235c293cc4ed06da49da93acd431a560dcc1b6828f1b5609a493a5277822a066293acd431ac20d9c1b683d1078e2e92939c16924e313b41b68196a4df168c33d526d85e219ea935cc490cd6310a934cd2900ba3612933c59f0c2d499635286a303660f942bf85589cdb098430b470587ce1a9435181b31cda15642c0859f1dfa1c146bc508d9b6639cc6bb4e6d8af215f467b85891cda34c267bd0030aca36d223fc5870b12349a02ac05519e633c48468cf680ab3bec02a8d2f08fe349a931cd891aea106c66252618ac2157c6be51bb80ba07a28d4c6e31d5d07a62c481e89e470ef40cb8f2303310ed61da91ba85bf0b7c8d44f558056161c7aa525f80a201da816d01709913e8e2c98fa2902f11140178817205949761e08196a4b73c9c7574f378a1214b479b882ca4b30ef42908f6b032e054c87b52578be21bac35b525589fa13dc4d4439387261be47ba525386460f3a91dc3bf0da916662cc840c9d7b1bd42fd45e78dea1ada219c5e708653a2672b864f1d793a1e744842708423a1a1edc39f07b5460e19e9182a21f0d0c887515f86fa48ea2fcc39d0bf144c61a09130a1df0e448af493989f643ba37ec3ad0df90b0e287893884b30eac161406780ce0962928c3ab17492ece1d383a507462eca91dc3872475476600a800d01a93a3e2d385589bd3379c20c8de89d133a2420d8e8e9bbf3a7c20d8ea49bb70abc8ec4dd99bbe376420c8ddaa49f0a645b9524d85360a745a4524b86d20d8417452498036004406846bf8a1e1afa923d1911f5548ee1c58b70893f127c24c923aa48b13e427b8c4aa48715e42fe52419fd6119291fd1911f693efe7df8a590536294a7dfc29d053229b20ffc1ff1f7e410a91ec4f909ee287291dc9a70342282a91cc6ff07f21c0c2bd82eca46f143c7968091216948d60cf89fa9ef309c460a4dcf93aa27a414b8a149b9713f427c84f715690b5e1ca82d692bf13e427b895e828f0e5c0a380430309040e6e78f79020604346e552338a161182918c50d08c10b9e17380d4a2f7176c112917a817b02f401040478af2011a055c53f015548be27d84fd09f22aea916c4fb09f2288a4d2c9a51412067c54e49a5834606844d24999933226dc0cf8a429333068c0d08998a45713ec27e84f7158543d601f90f48aef15dc1fc5229807243d2913c37d06f60dfc532522580ca00ec04551178076445a911c9fb033e2a32156c2ad027e04ba910c49d153d487e033806922b148764ef8297139523e61bd837f11f12b4e14c8bba936726cc5694c8189f613e46284ad395ca320456b49b395a626ca851c0c12145486e41c8f4699730e8c1824cb7997232dc2984c81853226da4dac4fb09f213dc64049b39366)))) (q (q (q (ReplayFast.packedGroup 6 0x20244088f3d1efa3fb402d8ca91afa102c8f28ccc8817161c015901b009e102c1fa84a50a3610bc27f841280b7015c0138025036615f402d8d7f049f3bec35286a30d42231c59385590b4a16746928d790c0e093a02dc4ed06da19f402d91e5199d07b62c381ec882f015c34784170d0a371220bc68f00ae038401386851b5e35fc2c392610b56202c79e928d02de341a177cb25163e193c57b405780ae05ac93841ed804e16aa0cdcf31024d03de20b8b1a80af038402b8d431ac2009c012836706da03dc3118db107a60c4a07bc05701c200940138dab01ee0bbc36286dd194e122c34c869f164a2c8c27d852d0fea2c8436284b9022f11dc3ca40f79a8635841b3836d0d4236c41e9819a80af07b42c780271dfa20244088f7d1fda1d1c02b8d0d02d232f402dc05308f9015e01380250d422c9c013858f1dfa20247be87470ac2016c93988111fda015c36180f70e3e334207bc58f004e3bf44088fed10123df43a3856100b6015c36286c324e6122c1ef862924fe009c77e880b0ac2009434c869f0d42328466381170d0e333202bc561083e015c3118d1702d21c7c6644057804e00946e18d1f1a6a05a40788d5519a233e402b802b01ed107e013802506ce0db434f86dd164a1b841ea8b0e882f2c5c36f8b1883db009c012836706da35640f68d8107a634f4189c3c9161d0bbe3508b2683db03846ba8ca30b1e122c1ef8027004a1a6434f86a10dba18a43118d771af21574801880b10123df43a38d0f02d232fc20584bb022e1a1c6be41178b8618dc40181af0362237446888d70d8e045a02dc05d00f9015e029805b00ae32bc0b48cee83b3011482641178d561ab4849852c81c300942b980270d4a1a8c0d98061918e0382024c37306ce045a013c06103da1bfc177804903b216dc01341d983b2107c20d8d7083b3330c20b8cbe804f01840f686ff05de009c02480250ae61a4493e86950d1606cc35186a50ab21a0c93d836706da1a7c310862707a6076465d8cbd23420f244a542ef80c207b437f8027009215cc341927b0d4a1a8c34f86a1036633046b784251b0a18843488d8d1b321b0c177859b0ab21a2c31389971b221aa46c542ef80c207b437f802700920094341927b198235bc2128d850c4236343488d990d863e5c6c6837306da1a84147866d1a7d07b67f5804900c2009c1b3836d00f21a0c93d862103da33046c68d3f020e0bbc34883d685df1a8417786911b310bbe36183cd094228520f6c07909420184024802700f21a4493e836d06ce0f5c01286210d0649ec27381ed1dc23c247e941ed89da0db4350912903b2332465d8cbd0d860f246328a15033e2aa20ecc6a1083635e469e8d5903371b0c1e48b1a80f3009427884e708c6209c23040498092018401380788093009c0308f8d0336108420c8cbf0092330a0cdc02700c23e346608d85084e01246b74117822e096a070c5b70ab1012601280491fe50186070806100be0db4276819a81c300ec013802501c215140ef808b07ca49e41b3837108460bbc3458d891aea105c6cd40e1804a0d9c1b880e108aa3fea070c0250076022c0f6801b06ce0dc40d9816d02e2038405d876f03b10386012803b004e13c41b9808b03da0c4c0b8816d02d2108c07786a50d460d9c1b683710366026c07083d1060207fc8ac9197230e08d42ac842908be105c6938d5b1a7e344417b83c71601117e1b3836d07a2139c0c48cdd1a4a34f467e8d591a1e05f41e382f7151910a66cd8d411a5249a42ca858d1b3d0c4e84a8115013507b601d837109de06cc0f68020860300941b9836703b2077c2bc825a83db05a40b6812e804f07b4180802708520c4c0b481711ff2117a189c301004e0094912837306ce0c4a22acff705dd10a6012922505a60dcc1b38d7506273fcc3a286fe860307b416983011aea0b4c0d9857f040a34ac01292651fe50c060f6842906263fac18044038f6238d468b430186020c7e7fc8d248603162402885ad10123bec3a482f11c6a06fc68783011afd0c4e0f683e70806009435284f106ce13b41b684e706e206cc2ad855d040a38c422a8feb24c24a143478687062e35646c083d31a7a0be41e48b00804f009c0f6c20d084e06cc0f682051e4232d435186a507ce15642cf84ed09ce13c47188ccf004a0db41b88e3519660c7c1808cc9196a0dcc1b6828f062632ea177c16d02e20baa0f6c20d084e012e2be85790a7e15841ee836d06e20bbc81b804b00de01c40328cb3196a331c6668caf0b124a2466485c304e607b46678685062a06fa0f6c1ad0c6e0c0429e875103d90836169820d198a019481b82d3041a33141f386a509e21a8c276836d09ce0dc40d982051c6215646d7859f02d205c468983191ac20bec93a460386e613c41b884ef022a045c04d8021245205a409742d3836615cc8e0420d804a0dcc1b6820d0d0a36bc71a8d1305a640846958301251236ac6a1828f062709a457142d38d0a0db41b88ff9063d083671a8d6106da0dc46898ff91a560c5417b81bf1b5e4a0434f8025161620cc15c8b072062193c6d641bf8d461a849374025a3be3fe40df802523be08349398cc11b12109c7f58d6e837f00948ef820d037e0c4c6c4860305a51c4e843880c8c070c4c0128d3f020e06fa027c04f08f90c4e7fc91de85cb3cbc093420980563e42102c6a50d46) (ReplayFast.packedGroup 6 0x38c46a7862900e23552003c8091df60f9c35284f109da139c0d980071b6615e41028e311a5e100c6e0400787ce009c01286a509e21a8c27684e70d3e06cc00385a31c6217942be81d30815001e406876d10123bec11a802506e60db434f86a11ff20a3c03e8d33000e09a43148af315e20a7c3708dc880fb00941b9836706da0a3c03e862904b634b480a8269040e331a03ec027004a1a840028d3500e31b0c59340038066009c01283730d460db40d98d8507ce04140018d9d0af217941028d410b3e34a41478d9f000b09a457340038066361416985d10c5e04140198d850b3e0b4c6cd8003029e08d401380250a5e20246a080050b1234a439680f104c233d407d9038800b03dc6ae8d9b1b4635c42b083dd0d3e369431b8071204234a40d6807d05f2200400285d3161501c61b6837108220c5a001c0331b0a0b4c6cd814f1b46041411a8d71194a009c0128699033634a4810807105e20c3c6d280031c0a367a001c5850c6e15841ee85c320da3f5440588090d8e1b143c68f3d100617042ef85dd035e000c0d8866f0876110c35681c307ed066e0198d8505a6366c0a78da3020a08d46b8856107ba009c0d6858903b207540cd824f1b3e170c836880b0f1a200c2ee86370d5206fa127c3e709da06cc791926683370b4c6cd85890ac2009c0cd8d0283b30b4c6cd8589035a15841ee83e7004e009435284f10d4613b427381b31c6207642ac8da51a06167c31b81270b22367a0a7c0331b0a0f9c01380250d4a13c427684e7036615f41028e310d1e3694694836d06e2357418b82f9160504166b880331b0a0b4c6cd856100f2009c01281b3029e33841218d9d082e3cf440581051b4615f410288471a5104166b88561088a0f74082869f1659090e352869f248506fe6d286811b4d053e0198d8505a6366c012804103ba15f46d188271b3a35c42b083dd00f2009c34f8b25020b1aa46d381050cfe3692082cf590c6e1614404810515b622d42e98800820b17542ed88c9100103de1b3869f0d4206fc33f8109062501862b081270e123cf429b8f6e80af00ec27381111e123eaa019c05700f2009c01286a50d4200cc6b8806119fa0b6c0708d750b0e498407b8cdd104e35dc2d7880d0eda34f4086810503b20b7429f814f046a0a8413084710c2e35e2082cd3d06ce0db434f841f1ab103de0198d3d013a0384012803300c233f416d804500ae35c4013810506020b7407b8235048640446bb40f79ab235f46ba85870e261592030c057006635c403c8027004a1a941b384e70d3e06cc098824f1aee209c2bc85fd19ba063411a8d3d00c235d407b81050d3e186c6c082e5054a05f452742e58d4205f452842a58dc23e54152424f80ae00cc03c8027004a1a94351869f0d4206cc2e880e11aea161c2ae85af1012231c5928b1d0bb62b6431782ef049e3e7c6bf82e51a490bbe01380250d3e15f40e982ef1af90b967be8efb07be06b472c8fa30cce19ac4008b390ba62cba07bc4711af100ce02b8079004e0094172832500660b9402b8027004a1a2c22a8da280670b942b385d101ee00cc02b802707aa161c2d78f03101612ac79e86351f221a1c6d143d585ca015c03c8027004a366c192c43d16390b9607b8057004e00941b3836d0d3e1a840d982e51b3a15e40308d9b0b0e3c0c2558da30d1e1a1c1f9431380b6369a030c6a50d460182172c0f700ae01e4013802507aa0b94189832509562c7a189c131004a0d9c273809d087e06345948a47095604dc6d68af9068a0c4a172c0f707aa009c7b98e6305ca0c921eac02506ce0db434f86a10d1e1a1c34583d51ee6104c1f88dbe882700941b3836d0d3e1a8441383f119d90f56012836706da1a7c35083f11b610c960128db5104e33aa07bc0f700ae009c1ea84231986014c015842519c20c946cd8e6310223fb47358d40864b009416d8da3004e0c9420984551b39104e0128412884b009416d80571b4615a403c80270d4a0dcc351836d0d3e06cc4138d9d1a8210942b9842911b615642cd85951a520a3c6cf826915e1115634f8b2508531aa43488da6884b0f7c34f8d9b0b0e2c7c4628b25163a16bc32485d31dc9108e0b680f6883f0f441e38b191622176c1524417805e4a0a209c36706da1a7c350862507e7369c1f8c3d300b50f5607b83d5087a10fc1f880250ae6009c35286a303660fcc41384711b661654463855887e7339430c847119cd0fc621f843d004a009c58f83f107e6104c20b8ce3195a014c73188111eee14ea20bc025104e36a438f8cc6882713b41b68161032d102e1778db487ab015c0f6c07903d90c4e6b4802511961a94351836d06e206cc2b985590b36165c18b8d311b8a0be458240f780ae01e468180f703db00940138b1c81ef009421e843f1a0a209c669405b9fb203da02bc0570916009c012869f0d42016c36e8b25164e2c8c27d85190a5a1fd442291a90df62c3a02dc36d06ce105c1ea805b03da157c02b8027004a13b420584130626479465e4313804e00949388169062632ea209c4ed06da4794668440b8b0e1a6434f86a10b622c945938b0f1016202440886e11e7a3df47f68d811956102a0f6c05701c2009c012869f0d4236bc33f8db1164a2c9c36f8b2280b7015c070805b1b5a19f46d7405b80ae016c2b08fbd24c1016e02b80270d3213b41b681ed1016)) (q (ReplayFast.packedGroup 6 0x3bfa07cc2ab065a0baa07bc98f0bb623da079c51701c3123c3f940cb8ef61cc2047c6dd0f11023628680cb08d101f6330807b8a3246a203cc42f20fd01de7b4852c80e30fa41f2905880c725c47a388fe80af0e3c792405587960f3473f4051926e0fbc49e404f89c20622026c38f2055012e20283288093228c0258049069a2212025c1a310ae0f9c1f283c7110a02242df8de500063a4c7458e9700a63d52024c3e71d52101444b4047884e37ca019c5091176409a017c42f1175009e39a87d3095d009639d84de800f189c0f3400587220a2a001ce871bb100067f580051ff2001c00282d30002000c01380250aba00bc69e8d2500a201343c5826124ce35e2017c003000e009c000800505a600941048f3d10161c12012cd751a8634ac0158567087a042c03d83f4800f001c002800105a636a400180272516351a003c02f000a0b4c1f380010006122c03c8027004a1a8c0d988270af2090c2f282050b3e001c21f8ce319ce336c66c85612135001e0d980050af208141698001004e35d40038d3d1a4a01443ef402f8006122c0f640058006122c03c8033004e00946b780051b16209c66f843f163900160198d6f0006122c03c8027004a0c92000c003091601e40198027004a0dcc1b381b3000215cc1698d6f198200ec047827d000a362c12d843d008e363402b802e808f1a94351859512a61562002c03305a635bc2b98003091601e401380250d4a1a8c35081b3104e186466f86251b1a10fc6cc89530ab2165c0798d9280030004002402f88ea33ca002c033004a000c6b78d89000a362c69f843d091601e41b3836d0c6a1a4c0238d5a800b00cc6b785610006122c03c8027004a209c1218cdf1a7e08d4017843f1cde1eac79e872710160234679800501e21ebc6c6400588fe151a000c003004a00040029273198e32fc4138049195a160c2a3404987ce000c01286a50d4606cc41385790ab216042cf854719cd001e1f386a50d4606cc6bb8d790af2167c2ac400580020f9c001848b00f2009435283730d460db40d98da91aea209c2bc8ce3040a15646a1843f1a56167c6d5828f04d22ba2000c005000e4a1c276836d000235e407c8198800300941b68371000240846ea816902e20c62023c3d1078e2c42000c003087a17441f3848b00f2009c35286a3036618bc2cf85590afa0004698816d0b6a33ea000c5890b3e157435286a10b5e202c79e8f91000239b40f44007800a1744001848b004e33146648cbf0aba001c801880b1e7a3e440008047196a07a41309266808f167c2084007998a16147ad8cce800b17442ff91950007000c019800501c23622002c20d0007000c0028033004e1a94350855d008e01246b78d79000e167c65f861704c2013418f4049808e000c0248033009649cc660404b800e012c6644049808e000c0028033004e00940248d8d009e1a3c6c8869f0c4636643548b24809f00cc6c6802506ce0db434f86a10c460f4c02d8d988093011c00180050aba009c0128049009e00ac1ee855d0d3e1a847fc8d2f035a162402888471016202479e8efb0d0a425c3a48b25164e37042e98f3a809f1a94350859f0c2e09847fc80272526013602881e88093011c00180050aba012c2d48027004a0db41b88d650092207c7fc83151a2e34bc58182fb03d501262d385a31a5e34646e04047800600142ae8027004a170c2c180470092013469e8cbb07ba01542d788111fda013c68586a1164e231420a8b211006198c6a740558b0615740138f6e809b00cc69f4049806634fc003c02509da0db40034047800600142e88025008e013401d8065244a012481b81dc809b000c0238583000a1574013804d197e16bc4048efb063e09a4103404d80060014013855d102e011c73988111fda0134656804f1c6a335a026c0271ce6202440c8003008e160c002802506e60db4026805500c6182202ac26104d21cb465a404d8d421a7c012802700060014739880d0eda202c79e802b212e17fc02388111fda0134083805480c717fc3038ff9051e2b9a02ac9bf1382176c30382a0809b0dcc1b680ef0226497c03b8293009a1cb46784047800a17fc2ae8033004e35bc40b8cdf1ce6202c40488111e7a3fb40238cc10056018c02a80ef022601dc0268cf280c7009c01282df1b22049c0b78cfe80ab00941b3836d1ab60f441e38107136d011e002855d004e009484a805f00c60152002c033000a35bc6c58025104e337c3138d891a7e18746c680711982011c11a80271ce620343b6826b19e6045488b40718c4e362401380711ce618746c6407b8f52497a038c025104e337c01388111fda01ea002c027004a1a9435181b307ce0b4c0028d751b52209c2bc8ce3040a15646a1802f1a5616042cf8dab04d201c4662803b00ca489430181de80e303fc0288f9924bd0016002804b9ff24a22003d2772449001600280070096351c0388f2f00f9012e0138025009636cc41380470486339c66484a101fe26e2025c0271ce6202c4088f3d1fda01f401280f703ba14fc40f804b009e345207bc02700760104663807b19c901f601380252022090c0119098800b009c012837306da06cc6bb8d791a7a15e41028d25051e0012003c0270366001c8468579040a1c12038c561004e1ebc6a4400787ce009c01286a509e213b427386a10366001c6a48d470af2) (ReplayFast.packedGroup 6 0x2202199c5ff0a321b3c1d3820c83d70dfc1c488ea82cf186c2e8848b00e2053c2ff852b07b6409c291819f106e21140b3888107a61b3c1ec83ab0666218a0b3c61b091606840a785510a96185c07383bd0326047c0f5816707b10f6e0a785510a9600640d0819f129621f41d983d91f620ccc1eb861706ca039c8c7420787d20f9410343d5883237f21e9c19f0342219a1e8c3e707ca3ae476384191da1018e031899686cf00041b9836704ad081e286820686e3053c00f436d81ce3daa196c68f04290c9619c905485a72504202893284d313f427b889e808f0f9c1f280471bf210642108dee829f01240a7404787ce0f9475880471d89093e1f483e50c4218649184061873e08141274049809209a403082d3034214841e08f6b032e225c451889f113603640a5849322490c7e1f383e5085e0fbc6b68794809301841698049034222b2024c0610dde0b4c37281a10091018637782d30aae082429083c107b6035c853925d1ed617fc330814b01b20c7c34191290cfa05a40b28060863f0bbc18f86e5130e10144ac431f863e145c24984050a5a258c3fa842f10690c7e28b895312aa123c8b987f50a5901861f383e5063e1b9475a8ecf1d523b246fb8e4d084e0b14030431f92da261c4bd848f085e3c0218bc40509010c563729146849f3dd4127431384d217ec8e242d38dde1e2416942e58dde0b92169c3c10a4224f40cb86ef214e198406b85ff1282145c169814b20f21f844998f6b0e1a101406c8486861f10141f78eb0860317c47ae414f803a053a177c4fb09f225b2172c685214d0b7e1c8902a85bb125c43e42db892e215a169c2a103d50a96249889685431bcc3c4420d892e219a0f5c49312650776247849312a506be27e84f91135066e37c8f92803f007c0f5894682df198407bc3b902b2410a00fc01f035e0f1c07b891b03360f9c1f2895703ba08340b78242841b066c0ee834507ce0f9410641dd87ce0f940b8816d1c7a390420c8e3e803f06bc00f82a103ba21e200fc95701ee246c1e1819b003e006400983e5003a25940ee88792316050c4bb83ef1c6d07764ab83e707ca077400142a181ee246c1e1846b231506be2df88d4820b0fbc74540f7820a263c07b864f12ed03de07b83c3231621e408282b9033615141f3801f0026154c1f2865f0292392c72381af1c86255c34a84191c9d03de082898f12ee193c28082a106f2066c00f8019002600744c184a51d1212c41e587d90fa61c4441e820905a21acc4b281bb0ba203dc05f81e685430f0c082898f054200748cd814f8a42053a150c97713061294082898f0a02066c74442058be6417a0d6c5f120bd04161028105130625dc252852113261a742898f2d208e0ae40cd854507ce004c0b6816502de255c202829f12d23b8406088f703c221e414e8e8107960c8c75b88d5125e06b4486429f87ce0f9421783ef09fe12bc6b5880e840b0ae41e1819b07ce0f948c5887903fe06bc4c182050d1e1a2c71f8e3d12ae106472042058786462c43c88a9057207fc0d7820506f2066c14f81810e621df4150892f054a1ba429083c1214e47240cb42a5925e21140cd854b0aa6264c33d82710cd60f3471d42a1867641cc0ac8e01022205ca0d7c321064606ba14fc09d115215442a58545003e00640098553003a0a7c4b280a711e61bd413e429f87d20f94417427d873a17cc35c426b873a1d3a134c4a100e3142c038424f8a1e007485a42438362377c6f5420d83623902046c3e907ca17d4046420987d20f9428684a1040f030423142058a0625da0ffc01f002605220f5c6fb07b20d2446a41bf873e063207cc38d01f106be49788d502b202240b9419b8336201c4a381310a8a154c1f2898312ae25dc25281af067606fc82381e9131e25a428083ef03d6246c32f864f1d4212b41e587d3107a451a0f5c97712ae07a44b483ef208e263c19d85510a8a0f9415590bd215e194427080f70bfa1a1c1dd919b1d7d06fe0d7833b12ee066c0988019115204dc1dc907302b2246c8ac80e702e602240ff41af92ee255c4c1819b100e251c09885450aa624bc0df891b026e22a4823898f0cbe06bc1f7896903d3143481f41af8c9e0f9c1f281af1d6605ac3428e55097e3b0a0dfc957100e251c1f383e5068a07a40b481bf036207ac74f869103db015475141eb92ee255c4c183e709561014753868b1d4906fe0f4816912ae201c4a383c7037e23520f4c345033604c40b981dd811223520ecc65b03870e6417541bf87ce0f942df8002836337a421084271d39066e0cd834d11a9066e4038947026215141f380190026154c4c1895712ee066c0b4808b036224bc0df82b9026e0c8c4549047131e197c32784051d4d06fe43c8013003a246c8c58397217a11ac80984e101a244840cb41b1802600640cd808b02d221e440381b112360aac8c590b30772453c80941b192ee04c400c801d026e22a48398eff09c203b40c4836323d1066e098817302b225dc4ab898310f2201c4a3813107ce0f94497918b208e066c24a8405131e06bc758891b08d6128a0d7c5450aa60f9415c83230c9e197c750419b8262411c4bb8957100e251c2a283e70aa60fbc255896908d6246c32f8323033637b20d6c1ef20aa1a0c10e419b88363a9a0a7d0ab024f0f047ab410b870a3c6c72b41058d3e143c78a40ff89c2))) (q (q (ReplayFast.packedGroup 6 0x53c17780568627201c030893d0dba007c0a782dd09ee082482f850f073e411c79686bb126e01442e88131013a191c24c844b096e08363e987bc80c3201c189820d0dba007c0a78060841b201c1b8820d12a10cb68238131063b12c4161c64720c508364038019003a2504161801f041a41cc0ac80ed127a045c33083251185045e28e869d094a13dc29687f5108a1f6c36686c909820d5408b42c3900e24844a0851d04e2213c3eb8313100e006400f820d0a5a13ec27c84f70586252a189c807112a0f4c00f42ef8dba201c18982dc841b201c10642db908a1bf2103c0e7077a3d2a0eec48b040e0772151c5d120bd084e1de8212849f02fc12a41ff8dbe3d1a0f5c5190a2a262a0efc8b30dfa22320d7cfc70e85034637d8f92819f0eb430380db03f10016002801e80e33c9c7a3404780020952015c02b07960f1c74a402b9d560f3474140058bfe053c002804700e2034440381af034617fc002802b008e01c40688807029e06bc0ef801d0026033c1f28937112a02840288e1a83bf201c068814f03be1b74030c06105b9077e002895f100e01c40238519000a07aa0d7c51910d600d443384f9054503460a785510a96185c07380d0833702248f04167869618fa068c54b0aa2053c30b802b000a047408f921501a10146028893281a30064009801d077a0b6c839819309c2463c0b08365045239c2038c00503b9018e24b848f10d5011e015804700c61b7431a814f0b7e2382031c0470dba053c015807105ba254403183cd07960684741832d116501c60a7800512e2123c0a78005008e01c40b388b30dba25c406880a7239a23fa0b3c6dd0aa21514009819b07223d0c2fe836b07b202fc12a8349067e077a068c0470dba0014009801d02ce1864015814f03fd01c6023814f000a25c40158013003a22040d780d100e205ec05080cf049d01c61e186dd029e01c2127c005005606bc30c814f12e2220424e81ff87ce0f9470f8e1b1c4610644ad40d1829e25c4440849d0026007416e89510be623fc068829d0146383a0d7c14f000a25c4440849d008e1b740158013003a06bc16e8f5d204622cc067891d03fe25fc05081371c0506be0a78881008e05c40cf88b282e31b747c94167a39a0352023c167029e00144b8802b12b612640b883e707ca011c30f8eb91d8e106c6fd4171829e25440b88fb882cf00ac0a785510a96068c4408617011b0ef4073819302d2047a031c14f000a123c4b8402b8a2e053c002824f02ce254404686230c3a06bc01582ef0fee20e40d181a1110222cc7ae90af00c50bbe245852c849f14640b380050c4618740d7802b091607ae296869d0bfe1fd43fb88450ef61b3c3648355074e24dc4a0842f213e12020b3c08d071a059a0d7c2ef1eba06ba0b3c623029e15442a5828b0c2d0236015861d0c4600141f3808d0f12244c0b38f5d03fe225449e813705a639320b3c14f12a21464489848b05de252c49e81518e96395a046c005029e02340a88971029e24744cb854507ce154c1f2895b0cbe25fc4c583ef0c9e10147594151800a0234177802b091617fc1ea408d80561874311848b0bfe3d740468519074e1b3c0d0884f113e1f5c7b6408d829e0684459407192a23e4c459402b8c3a188c002814f00560b747ae902300af015c0ff83e707ca01c43718971116625fc48e898b07de04dc2028e4480e30f9c1f28895126e24f448982d307de04dc722405792661b8c4ad403590ce1b8c440402b8c461e22002c14f000a1b74015861d006a015c16e91bd11b5015e7ae8312806b1b740a786a70dbe0b747d888e08057053c0388005011e0b72002c1670872053c2a8854b07ce0fa41f28057049e1434002923108c6186c75c8ec71da20f442c38561006a0544413831d005637ec10586171cf609848dd400580ae02341048167029e17fc2a8854b0c46187430b8f5d000a07ac43e8867110213ec1eac51705470e9c120c0770d9d07ae2a283e70026068c475846b03c20b4c7498ecd0482399a02bc05700e2188c189408b9be20f546fb405783d6015c25086230f120f4a02bc14f02ce07ac0cf81a10546006400983e520f611941ed861f07e2011c045808900ad0fc61f2814f02ce07ac0cf81a10546119483d88c707e2015e1e9805723450f6e0b383e71d8e053c0f5819f03420a8c1f28eb920f618d41ed841b1bf616fc00c801301170fc404543db82ce3a540a7819f03420a8c31a8ed520f6139c21c83e51d720f6c0a882410ad90f6e1f38ec70aa2152c00c80130e3639ec02e85931cda1daa151c5510a960f9c1f2861b0c3a186475c8ec71d2a3b441e885871dfa20343b68e6d054500d62b08035063907ae45684fb029e22cc28c816707b607ac2e885f511120e243a586b087b71284311885703461e2444a41eb87d20f94230846503d6030c42b81a3054a22520f5c4e1029e15442a583db2345059e0a785510a960fa41f2848b02ce1184918846509c20f6c0f543f1829e13842a8854b07b7185c199c0e710290b6e073819883d7004c00e80cd03d6215c1e982a5871e1d320f5c19f05b5059e0b3848b03d6081c15241eb82ce186c2458071029e0b6c7c981eb05bb0b744cb86e512a10b7637186df129507ae24580710ba217d40b382db0c363e4c19982dd09f607ac358433382ce0b6c30d8f93029e20dc4228333092e) (ReplayFast.packedGroup 6 0x15e61ef83e10922120a266c821089112de1f183df0cd61322171c2e30fd112ce25984cd096d109e0e585bd0441106e2138ebb08363b22213c42708423ad22b9d0270d6214144d341c38556070a2b3c22905a6448c8d5455b87c20f8c3c84555873e143c7c2454d8c0e07e2277c01d1f1e026a23ac13d003911b61cf9236887b174436e8f5c858f17cc31841c5858e194c0e241b38366156a033c1b300cd00160d9800487e706cc1f94035836600d200ec1b30039007e0d9801e87d306cc1f443e583660f920afc1b302bd097e0d9825e87b706cc1ed43d983660f621eac1b307a90f460d983d086e306cc1b8434983660d2218fc1b3063d0b760d982dc85a706cc169429f83660a7a134c1b304d108260d98208840706cc10141eb836607aa05dc1b30175053e0d9814e804306cc010428d830a061c1b0824f89c2065a0dbc50b239506d61d68ef2836710f446981b7036606d406c8807118213bc0d18859051a093c45c88b7052e089423a846d0a420e7c1cb8eff11b222f445f86e51e16233223ac3a511be159c2bc41b5836a201c46041b58ae63dac46f869d11a615340da85550786068c2b383a709de216405f828d08ea41cc45b88b9117e19ec46782970cd609c47168d4d1cee21441368ef68ae7234c40388c1034642241e184ef07ea15cc0b084e1030d15e637e86071ddd15ce0cc819506c205840c2456d872e428a2b4c3452289159e46986e311bd15962ed8fcf1e8d054627d815089770ef425d4561839642e22afc6e31471157631985c70c690f9e0e883e68ab703ac074802102be47b210cc5bf043e00ec10c404f809e065a2acc67305660c622abc503026e12c20d4c5db0351154e1cf86be87eb06540c984e107e915467fd84648a9704dc05e454782620602229c5831cbd10ee375843a86e70dac1b9409588a602522a2c5e921a10af61d48f0484e70e1c15e426d84e609b229ec3ab22910d461a88fe484b3147412c453b8ade47ba29bc38b236514be28d91108a470e2486143d3875a40f21b9c37307a50dc6377837080cf402c0338f6a89e3030c89944ef9182220c0d088d289771a7c8f5424f8736093a23ac8f90976412c23a44bb86f60df444344b986460aa48fd44ab8dbe09c223fc6850cfa0bb223ec6ef214d0c5627d831488ef142c92b428d836a06dc1de828c88eb0de41bd88e488e31464367446d8d420f0478f41bf8a1e06fa22fc2251f05115642486fc888b1ce4131428d81ce0a32081c627020510f61a6843c888710bc80c443d8b7e1bda21dc5e108761b6427084eb1e7e0d942e7443b86c20dac79f84e50b9d10ce149919907a910a634d85010f21109628d8495080a121a211c2310865107e1de80e70325049e2908126883319d430a923a882f0a5c7c0441389fe0fbc227441180c63d1a205c0631cad100e34e846d08e21e4442486c885b70b6c3cd403f8d76138436b8f1f06910016048803f00090fde0cc83f586c2062a1f9c5c70b3e053a1f8c4a50a2a130a128c747097e1e9a04ac5c9012a10da002c00504a10fa6002925887cf001487641b9800a06e21f2c00521e9057e002815e84bf001412f43db800a3f7a1ecc00523ed0f5600290f687a700147ce43d1800a1e921b8c00521390d260028fa6863f00148584313800a422a177c0051ef50b7600285e485a70014306429f800a42fa134c0052189082600290828407001483b41eb800a178a05dc0050175019e002806683bf00147d441dd800a3e7a0a7c0050ab100860028020817b1294058c5011d11018e16d883680c30a2430b40498ac616b201ac00504b6095c0488ef0803f001405880bc803b001405c8e688033189c31586b880270ee40ac832f2085001600f8049006a082400e880707ce0f940a78517000a0b743719047131625fc4b8895b026212941f784051ada0a7a002c14f006a145c024820912be00142a585450032004c030898b12c6123c29687f5108a1bf4484833301ce0ef414884e120e63d2c78480630f59018602480350412257c0a7851703ba14b43fb87f500c225fc4b8895b094a0f9c1f283ef080a35ac18f406180c200d428b80490412257c00e83e707ca1a748d482710cc2077c4958927094a10bc491879107de10146b541df8092152c2a2801900260ee419d8eff20e6056427080e70636410c0bf820300c7078476d4061909e1f5c01a8517009208244af81dd0a5900d600e81a30092201c1b8886f006a13dc0f58875094a018442f81df10fa0e7c823813104d2212442787d10fae12c4296864722f2018a134c049073e143c1b88875110209c44319073040a417c2f890de80c300740d1880700920dc443a81eb10de13dc44080351e120184270852d1dfe1fd48a8886283bf00740d1804910de201c1b88875094a07ac27b8881006a395c7448837026221148d482710cc2218c1dc833b1dfe0564270831906c60622030c04908d6018a024c01d100e012400f83d30346215a024c01d003e06840248517112e228c45984930dc609a444f852d022e1fd43358845112201440ef40579dae411a00ec80712660dc400f81eb127a25044a8801d00c2124c08b8f6d0cd61fd4490884520e61bf4073890280a3039c839401d803e201c4998313112a0f9c00983e5003a053c16e82ef126e014402b913711d6035405382d31c31015e40389330626)) (q (ReplayFast.packedGroup 6 0x6341cd88f482e314741f183df0cd6462413840f98212115c1fb83dd07c2401c04e817110ee259c07c8491089103e64ba83dd07c61ee43de88450fa612b4323864f05be24644c8918301f21b74138892c82e30424803809d08ae0fdc1ee83e10a2a05c417d8869091e11243dd82df0fee175429642fb892e3d4427083df07c217241d985b1033105c628a809d07ba0f8c1ef83e110da257424e84490f721f6c261814b0b91042622b83f707ba0f8409881430bbe170c265809d0c1a1454084895d093a11243dd87f702e214b2084c60d0a2a0e441fb869b07ba0f8c1ef84af0b261f3c3e8834f06b21f6c3fb921707e204242cd852d093a2452084c3dd07ee0f8c25787d90e221b7429581090b56249448a82fb206518364ba8967092216aa2efc1430bbe25d448c89450c121b7430645df8286177c09883f70c3e21b40d1893a8c3f14541ee83e307be12bc3e787d10fb61fdc90b86610c32166c296849d10b9186636e86e50dbe429c4a745df92ce24d44ae86251229170e0a1887710da217430482df0ba9132e77184e10766065c0b1863e88af0f741f183df10f625ac4c6849d0a2a13e422b813112f212bc2d587cf013a028c3ed88fb09860e6c0a581a30316177c4a44457931a115c803862088af263427c8515093a0f741f183df07c2027422487b90fb6130c0a581a30b9225221fbc4fb0a0a259a186c25f032503f600480fd1e5a411c84080ad027a0b8c18683f70b7a00f402c825f12fa4094494869d127619ac371835487ef411c09883dd07c60f7c25787cf0faa1f6c3df9217208e04f4796809d21020f742de805907ee19ac3f8892487ef0f743f8896e861b411c09e813121020f741f183df12ea12bc2de80590f9e264449687db0a3a19ac26042e387ee25d427f896681fb0b8c27a84cb09a626d478480fd13190b8e1ee83e307be0c340988141027a0b8c4c68979007a01642578f6b12621f3c4ca87db0cd6485a171c30d027a050409883dd07c61a6c22b84af0f9e1f543ec87db0f7e1c4430f80bf015a027401e825f204a186417185c312cd187e0a1813d028204c430f891900b21774304864f125a058c36e84b921de251230fc13d02820f7c1f8814b0bbb00f41fa445792ea00f402c8f6b125217744be866b06a90c361f183df061a25d44bc895d0a2a115c8038185051a24ec1cd814b0dca23bc2618f351e8d115e05c80ad08ae1862186c30d131a259c30f80b9015a170c22b89448c3f0f741f19013030a24641cd864f11ea178e2568f891009170e1ee83e1013a02e405680bf04be23d420f85db1216113c860905a861b0f742e1861f12d62524313809d017202b412f841f201a243c4ca85e30619189e1ef83e1030e061414684e106c2052c0cc80d9091e3c0230fc51507c60f7c30c9013030a0e6c30f87dd0986052c14646258dca182230fc3dd07c61f4441c84ad0c9e245448888e70dca3d1a30cc69b0a2a027405c80ad017e097c20f900d0c3224d44b788ed120a1b941aa82250c0e0a5c33581b523f2249230cc3dd0ba623a447188fd0dca0c363f8830d0df9174e1ee83e10bb6113c3df883f1e8e07fc372894e8b87401c05c80ad08af097c2e443f789ee13e44ae42e387ba0f8447485d3126903f64ba82e3123100262868009018207a4032cef9027a062c1b0803d03260fdc0ab806504bd00f6071803c80b341cc2f4803d81be0082004c1ad0b86145430f800910da11ac42e86090dba1b947c988648013170c28680091dc23be447781a312763d44771813d016a097c806861512fa177475b89068013170c28a861f09f6145428683dd07c60f7c1f0846b1df2068c00486191221002627d851507ba0f8c1ef860905c6193c29584ad0f9e1f6c26180091b42363c6bd8457007a33a407e8cca80130f741ef8ff51ad600247fc8d2280130f74004868f0d1635cc02c8d568c3f25e443d861f0c43068c4a4461f9df213dc28683dd07c60f7c1f086199ea23b8c09880b5095e097c24b87cf204a1dec06c84828b8726342e1846b123218244ba4615877a0f540c946098a02166a2e1c6dd0c1214742e146098dba143430489450c1b1b842e1c5c313210b8e34d83dd07c60f84280864f05c518261ee83e307be0e447848109031225d448c892d02620e1432782a909661f3c3ec87db0e22130c26082fb0599164e1ee83e307c213dc2c9460384be40322f4c0e320d117961c8874286ab14541f183df242e0a1c3858355209d178e37286e31329177e1d9824e8bbb25e436f897c8bab21ec36f887e8ba7176c22745cf90fe09c43a188608b8f171c4c8406589d613ba01ec065206e00f20e1c331038517261d9824f1ea1171e37785c381ae17fc853866107c60f7c1f0851b09821f8438685c19ece12222ded00d1e5a411c0028f6a8b570f741f183e10b5516d611290088b63052c06c8f008b5f0f8c1ef83e10a36120483784c0850f0f8c1ef82868b5713fc224820d095d15f62be87e68b0f0f8c1ef85868b5341bc24445a78c62169632a82d28b3b428c2cd8397122d162634e83e307c216222cdc3dd07c6395c3278f8a8b2f198426042878ab60a1a2cac6e10df9164e40784ae8b23111c10684ac8b1b1a741f183e10a3a0bfc13845898dfa147c17f45878ab61f74261458589821f6c3e745838ba2154a2bfc961209222822bec70d0901) (ReplayFast.packedGroup 6 0x3c2480984e10166097c0ca80d907ef181c2478722857706844d58a330dc60eb434e90471e5a412c09889f307ee273c112829706f2027482f86f520c617441298d511cba191c15d43f7834226ac51384f70dc614647708a1f07c739f437e43e18dba09aa1efc5d105d206ec1264359a08e04f479690810c2a02d412f429385a60a4a188c01d06210d562d183f683af075c88a403f8dd200fa1a7c1c71db50b8e1ce85fb07f215dc2bd86b8850f16dc101400980120d3c0cf81a105c62194415887b10e6145414386f1201a429c0a58358850f00240ba83e107c60d3c27e819f05c60684432882b10f61a6c43985150f26213c1a583b3050e21fc2c6886102b2173c8df835485c700241a781a1050e13f40ba82e3100e253c1ef858912010f7e1f183e1069e002483f87dd0a32068420f8051029624fc25b891e86b319841ac42e3869e145c004828709fa05d41f183df07c23dac06c86ef01ae429c2ff867509121c343f383f71b2d0a1e004834f0342201c20a843b07c60f8483f87c70d3a149429584fd02ea24fc14386c305c510561a780090342149420a443b80120d3c0d08807129d105636086dd00120d3c27e817507be0f8485380d706e219d42ff85bb07ee10542ad87c70b81105629c853307be1a6c3738853101a16b46c343f79e9210541eec06b1e1d0ace33b83bb09d20acc7eb8f630c1e182c10191c3029d0ace159908e807f1a7c84890230732196c27184e10bd6178401f834906d21914369860f04050ebe117815e869f00241a7850312e90d3e1a7843b0012201c4a283af13220e9c34e817507c60f843c9884f0d9e0f74303890a87bb0d3c4038945075e26440048175033a21dc4c08051088d0d3e21d8807128a0ebc4c8869d001205d41ee83e307c21b74370898d07ee259c28387950e621ee43e7834f1232408c89b85d111ea029c227434f8012141c26188f504fa191c1a7897489870024131897487ef0ebc4c88807128a1b844c686dd08761a74004817507c60f8428585f112ea0c2435b85031232191c3ca83f688af48044244335866a3ee2223c58d125910ee1d7851f13210fde3e7834e875f26041d7898d201a052c29083c103320364374851b07c60f7c1f090a701ae19842ff85a909910ed6305843a875f1bbc1e085210dae1b6433085ff13020024284869b02ea0f8c1ef83e10a361f9c1ac870d0296441c24443598012142434d817507c60f7c1f0902c869f00241ee83e3026e12d2161c839100906be16184b8818f02d4063802080cf0f0403341478af60ff40a3865e82e3097c0cb406583d20304286806481fb050409e803c80af08940da4009801203f40b8834f035e015a17dc39b103906be36f83590d82146436f83af12c225cc27d83dd07c20ed4247852d0fee1eec3e88449035e0bea1dac4fb127e068c4399013215e02742e988f0875f11ac1acc9170c1225ca08dc4a10235015e004805706b21b743c4893e86b305c41a7851901fa00241ee83e3130a411c7968131013a25cc27b84af0faa1f443df87f70a5a125c3f8857f10e5015e1a780fd0012068c4c288730afe25cc2478056869f00244c042fb87ba0f8c28084ae835f02747e5417181fa00240b881af05f60b7c49f42fb930a0bec4c0869b07c60f7c1f084fb0dca0d3c377900d214e035c20a85ff0a2e123c6ca857c869f1b9427d896110e616744b942fb83462602171c3df07c2145c24041af801226220c6cf47052e3bb20b8c6f502e20c044b0405789f20f741f08057075e112202bc3dd07c61ef43e9805682e310e41ee83e307c2417c83185d105c6191c4b984ad0faa1efc223848f130103f600488a081f3145c241400987be002407e889305f603e4458900d0296063429083b50de210546ca40f985f6002407e8893076603e4453869d02e20d544478661069605640d742fb801203f444988a705f622c436f882b11550bee00488a70a561b741a790a6831b002407e889301f2229c28a85870d3622ac3768f6102d6347207ec18d01fa00240c688b1114e1b8c0b8888f0eca21340d1907310aa1bf4073888a831b0024453851507c60f7c1f083c10a42063442a900d1ed6455c0a5815301b2130c01e87e101061c34241848b091e226400f8120831b00240d188a68213198437490a681fb002407c88a711621a7437183a706aa05c4330888f02b20cec18d81e301fa068c42a40fd911e0564839841f01b2222c303858906b609fa07cc009114e13dc44e4009801203f407c810910ee0b8c4b383e307be06343bd87db0a3615e426180d901b6052c5fb890a831b143c1ee83e10f721f3c17d818d0546113a17dc3dd07c604c425789748213002407e80f905f6411c084851507ba0f8c09882e312ba12bc3e887f7092e14b436e81a31f2624d217dc00901fa042407c849d208e04c4796809d0b56068c415893a821303e4434848f208e04c443683af0b5503e622b83f7021203e417d851506b2219443486e5091e0f741f0852d0fe61fdc265885a86b314541fb83dd07c2068c49a849d06b214b43f987f711d2132e3dd839b207611221acc6dd0dbe18644a7834f8cc2035c2ff85ae85f703e4084845707ee1a6c1ee83e307c221dc4b3894505f623d42ed80a3053a113c3e187bf0eba148c1ad851b0fcd0bee1cd818909c2171c37081711dfe24b20c6c09d0146))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c5ad4625977e1b7c5e0441786f6105a0c6c37f0319188630f8bbe888b0e1c0ba82a90889187e03b86fc8c37493c5e0461980c607fa30bc48f141518365b9883118a506fe0f08045008206fa304d2270b823f722efc3ab0bbd180630389d88a7f14fc34b45df875a27621fcc64307f1175628b87fc8ba7138480245cf86de04bc0ef45cb8322087a01ac1df0069086e0e5821a8b93036c1e945c780d2017c10f45c38c66157430b41b18362377a04dc02105b2026a2e0c38507062a9a2d8cf2b0d6516be62886df18a516b62df834d23c516ae5fa86df17e516a660a8c1307de30422c7c22d029d120e28b842f091e120a128c58f04a1168e27e84f7154112ee11484ba8b3b123c511459b8b96026421b4593838e3b9a2c6c61b0db509762478a1c83a7074c87c825c8b1319841e942d581b62f02000c00105a9106e1d383ad24a107560ea81e68117106c045453f8a7e197a16cc0b305b115fe27d84f9191915f66288c4b1cae2faa2bdc36b22ae077a2b3c4991ed9157e2478a2487f3077c1ba43f78a2e0fe21f0c3ad07ed0f461e886e50abd0f4650a86df142509e630382790df908ce081882b012504a600d8129046506e682e82530aa5024e0818005012631740dc85bd19360f84770830106b22e2436e83d087c3040c823813d210200141f08bdb02ca18521f0cc850b7a326c28791f305760f845c445558dea0e742f9827d0bf219542b34093820600140d1819f154616f41cf8c6101263dd477083590dba2db475b8bba8127040c1cf85bd18c2411c09e904b1e5a143c34f8005189a15ec5dd8237077a0f64870809303b70dd40ed82150aa6186c2aa457ba3e60aec1f08b6c889317e41a44415869248ea151c7f70f760a8c83343d19d6e2f6a15fc75506f20e9411282bf23e10b660628020825b19040964103900e040c16c41f1a16e184c1df85bf0dde433436a867105b907260f8808123c1058e2df834d0391040e40380050206058c0dcc1a3033a2b1a0b1cc5d033e2a8a081c1b9000a040c0b1829d18ba105428b849722163134235857a82c7040c11b800502c6068c5c44237877a08a41cd8587009e18541ea825f22ba0662027c153027a013a0b1cc5d16da10541e88517092e15ea081c1b9000a040c14d81a317b5040e00281b9046e31745dd8b6d1dc22c54626810318c2038415d410387360f042908f6b201a463477f8f5722ae054c0c28829012e00d40b181610206087a0dcc80703720b6664c82d900090ade1548eea837b0fbc22441b9900e15f415b81bd000a15fc64d86e1074e067456385891712442c642846b181206e40858c8e837311ac6048323186606e459945898b0e0f446048c8f02160c8c6198b33036641ca2bfc0051e0e1b740ce83e9158e161c77c8b89221632122bec57f056d122630a84e9027a3d1215bc57d037b16245ed8489000a067456381bd0dba1b8464d837121f6049c35083c10a4240347b591031eae150c64281532026025c15b90e906ea0e6c5c441bd800a06745638bdb037a326c2c68eb71711163677082bb190906f6002819d158e2f6c0de8b891062049c64241bd8a423bfc6198f6b201a06f46478f0b181116262bf8488889f0e942274587873637722bfc1a3000915f60028c5d033e2a8c24b84150afa2db48858c4d08d6105462a8bef0a2e05422bec4150a2e0f442bdcbef02a231522b2cf271cad12260028c5d1776067c551856516da43a4626812701c21222093c50d0d420dc409385211ed6150c00d8099229515960028c5d033e2a8c0028ee1189a0e6c5dd8565057631841e083710a423dac2f790d68acb0e6c2b2434b87220d2a1c7c38f0695132e379905086970d2c7d24009899600222bcc50d1e663be47a880b5027a097c30a457789ba002a2b2c6dd01c2429c87d86a1078214847b5900d1eae19c40a981bd012e481a2adcfc11da514e62df86968a671bf4565400980121faa291c0091005132e004870689930024380415f8456057a261c38f0e8512de280864f0d6510ce216846681930ef42fa8395045242ec81a90db06ce0324169910d0865122675b8c60889f0e8c5d6444787aa3d3220ac6dd1e0e0382192d1e706e10b660d18c5e859717fc85442bba3a21f2c37e4237853a2b4a070c6df0dca318202bc60700ad001651780e1100e283c0d089ab201a3dac11b8a31208e001479642378a423bfc50090ab13c606844d584fb0dca0dfc11b89cf044a0a5c20a844f13e508de2908eff140242ac8068f6b07820e6c51381bd13e6193c15483230d1a04c48818184837b4554809809104bd03865178a330576278c4038a0f034226ac1de80e114621a7c8239081073e0f6409e83d50c2a097c117907d06ea0b6410a861b0aa5038622389cf0a321b8c0d089ab01c227cc1928a01144e002419182a906fe0e9c34e88711cae193c0858837107a21143ba89bb1d5e1b3c16582370b7e0d3433486650c0206f429888031abe202c024432582b2289c72b8837108a3abc33083251375038623580e1143d111e0d089ab0dc6146477083d1143e289c4f983f9891e054215dca2f146614644038a0f0dc606844d582bb14620dfc1fc89cf044a0a5c20a89f3088e2804227cf0b144d111e839843b81b241aa20ad01308d602742b28a1e87f306844d586e3144e0fe420589f287f33b8450f83ad22aa) (ReplayFast.packedGroup 6 0xa5c1bc83a501de06bc34e84df0dba1dac54b88a505520c8c3a7853d0ea61dc40d3873d0e561db48f884dd02ee1df48ed82470592092432380a50ba2175c22086b90bb204ec35b83610c96138429181990c0a036426a477d83763b6c526476d844a0a5c1d287610efe09dc3618cb88ed70de415c850f073e06247969063026202740dc86470e863b6c21e84b91611162621e84b889bf0a5c1bc84df152e0c8c3a28ac689bf0ae4287839f03123cb482f9063026202740dc85d10c8e1d0c76541af86f22b3c61d850f073e06247968323026202740d7843d844a0a5c3bb87730eb21e74125843d082d0a561ae82950b12137c5aa83318dea0cc226fc175074a0a5c112876b0d3a1bd41988c051dfe41cc2898c0901b212943038ef509bd1dae606875785560cbc2f4815920e60ee41a980df011204fc0b945898b122e4477f90730a262e2406c8607170610fe217869d0a0e05d409b84a50e0e1e4439887cf0f8e08f4242843f095d162628383a5052e089405385890d3a0afc3b087568ecf0ee41a94757a0e60364822474d81123b6c2df8e0923c2094c0f190c70c590afe14b837d02ea1ccc15f81808b130a5c11280a706fa325413187370eb2091c0dd8edb166d0a561ae874d052e089414a848d159e2a24155832f02b241cc1dc831901b216223a6ca63091b143c1cf9081031204f402c4295874a0d7414b8225052a2b3c77f90730a260364217860720121234557474b94c6412c5aa46d984862aba14ac2b90a1e0e7c0c48f2d037211d414a850f073e0624796809d02621bd47ae82150ba2191c82d87570fa62cc427f8f1316650d76159835d168e1d342de8a77175e1bac80690a7029619843658bd486bb1d2c15990dd0dd61b645b085bd14c63dac80690a701ae2e2406c814b0cc217fc217851b170612943b3850702ea1fb43bf87830f221d941ae83cd04f51d9e01f8b548db31d2c15990dd052e08942de86d90dd600fc7b580d7085e302406c85ff0a3640242468bf88db30a5c3758767014e0f2c36c8c2d1ed6035c13180d90bfe3eba36cc5211ed640341e090a701b2052c33086d88ecf0a5c3758a971ed6403485380d701b2052c33085ff0ea31fb43b48fc88e9f078c0cd8a4c8e971bac159874b175e2d1c2de900d214e29dc0a5866117aa1b2c3a6c03f173d1b2e3f686cb04c51d2e01f86eb056616f489f874b16aa2f9c7b5900d10520a5c06f82bd04be482c04191e08e971bac15985bd227e43743a58f6b201a20a406f825f01064784570474b852e08943a58507014e1d343ce84171aa609ca3a6c175052e1ccc0c08d53057d1d2e54b832305791d2676d8aee8e873b6c905465f9dfe41cc289865e8bbb08a43a1409b817e00f42ee815701351d1e0a0818685ff1a7425282ff1f851d161d387ee88773bfc839851308751d0e20f8051077a039c0a981570d3202ec38a46d9852e1fb426887810bfe1e7c36c86dd082d1c5604481188993132438a413f827e051401047399db23032396cb6f014e2a92393c70b098d083610684b28e4710bc3f387bf08251c7e217871d8e0e20da38dc225052e41aa384c5db0e123d1a38cc7c10eb51c4e8a98f468e13432441f42bd857a3e02383c51b20ad1c1628e8024837b13fc217848d037919d630990a10cea438a18bc51b085e123418b402582ea098c2528024857b1e6c3af877d05791c062dd85ef0c691bde138809285230a4420646ed803a062a373c42f01b6124428d90088dab12947e484c50b3f1f8c3b3456b85ae46aa148d28f0b3e3fe4148440998021b945f541c58ad60712203c4fb23e90026203840900111b4e37e8bb68d93124c55546c7845e0082224c3b508911b1606c90088cd33c4c2aec6690fa914e62df83390c6618d42ae85eb04d21a5c32a82ef236d0cc61cc865b20460cc415585eb0bc243c4134853882bf0e541dc8331055638a48d282e9223a446c000826902bd1b060708c5e8d7f0dac8ee46b3876a1bac224c26b04fa13842fc84490caa1b4c307814e83e31bbc30981f122263ca22c1c6470b06419a1ddc521078243fc7b543b78a5a1fd43bd82cb05c10ebe37783ba85d708bc1db4047872a08a40238f0c83df0dbc1b282ea82bf057c7f04139867207bc10c81b302720ebc8dc41c38cb6070a356c7f50fee211441c8271138e3d1c50246ab9cfa09c2354c4f907c51a9624786a38cd6045a145c28b06ca1a660739193083d1a5613886fd14d51a4e86d82d28d231a445b986e517251a4637186df16e10c0e18187308d1f0734110466d8cda12e2346c6730dca2b42342c6e313451a064e486e313a90ede1db8fa08cf71e643bc41fd83fa0a4233bc3ef107519ce55386df155119be08e811f006e0352336c7770cd31efc83346678a3201dc364462f875a1a7490740cb8196121230bc2530c5d175611086ff0115100656a8f4715f90c4625186328363125c30b407380e606c204dc1df0135051e20081468023004418842e1891e1752000c2e1000106e602081b888931ba42244665872a39422e0c3790b81155689b855485671bac15942bd87820af2201c51f080509b634e826c8cbf03640da4653873a458a2afc4970abd19161d283a717a1190e2478493187d190662486df188d18fe62d86df18b118de60e86df183518ae27e84f914e10b1e37a82c68c530a9c18c46279836)) (q (ReplayFast.packedGroup 6 0x4a21a4c6ef0c2618ca193c4a101824182145c3b30df60cd414543038bb6029c7e68f4682ab05548e742cd81b20d42142c363025d06e68ce8b8e82570a1409540a58aea153c2fe400b80163af4005839d014a1be40dc8fb10d7e0f5a052c00b226e02920ecc7bb037907460f3825b03a20dac115825f032e064c27480e3027e173a052c00b014a155418181d9177a30646278c450c0e094c62e41d98606002c2aa80a503b22ffc5cf8be717f2181c1298c0883b3002c2aa80a50606106c37a827d0c8e20942f9869d073a0de40ec8ab9184a31fc0ba8323055204dc0e482cc8607002c164c6f501fe09aa052c00b0d4e02941648f4108910b26052882b18c902960058ebd014908ee12f84e309c2065c0ca836901c600f41f2812e814b0f0c00586f5226e15542248c0d03b2322a005c00b228602920dcc6f906bd02960dc86f500160c24270833106be08ec1d583330a3e029463f8c8518da12f45e640a5814a31746228bbd057f181c129423b9832029461241b9801600fc64586f506be0294632400b8dea002c0dc85f10942459c57041b9900e002c5b780a516f5002e37a800b037217c4250916715f506e64038bf1014a2ffa0d7c381044a06ba005c6f5100e002c28581ad0be212841398f7506161adc8b3836306c2191c0bb8b1721ba2cdc577869d07020894526817516120aa43c78775097204dc598417786760d4a005c8070016315c62783030e5a2a9411e81370e6a1f4c193400b8702201c0528c7f0016309419182a9074605dc55c8175026e0d2415f869d059206e420f8c85029619ac3f6877f0e661dcc390823b04790b2634e83a305520c8c1c082250a621dc416481bb1db62caa1a4c3a30dea469c85490a71ed640345e685ff0cc203640a582970ea105363b487ec8017201c052848d067601448398159077243f455c8bcd0c8a036415f8175044a0a5c30383d30d3a0534005432789fe201c62283ef095e129462e4177900e03943b581768617142c37a85f10d6e19547ba83610bee0ed41a49165029d0c0e40381bf1db62c5a15fc80718ca029464541b983722f32139c6f50a1617c425085f70b4e1ada0aec4a102b9080614b8aee82bb0ee42f48193023a057400f41fd8e5e21320a6c2a7029906fe1cf850f1f3606fa0ecc0a5073a17cc37a844904d609f427084f50c8e076477f90dd040207f46168bd518e6181c64782539f861f2c18b41fd8d3a43740ba8137085e07f45d784b90ee21c1c5ed41fd8c0e147c217869d06f207f415484b905fe1dc43bb8c75044f14c43df82231dd206f20fec42f184230cc1f781fc840305d41bc8c3b192a31e41548323026e0fbc16687710eee1de43df87c1037a12d404e84d9236107f62528707044d076637a826b09c20b8c224882514ee2b045578acf07de181c77f8a9706461d3c0ec8055069a29320eccec11d4639e41a6820083931dc43bc85310e1e088c774823c814b02940ec91a7039207f40ba850704a62d845c8869d17122e0c1938b7484a707f437a80a704e63b6c12480e706661c54020c4e10082094c82e86b684e709cc0fe850702ea039437a82bf068a196c81185690bd60da41b782af04060b4c2e6828e857f1a741de80e70d320ccc28f8c0906ca08bc270842f1e7e19bc60285d10916414a139c6f5057e092618484e1066507f607291a70dea09245678a890d3a408c18484f508ba2b1c5608aaf0a3a12941f78291085e10141418d6b202d07260ec80a5234e471c1bc81fd02ea07245b08b9105521a7420f814b171219ac3f6877f0f021c84425822304e63f0a0e4c1fd014a469c0ec81c9064630ec34e83330a2630cc0128c2c8393469c8e381c9166e2c24599841f0cd6052c3658b308393469c04491e103c60c0c34e808923c207cc15c8edb07d60d342df81c91e92090c639870518e90c0e1858c950552107c131814b060507f615c80a501ca076454b832306ae2932072c50f073e0624796820908ea184407281fc86af07240448edb0b7e0d348f083eb03e63d2436c430ba34e30ea15fd1a718190a56153835707320f7c35c42738bfe084a0f6c40518f1076602880a586ba02945f08b470d3a1bd40bb8a7702ea141c05381b9173e408c2e88bdb17aa09cc5e241b9968e05dc53b8be10d3a2f6c28e802517a905de840904b20be48343a440a5852a02940bb8b550dea0d145c18b7524720fbc0f68ae1011216fc8f0881b00060f240454177852a02940dc837d0a0e05d41ae81770d3a0e9414b8225014e1bd415f834520461744125830b0eb60a9c387854703b10afe1ae817703720afc0538225052e0df40bd8c0909be1d0c1e581bb08ae09c226fc66b15f602241a691e11c123a148ec8fb2888310bc30382fe857f029c28381750d3a2f9c37a90230ba230cc6168c2104e71474252872283731d2c14b81b915120d145579239149a02242df91e11036000a0dccf2d209606e476d8afa84932a5c8258be682ef2e44606904b159e029c37a90230ba2325463c905b0eb61e640de40a5852a0ae40528b6106462b840448edb0b7e0d348f083eb1036090c5ba40a585720a541d2835d052e08940528507014e05dc34e82bf04e61d843ce84170dba09245848445166109261a6874c835f181c12c4177844a0a5c1d28c3b064605dc2228c9482ef2cdc1a68d3682770d3459b40a5844a) (ReplayFast.packedGroup 6 0x12345cd86a31729030637180f280cf015405c80dd00ca06845344039818207a40338039024102e602a80dd02fe43f4414900d02963dac06c83a5078606841a883b70dba1b9406b90a70bfe19841f280b90b7a026c5ab8517091e10bc17c40b9950e0b843e480b915090f9620485bd15050ede1f2848f0a2e13e47b580d9076d0f961e1835103362be21a8c0650dde030c18582fb874204aa0bfc35101ba01540bf86e30dca300c60781a11516417c04d8f2d0ba22d6404e905b04ef4304833417f86a2015406e81a102fe09dc545809b037e3b6c57f42778a2e1bf4424884f0fa21f5c13b84f91cc909de5418bfd208e418c5fd81310c8e13dc789417f82fe145c5458c03181e026c24787f316b105fe37e8607109a1c340bf809b15062a1c18b8a8082ff1bf4426870d0eca212441c860702fe2d3c5a98317169905fe1d28297044a09dc0f1819b08022be204dc2fb02fe161c09e84e501350d4606e805500ca0d4437181a115150d4606e806500aa030c0d08a551516145c14b82250c0e06d406c816f147d0c5604480451db605bc8f090610b7e064430b40c38942030c830835085f30a5c2da42f7818617d492084f080f7124c296405580aa037403d80ad0c561d5c0eb81a114ea29c45358a7b0a2a1b8c355407b80aa03740d081d7068a15b453a8a7b0dc601ec425870b0eae15b45358a73050629ba11dc6e30dca2f8a02ac0dd00aa075e29083c11ed640348ab80df027e097c1b8834503ad01c625083710dde16ec2f6863480ab01c489b8054820b0dec14b917680ab412c1cc81050dba1b8c7ba81a1157a2b141a2923915660fbc02a4105a09608ec8a181a114ce2af414b86f5068a2b1491c8105156508ee8a181a120961bd418484f5047501c606e83c300e20bdc37190af03421a3217bc07101ba068417b80ad069e294217bc0ad03a248bc0e880ad0477146437e884f0fae14b424786c883a3030c1ca85f503a101c606e83c3034201c437180ad0d1901c60d080ad00e22b445338ac5047603cc55e423b815a068427d8a51094202b45658345011205bc830823b01be038c1f2423b8a2a05cc559814b092610142968f3907e1044606f80e3027e0bb417c801f0222054c0b94071834208ec03880ad14c20d1427d851900f6213c3eb852d0926296a038c1a1047602b49138297044a0c54038843b044a0a5c1d286951092212c426885110721c2c3b287a31e8e3e04548866b0c0e101c83c82f704ed01c62998071156d101e55a871315250c560d0823b015a489c112829709f6146405681a1074a1bf4303884b109a213c428865f036a1c2c3b287d70f46036413b8f81062a101c296849308e60fc417b8a8e880f128490a8a48862b292c0b7c4a1242901ee03d816f0d2908ee0568a650476146455d922f07c508ee112829706f614641d2806515922b0c91586fd0c0e212c426884f10a2197c0da870b0eca1f5c3d18a9904ee14b47c082f708e60fc205cc70b20f102b67849013017202b411d42f9894241848cf41cf8686073c8c042cb801e3ed206ec1a30342037416589d720962672165c0dd0342068c165899f0b7a27e44f886e30c0e1bf4425884d10a21c2c3b287a305f208144e242f98dc614641d283c3052e08940da80d920e609dc20b809313d60bdc17c9078835719ac13881ab20f10b2e89b904b0342068c4cd82cb007e26c2165c225052e412c1d281a103460f0c28c86e30126181c37e81b51096213442880d90e161d943d1907304ee105c4d082f705f241e44d440dd8342068c06e89e713ae2674372834508d602cc13dc9df01e6270a06ec1a103460374081827b13ee267c1cd8587059627e435083c10a4243f4027915707f211f2165cee113de1b9427d851507c509ee0d081a3068a02cc13d80c5136109ee0d181a1135e1b9407b89a102060f0c25588491072101c18a85d10c8e15c44cc40dd874a06840d1921904f627dc4e2899f0dca0a5c06e89f91ed6036409389ef1e8e20dc3af82cb1f910da62a1837081bb089414b851913ee1b941d286070dfa06d4425884d10a2036406e870b0eca1e8c8398277079e040c4f582f7205e41e44f8427b83460f0c1a2844904f611ac8098f09245a13848819013013a11ac1b483c10ca228e44ea8dcf144a191c8bd427b83460e940d0899b13620a5c112900d1ed6040c0a580d9068a0dc485486ef0b7643ac2ff89a90cc209ec2cf907888930d140d18449245a040c22b814320263c2404e84e11dfe12f478484e11dfe040c37186ad0a32399225ed219144648744e589fd044a12ac42487551072091c88c831488af068c0d086e3135e266c30c89a688931b8c28c81a324320e940d0846b13360a5c11281030c0e1bf40da884b109a214406c80dd0e161d943d1907304ee0f3c4d082f7205e09b426d84c487bf299c1388a5681ef0e541a283b9055603dc88d911d04d1074e37186e5181d0316290834506e219748c681d28167050c80990bd018a02cc270825f032a46b40b943d7945a09c44ff435f8d0e0d76235923f20250d5e285830886a3128406185f50aa213c2095c6a10782035c8538f6b0256403206ac11f0232128406a43038a121a6c1c080a706063d1c41b88410a621c3c7e841e181120564094c173027a050402c404582720ce41dc80891dfe056476d84ed02e6011402c81e10a82))) (q (q (ReplayFast.packedGroup 6 0xb4c10943e58326065c7e28e24876f389402185d286d30ef48c98192810b02143474207877a08a485d83950d26081a1afc6c7231d0d461b7876e867b125c78b89b880df01bc03d433185323f22184c5190926187a17ec5bf05f3172c31942f789420bda14ac09d0209050e4ed86e313d1044627e84f714e5031611d8624817344dc1984055892e276a00cc055003203140888807015a29b45dd817509fa14540eb8bc10d3a050c36e86df177e2ee48a19137204612945db8b3f0ba202e20a1c757174a2eec0568a6d03ae2f04335851504e2212c3858143177105f603b8270818b015400c80c50223201c5cb40c59d32276c1a2811101660312088c9db167e03140888bc10a32276c0be8bb7093a412c5df86df0fe50446882811082fb3a640be41d184e219ac425870b028505f6235811193b603160cf8a6c80ff40340a985211ed61a8416f86f11ee220ac729859b0a22452a00cc0c500fe006402a8071201a3dac0a580d90dde42a440390a70bfe2fbc5f586610a2a0b845f487c9080a1c9a01cc4a1007101fe403801900aa2fd403f80c50dba16ac0888beb17de181c2178be9062e094c3e38be5091a29fc5f684a520fd044625085f122ce2bd203fc0c50032015403f80c3100e2fd45f585170d5101fe4038110801b0054006807f01c60352088c01900aa2fd45a5801900aa03140888a7f09fa14640be83e317d505f600c8055018a044453f838702ea08941d685190d3a128430386cf10921c841538bef02fa2f941dc815906760c641a9831f0cfe459a0bec11114fe0eb428c86070d9e212c385866b02862fb2088c51900ca1aa45f540c5803205f400c805503a21b7408891cd05f20a5406242f98dba47342d58205018907460e88111009a006408881d1052a015406242958a420f04350818f8b0e0e6c0278eff231a15ec0c2837506d2063a0e8c111003201544038bf5018a3b8415d8bea8223044400c817d80aa201c4f64111803201540be80d10222006402a8b4b03a216f45f9812721d22faa0e8cb4b17ea16ac0d691f317d5044600c811100aa05f640380c48223044400c80550b7a0b7c5f98b4b1062049c5f54111900e006402a8bf51d6e2d2a062c19f14fd019e0349068803300640eb806680f70d5470286da80cf0064062801922de015400c834506e21bbc2dd865d21d60d54806816502d244d417689b31fe6000c587401980aa019c74c801880f3124c54e4019a0ea0be40ba84fd00f2318400c86dd0dea319c03d8c5318b6123c21784a50a5a10a43fb407b80f6124c624407b83a213f483a83451e6e14b432387f71072409c2e8811102de2c6a00cc07918c20be427e817520ea1d5c62d84a500322dcc0e8913718a6319c217869b0fd21c1c3e987b918920fbc0de817d095d00666308c5b094a13f40ba9075068a01ec63383990cb6450c811830918a6174422e8c490c86029c217840507de0a5480c80191ada1c9434b407b98c2316c25284fd02ea41d434d807b0916128462980a7085e176c80c407b868a0a5432b807b1636066c8b382ef0c650a5603d8697200218ca03dc5bf163501e617c84fd02ea41d43ab807b00f21b7c14a81d1226e16bc31f844118350a5636e869d09fa05d430382952286408c2e882fd182a2d6c6098c11094a029c39142fd85fa312c1298c4085fb3f0c425870b05fe0a0c2178c3e852b181c36f83ad0d3a13f40ba863f0d22306c8af84a505fe08943358fc31092212c42687210e161d9483c84c105fa11e413f407980f60be483a8757067a1bd403c84fd068a1bf442787d7052a14b42498c10852b1bf4425870b109220e4335814318b20a54589433d80f60be483a8757067a01e60e886070dfa2124425870b06a219ac60a8c13094a01e21a8c4fd0286312c2478666867b0eb427e87570c0e1bf4424884d109e1d943eb833d182a2d6c252822520fe14b4237827f03c6066c580433d8dfa212c385884910720d143ab866b02862c4c14a8089033616fc62c881b22861754620429596d6409c41681ff0ba2191c19e8c4a828713f40ba84a50286045a03dc3ad0d3a0be40ba834500f61b7436f8c5f18aa196c8a19137204631345b685d11886029c2178387044a0a54209433d822205ba03dc6fd109e1f5c17c84fd20ea01ec62142f98eae02b454680ad15462aa43038fc310961c2c5548aa315420a0c54e414388061302033ce9900aa019c0a1819f1429019e02a806702850a563dc87c30a621d7414a406785f2019c89b833c80cf024c0cf83d10c0e019c1988a0b13f6094c504433d833e0f4217cc6fd109e1f5c28c84fd02f614b424989a482873a640a141e987663f9c19e8f09016613841af916a8287050c1a281e9134619cc8a18a9f154244dc54e923914b2034c7df83ef0146382a0f4c345209611ac05983d10b5e1a440f490e918cd07a6825869108d647cc2d7417f818214b20a1c1431552268c0bf8aa301ee2a343358497022e2a820bfceb714b1050e1a2904b08d602cc0a18a150c1a319a0a1d07508d60d1482580b30206050c85e84e11dfe0304235924501bb06c429640c18fea1fdc422883904e2189c60940b9814e123c22140678dba0d5a02ac0b900aa03740338b9901822e8c0d08a690b7a026c5d08b3b0dca03ca060c6e300aa02e40338b9901ba0684534809b173a2cec24780c11742) (ReplayFast.packedGroup 6 0x107a014c029006e067c0d0805700f20a845064079805200dc0cf8057000a14548068153029643f47b58521034205d401d84a5028e01e426586f30032003c8538137029219840588d09098a0d7c50289e70fba0aa41d491f080f327b450981370161015e01b81a1033e00a402b88071419015e01b802900ae201c0d0819f007627b45098137018202c202bc1a1033e00ec28583930be2104c4f6807913b61bf428c80570183129404940798a32142c1de800503a2488c839815900f100de0148037018226a4150815a818300dc806814b0a4200a40a381ef0206132c37985150032429c33090790fba1c2c41c87f9018107be01d83a102f31bbc09541478782403429086a10a16469c23b84350c7900de01480371352201c0ad40f190562b0a01bc807006d030672b80c10a59033624b8150806f00a4049803b005207942098519094a03c477f907302b21384275814702f2054472b864f0162122c41e81310fa612b41f684630122033401b833b02e5051e01480f11dfe13ac27090730be2051c0078fc5105e3fd42f341e5933e068c53f4179954e068c4d7414781e23bfc27083b902b241cc2f88079876e122c08b866100f103c60be8441091609c43358849109620e43859079029603c400c8e57028e29e40fc8aa6828f17c40f783b681e3122c01d83bd076e17442f886090d62030624b89ae80f30cec2ac905506360c6407881fb06c6108c0a78659225d015e09b8849109e1ccc3e8907f0fae08f4257842d0a5a02741f6848b08c500a640380710182015c00c8029034201e401d83a10942051c0bc8045162505e60d0813702f21bf44248733107208f472b809d20c22c620bccc67017a31820a3c1a102ea00640a38c5b03ca11520a3c0190b8206840ba8179028e05d400c86fd109220e43178e57183505e66338c1d16e61a6c72b83a90552117a03cc019177e2ee472b88410e1e08f404e84a120c22b92014c057018200640148aa1154e29b472b883700e2211437e8aa88053015c060801900523bfc87e851300f205e452f8213158905e687e803b074205e410981478816051a109c225052e10ea0bcc04514a101e653c8a7302f20542014c05701820064038802900f21bf442881f90f46297c0918a9283f3212442888390f46395c0a38a9902470c8c20b4079803229e45398e57106e211409140578182015c0d0830b007612842f881f91dfe17a471280790ba507e62f884a10a2e006428581f9042609d45ad8b6d03a22daa13ac1750dfa2124399862f182e079411e84a5013a10cc83f42138be2128458d86f522cd07e628b8bc1174a2ee40e88bba83df0d848a041e596d618bc60a40578616015a082c4510a59015e060803b00ae3bfc2f484eb094217c4712923300f3007c1f582b107723b6c0bb40578182006402b8a59151a2aa453686fd0c0e0eac424862f148613740b780d900f207e202bc0c10a2e2ecc014810502de036402b81e514be0a5c53941e583ca0a5c184844283cb048c42787d71eda05e62498a6e82471a5453a40579766145c00c812302f2015c52b417986f20c8c3a283cf0f362114299412380320de453583230e8a29d2082c105147a046e14b8a3a820b290400c837906460f3c3cd884508e2181c51e402980320de45d984a101de299c4578a9b14f608941548323052e0f3c3cd879d0ebe1d54528808902de418406c80e3196e027400f8275020a048c0f28029099210c40bc403b857200641de803b09ea3c2408d9255034648ac3e285a2823700ec27a8f091b960ae400c80c186a2107c073815702a6046a01dc2b9007600641a8841f01ce055c0a980c10237007c08d40c180760d1415c801900a2039c1b68351015a0cfc124811f091648e40f785170a5a03041ef81a115621fcc55541ef883e05941de841f06a2039c71a834500a20a4c1b985bf226a084c0f7808a87bf30fc0798c4681831fd442280c103420f7c53040c196e603045b6444394b606845b3414794ca06845b8403b867e00ec235901324923c242708345057200641de824f033248fc1ea8fe90cae051c3438e350d16022c143844280770ae400c90ab0075056e0cf81a3154100ee19f82b900320ef401d815b0826024c1a2817d0882122c138866b1092212c41c870b0892115c83c814b0326065c1db80e909d2138427585ed055a03ac09f861502e63e1c01b846288af125c50681a11351112624b81b10b3a068490c8573134e176c4cd415b867e104c15c80190126056c8a189a5093e05f628a817d0881110e58781a313710f9621b9100876f065c1db83e48883488c0d081a31341104e20989b103422852209c19f03462aa2204c27115250e3652f819f13990d7e532819f13a507660ec87f6867f0e3415c833f1f4a0062175c6ef20a10a1e0e691d283870e6437a865b0d76138c35c869721e60a1a0adc34507321a7c0ad81c28557184c3778630815702ac316415b8556056c175813e8527464c1b2829286a3107c0ab815300a2039c1de808301120d7a149d19306a2046201dc2ab02b2004c197815b1dfe41cc27480e9027e05cc0978615007611fa0f7d131068a0ef40a9816507aa07bc0cc829309d2376a203cc2f04e2325a1f8c63f0dca0fc2201c6410dca1b8c63d44018d1a1b8c33943f18dc6325a124c6f504910dce0f985b9043d084e32e865706e6)) (q (ReplayFast.packedGroup 6 0x2b6a0f7c48f0a5a1fdc3b987bb0b0612e20a3cb4916821a9459e40f18052037403c801901e2051c0f081ef186e102c61a41ef852e0c8c785841705b632720f0c225052e01e406e801906f2411c7968131013a042461b81838dfa21243aa913920bd051e27b807901ba2ecc00c837900ca00ec5e58bad085e123c1548323028e2f74327810b0bb6419411f85b0828f01e40df8edb15d903c606e80790032145c03284a501e2051c0c1817d89ee078424780f302f90786614840b184d060e14b84f706f20c8c0608f0b082e323473a87a082fb187c61e414789ee411c7968131013a418c82f86470ba212c438c905a8213089414b8379064610f420b84b90f3a191c3aa91390aa503c606e80790032145c03280f102122ea40798bb0821304240a883f709262f0a084cbe30d4a2f3a078c4a509ee037403c8019208e418c098864709621f643e887110fee12e42968493174d037603c8eff0bd20ee419d84e103c20d4c1b182b10dd901e6199841f01ce1384275815702a6007427787470041015e3af82cc806f0e941d38a7a805300a401b805721fa03741c68079003203c40ba819f034228744ff89e1141a08941d4882b060628aa078c03701ba0e340148ab51352056c88580f081bb015c806814b1ed6036401b80291b9601e400c80dd033e068409b80050a2a1294058807f1056044451140dd80f2006402b900d02963dac06c80370052372c06e882b0206145408889a7019a2aea06ed00d029643f4049844101ba04240f740dd8a2a41e43f2870b0f0e1fe43f6852d2442268a03fc5150222282a03cc057229a469c0f74057806e015c1c6802900f2067c50e80a7145a372c12e842f00fe28ac0ff85db030501fe02b8029006e0e3403c819f034220ac5064079956a2b144d4815b00f23adc53940798762442c5614057806e015c0148dcb100e06840cf803b082627244f68a0b0a32098c39987f701b9015e01b802900f2051c00c807f02fa001455b8acb093a146402b417d8826268c52c8eb714d9051e01b807f02060ec4049407f8052372c01b80790a2e201c01d807f094a034c20989a314b206c434e80a3085e045c296817d0cd6198c3fa907302b21dec3ca80d90a5e120c1288cd480ff2a0c54f89a7092e05444158aba80f300dc1e184130a321a7401b81a30052269c01d83c303ca372c11983f7091e10bc4d781170a5a05f43fa907302b21dec38380d90dea120c25f8d1a806f00a46e5803706da3dac06f8079028e06840d5900d02a643f403f8019070605d4806814b1ed6036429086a100762dac5dc8c15014e089415483a90606316437583b50256035c85384370bfe19847f782e109e61f1c3e486b50e6647c43c081811b8e0b1418341ab80fe312a0a3c079006e0db400c90fd00522ad452f8a731526051c03f8aa0828f0e0414b8323031a0af43758ac280f300dc7b580d906da00a46e580790342051c0d5807f03b300645b6826310861cc462f877b05c21bac86741ab80fe31320a3c36d201a3dac0a580d90a2a044487e900d00fe006409b84a5016205d40a58c1316d22edc62882a907521ba4853866120f21f748f881651a1101e601b836d003243f40148dcb00f229d454a8a61028e01fc551414787020a5c1918f0b057a1bac56440798a2e40340a58f6b01b243f403c811100fe2a7a03cd00d02963dac06c80790223123c217852d0fea1dec3ed8485225641e203cc01906f229c452e8a91052e0c8c78582bd0dd62aea01bc029006e01e40d0811118aa31f45c080f310563242088c079034200dc0148dcb01f204144038515091e187c2968bb90fea01444228f78820b201c62540f9900e316a03cc037158a2afc0148ab51b9601e2060c3230e8901e624785190c3e14b453987f500a2211420440378052372c01b81a1100e01e407c851900762fbc6268b6d0182098a07cc03b18a62dcc5fa82630a2e0306399848f0fee14b203cc07901f200ec060869d0a2a0414321861e820b2edc0128b3e81f300ec060869d0a2a107c028814b0356304c0128b5a8183145400c805103a22f9203cc5150076314c5b98bf504c61ccc3fb8567189100de403803680af05444158ac8806f00a46e5805700f241cc06c803715962adc1f08a74806f41cc06c8eff0a26056401d80370182044407c8105044a181c1f0865f052e2a7a082c48f14e103e634e82f10a5a05443fa81170cc6187c3bd8a7114f2120c21787070dea10141288d1a81832af4247842f0a5a1fd43bd80f9080a2aca03cc0291b96015c082803b006e01e428b81110836051c060411194ba0f8c52940c1818204420a3c79b108a11c43038a748223187c53a40798a2e00ec03c8036820b00ec01b851500f21a5442788510fae1e8c29680c1091e2972060c48f070229c454f8a91052e0c8c7c04079957a299c54d8aa914f60c8c2478105082d015e0148dcb06a2039c028851700ae2adc2478119013a14b40ec8aac80af145c6e5811f0232122c04e852d0fea1fdc42287bb00ae09c454881bd151d015e55e81bd156500de54180191516014454386a514f900a601d802909fa13dc293922b14be00dc92a882b02b500de27e84f7150a48ac01b830b158900de91580371056168a01bc4f709fa0e9c02b8a93006e2afa02bc4cf20e6014406c854d022100de26982a9064606bc7d681110296) (ReplayFast.packedGroup 6 0x74803801106ee03e408490d90336049c09180f316bd049e0798b6a82470c8c0c68adc822300a403190fd00fa01fc03c8019201a054c7b5803d078214848ab801106ee03e45bc8c23024e06aa084cb8518b2049c61740f98052018c03c85bd00fa01fc5a18bc901e62f5a03fc0b50052018c03e900d02963dac06c90fd0b7a0b7c07c823300fe0064084851509ee125c08881228213145400c84f7092e04440a88bce80ff00a403180f904660b7c80690fd016a01f40a58f6b01b216f428a801909ee01fc0848111144627f490e8f0a821309ec4f340f98052018c2de90fd00fa02d400c82df01f204241e0852122ae40340a98f6b007a00441bb851702ce0fdc0a8849318d5059e62f8c351716049e19182970dde0af2084cbcb07ee2f7207cc1090a2a00a4031900d02a63dac01e8083078214848ab801d05be02d400c84f700fa052c06c90fd0b7a044407c812389ee14b40a887ff16fa314461387a30245042628a802900c640340a98f6b007a020c1e0852122ae007405a801909ee01f40a580d90b7a044428a8bcf02a203e62458120816b42ac031407d80ca0414093407783462ee2031c0f900c600a403b807d01a2068c05a40f980c600a403e80d10346316a031c02900ee006403e8063145a27344f086fd0c0e21343b280d1141a08cc1d68381052e03047e491f913fd02d65dc8eb716d501de07c849700fa00a40828063046600ec05889b5016a01dc066838501e2042428b852c828f442c5af41098fea1fdc422883904e21ac461185db16bd01de07c806300fa00a401d80b10466041424b89b50a2e03c403b840681f3018c03e8029020a00ec05880b50466273450e8a2b03fe20dc42280f107ad03364f88b5117f6442c60340b5945a325c5c3910b190502c608283bd0d3e411c28783d9073e04f4870822f03b501f60318029019a02c407c81090466051c24b80190a3213dc29681510fea211413881671dfe05641dc90730676138416590df1dc60d8c05a807d0631059e5d8817d16c5051e00c814703060ee42ce856502cd04260bf802900c608cc8238131019a125c252851909ee04220bfc02900c602c4236823320e6411c09880f9019a129427b81ef02cf177c138860108e103e605880cd00c603e40148233077a13dc0a380f10346059c28c81b102fd03c677f8159067603c42708141236a061a0a3c147091e124c50b4147828e146427b852d02a2288c35681171dfe0564839833b0cc213847e390de828f00ec4e289ef01e627da07cc029208e42040b280f88163051c01480cd00c608cc0da80b101a2041400c8497016b146427b81510c4102c606881050032060c0da84a5142602c409880b4836b068c01d8fdb094a041400c85190306078405a81310162274c14b82250c0e03040da91f9140902d60828ef90a1a31a40c480b506c2097c0c9914f00be05cc1a6833c83c300640c1849313b9060e28c84f702a2187c4f34147835a00a2082cef901f2054c223825e81f30ef430a8197027a013c2748284819b03e40668063005208cc28a81050032051c27b855f0a5a05443fb8a39172632343dd80a3037a31ea0a3c02900c6033411990470262129428a84f70abe042629681e10fed0416252851509ee157c29687f70fa20cb4082815118ce0e4480f8b38820b00ec5ac8c0301e6303a07cc063046603340318029094a145427b855f0a5a1fdc3e880f902a20cb408240cd80c600a401d8517021203340d6851704660064252850d028e0544058849702623d4450a414781a2319a066c57906b228545fa80cd18cd042628b81ad020a03e40a884970926286a082c1a3147103e601d81a313f103c677f81590911018e078810900c6201c5b54063805203c4084814700ca060c07c8063020a07fc4038c58830700a40788109007620ac0df8edb1625051e03c880717710426078802901ba01e428b80650212051c4038b6c828f13dc00c814703060ecc3e281f883072dcc1f18b68821303c40148079003204240c1823f04a2102c4038c5e84a3201c630423f807620ac0fdc1bf1db62c520c1c079100e2eea084c4f701e200a406e80790032145c032803b0212060c0fd83b30f8a05f20fdcc1d07c6304a0c1c4f70a2e01940c181fb04e2212442788390fae14b424788070af907ee0fd80f30427201c63341fb900e314a0c1c4a509ee145c03290471e5a20ac098809d030609c40f7c84903c31f4418e418398a6123c151852c821303c401480dd00f200640328109174a2ea41d987c507ee2ec2084c0f1005201e4032880717821a945db40f18052037403c801900ca0de45d980f102122e1c5a18b8116f22d7c37e866b07c20aa419180c11096099c909410981ba01e400c8065021230ac5e98c7d064607840c68c908213037403c801900ca07bc08481831862308c2088c2e83070a5c1bc83230182325c0c68c828213089414b807901ba00641bc90471e5a04c404e8109030630c20f7cbb317b22eac138866b05520c8c425878115d60c140f1819a81e300a403c8019007603c40f78b8d168a1bf442488391cae2e2c0df8edb15bd07be27b80dd00f2006428b8065028e07bc0fcc4f703f21bf430f8849091e20e472b8b7c83f32e4c1fb8b7e83df019428b80dd03f201e400c90471e5a04c404e81ee83f32d941f18b5c83df00ec0df81ef1db6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3406c8f7e81e706940ba808d01fa1b7407985550bf20e7413e85f304d6049c0a086470caa060c2708383044608b40a785b70c5a17fc12c84a5026e155c3ec873b0e2208f404e81e703760b44167832105521d9c580425998b6096477f8c1481e7099c0d2404b834a023407e86dd0096099c044834d01e616fc17c921484cf03f40ba80390b462c4c0e98267050b2da40fc8b7284cf12940138b11048305d40fc402797ea314c09b83ef004e098a0e9c515187e110c5f48c490d3a00920d2c52b0072168c04680fd01de1b7454f8aa115522a741f781f9080a06943a0881103a6290c0cd8edb1ff20fac6b541d3894a0fbc13e8647048212b2025c555009503760e985aa811b03f401c8401034203f401c80dd0942099c15c808d0031099e36e80c30742016c06180450509037607e85af0072100427e81750a2a14ac06e82b9068a049c00c83f10d2210bc25280a708060a4491c840507de35b426640dd81fa16ac07e803908020fc409b84a50b5e13f40ba8515085e100c06e81f918cd09762528405037a0cac90b40fd84ba099c185803905661acc8d386dd0a560f340d083c50a2a0064806814b1ed6036406b85ff214e198414787ed14ae2a445358225085e03f2147c7830f0a1c343f1917085170d54853425d84ce0c2c12e4285894202240b7834d05f9099e36e8f0700721b7413342759e42103c035811884cf006405d81bf85720bea031c32304cd00e601c882b04ea00e403c806300b3411c09e90810032016437186dd042a0c04287826b1eba1744323904b037e3b6c5978b0d208e04c4796809d0cd9018e01c86dd0602491482381311e5a02747ae85d1042a191c03c8063176e08363348bb880c700e4823813d2102016436e83011e5a04c404e850f04d6412c0df821504ea3d742e886470d4e3b6c321828500c616a460a820d08950a169228b11163609ee33482bf188109d601c86dd2411099e1bc8f2d208e02740988588847719ec25c40fd81ae3dac2ff86c481bb1a6c3278d2080730194056809b0072099c37186e5191a201c20183f107de129460784990afe01e411d85150d220a5c2178405024a037461e832301f9049604e81251a7234ec26640fd84ea09ec1fa80fd051909ee71a816b1d3909d640386ff04e9099e403803904ce0c9c02d42759db6016a133c0ad100e00e420185ab190216bc03c80dd01360fc434884a507de099c6338bbf057e306a133c64f0bc500e601c8266836b1b9428a81b484cf099c37280790a2a1b74854900d214e026c7b585ff0296198406c81b5836a0f141e68275080a131c837848684eb31bc5e38b7704df10bc2da426785be097636e90a9201a429c7b585ff0296198406c82518c86145412887e10e1a0b842438405187d094628a84c720f21014620424187de10143e787d50ef61edc3df83170856114c41d423f89ae12020ffc42f0e0e1ee433b41f9894a10bc28a869d0f221f1c3ee84a5062e1014361921683df3eec52741e99f760a2a0f0c20b051d0756377870106e107164038036836b123c2498c6e81171554008404b873a1bd489b85f3058e09f42fc91670c6a3ffc8d585b70b1d00de00885dd002202ec0a38011018606d404581e90022049c0b8804b006d05c620d8bc107523072025c6430706145c27e81750a5a1fd43ff88450ef607840b88bc118ce30746248c610d360aa4025831704de1e5a0b8c51708e21b3419486fd0cd62e92045c1e900221bd413584e102e21bd4008851705c607140cd85bf03aa3fe40458c4883ab00dc27e819b0b7e3fe40458c3f07c62ed20e2c6f505c609ac270827d0caa17e40a0836b045a065c0a78e350b6e022c58741718112020c0a0836b045605c20dac1b503d2145c008864320e603640e281d502a2049a0f4c1a1006d06d616480108037006c0da41e18da6314a025c48300960b820eacc5b17720f8462541c598ce2efc1f08c50806f004404d8036836b0d0409f8664806f004401b80bb86e23dac80680e301be17bc0a9825f0176075201bc1b5006e201c00881c501120d3c0cd8163069a109c2df80c31ff20ff491781e103b62aa41848a6c83c300dc00881c5069e030c91781b50a2e2acc53783e31555076e12183c70005071652280370022049c5278111149106d62ee8010806f201c00885f30aaa3af437a8dcb0a2e00dc044916703360d342df848b1ff21754559861f14dd00de28b80110be60e7437a86b90caa17e475e8dcb226e15540a0822d029e16dc31a862d091617fc01b8a51075a090201bca6d14f600dc12041118a2e0442059d0af016506ae05681e883070dbc2b5417fa49a186a07cc4f901f1048e1bc812282fb01443ab416780322e7a0a3c2b9003105061ce91dc806300c40e241278bba0062091c3a324a5044624981508213184c1a486ef055615bc20a40f98a2e3992079c6f50a7103362c690a6818305648d740b585520c8c7d6407f833e06844f64077834248d2031cc131056309a01dc1a1159500a61bc80c0802300ec0148063002201f403f90fd016a03e416f80cd01e601dc09383850646063437789cd05360af203bc07713c103e62de8bd7170a0e0416f810881e7051c4ff40cd943a068c625403b802201fc014806300fa16f401d80cc8023044401480630b7a43f403f8079003240340a98f6b007a05041e0852122ae) (ReplayFast.packedGroup 6 0xc36e8f5d0ba208543238205060211b407e852b0a5200ac839809302e201e415480c5019609ec10640cb8d3a2edc5b4838101c103165e08b7302fe314c112838104ee092a03ccba518262d6c8f98c1c80e7012c02c82b9040a000c058804b00b2081401580fd00061a040578f2d013a411c09886dd1eba174410a8647060211b429480cb20e6024c03c84a5011a12c42ae8a0a80b303f4025802b00060f440d1805901e208dc082809301e61a4407280a300e6319c33583f104ba100a039c00301fa00ac1e8804b00b208dc348810501ca028c217852b20ca193c1f8406b8c0e47443e58fc280b300ac00180fd0096016477080e507e2024c2c3852b05721b7402d85bf069a100c01d84a307f60c3a02cc02b01fa031400183d1034614ac348838105320894035817101e60aa4039869d01b6181c02c4073800601cc0814109818e062a039c0030056012c07e80c50d220f4414c806b01e6068c63382250a5214ac1c083f10c9e45a4072850d00b60d342df82d50d360ae436e84a5080600ec08487290ea61f3c25884ad02620fb40c3809d021e091c160807282131dec13284dd0a5d01ae01580fd018a1a44112800307a20a641c081a30a560cec8398159077203640848c670d3a0eb41e986c30cc218a4035410981fa00ac00183d11dfe13840259073002e024c1dc815906761a4406285250a5243a407283f1094a193c0848403080a044c1b18dbb0632031c3308c69242e04c48b087dc822712940c4818b0262031c25880670f9e0c6c3ed8596821303f4015805a81fb0344025c02b00061b7407e804b0212104c37181130236067c52c85f31332128c8b3411b822600ac001810908261a7407e85290dba03043408175070615541ce827d0be609ac04980cb0c8e13840578eff026e129403c84b10f9e1f64132873b04463ba40c041138056000c08484130dc6012c089819f153e028c08d8093024a2a34335815b04ba2692092c0030272266208dc113009600ac001810908261b8c0cf8a9f23e629b2089c02b0006042420980c10dc6012c505869d0a4a02bc0128092821320ac07e404b81fa00ac00186dd072617ec20986e3009629640cf89c880971b7407e81b700560e4c32a85f7000617c435e83610126104c37183630212067c02582d322462662025c5fb14da3efc11280db07a619843358a8d02ee0cec0ac804a821303f4015839300061b742f886bd06c2024c209869d0bf606dc32383770a16149429482b9018202bc0ba8137094a12c43e787d90f2a1cec2168181013a11a41f589a50a6a01042028e33048a392207ec02b0006201c1e8819f080103ce31b86e30dca30f2072c5af0dc6314c3728c8c81c3181c03540cb8006050a060c0030d0a26c2057c003141a1b8c51640798006281c37189fa809f0e6c8ab8587009e0fe2015c80700560dc42f586dd0616000c03c408da0c6191c031407986e216ec251863480d7036c112829900b315dc26a402b8dba000c15c802b0072040c1b890fd214e035c414900d1ed619842ff85ad0296036409583a100fa06d4128403b881a1c942a4853e80730efc85086130832448c33881eb094600e2015c02b000601f44cc402b8006266400182b90a561a8436e8f0706e20f048068543077603041ba839b13660b9401383cb136e2b945888b1921d22b5a013c4a31d05000e403806b00b200ac00186e3004e039401d402b800601ac03c808c8007009c00180cb00562fba001c0590196155413982b900f201ac0138c61189a2db4551869d00a2305c05783ab03363b6c2df8089091e3fe41f58c551886111410782390005032e03580270d8101e603c8058811b06842004059804e016425086dd00d602342f89167060202bc371803a815f009c58a4059804e01ac05786e3011a016401d40af804e2eec0358c61075a1a740a38bef189a023436e852b015e20941ce827d0be609ac551864709c23154621817507063bfc09b83ef182e12cc15487cf044e1f52057cb6d177631841d6869d028e2fbc83a8329085e02bc24690731546315406c80cb04c502be0a38bef16da2eec1128c1703f62a8c2228c54811b038436086e3193901ae8558019004e1a8436e80bb00e243f429090a701ae3dac80688290cc217fc06c859b0296054c0cd8fef09e601ac0d08c4d03b23152035c5250a5601ac2878aa314ea298455b844f023609ba035c06b186a1b9460b406b962a1b943f68c870f061c34170404b86320c6c1b181f707b500e676e8349021208c42df8674804f201c046802700570ae41248018804f009c37180fd0072145436e85290a560f340d083cb158a129401584a115662af4217840507de0494528834d04ea3a02015ca51069a00aa020c40f1c6a01ac0c940278dba0234013850b0be21adc250803904e6459c52185a30a2a2c4c25281750c8e14ac00c81370aae1f3c3ec873b047a027423284670a6a10b46808794804f023407e86dd034a012c079808903363b6c2df81e3004e17e41ce827d0be609ac0b186550c5a13840ee822d04b602bc089825f0329009e0ba852b0072168c36e812703a60a1425281750a2a1b74013824117d610140a08041176d050611283ad035e181c609907301b2121c108827e824f316c5f68b6b189631040938bb90083039c19980410231049e11283ad035e181c60a831720e6)) (q (ReplayFast.packedGroup 6 0x41cc0ac83b900f1022e0018019006e01ac0408eff09c20cec8398159077200ac14d90df05960d8c14690a5063204c40f18661011602f43708c8b21d22e42045c00310463252040ceff09c241cc00b8ee11dbe0b6403380af0cf219fc34184a30b8501ae001802b006e006415c86a100fa43f48068f6b0a420f0485483710dde052c0a980d90bfe166c2a190a7094e198402784f309ea01ac63f90e9170501ae001829b074a1a6c252864f00d608948b48331029a3092035c00305360e945b08b7b0fda146c373842f0f0a0d6c3c94063800630944188b608057000c01b83a50032018c51b80030dc21bf442488390055018e00182b90d4201f487e900d0a420f043778a211406052c85382a9064619840278a29060e274432782c30efd00de00180d100320ae4508803718ca018c60c866b00d62dbc14c82250b9101ae0018ee100d6313a031c00301a20ae400c8a11006e31941dc815920e63bfc19d80d909c2018c5b78299044a0f4c3308079815e0c6403383631f6e062a031c00307363b840c48c4f18ae04c428291d1094a193c8b087c6806f000c06886a100fa43f429083c10dde313c85390e9009e2dba015ce5714510066001802b00322f7c8238f2d02622f5404e882b177a06b4102906320be2f3423686470ba213fc8398ed304762eba015c003003200ac14d806300f2327c0408b8f044a022c28680db07a619843358c390772056419d80af0632055403380368117000c00c802b00c601e414d8c9f01022e3c8f98c888103000c28e869d1dc2322464984a509fe47448c2842f0f8e0d6c3c8407980060a6c34f850f073e411c796813d035a418c82f820521be195404a9073094e13cc289807900fe30940468b7a80ff000c30391f3230a10bc5c18b6106b613fc17f4079800608145c8808d187501de15d8c2480c7000c00c802b05360e9415c86a100fa43f42de85210782322485486ef0bfe1b5c373804f044a2e3a015c0030056018c0688c6280c7000c4158c65035a081402ccc4f23e62dba015c00305be16f46314019800627940018a351056284400190810572418c82f8209040a191c32c905d0bc22744015801880ab04c41608295030d01360018b08809702040fa91e08057000c02589bc8033018c5014011844a0f4a001c055009a068c00181c5034201644d7802b13620044002801900ee267c07b89a10956213c3eb80f90192269a03bc055009a068c00181c5034226a402a8003038a01340d181a100b226bc1e1811113490166001808b0031015602c801980f2000c0e2804d0346068403b80550032267437e88491072395c4d4407980aa006402681a3000607140088ee100f227841fb89de80f3000c0088ee100ee015427d804d03460714002851500f20f8c50e4079800601dc02a840b003101de02a8019009a068c00181c5002200140d0802b13623b84516855f011d015602681a30006071400880050a2a068402a807724aa26bc4ce839d22820f8c4d3407780aa01340d18003038a004400285151dc2081491e89e707c6288a02ac04d0346000c0e28011034200ac51c8205136101364038003002201340cf81c5000a14540bd802b0826015403c80f700ee0744506405580060714026819f000a01542a58a0c80ab000c008805500320e3c0018011009a067c0e2855514250156403804d033e000c0e28011000a13f40bd802b1426104c37a8a0d04d609f409b84a509c2191c2588eff0f9e454403b404d900e013402a8003038a268c0ad8003038a013402a89a3092e00ac55486a70022040c047811714fe19ac07b8a8c80ab000c00882370006004477081c50d4e040c03f80c1003206c402a808f0576312a060c02b18b6314c00c849d011d01fe00180111dc2071435381030a2a13ec0158a1514160f8c4ed404d809a030403f80cb105603040018011009a01fc062855514d9031600180c1009a146424b80cf099e187a03fc07f100e000c0088ee1136a14646288059093a1882060c0c1018a032e0f78aa6818b20ac0608003038a268a060c0d100fe000c0e28a1280b3000c11b8010809b00ac02c80ef0182104c56886f900990306015807f0425016602c802b147220ac50a404784520e5402383e704a9015602a8bbf011e2ee2057c1590b6501fe0018205002100ae855802b003101e603f81e4806f0d8c084402b9ed601e40158003002200dc87e90a906e206442d68998811f1454001815080f3000c0e283c10a420ae43508003002208dc0c74073819a096a02cc0030389013600191cd002100ae001804d0021000e039802b0346000a015c0c520960162001c6dd018a0164015807900e6023c001819f14b1000e36e80c500b20d5c039808f000602bc54f8aa101460d140e180930cc2097454e40af833e01ca03cc27d0be60b5c25d402b8056006202cc02b00b2031400c855500e6000c058819f00f101ce0628059011e000c03991432096030405780930342023c06081750006495450a8a0b03f22822062c08f00b200ac00c83bd01ba000c1e8852b033e1004049846b1e120394270824f07e210bc0cc814b01b23c04202840280f3023c0158a7f0dc62a2a039c08f0056000c4f686e313f1016601586dd1e0e0062025c5b9069a07dc134831b02d20872015c04b0572000c02c8205016201cc0d1804b00b23cb404e90470262) (ReplayFast.packedGroup 6 0x11405b808f0cae0bbc188408fa4960bb40b0819280bf007c0e380ef068216fc0b190710ff6006c0ef804502d21a1c925819280a3000c567819d18c901162c9911f1e31007e077802c801b000c01e8c5d0006002c6318bf1154a01142ee841f01ce0d440068b6f02a6046400f8c4f1086315a022c003177a000c02880c3189e011460c800b00be319430382531889014600180451832002c5f88aa502ea2dbc0d7805f18c901160018bf1154a41cc87e8eff00a203646328513177a181c62b843f189e000c00582f70742000c0228b1681170a5c7f8403d800600f4005805f8dde02ec17d403d8006002c02f803d1912000c00580c30742022c59a403d80be000c005808f007a322c06183a101162cda01ec6e1016202f406081370c9e395c41e88410eea1c3c25c823d013a02cc2508121023a020c1a8803d009a0cec15887668167000c0598c248183000c59840bd800602241a68edb033616fc7fc8feb03b631d42a58c728163000c0058ab901860e840458094811f000c0058bff01860e8457d808b8186128418a405f8006002c02f8c0b159a327c001800b1932324c252869d0a0e05d428e842f004a1f9c5c7870d0bba2f7c303831718ed017e00185050d3610e405880b32416017c0478c3b159e326c64a82a902ea022a02fc0030dc2023c04a805f191e0adc619405f8dc2017a059c5e920e60cec0ac80510ece037c1588021251e020c0b9870300e6076c3419085015d02c600185050d3610e4044834d1db6066c2df86ff1ff2076c63a8bf918f22abc63986e102ea10bc38e8e56812b000c526408f80062bea046c1750a0e07fa045c42f0e0e1dc429b4081800606e203fcde101ea38aa03ec00321cd01ae035807980064392039c003164501ae0018a1113a20a5c4f2406780062cd2031c003162d00de00189bc805b08cc00cc02700320d1401b802d08d63c2427083bd03320d7432e86870d160b4c188402d868a0abc893402780060064013834b17e2018c8558c0d0dc200b46054063804e006400189f5046e04140588b5517fe442c605402780320d2c013405f80060e145848b3100722cda02ac00316122cdc3898b2a8073193c2808058804f000c00c80270d360e1402f805500c61b8401c80372156471c61d8b91020a0aa414e8c8b0a0a176c05190d3085e12448be87b906b61c1c64a40398006017c01380630dc200e400c406380aa017c013801900c6041400182372156019c6128c8b16f60a74014406780060e14282910b16c22e4402c864f1705018e0018055004e0064501803713a2018c0828a2080c7000c3898039946e1bbc01c89bc80bf000c0138019142200dc5b7805f020a313a02fc0032212193c62b405581e2006201dc0030a3a315c2528c45080a109436184c0806f08dc00c40278006006401d8037146a03c461c8323046e04145c78c89053a124459a8019020a0d34013403b800600640168c62806f0064016c237016100660018019005a059c1a2904b08d63c245ef8bcd09c213d477f81ab016644145d78bbd168e2f8433590dd06fe176c28e86e124221b32016c807005a00dc1a2846b202602cc784809d09c213d4882803b009e015402f8647227a194202fc37f0536019c370806300b3454c3574055800611ac02c8c64809f000c5088a371442274437087088077000c235904b146a32245c791f3193d00de001802d003227d45f88037181a00ec60586e1009e3adc5aa404f80063b8415d8bfe8077000c00c802d006e303428e89f517e20a6c10281ad00fe2ffa01bc00313ea16f403e803718162ffc8748b54805b179400180191dfe43f403c84e10cc23c245f883a5000627d4606851d01b6181c368884d0eca1c3419891d123fa2d52015c00318c6412c5f840198006006401580d1177a00b45d7803b17c21b8413888491072395c5ea403b800600ac0688bbd005a0ae44f28019006e2d1c5ea8003053a1a6c327850100fa2f348b4880506b61c7a01bd00d02a6055c1e085210d420e6c2c3804f0af60b64039402d800600ac0688bbd003243f477f8be10a261b8403c8bd50cc2496c72b402b8006006401b802b053601ac02a802d192a30b43708028805b000c0168055006e00ac14d801900761474370802916c2036c38d403b8006006401b802b00d60154016864f01023be4280829b074a03441c286a70d360ae439c8c3b1722042c15480db044a016c36e834d0b7e00ec63c84051eca38bc7538131002e3fd4634824300be031a040c29b00ce1b84014806280cf000c645917f172100b6001805500d600dc015801907363b8403386e11876322c64a85050c9e0204016815702a60b640b2818481031294045402d8006006403580370056015477080670dc232543278c8b0a0a30ec27184e109ca139c0ca80170276065425282b9005a0204146402d85b200b402f817281170e6c0c48081826212e403bc7790f8212c2033c0030536019c0148f0b1929019e001807718750156001806b006e00ac14d801902b241cc77f80d9002e138427585130102022c03c8661063e01543708c95094a193c28080671f6e0a34234813107da31e425a84050b09019e0018c951dfe144c270833b02b2019c852836303da044a02ac00300aa325438d8b8280ab000c1d2810b1cae20dc41f88450eb23abc5c88055017901e677f84e10676))) (q (q (ReplayFast.packedGroup 6 0x2c08280db028e04dc09e86f5036e06d40698205006e0d3470087030141036e37a800b226e0d5c1a2813d034606d406982052472028605983ef1c2901f603e806280f30284102812e80ef007408c403b86de0a02004c1b9005a044c01d8009034d00ee85580cf0286067c0aa864f0a1205d40bf83850d3601640a68127013e08f439888450ef61f6c3838fc308f600ea004c13900c5000601684e100023bfc0d3400180121b740aa81130a22067c27a817f094a0004190834502860aa409b864f00ee14da000c1b905e205fc09980e501b6018c010812700f2027c09a83712152429c80685ff0cc2052c2688001028504d6067866b002104ce27083bd0332065c0a983d500c616fc10c808703220be422c91228023033c072806301b600840938079002100260dc802d022605540cf8009013e0534093400989c213d40bf84a51dfe069c1c5817502b6146c10880cf04e219ac02c8849109619243268733107210a438581810d6210c42e2813502660024260421182fe1bbc17583c10516440c0a784051c4105360108062829305347a38148841f03bc106c02d03d9082e00c8092840b028c0da80a70209028e051809f0219080610080e5075a033a100c3a7074a0312050c0a10146045a0fdc69d0d36032a0ecc1d9006d02060408126838307040dd41f9870605d4112809f0a621cc411e41f58dc202f20f7c395055e195c1744115822a3daa0b0c66b008901d6202818680a7014c03a4001800244d2098c131001604f2000d00d078205140b083e9077620a4000821683db018c0ce8094836706241f781b28383044c37081108093158c14b81c1009107ae27f859083cb147c38d400380060802005c00300150786001872c83bb000c90541d9800643520e9c0031405074600189e48397000c5a341c580062f7a0ddc003159906e60018a10836b000c51041b38006323a0d8c003152d06be0018c248357000c61041a7800630620d2c00318e5068e0018a288343000c616419f8006315a0cac00317a9063e0018c948317000c5c44189800631d20c3c003158d06160018c8482ff000c62e4171800632620b6c0031935059e00181a682b7000c4a141558006318a0a8c003189d053e0018c44829b000c5aa414980062ffa0a3c00313e9050e0018bf08283000c606413d8006274209dc00316c104c60018b8e825f000c5bd412780062dba092c003170504860018b32823b000c577411b80062b8208bc00314c5044e0018aa48223000c567410f80062aba086c0031571042e0018a888213000c5604105800626b207ec003166d03e60018b2a81eb000c51a40f380062f32078c00314ed03960018bbc81bb000c63b40cf80063192066c0031915032e0018c9e818f000c51b40c580062f82061c003172102f60018c78816b000c63640b380062862057c00317f102460018bc480ff000c5ba40458a361b44425884d0e161c3411f84c08073000c5088a03064627d201ac269015d0086403801f004217bc059837100a1008601c834d00fe16fc2e38163100e007c0228021006a02441928050808b03bc03f80170073000c0b1801f100e0114047807f01de0ef407483d50aaa0fa485681390126097c02f85c100a202740cb8039016613a45528509016a0d8c15a8f1d0ac2053c7d582d30a8902d6001816301d2097c1ea85bf025e315c32780590dba18b4144816d23c100d6001801f100e02c4077807f02c60d342df85c7016602d402f803901b2011400b80ed0c0e00d4048836303ce024c05b809d1f8621343868425188902de1a68159214a082c8ff40b5873a155405a403981660d3403f85bf0b8e058c077803906c20ef405ac017006900e600f80b306ce0d3403f85bf0b8e058c4038045011e03bc049803906c60dbc01a82571ea6475c0a98017039605cc16981e08073000c370819d069a036401c80b1053609e401481e3214a2a5a01cc0030dc20de40ce8139013a00e456040b380061a740b1801f100e0114047807f0ba217cc2fa805f0b8202cc05a80b1016e06741e582bb157102de0018939154a313c050855b23a102d600185f50ba2007c4038045011e03bc09c8093013a0c8c5528c4f18ae12440468c448167000c49c80ef1f5617441a680b5033a02dc1d380b3152e06cc53b40b78dc21ac441b884501de1bda05ac00301de2a9462780a11c1204342518e1681670a6c6dc40b180062ef40ce8a76813b000c54b819d1831023e001920480ff058c001808f01de201c0498f6b20e6011400f80510a3a0d342df809d18322fc41d5866b00fe1b7437a86cd00be212441c8e5718ad01fe00180ef100e024c00f8051183219ac0228bf1154a01fc080810701f602c46e9816d18ae04dc71340b18006007c55280ef012619f462b827d094a08f402f87350c9e1f4c2ab407f800603bc4038093003e014460c866b008a2fc455285bf0162017c059800317e2315c09b864f0cfa38e40b6807e8167000c71680f518ae378c09b816d1c7502c60018bf1154a3af42f9839d04fa096c3168c570caa475409b913b029238ea04ec0031ed6067454b8a890cd60c8c04e86dd0dc20f345668e850be609f431d913b0c59027600180b50052052c14d8193077a29da047c36b04560c3202fc0032405011600f81c7068203bc02f910f0b7e058c83887fb0036077c0108f191dce) (ReplayFast.packedGroup 6 0x5ca034c3bd032e201c09c84ed09c203bc04b807d183e00242f984bb00d2194a051c29d033a025c050c021022d021e0438062812f067400f8094812300e40b0408b8bb6141404590c100e9023675b811081170e1c80e405580aa048203bc84500ed01fe0f2874504da013e28d86070cd6013a03bc6fd022101d605385db089901ce1068004802b108400a406d815a082a01ec3c3007901a61b1818280bb147417f4059877205da025c5010a120422001c003023500fe24a8014806b03bc01f80350032040a01fc34501de005403480d324723a6401f804309360fbc2518e1a808f0e6c12d403b801600d201cc405002900de0f4800b01ce3dac0fd83bd0332138401b8039040e41cc1a880db1e1200ac08f816f002a122c01d817f024e044c0a885db011a067a01dc41f01ce38d400a83510232047c8398039006e036c2c585bf03b500e620f80e706a2054c0ab8077001900de01b841f01ce054c0ab83410e2a0074006403781ce41cc1a8841f0232054c0ab801d0266003201ac3990d3e00d419783b9219641cc0ac8097243e00ec07640358d4e00aa007c3ef0029001600780190009005e1e180f10222045c0e081e4802b201c0a7801501660674016810e802b005c1a2800b01ba0f0c0be81ab0312075c05e807504e2212441c80150bba036c073807f02de3d1c05a4015802e05f40d5818903ae02f4335809100e60d3c0cd8edb002a01fc7a78fb3052e16843038e9a802f02bc00580dd0786062401e80650136069405a807f0a021294327851b0bb6005c01a8d4b078e359c1a68072806b02946a283cd078e36f43448d62804f0b94414853b043e045431a401b8d4e00ac054800b0416006c005833b0bc217ac1dc8159006a156410181f70049006e82f86f5003602a431685bf0016009200dc6a7001600ac00d85b70b7e08240548025841e003a00dc6f50036009431a401b8d4e00ac05485eb0bc209a42f985f10172002c01286f50676024c34b80270caa006c00780d300d20fcc189806b1c1a384c7088e071c1e382402e841d10250096353802b004a1bd401b8f7506c60d8419d867d02b20c6201bc00b0945009630e86f50d4e1adc07f802a803719642d240178d3610bc6ff8804801f00941528105004a003c00b80c703720df405085090dc2011c1908039006e16fc0b1910f038e07bc3fd801b03be164c2e882dd0d6207cc0258836808f0414012800f002e031c0dc80a10dc2074c0518105004a003c00b80c703720284370850906fa074c1ca834500da0ef411490bb0192436c16980051e96016407580e90c8e491c023406d83721b8428483a306fa074437e884910a220e43d19147204e0f3c32385d10ae20762025c8450dfa074200bc01703e2074200bc26110520dc42d68036801f003c1648024801f02c4082802500da03d487e80c720e606e437080f702b214241dc81d1002e003c37e8849006e20e402591f5229e077c2e881e704b60d8c05b406d8986009601290ab03a243f40e983a9000a146c1e086ef0a421b5c33090a90bfe04f48068f6b02960364036916f034601ac36a406da1fa028435386ef025601b41d04025804a022c058c139006d022e04580c68147051c1548eeb0345022e40381b901421b840e9800504e202cc425870b0506068a02bc3bd032e185427482ac804b041409e838702ea00940da80570df601b67d8803680af031c0e883ad027a089428f869d037201ac04581d300da1b8437e884910a21c843d183cf05ea0bcc02b408b818e0eb4112869d01160a9c1b18721228221242ca80f481170cec0ac83b9044a031c28f90a50632078c33080578c0e013e1d681fd0da1009609e81050872029c0128807018e07441d6869d027a0e1c0ba81b900d6013c82d808b00561d4c839833b0772056402b4025818e147c34e813d0ba2176c07a86f52046051c0d18025000901e60f0815080eb07d40a7405f86fe0e24093402b8142017c015882b041d01b6015805f014203bc1c9820c808704240ce819e8057017c050802b072603bc37a81ad06ae3af48a0830b00da0ddc10080430916024c04e808f00a202c409a82a90d3a0674070811680871bd40db914106c217c4285843508c2119c0218ff480db17c437a85bf0bee06dc32a829e80d303bc03c402b80be00ac050403f82a20674086402b869a1bd41a380ef004201a4015819d005a045c0868109011e028c248842f09fe00fc81181c3012601442e8851d094a1c9408784a30d3a406403a8d8280571bd40778151028600ac089819f092200fc81181750a0e024c02885d1029e1a740ff406980420d341a380ef005a0274034815102260784093819f04c61cdc3df81bd029d01a607780d30646067408b829d0146382202fc0a101de201c105805e802b07340e3834101120054034806d22b60352050c0a1100e055407a81371db616fc0cd834d01123fe406e8feb03b504de050806682670d1406dc0ad0bba0d440738369023e04641b78365045e128417340a19056002c0dc81d30dea00b40508321007244dc1ab813d034648e40da80d3040a02cc1f78e1d0792382a050c00b03721bd4016810506fa05d41d180db028e0aa4050839d0be609f43598647018e068c34e8137039212e2050c00b0346002c0dc802d01b6051c0828503026e028432384b90ef21f0478980928143)) (q (ReplayFast.packedGroup 6 0x5c0ba893900be1a6c0a88079019e10bc2ed807b0a3e00dc83290190f86039431c873b0eba08940c0824d095200c200ac8070022003c25080070916005409381510a0a176c000819f009220ec3df883f096e01b401040158022001c005800f0002128437083cd0dba05b4025803900460d340014011802600aa007c4a1000e122c0008011002a00ac0078019019a04bc068806b02ea00dc07986fd109220e43178e990291006601b848b000e128400a802b001e004400080d100d610bc00d83ab005a072c00c80268037006c06185db006500b621785050dfa21243dd8075005d009e05381a8802b0cd4008400f827606840d78501001e0052008c0010942001c077848b006e0804008802d002600bc01380cd006a03ca013c5050bb6009a017c0c30276072c017818a805b03bc003800100220804250848b00360064009802d006b06140d7802f8c0e0242016c1b3001e049438981a080230044015402780be36da00acf470bb600ba003c037000e002c250848b01f204742178807017603f402d86070a3e1bf4426870d090200e40904007800e188c7d880070c3a02240cd834f0b42000400a811900c200341168046802b0d3c05f800c800f022485484a1004e3eec00385bf1db60d3c1a686ff002a00f402440078b7e3eec013800b0942122c190800720e200b401a803d813600f201ac1fb019e05440aa81430092067c0bf851f085e141472b8039094a20dc6b58794805b1b741e5862d02a205540a185d1085e0544024819f02fe193c25281ea800f109c37f83ff000e0882013cf211ff24782010c1410dc2050a00dc18f001e033200cc0f3001e0652009c1590032004c001802d01120cdc094401982fa3a640044013866a00340044011800a04c419a801102fa0032008c01b006e071400080cb0772000c068907302aa03640b8829703ca1b7419c8041004d00260088005003e00040218051000a007c0f6869d000a007c00b819d011e0084093809f047a1cc43af80130056027435383ab055200240fc80e48027005c0ce8021024e006409c916d01c900460028001005a005c028819d003201cc1a080110772004c896815922b2198407281e3104500460168073002e00140ce804f024e027c01a80190002014404e83ab00220ef4049806900a60ef40208039007e01147468e0d0bfe19fc22d912280a7010401c8e90802300b40028017033a000404980690021013e002802d004207b2025c40d1cb6166405540278072008e74083cb1d2500068068f6b100e009c002801f21fa00ac35380170a420f0437790ab214e3d5c09680990046067400040279ed6037c37790a7201a04b406b860b00161484350804b0dde000c01b852106e20ebc2df8026809701c41f240238d42148427940159bce3a7400a8e9e8007012c027802d00aa0d8c1cb8003006e03440328059006e002c0ee8056800700b402a8397009e012c01b800301de03440bd900d1ed6037c30190fd02ce01bc011808303ba1cfc38b816b1d02014c6eb4055809600b402a80ad02f10156016804b00aa013a02bc0f90236019c08e805b0319015685180370006002c06880fd0236019c08e805b044a10ec02a404f81a2018a025c09b005901260cf800f02a100ee00180628053002c00240178052002c00b811700d600ec05d81c0807700a401b80f1001606ec00b811700d6044c01d81110dfa212441c8049009e042c0af86470095013e014803701e200ec08886fd109220e400580770375012601d8111005200dc078860700d6044c00581bb03621bf404a804f00ae212441c8017022e012408580779cae0422024c5bf0572071c1a1910f230208847f185811d5a0124730404f8052005c08b806b02260c8c0274057805200dc078803b02221bf442887a3012a01ac0898017022e048c027c34f021500ee0148037002e045c87e81d506e220a408a85bb04360252014c005012a028400bc06b022608d401481b1009e042c01d805700ee3bfc197815920e6004c27480d9055a005c1ea8139028a05cc88b847e80ef01ac027810b0076015c0e08111037600a40d88235022600dc00b80f101b21bf40ae88492436043202bc02921fa06c2027c029036243f4035804f05720032027c06b0036044c0028029036208d483980d9002e04e40f6402985e200ac014800500d6044c01b80f1044a0a5c02b8323012a042c0eb819b0222078c027818680af01ac0898029000a00dc078829707460dec02b818d079e04343cd807100ed015e0358029000a00dc35382f1046a1b740e080d706e2183c2dd80570216073c04a405780d606fa014c09500d6044c14e86a700fa061c02b810b215601ac08981c10052044202bc06b030e0d0485585bf03820444138866b10961c2c14381870a36015c0a58f11021101f6078806b0d4e08d403e83a102f201ac043407d80d61a9c03e808783820232025c04b228d01f6806837102ca44d203dc505022610bc03a406f80de0f7403d402581de3eec4038024806b00d4002406b9f76025200cc807003203bc035802103b101a6067866b034d0066077806902b200ac3538103003205a40b5815302ae040407d8107100e42ac04e80a300a2103c3358009007237446fa8dcd07aa19f48c84069877a03bc0c980eb01d201a401586a70206006440380a30012015c1a2813f010e) (ReplayFast.packedGroup 3 0xe001400980030012201c000921501c64184044800d003a11d40a9834d02e50026000921501c6037c0448037068204fc0b9825f0ec645d40424003900e000c0038005006e047400480fd00160bdc07c8607085e004c026802b0006005c284817502420174060400b800e00a4001800900b603f40028037023a018c009804d0056005c1c581750076046c112807f024100260038005000200a40ea86ef03ae0bea003c007003e0092003c0ef0011000600a8017100e0044007800b0942001c24580010102006437083cd019a00dc21780c5044a022a00cc00b0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31139 : (runProg 6 (evenMask 217) (s31139,get4 s31139 0) p31139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h76 h79 h80 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,(R Z4843 u107 107),Z984,Z984⟩,⟨(R Z1763 u106 106),Z5623,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u39 Z2801 39),Z6906,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u76 Z175 76),Z4048,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1186,(R Z5117 u100 100),Z1186,Z1186⟩,⟨(R u39 Z1998 39),(R Z5800 u106 106),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3085 124),(R Z7634 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4379,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1380,(R Z5352 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2335 45),Z6203,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3319⟩,⟨⟨Z696,(R (R Z4675 u107 107) u112 112),Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5488 u106 106) u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,Z6568,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),(R Z4871 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,(R (R Z5667 u100 100) u112 112),Z1828,Z1828⟩,⟨(R u120 Z2872 120),Z7008,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z262,(R Z4167 u107 107),Z262,Z262⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5141 u106 106),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z5874,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7694,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4472,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,(R (R (R Z5376 u20 20) u100 100) u107 107),Z1413,Z1413⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6372,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3366⟩,⟨⟨(R u16 Z793 16),Z4756,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1552,Z5519,Z1552,Z1552⟩,⟨(R u113 Z2614 113),Z6617,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5076 u20 20),Z1108,Z1108⟩,⟨Z1940,(R (R Z5710 u100 100) u106 106),Z1940,Z1940⟩,⟨(R u113 Z2933 113),Z7242,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z288,(R Z4270 u20 20),Z288,Z288⟩,⟨Z1321,(R (R Z5173 u106 106) u112 112),Z1321,Z1321⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z496 76),(R Z4532 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1453 76),Z5422,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2507 113),(R Z6464 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3473⟩,⟨⟨(R Z905 u20 20),(R Z4798 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5541,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2681,Z6696,Z2681,Z2681⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z5096 u107 107),Z1148,Z1148⟩,⟨Z1971,(R Z5742 u107 107),Z1971,Z1971⟩,⟨Z2999,Z7518,Z2999,Z2999⟩⟩,⟨⟨Z329,(R Z4312 u20 20),Z329,Z329⟩,⟨Z1350,(R (R Z5322 u20 20) u112 112),Z1350,Z1350⟩,⟨(R u109 Z2313 109),Z6072,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3268⟩,⟨⟨(R u76 Z593 76),(R Z4599 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),(R Z5449 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z6512,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3538⟩,⟨⟨Z934,(R Z4819 u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5580 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2762 120),(R Z6826 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1017,(R Z4849 u100 100),Z1017,Z1017⟩,⟨(R u39 Z1783 39),(R (R Z5638 u107 107) u112 112),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2809 u56 56),(R Z6971 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z184 76),Z4132,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1193,(R Z5122 u112 112),Z1193,Z1193⟩,⟨(R u39 Z2003 39),(R Z5809 u112 112),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3091 124),(R Z7646 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4400 u107 107),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1388,(R (R Z5358 u20 20) u112 112),Z1388,Z1388⟩,⟨(R u45 Z2339 45),Z6231,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3326⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4691 u107 107),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5494 u107 107) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z4884 u106 106) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5679,Z1837,Z1837⟩,⟨(R u120 Z2880 120),Z7087,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z268,(R Z4172 u112 112),Z268,Z268⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z5942,Z2146,Z2146⟩,⟨Z3169,Z7704,Z3169,Z3169⟩⟩,⟨⟨(R u65 Z440 65),(R Z4487 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5383 u20 20) u106 106),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u16 Z2451 16),Z6420,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3392⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R Z4761 u106 106),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,Z6656,Z2628,Z2628⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,(R (R Z5081 u20 20) u106 106),Z1117,Z1117⟩,⟨Z1946,(R Z5716 u100 100),Z1946,Z1946⟩,⟨Z2952,Z7260,Z2952,Z2952⟩⟩,⟨⟨Z292,(R Z4277 u20 20),Z292,Z292⟩,⟨Z1328,(R Z5181 u107 107),Z1328,Z1328⟩,⟨Z2215,Z6016,Z2215,Z2215⟩,⟨Z3232,Z7786,Z3232,Z3232⟩⟩,⟨⟨(R Z510 u106 106),Z4547,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 Z1457 124),Z5430,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2512 113),(R Z6480 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z921,Z4802,Z921,Z921⟩,⟨Z1624,(R Z5552 u106 106),Z1624,Z1624⟩,⟨(R u113 Z2713 113),Z6712,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z5102,Z1155,Z1155⟩,⟨Z1975,(R (R Z5754 u100 100) u106 106),Z1975,Z1975⟩,⟨Z3017,Z7540,Z3017,Z3017⟩⟩,⟨⟨(R u79 Z340 79),Z4327,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R Z5331 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2318 109),Z6089,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4604 u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z6524,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3543⟩,⟨⟨(R Z959 u20 20),Z4825,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2770,Z6830,Z2770,Z2770⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z4854 u112 112),Z1025,Z1025⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5653 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2820 120),(R Z6976 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5129,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2034 39),(R (R Z5841 u106 106) u107 107),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7658 u88 88),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z380,Z4427,Z380,Z380⟩,⟨Z1402,(R Z5364 u20 20),Z1402,Z1402⟩,⟨(R (R Z2381 u106 106) u112 112),Z6260,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R u79 Z768 79),(R Z4707 u112 112),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1529 93),(R Z5502 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z4892 u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5692 u106 106),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7165,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z277,Z4187,Z277,Z277⟩,⟨(R u93 Z1292 93),(R Z5155 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z5964,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3182,Z7733,Z3182,Z3182⟩⟩,⟨⟨Z459,Z4507,Z459,Z459⟩,⟨(R u124 Z1443 124),(R (R (R Z5398 u20 20) u106 106) u112 112),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2492 49),Z6440,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4767,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5530,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6672,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,(R Z5087 u20 20),Z1138,Z1138⟩,⟨Z1950,Z5723,Z1950,Z1950⟩,⟨(R Z2968 u60 60),Z7285,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z296,(R (R Z4293 u20 20) u112 112),Z296,Z296⟩,⟨Z1333,Z5192,Z1333,Z1333⟩,⟨(R u45 Z2300 45),Z6028,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,Z7807,Z3237,Z3237⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4552,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1473 29),(R Z5436 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),(R Z6489 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨Z926,(R Z4808 u112 112),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5558,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,Z6739,Z2734,Z2734⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,Z5106,Z1165,Z1165⟩,⟨(R u39 Z1983 39),(R Z5760 u100 100),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3026 124),Z7544,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z354,(R Z4347 u107 107),Z354,Z354⟩,⟨Z1360,(R Z5338 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4620,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1495 93),Z5462,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),Z6540,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3563⟩,⟨⟨Z968,(R Z4831 u106 106),Z968,Z968⟩,⟨Z1729,(R Z5603 u112 112),Z1729,Z1729⟩,⟨(R u120 Z2774 120),Z6847,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),(R (R Z4863 u100 100) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1821,(R Z5658 u112 112),Z1821,Z1821⟩,⟨(R u120 Z2867 120),Z6992,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1204,Z5136,Z1204,Z1204⟩,⟨Z2041,(R (R Z5855 u107 107) u112 112),Z2041,Z2041⟩,⟨Z3105,(R Z7680 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4451 u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1409,(R Z5371 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3355⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4752 u20 20),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2604 113),Z6600,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z4903,Z1099,Z1099⟩,⟨Z1924,(R Z5700 u112 112),Z1924,Z1924⟩,⟨(R u49 Z2901 49),(R Z7235 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z284,(R Z4258 u20 20),Z284,Z284⟩,⟨Z1307,(R Z5160 u112 112),Z1307,Z1307⟩,⟨Z2203,(R Z5983 u88 88),Z2203,Z2203⟩,⟨Z3206,Z7747,Z3206,Z3206⟩⟩,⟨⟨(R Z480 u12 12),(R Z4526 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u124 Z1448 124),(R Z5417 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2497 49),(R Z6453 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4789 u20 20) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5535 u106 106),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u124 Z2663 124),Z6683,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3986 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z5091,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,(R Z5736 u106 106),Z1964,Z1964⟩,⟨(R u124 Z2983 124),Z7493,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z300,(R Z4306 u20 20),Z300,Z300⟩,⟨Z1343,(R (R Z5317 u20 20) u100 100),Z1343,Z1343⟩,⟨(R u45 Z2307 45),Z6052,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3261,Z7844,Z3261,Z3261⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4584 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1478 29),Z5442,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2521 113),Z6496,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3531⟩,⟨⟨Z930,Z4814,Z930,Z930⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5571 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2753,(R Z6819 u88 88),Z2753,Z2753⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4032 u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1171,Z5113,Z1171,Z1171⟩,⟨(R u39 Z1990 39),(R (R Z5782 u100 100) u112 112),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3034 124),Z7596,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z360,Z4362,Z360,Z360⟩,⟨Z1369,(R Z5343 u20 20),Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z6168,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4667 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5474 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3569⟩,⟨⟨Z979,Z4837,Z979,Z979⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5612 u100 100) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2778,Z6857,Z2778,Z2778⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,(R Z4844 u112 112),Z985,Z985⟩,⟨Z1765,Z5624,Z1765,Z1765⟩,⟨(R u39 Z2803 39),Z6909,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4126 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1187,Z5118,Z1187,Z1187⟩,⟨(R u39 Z1999 39),(R Z5801 u106 106),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7635 u88 88),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 Z368 16),Z4380,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1381,(R (R Z5353 u20 20) u100 100),Z1381,Z1381⟩,⟨(R u45 Z2336 45),Z6204,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩,⟨⟨Z715,(R (R Z4676 u107 107) u112 112),Z715,Z715⟩,⟨(R u29 Z1506 29),(R (R Z5489 u106 106) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2576 49),Z6569,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3577⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z1042,Z4874,Z1042,Z1042⟩,⟨Z1830,(R Z5673 u106 106),Z1830,Z1830⟩,⟨(R u120 Z2874 120),Z7010,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z263,(R Z4168 u107 107),Z263,Z263⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5142 u107 107),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z5914,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z406,(R Z4476 u100 100),Z406,Z406⟩,⟨Z1414,(R (R (R Z5377 u20 20) u100 100) u112 112),Z1414,Z1414⟩,⟨(R u16 Z2444 16),Z6409,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3368⟩,⟨⟨(R u16 Z797 16),Z4757,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1554 29),Z5520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2615 113),Z6620,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,(R Z5077 u20 20),Z1111,Z1111⟩,⟨Z1941,(R (R Z5711 u100 100) u107 107),Z1941,Z1941⟩,⟨(R u113 Z2934 113),Z7245,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z289,(R Z4272 u20 20),Z289,Z289⟩,⟨Z1322,(R Z5176 u106 106),Z1322,Z1322⟩,⟨(R Z2211 u44 44),Z6000,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3216,Z7766,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z497 76),(R Z4533 u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u124 Z1454 124),(R Z5424 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2508 113),(R Z6472 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨(R Z906 u20 20),Z4799,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,(R Z5542 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2682 49),Z6700,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R Z5097 u112 112),Z1149,Z1149⟩,⟨Z1972,(R Z5745 u112 112),Z1972,Z1972⟩,⟨Z3011,Z7523,Z3011,Z3011⟩⟩,⟨⟨(R u79 Z331 79),Z4315,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1351,(R Z5328 u20 20),Z1351,Z1351⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3274⟩,⟨⟨(R u76 Z594 76),(R Z4600 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1485 93),Z5452,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),Z6513,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3539⟩,⟨⟨Z936,(R Z4820 u107 107),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5586,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2763 120),(R Z6827 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z4850,Z1018,Z1018⟩,⟨Z1789,(R Z5645 u112 112),Z1789,Z1789⟩,⟨(R u120 Z2815 120),(R Z6972 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4135,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1194,Z5126,Z1194,Z1194⟩,⟨Z2030,(R Z5810 u112 112),Z2030,Z2030⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7651 u88 88),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z372,(R Z4403 u112 112),Z372,Z372⟩,⟨Z1391,(R Z5361 u20 20),Z1391,Z1391⟩,⟨(R u109 Z2363 109),(R Z6248 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3333⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4692 u107 107),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),(R Z5497 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z4887 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u44 44),(R (R Z5687 u106 106) u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2883 120),(R Z7115 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z270,Z4183,Z270,Z270⟩,⟨(R u93 Z1281 93),(R Z5148 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5950,Z2156,Z2156⟩,⟨Z3175,Z7711,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R Z4488 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5385 u20 20) u112 112),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u16 Z2455 16),Z6428,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4762 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5525 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6660,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1119,(R (R Z5082 u20 20) u107 107),Z1119,Z1119⟩,⟨Z1947,(R Z5718 u106 106),Z1947,Z1947⟩,⟨Z2956,Z7262,Z2956,Z2956⟩⟩,⟨⟨Z293,(R Z4280 u20 20),Z293,Z293⟩,⟨Z1329,(R Z5182 u107 107),Z1329,Z1329⟩,⟨(R u45 Z2297 45),Z6017,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3233,Z7789,Z3233,Z3233⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5432,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2513 113),(R Z6481 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩,⟨⟨Z922,Z4804,Z922,Z922⟩,⟨(R u16 Z1625 16),(R Z5553 u107 107),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2719 113),(R Z6719 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z5103,Z1158,Z1158⟩,⟨Z1976,(R (R Z5755 u100 100) u107 107),Z1976,Z1976⟩,⟨Z3018,Z7541,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4328,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5333 u20 20) u106 106),Z1356,Z1356⟩,⟨(R u109 Z2319 109),Z6092,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4615,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1490 93),(R Z5457 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),Z6533,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨(R Z960 u20 20),Z4826,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2771 120),Z6833,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z4857,Z1030,Z1030⟩,⟨(R (R Z1815 u100 100) u107 107),Z5654,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2822 120),(R Z6980 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R Z5131 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z5845 u106 106) u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7659 u88 88),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z383,Z4428,Z383,Z383⟩,⟨Z1406,(R (R Z5366 u20 20) u106 106),Z1406,Z1406⟩,⟨Z2382,Z6272,Z2382,Z2382⟩,Z3351⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4708 u112 112),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1530 93),Z5508,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z4893 u107 107),Z1091,Z1091⟩,⟨(R u109 Z1905 109),(R (R Z5693 u107 107) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7206,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z281,Z4188,Z281,Z281⟩,⟨(R u93 Z1293 93),(R Z5156 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u44 44),Z5968,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3183,Z7738,Z3183,Z3183⟩⟩,⟨⟨Z466,(R Z4516 u100 100),Z466,Z466⟩,⟨(R u76 Z1445 76),(R (R (R Z5403 u20 20) u107 107) u112 112),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2493 49),Z6444,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5531,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6676,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3889,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z5088,Z1140,Z1140⟩,⟨Z1960,Z5724,Z1960,Z1960⟩,⟨(R Z2970 u60 60),Z7312,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z297,(R (R Z4294 u20 20) u112 112),Z297,Z297⟩,⟨Z1335,(R Z5313 u20 20),Z1335,Z1335⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,Z7810,Z3258,Z3258⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4556 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1474 29),(R Z5437 u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2518 113),(R Z6491 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3527⟩,⟨⟨Z927,Z4811,Z927,Z927⟩,⟨(R Z1654 u88 88),(R (R Z5566 u106 106) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2742,Z6746,Z2742,Z2742⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R Z4027 u107 107),Z141,Z141⟩,⟨Z1167,(R Z5108 u106 106),Z1167,Z1167⟩,⟨(R u39 Z1984 39),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3029 124),Z7545,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z356,(R Z4350 u112 112),Z356,Z356⟩,⟨Z1362,(R Z5339 u20 20),Z1362,Z1362⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6136,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4651 u106 106) u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),Z6545,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩,⟨⟨Z969,(R Z4832 u107 107),Z969,Z969⟩,⟨Z1730,Z5606,Z1730,Z1730⟩,⟨(R u120 Z2775 120),Z6848,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),(R Z4867 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R u120 Z2868 120),Z6993,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4156,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1209,Z5137,Z1209,Z1209⟩,⟨Z2043,(R (R Z5856 u107 107) u112 112),Z2043,Z2043⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7683 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4452 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1410,(R Z5372 u20 20),Z1410,Z1410⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6289,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3357⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4753,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1534 93),(R Z5514 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),Z6608,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z5073 u20 20),Z1101,Z1101⟩,⟨Z1930,(R Z5701 u112 112),Z1930,Z1930⟩,⟨(R u113 Z2921 113),(R Z7236 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z285,(R Z4261 u20 20),Z285,Z285⟩,⟨Z1309,Z5163,Z1309,Z1309⟩,⟨Z2206,(R Z5984 u88 88),Z2206,Z2206⟩,⟨Z3207,Z7758,Z3207,Z3207⟩⟩,⟨⟨(R Z481 u12 12),(R Z4527 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5418,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2498 49),(R Z6455 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3458⟩,⟨⟨Z883,(R (R Z4793 u20 20) u107 107),Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5536 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6684,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R Z5092 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(R Z5737 u106 106),Z1966,Z1966⟩,⟨(R u124 Z2985 124),(R Z7504 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4308 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1344,(R Z5318 u20 20),Z1344,Z1344⟩,⟨(R u45 Z2308 45),(R Z6056 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,Z7846,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z546 76),(R Z4588 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1480 29),Z5443,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2522,Z6500,Z2522,Z2522⟩,Z3533⟩,⟨⟨Z931,Z4815,Z931,Z931⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5572 u107 107) u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2754,(R Z6820 u88 88),Z2754,Z2754⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4043,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1172,Z5114,Z1172,Z1172⟩,⟨(R u39 Z1993 39),(R Z5788 u100 100),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z3051 u107 107),Z7611,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u16 Z361 16),Z4363,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1370,(R (R Z5347 u20 20) u112 112),Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z6184,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z671,(R Z4668 u106 106),Z671,Z671⟩,⟨(R u29 Z1502 29),(R Z5476 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),Z6557,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩,⟨⟨Z980,Z4838,Z980,Z980⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5618 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2780,Z6862,Z2780,Z2780⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3773,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z986,Z4847,Z986,Z986⟩,⟨(R u39 Z1770 39),(R (R Z5633 u106 106) u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2805,Z6951,Z2805,Z2805⟩⟩,⟨⟨Z179,(R Z4128 u20 20),Z179,Z179⟩,⟨Z1190,(R Z5120 u106 106),Z1190,Z1190⟩,⟨(R u39 Z2001 39),(R (R Z5802 u107 107) u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7641 u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z369,Z4387,Z369,Z369⟩,⟨Z1382,(R Z5354 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3324⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4687 u107 107),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5492 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4875,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R Z5675 u112 112),Z1831,Z1831⟩,⟨(R u120 Z2877 120),Z7029,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z266,(R Z4169 u112 112),Z266,Z266⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5143 u112 112),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z5922,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7699,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z4479,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5380 u20 20) u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u16 Z2445 16),Z6412,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3373⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),(R Z4758 u100 100),(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),Z6624,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5078 u20 20) u100 100),Z1114,Z1114⟩,⟨Z1943,(R (R Z5712 u100 100) u112 112),Z1943,Z1943⟩,⟨Z2942,Z7248,Z2942,Z2942⟩⟩,⟨⟨Z290,(R (R Z4273 u20 20) u100 100),Z290,Z290⟩,⟨Z1323,(R Z5177 u106 106),Z1323,Z1323⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3228,Z7770,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z499 76),(R Z4535 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5425 u107 107),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u113 Z2509 113),(R Z6473 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨(R Z907 u20 20),Z4800,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1616 16),(R (R Z5546 u100 100) u112 112),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2687 49),Z6704,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,Z5100,Z1153,Z1153⟩,⟨Z1973,(R Z5746 u112 112),Z1973,Z1973⟩,⟨Z3012,Z7531,Z3012,Z3012⟩⟩,⟨⟨Z332,Z4318,Z332,Z332⟩,⟨Z1353,(R Z5329 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z6084,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3280⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4602 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1486 93),Z5453,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),Z6520,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩,⟨⟨Z953,(R Z4821 u112 112),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2764 120),(R Z6828 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R Z4852 u106 106),Z1019,Z1019⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5646 u112 112),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2817 120),(R Z6973 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4136,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5127,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2031 39),Z5816,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3093 124),(R Z7652 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4404 u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1394,(R Z5362 u20 20),Z1394,Z1394⟩,⟨(R u109 Z2364 109),Z6252,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3335⟩,⟨⟨(R Z722 u77 77),(R Z4703 u112 112),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1527 93),(R Z5498 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4888 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R (R Z5688 u106 106) u112 112),Z1871,Z1871⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7116 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z275,Z4184,Z275,Z275⟩,⟨(R u93 Z1286 93),(R (R Z5151 u100 100) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z5956,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3176,Z7719,Z3176,Z3176⟩⟩,⟨⟨(R u65 Z447 65),(R Z4495 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R Z5388 u20 20),Z1440,Z1440⟩,⟨(R Z2456 u44 44),Z6432,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4763 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5526 u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6664,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,(R (R Z5083 u20 20) u112 112),Z1120,Z1120⟩,⟨Z1948,(R Z5719 u107 107),Z1948,Z1948⟩,⟨Z2963,Z7264,Z2963,Z2963⟩⟩,⟨⟨Z294,(R (R Z4286 u20 20) u106 106),Z294,Z294⟩,⟨Z1330,(R Z5185 u112 112),Z1330,Z1330⟩,⟨(R u45 Z2298 45),Z6020,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3234,Z7790,Z3234,Z3234⟩⟩,⟨⟨Z528,Z4549,Z528,Z528⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5433 u100 100),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u113 Z2514 113),(R Z6485 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩,⟨⟨Z923,(R Z4806 u106 106),Z923,Z923⟩,⟨(R u16 Z1626 16),(R Z5554 u112 112),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2720 113),Z6722,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5104,Z1160,Z1160⟩,⟨(R u39 Z1978 39),(R (R Z5756 u100 100) u112 112),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z3021 u60 60),Z7542,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4335,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1357,(R (R Z5334 u20 20) u107 107),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z6100,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3294⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4616,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1492 93),(R Z5458 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),Z6535,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩,⟨⟨Z962,Z4827,Z962,Z962⟩,⟨Z1712,(R Z5601 u106 106),Z1712,Z1712⟩,⟨(R u120 Z2772 120),Z6836,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z4858,Z1031,Z1031⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5656 u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2831,Z6982,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z5132 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z5846 u106 106) u112 112),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7666 u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z386,Z4435,Z386,Z386⟩,⟨Z1407,(R (R Z5367 u20 20) u107 107),Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z6276,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3352⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4731,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),Z6597,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z4896 u112 112),Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z5696 u107 107),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7207,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z282,(R Z4253 u20 20),Z282,Z282⟩,⟨(R u93 Z1299 93),(R Z5158 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z5980,Z2161,Z2161⟩,⟨Z3203,Z7740,Z3203,Z3203⟩⟩,⟨⟨Z477,Z4519,Z477,Z477⟩,⟨(R u124 Z1446 124),(R (R Z5410 u20 20) u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2494 49),Z6448,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5532 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6680,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3979,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5089,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,(R (R Z5732 u106 106) u107 107),Z1962,Z1962⟩,⟨(R u124 Z2973 124),Z7359,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z298,(R (R Z4296 u20 20) u112 112),Z298,Z298⟩,⟨Z1341,(R Z5314 u20 20),Z1341,Z1341⟩,⟨(R u45 Z2305 45),Z6037,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3259,Z7811,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4568 u100 100) u107 107),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1475 29),(R Z5438 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),(R Z6492 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3528⟩,⟨⟨Z928,Z4812,Z928,Z928⟩,⟨(R Z1655 u80 80),(R (R Z5567 u106 106) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2743,Z6798,Z2743,Z2743⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4028 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1169,(R Z5109 u107 107),Z1169,Z1169⟩,⟨(R u39 Z1987 39),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3030 124),Z7559,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4351 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1364,(R Z5341 u20 20),Z1364,Z1364⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4655 u106 106) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5468 u100 100) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3566⟩,⟨⟨Z970,(R Z4833 u112 112),Z970,Z970⟩,⟨Z1735,Z5607,Z1735,Z1735⟩,⟨(R u120 Z2776 120),Z6854,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,(R Z4869 u106 106),Z1039,Z1039⟩,⟨Z1824,Z5662,Z1824,Z1824⟩,⟨(R u120 Z2869 120),Z7000,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z247,(R Z4163 u106 106),Z247,Z247⟩,⟨Z1215,(R Z5138 u100 100),Z1215,Z1215⟩,⟨Z2045,(R Z5862 u107 107),Z2045,Z2045⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7688,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4468,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1411,(R (R Z5373 u20 20) u100 100),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6291,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3359⟩,⟨⟨(R u16 Z791 16),Z4754,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1535 93),(R Z5515 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),Z6612,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R Z5074 u20 20),Z1106,Z1106⟩,⟨Z1936,Z5707,Z1936,Z1936⟩,⟨(R u113 Z2927 113),Z7238,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z286,(R Z4262 u20 20),Z286,Z286⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2207,Z5988,Z2207,Z2207⟩,⟨Z3208,Z7761,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z486 76),(R Z4528 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1451 76),Z5419,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2505 49),(R Z6456 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3470⟩,⟨⟨Z901,(R (R Z4794 u20 20) u112 112),Z901,Z901⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5537 u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u120 Z2667 120),Z6685,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨Z1967,(R (R Z5738 u107 107) u112 112),Z1967,Z1967⟩,⟨(R u124 Z2987 124),(R Z7511 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4309 u20 20),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1347,(R (R Z5320 u20 20) u106 106),Z1347,Z1347⟩,⟨(R u45 Z2310 45),Z6064,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3264,Z7848,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4595 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1481 29),Z5445,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2523 49),Z6504,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3534⟩,⟨⟨Z932,(R Z4816 u100 100),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5575 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2756 u56 56),(R Z6821 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4044,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1173,Z5115,Z1173,Z1173⟩,⟨(R u39 Z1994 39),(R (R Z5796 u106 106) u107 107),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7625,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z364 16),Z4367,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1374,(R Z5350 u20 20),Z1374,Z1374⟩,⟨(R u45 Z2333 45),Z6196,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨(R u16 Z682 16),(R Z4671 u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5479,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨Z981,Z4840,Z981,Z981⟩,⟨(R Z1761 u100 100),(R Z5619 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2785,Z6873,Z2785,Z2785⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,Z4848,Z988,Z988⟩,⟨(R u39 Z1782 39),(R Z5636 u106 106),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u39 Z2807 39),(R Z6959 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u76 Z181 76),Z4130,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1192,(R Z5121 u107 107),Z1192,Z1192⟩,⟨(R u39 Z2002 39),(R Z5805 u107 107),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7643 u88 88),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4395 u106 106),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1383,(R (R Z5356 u20 20) u106 106),Z1383,Z1383⟩,⟨(R u45 Z2338 45),Z6228,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3325⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4688 u107 107),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R Z5493 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2578 49),Z6579,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),(R (R Z4883 u106 106) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5678,Z1834,Z1834⟩,⟨(R u120 Z2878 120),Z7051,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z267,(R Z4171 u112 112),Z267,Z267⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨(R (R Z2133 u106 106) u107 107),Z5930,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3158,Z7702,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5381 u20 20) u100 100),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u16 Z2450 16),Z6416,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3375⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4759,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u29 Z1557 29),(R Z5522 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2617 113),Z6628,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R Z5079 u20 20),Z1116,Z1116⟩,⟨Z1945,(R Z5715 u100 100),Z1945,Z1945⟩,⟨Z2946,Z7254,Z2946,Z2946⟩⟩,⟨⟨Z291,(R (R Z4276 u20 20) u100 100),Z291,Z291⟩,⟨Z1327,(R (R Z5178 u107 107) u112 112),Z1327,Z1327⟩,⟨(R Z2214 u44 44),Z6012,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3229,Z7775,Z3229,Z3229⟩⟩,⟨⟨Z502,(R Z4536 u112 112),Z502,Z502⟩,⟨(R u76 Z1456 76),(R Z5426 u112 112),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2511 113),(R Z6476 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z920,Z4801,Z920,Z920⟩,⟨(R u16 Z1623 16),(R Z5549 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2708 113),Z6707,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z5101,Z1154,Z1154⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,⟨Z3015,Z7538,Z3015,Z3015⟩⟩,⟨⟨(R u79 Z334 79),Z4319,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1354,(R (R Z5330 u20 20) u100 100),Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3286 u56 56) u60 60)⟩,⟨⟨(R u76 Z599 76),(R Z4603 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1488 93),(R Z5454 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),Z6521,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3542⟩,⟨⟨(R Z957 u20 20),Z4824,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6829,Z2768,Z2768⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z4853 u107 107),Z1024,Z1024⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5652,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2818 120),(R Z6974 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z218,Z4143,Z218,Z218⟩,⟨(R Z1196 u88 88),(R Z5128 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2032 39),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7654 u88 88),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z376,Z4415,Z376,Z376⟩,⟨Z1395,(R (R Z5363 u20 20) u100 100),Z1395,Z1395⟩,⟨(R u109 Z2365 109),Z6256,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3337⟩,⟨⟨(R u79 Z767 79),(R Z4704 u112 112),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1528 93),(R Z5501 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),Z6589,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z4889 u107 107) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5691 u106 106),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7119,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z276,Z4185,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5152 u100 100) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z5960,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3181,Z7725,Z3181,Z3181⟩⟩,⟨⟨(R Z455 u77 77),(R Z4496 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u76 Z1442 76),(R Z5389 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4766,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5527 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6668,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,(R Z5086 u20 20),Z1127,Z1127⟩,⟨Z1949,(R Z5720 u112 112),Z1949,Z1949⟩,⟨Z2965,Z7280,Z2965,Z2965⟩⟩,⟨⟨Z295,(R (R Z4290 u20 20) u107 107),Z295,Z295⟩,⟨Z1332,(R Z5186 u112 112),Z1332,Z1332⟩,⟨(R u45 Z2299 45),Z6024,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3235,Z7795,Z3235,Z3235⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4551,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1471 29),Z5434,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2515 113),(R Z6488 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨Z924,(R Z4807 u107 107),Z924,Z924⟩,⟨Z1628,Z5557,Z1628,Z1628⟩,⟨Z2731,Z6723,Z2731,Z2731⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1164,(R Z5105 u100 100),Z1164,Z1164⟩,⟨(R u39 Z1981 39),(R Z5759 u100 100),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z3023 u60 60),Z7543,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z353,(R Z4343 u106 106),Z353,Z353⟩,⟨Z1359,(R (R Z5335 u20 20) u112 112),Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z6108,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4619,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1493 93),(R Z5459 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3550⟩,⟨⟨Z967,Z4829,Z967,Z967⟩,⟨Z1723,(R Z5602 u107 107),Z1723,Z1723⟩,⟨(R u120 Z2773 120),Z6840,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R Z4859 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1819,(R Z5657 u107 107),Z1819,Z1819⟩,⟨(R Z2839 u103 103),Z6984,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4152 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R Z5133 u112 112),Z1203,Z1203⟩,⟨(R u39 Z2039 39),(R Z5852 u106 106),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3100 124),(R Z7677 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z392,(R Z4447 u107 107),Z392,Z392⟩,⟨Z1408,(R (R Z5368 u20 20) u112 112),Z1408,Z1408⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6280,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3353⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4732,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z5510,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2603 113),Z6599,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R Z4897 u112 112),Z1096,Z1096⟩,⟨(R Z1920 u103 103),(R Z5697 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2895 49),(R Z7228 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,(R Z4254 u20 20),Z283,Z283⟩,⟨Z1304,(R Z5159 u107 107),Z1304,Z1304⟩,⟨(R Z2162 u44 44),(R Z5981 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3205,Z7742,Z3205,Z3205⟩⟩,⟨⟨Z478,Z4520,Z478,Z478⟩,⟨(R u76 Z1447 76),(R (R Z5411 u20 20) u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2496 49),(R Z6451 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4788 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5533,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6681,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3980,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z5090,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,(R (R Z5733 u106 106) u112 112),Z1963,Z1963⟩,⟨(R u124 Z2976 124),Z7390,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z299,(R Z4305 u20 20),Z299,Z299⟩,⟨Z1342,(R Z5316 u20 20),Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z6040,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,Z7835,Z3260,Z3260⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4572 u100 100) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2520 113),Z6493,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3530⟩,⟨⟨Z929,Z4813,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5570 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2744,(R Z6818 u88 88),Z2744,Z2744⟩,Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4031 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1170,(R Z5110 u112 112),Z1170,Z1170⟩,⟨(R u39 Z1989 39),(R (R Z5781 u100 100) u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3032 124),(R Z7576 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z359,(R Z4352 u112 112),Z359,Z359⟩,⟨Z1368,(R (R Z5342 u20 20) u100 100),Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4656 u106 106) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R Z5471 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3568⟩,⟨⟨Z971,Z4836,Z971,Z971⟩,⟨Z1736,(R (R Z5611 u100 100) u107 107),Z1736,Z1736⟩,⟨Z2777,Z6855,Z2777,Z2777⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),(R Z4870 u107 107),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,(R (R Z5666 u100 100) u107 107),Z1825,Z1825⟩,⟨(R u120 Z2871 120),Z7001,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z261,(R Z4164 u106 106),Z261,Z261⟩,⟨(R (R Z1223 u20 20) u56 56),Z5139,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2048,(R Z5868 u112 112),Z2048,Z2048⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7691,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4471,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1412,(R (R (R Z5375 u20 20) u100 100) u106 106),Z1412,Z1412⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6292,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3363⟩,⟨⟨(R u16 Z792 16),Z4755,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1536 93),(R Z5516 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2613 113),Z6616,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R Z5075 u20 20),Z1107,Z1107⟩,⟨Z1937,(R Z5708 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2928 113),Z7239,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z287,(R Z4266 u20 20),Z287,Z287⟩,⟨Z1315,(R (R Z5172 u106 106) u107 107),Z1315,Z1315⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨Z3209,Z7762,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z488 76),(R Z4531 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u124 Z1452 124),Z5420,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),(R Z6460 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3471⟩,⟨⟨(R Z904 u20 20),(R Z4797 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1594 93),Z5540,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6688,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R Z5095 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R Z5741 u107 107),Z1969,Z1969⟩,⟨(R Z2997 u106 106),Z7514,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4310 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1348,(R (R Z5321 u20 20) u107 107),Z1348,Z1348⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3267⟩,⟨⟨(R u79 Z555 79),(R Z4596 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1483 29),(R Z5447 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2524 49),Z6509,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z933,Z4817,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5579 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2757 u56 56),(R Z6823 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4047,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1174,Z5116,Z1174,Z1174⟩,⟨(R u39 Z1996 39),(R (R Z5797 u106 106) u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7633 u88 88),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z365,Z4368,Z365,Z365⟩,⟨Z1377,(R Z5351 u20 20),Z1377,Z1377⟩,⟨(R u45 Z2334 45),Z6200,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3318⟩,⟨⟨(R u16 Z683 16),(R Z4672 u106 106),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1504 29),Z5480,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩,⟨⟨Z983,(R Z4842 u106 106),Z983,Z983⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5620 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2787,Z6876,Z2787,Z2787⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31139 ok31139)
