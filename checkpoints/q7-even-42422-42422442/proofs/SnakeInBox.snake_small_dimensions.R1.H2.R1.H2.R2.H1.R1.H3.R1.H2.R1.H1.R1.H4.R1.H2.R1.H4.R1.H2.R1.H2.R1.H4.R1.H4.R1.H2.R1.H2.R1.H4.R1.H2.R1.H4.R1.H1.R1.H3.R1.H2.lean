import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857684640227372) (lf 57349) (lf 57349)) (node (lf 11363716799950764785684) (lf 9371765736944066543656) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704470319301) (lf 85221681332238) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 8560226089090658467876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167620109) (lf 13691805772) (lf 5167620109) (lf 5167620109)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989)) (lf 17249067233)) (node (node (lf 12684861581) (lf 6715425576528734748700) (lf 12684861581) (lf 12684861581)) (node (lf 12027736550504451858498) (lf 105565330604086) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 2751766537) (lf 7084360459103108497438) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871749) (lf 139654889193596) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 130849266401288) (lf 15906726093) (lf 15906726093)) (lf 3441023))) (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 9371864816135868874792) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 114359611818004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975162455) (lf 7674737355146901635140) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8523341855) (lf 7822284274044454305838) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1130533261996294212) (lf 1843423) (lf 1843423)) (lf 3383707)) (node (node (lf 1843393) (lf 9371810766343270563868) (lf 1843393) (lf 1843393)) (node (lf 57729259987013) (lf 7527172407557188288576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 882782497342062600) (lf 7449944167) (lf 7449944167)) (lf 3473755)) (node (node (lf 8633859947400709554314) (lf 9371810767442782191646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730823) (lf 114359611817992) (lf 16040730823) (lf 16040730823)) (node (lf 69826438324271) (lf 882782498684698636) (lf 69826438324271) (lf 69826438324271)) (lf 10469269532))) (node (node (node (lf 13221601413) (lf 900825483422752832) (lf 13221601413) (lf 13221601413)) (node (lf 1007677) (lf 7895990184446622285868) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 138004547862550) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 8707800060372300988486) (lf 1040507) (lf 1040507))) (node (node (lf 122889) (lf 6346391615862070296604) (lf 122889) (lf 122889)) (node (lf 2105537) (lf 9298113871936450363438) (lf 2105537) (lf 2105537)) (node (lf 15101321425) (lf 1071965573368102982) (lf 15101321425) (lf 15101321425)) (lf 3522845)) (node (node (lf 125905692598437) (lf 123155772080156) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 91262015422472) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 3154436111) (lf 9298122870339612098590) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 85221546557452) (lf 1712209) (lf 1712209)) (node (lf 16040960233) (lf 140746884317196) (lf 16040960233) (lf 16040960233)) (lf 918823944785068062))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1130534359360454692) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 1099005860212703320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447049751) (lf 7084324429206577840156) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115943859833552900) (lf 9298023803242437673012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 96218610196615) (lf 6641602572536254922782) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679563) (lf 9371909871923351961676) (lf 1679563) (lf 1679563)) (node (lf 15638012073) (lf 1044942872669356040) (lf 15638012073) (lf 15638012073)) (lf 3252619)) (node (node (lf 385069) (lf 9297933724652820332584) (lf 385069) (lf 385069)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1108015258624950292) (lf 7986913395) (lf 7986913395)) (lf 900827139132686376)))) (node (node (node (node (lf 548871) (lf 1135001672419401772) (lf 548871) (lf 548871)) (node (lf 12685058213) (lf 105564391079976) (lf 12685058213) (lf 12685058213)) (node (lf 134155184283858) (lf 1062934733740933134) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664461493) (lf 9076734923155465437220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293049483) (lf 1144026463994478659) (lf 95118293049483) (lf 95118293049483)) (node (lf 16980091053) (lf 139649520484396) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 140754334040102) (lf 16980353229) (lf 16980353229)) (lf 17248821441)) (node (node (lf 10551960982613777399830) (lf 9297969746852769595420) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430052551) (lf 109963377180726) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 11342766245) (lf 9371756724247253647390) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 137998238859272) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 140753058463752) (lf 16980484325) (lf 16980484325)) (lf 878288799225069596))) (node (node (node (lf 7158066364012550996100) (lf 1144021519413788718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405033) (lf 9371900844932887904296) (lf 12282405033) (lf 12282405033)) (node (lf 122060220809414) (lf 138004279394324) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204310421687) (lf 936856480538820676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154370575) (lf 15033172035) (lf 3154370575) (lf 3154370575)) (node (lf 12819292335) (lf 9298023799943902789678) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 352291) (lf 9371846795140289593372) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 9371846814931498893376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1044912086343319560) (lf 7986864231) (lf 7986864231)) (lf 3375457)) (node (node (lf 7315234829) (lf 9371846796239801221150) (lf 7315234829) (lf 7315234829)) (node (lf 13624729743) (lf 127553751547912) (lf 13624729743) (lf 13624729743)) (node (lf 1958123) (lf 8707754992490189996044) (lf 1958123) (lf 1958123)) (lf 1134996726765027356))) (node (node (node (lf 1006706695) (lf 954868679756505152) (lf 1006706695) (lf 1006706695)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1098987168514900038) (lf 2056427) (lf 2056427))) (node (node (lf 663565) (lf 7822131141761518780444) (lf 663565) (lf 663565)) (node (lf 680003) (lf 9371909855430677545006) (lf 680003) (lf 680003)) (node (lf 17248821457) (lf 140750777180230) (lf 17248821457) (lf 17248821457)) (lf 3490079)) (node (node (lf 125906229502117) (lf 6346436652957855711262) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 9372081002112122585152) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 936838887815544840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195245)) (node (node (lf 96218744414351) (lf 138549069316126) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 1130493675819008012) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 1153012773601722382) (lf 16040927441) (lf 16040927441)) (lf 963857187447791646))) (node (node (node (lf 9740205152082650513412) (lf 13422362691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 140754334023716) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 140753863868504) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777044239291965446) (lf 94568469331996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 117111478853765) (lf 112162266251316) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 138004279394392) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 6715398561535624495238) (lf 7822194193255813709854) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 9372081008709192351820) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 936857579513495560) (lf 16040960235) (lf 16040960235)) (lf 3187075)) (node (node (lf 532525) (lf 7527055300772736909352) (lf 532525) (lf 532525)) (node (lf 16309215443) (lf 140747891376140) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 114355115524118) (lf 16577880275) (lf 16577880275)) (lf 11275624488)))) (node (node (node (node (lf 1138821) (lf 864786790463569966) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130537656418992142) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1153049058962374692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112710479093893) (lf 1008922871206674499) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 999903581552459918) (lf 100066027552796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118210990497927) (lf 9371864823832450269238) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 140754334613612) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 127554691580068) (lf 9297978755151535980574) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 90170355646472) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 936825693675880460) (lf 16980484269) (lf 16980484269)) (lf 878297595318222876))) (node (node (node (lf 2483101701) (lf 1008913530995081268) (lf 2483101701) (lf 2483101701)) (node (lf 12953493673) (lf 123156577386536) (lf 12953493673) (lf 12953493673)) (node (lf 1108007568553951430) (lf 138005084798996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 9076734940747651481668) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325167) (lf 109962840309806) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 1400995) (lf 112160655638556) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 9298077853035035983936) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 882783596853706760) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 130303739076749) (lf 9298077834343338311710) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 130852286480392) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 8707800028486463782924) (lf 16040911023) (lf 16040911023)) (lf 1144021518205829148))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 936838892849070116) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 1044949469739286608) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 9371657643955939688476) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 138002668650576) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 7084306415907579953182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747652) (lf 138551887888456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 891803990382395400) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211631)) (node (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 1130511268005314572) (lf 15101206729) (lf 15101206729)) (node (lf 17248919761) (lf 8560226076996030562318) (lf 17248919761) (lf 17248919761)) (lf 1134993975838007326))) (node (node (node (lf 11476787339) (lf 1144024264971190339) (lf 11476787339) (lf 11476787339)) (node (lf 4094074909) (lf 8265060173910305767468) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1130512369261789222) (lf 8389369941) (lf 8389369941)) (lf 9445881521099734106334)) (node (node (lf 1302683) (lf 7379481341585722294300) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 117659824472116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 138005084799064) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 9371720695450234617886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 114355115524104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 12148170899) (lf 9371729708147047514152) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7674593222366639472676) (lf 2007157) (lf 2007157)) (lf 878297596391964716)))) (node (node (node (node (lf 1138823) (lf 954858784151683107) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503578646) (lf 7822338313941447966760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254295) (lf 91269867290644) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041811574325428) (lf 1071947978161979430) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 918820095354028164) (lf 14227767363) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 138001863344196) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 1581215) (lf 7822284264148849655836) (lf 1581215) (lf 1581215)) (node (lf 8486466154191170060422) (lf 123157516910646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 140754334679156) (lf 16443547813) (lf 16443547813)) (lf 3539287)) (node (node (lf 15772000427) (lf 7896071241543333707806) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 107762541953032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 738667310608580620) (lf 130307497500845) (lf 130307497500845)) (lf 900805692213452828))) (node (node (node (lf 4630618117) (lf 1135006073083625524) (lf 4630618117) (lf 4630618117)) (node (lf 105565331554472) (lf 7084333445201925619756) (lf 105565331554472) (lf 105565331554472)) (node (lf 1549287205854937160) (lf 138002668584982) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280234678) (lf 140750642413636) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 783713206178758790) (lf 1144052854756982908) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 175926223028284) (lf 112161863598126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 1044943975603830854) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 9298113862040845713436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 9371900858127027437632) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1044913185854963720) (lf 15638257863) (lf 15638257863)) (lf 3228003)) (node (node (lf 1062952877763674252) (lf 9298113863140357341214) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071971074081079438) (lf 138005219033096) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943791) (lf 1044912086343942156) (lf 16040943791) (lf 16040943791)) (lf 864780749256523806))) (node (node (node (lf 4764917767) (lf 1135014321366990912) (lf 4764917767) (lf 4764917767)) (node (lf 2056383) (lf 7822284272944942678060) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130531060825522212) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 140751447720016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734412128261) (lf 7379562419573154644020) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1130533262801600592) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 88859811120685952419553314) (lf 7895963155152276619294) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127557309112518) (lf 116561923440716) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638257865) (lf 140748628738056) (lf 15638257865) (lf 15638257865)) (lf 3342703)) (node (node (lf 1071961176664227982) (lf 7822194198753371848744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 85221547114508) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 9076861011850404134926) (lf 130857723298000) (lf 130857723298000)) (lf 1144021518340046878))) (node (node (node (lf 1946263563) (lf 954875284275494988) (lf 1946263563) (lf 1946263563)) (node (lf 8389107741) (lf 9298113870836938735660) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1044926383417786406) (lf 8389369885) (lf 8389369885)) (lf 9408965512754617893054)) (node (node (lf 10478164980977407000588) (lf 8264925057125391384604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 17181925464) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 57727112241189) (lf 7895990176750040891422) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 138552827412566) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1098992666072973320) (lf 68726792429645) (lf 68726792429645)) (lf 3539325)) (node (node (lf 16308920467) (lf 7084369471799921393704) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 891797947900542990) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 882795692824231972) (lf 68727329300533) (lf 68727329300533)) (lf 900827139401121836))))) (node (node (node (node (node (lf 155653) (lf 963864884029186092) (lf 155653) (lf 155653)) (node (lf 12148170917) (lf 7379562412976084877352) (lf 12148170917) (lf 12148170917)) (node (lf 134705007206597) (lf 137998239465486) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 8707800041680603316260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167751181) (lf 1135019264605519939) (lf 5167751181) (lf 5167751181)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045)) (lf 17249067201)) (node (node (lf 14832345229) (lf 7379508363183486566428) (lf 14832345229) (lf 14832345229)) (node (lf 12027664485213765386246) (lf 9298023804341949300790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1130537662458789992) (lf 7315693605) (lf 7315693605)) (lf 3260743)) (node (node (lf 7046766629) (lf 7527082316872943042590) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 85221546491912) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 134148203937800) (lf 15906726061) (lf 15906726061)) (lf 3506559))) (node (node (node (lf 1335435) (lf 1135002774548742190) (lf 1335435) (lf 1335435)) (node (lf 135802505322663) (lf 7896161319033439420456) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 138002668584980) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 891820484265033796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 1071964473856475204) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 123158188507292) (lf 7527172387765978988572) (lf 123158188507292) (lf 123158188507292)) (node (lf 40136939708425) (lf 7822320312737077985344) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 891789696731021320) (lf 7986815079) (lf 7986815079)) (lf 3490139)) (node (node (lf 1417261) (lf 7527172388865490616350) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 138002668584968) (lf 14027382927) (lf 14027382927)) (node (lf 1648378493627318318) (lf 1153029266142167052) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 918839888039215168) (lf 13221798021) (lf 13221798021)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 680011) (lf 17181925398) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 9076734941847163109446) (lf 2072827) (lf 2072827))) (node (node (lf 663567) (lf 6641539521041959993372) (lf 663567) (lf 663567)) (node (lf 565315) (lf 9371900848231422787630) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 1130534361642156102) (lf 17248821471) (lf 17248821471)) (lf 3359007)) (node (node (lf 99517145063557) (lf 138548935098396) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 9371954901322555981888) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 108856348950536) (lf 16577781959) (lf 16577781959)) (lf 3309929)) (node (node (lf 7449468967) (lf 9371909846634584522782) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 137998104690700) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936173) (lf 9003056020057410568204) (lf 17248936173) (lf 17248936173)) (lf 918821190502998046))) (node (node (node (lf 108862792384647) (lf 954873077803057219) (lf 108862792384647) (lf 108862792384647)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130537657895387172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 140753058463832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747322053) (lf 9371810779537410097204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 140751448268880) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 127005338443943) (lf 7084324430306089467934) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 1098986069003108360) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277175)) (node (node (lf 385065) (lf 9371720700947792756776) (lf 385065) (lf 385065)) (node (lf 14430150867) (lf 1071941932861472780) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 936838887815544854) (lf 16577896691) (lf 16577896691)) (lf 918841537642201128)))) (node (node (node (node (lf 286739) (lf 1135014320024813612) (lf 286739) (lf 286739)) (node (lf 16443220149) (lf 9298023796645367906344) (lf 16443220149) (lf 16443220149)) (node (lf 134154714497220) (lf 1130533258372415502) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664330421) (lf 1153035864822644772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112710479093899) (lf 1144026468625399884) (lf 112710479093899) (lf 112710479093899)) (node (lf 16980091037) (lf 9372080991117006307372) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 891820483057057819) (lf 14832738461) (lf 14832738461)) (lf 1157564759124213952)) (node (node (lf 10551960982613777399822) (lf 9371756723147742019612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 7822338321638029361206) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1099008061853302892) (lf 16443580645) (lf 16443580645)) (lf 3293515)) (node (node (lf 128104447402149) (lf 7084369466302363254814) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 10402037768) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1108015258624950280) (lf 15906676941) (lf 15906676941)) (lf 878294296783290396))) (node (node (node (lf 1089541) (lf 864790095440904244) (lf 1089541) (lf 1089541)) (node (lf 1499317) (lf 8265105207707556298792) (lf 1499317) (lf 1499317)) (node (lf 135254830145746) (lf 129752774836244) (lf 135254830145746) (lf 135254830145746)) (node (lf 135805995245751) (lf 8560226106682844512324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938911371) (lf 15033983072) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292319) (lf 9371810776238875213870) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 140750642962500) (lf 2089183) (lf 2089183)) (lf 3457297)) (node (node (lf 417827) (lf 7822338307344378200092) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 7822338327135587500096) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 1098955282677071880) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 59926403915789) (lf 7822338308443889827870) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 138004279394312) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1153030365653811212) (lf 16040943791) (lf 16040943791)) (lf 1134992876326379548))) (node (node (node (lf 1543577607) (lf 963875879145463872) (lf 1543577607) (lf 1543577607)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 140750776631366) (lf 2072701) (lf 2072701))) (node (node (lf 663561) (lf 7895918118056491204636) (lf 663561) (lf 663561)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 140750776918086) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522847)) (node (node (lf 125905692565637) (lf 6420223629252828135454) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 7896125307828606435400) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 90165859352584) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 131403384971407) (lf 139648580960286) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 747682759690207244) (lf 14027432137) (lf 14027432137)) (node (lf 17248936145) (lf 7674728318260832927758) (lf 17248936145) (lf 17248936145)) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 4362575925) (lf 9298059827641410191404) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 882796796832153638) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 9076861061328427384936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237595) (lf 9297933718055750565916) (lf 237595) (lf 237595)) (node (lf 125907571875973) (lf 9371864822732938641460) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 129752774836312) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 8486322024707362447522) (lf 7895981169550786134046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 108857557303304) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 532521) (lf 7822203205952626606120) (lf 532521) (lf 532521)) (node (lf 14430134419) (lf 85221680775182) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1107999865461932054) (lf 16577880243) (lf 16577880243)) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 878307492130979886) (lf 1204357) (lf 1204357)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254355) (lf 140754333843470) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135041812513849524) (lf 9076861023945032040484) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112711552835717) (lf 1008922877850550356) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592303) (lf 9297969756748374245422) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 936856485035114564) (lf 6510338135) (lf 6510338135)) (lf 3219847)) (node (node (lf 1302685) (lf 9297978754052024352796) (lf 1302685) (lf 1302685)) (node (lf 15503909063) (lf 116560447045686) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1130537662861443182) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 1400875) (lf 9371765731446508404766) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 137999715434504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 140746883760140) (lf 15906480301) (lf 15906480301)) (lf 864780749122306076))) (node (node (node (lf 4630585349) (lf 12080021539) (lf 4630585349) (lf 4630585349)) (node (lf 1581237) (lf 138549740404776) (lf 1581237) (lf 1581237)) (node (lf 53332287348821) (lf 17181925396) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 1153035866970128452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671480967) (lf 16913031292) (lf 10671480967) (lf 10671480967)) (node (lf 17114325151) (lf 9371846805035894243374) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 108862053744710) (lf 53332690018385) (lf 53332690018385)) (lf 3277079)) (node (node (lf 1466531) (lf 9298077833243826683932) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 9371864829330008408128) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 891790796242665480) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 846771849111306380) (lf 9371864810638310735902) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 138004682096648) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 9002947933666353479692) (lf 2089199) (lf 2089199)) (lf 878294296917508126))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1130517866685792292) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 1062963868517204048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 115460667555987) (lf 6641584557038233780252) (lf 115460667555987) (lf 115460667555987)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 1044949473161969744) (lf 827427) (lf 827427)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 7379454321087469649950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792580) (lf 139651399532616) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282128667113555558440) (lf 936839987327189000) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244399)) (node (node (lf 1071961176664260774) (lf 7084324435803647606824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712329) (lf 891797947766325260) (lf 1712329) (lf 1712329)) (node (lf 17248886993) (lf 1153035863346249742) (lf 17248886993) (lf 17248886993)) (lf 1135014319085289502))) (node (node (node (lf 13624270987) (lf 1144024269602144328) (lf 13624270987) (lf 13624270987)) (node (lf 8389107765) (lf 112161729380396) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 936839992360697894) (lf 6241820701) (lf 6241820701)) (lf 9445881521099734106302)) (node (node (lf 1269907) (lf 7527055294175667142684) (lf 1269907) (lf 1269907)) (node (lf 125908377182341) (lf 123157382692916) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 138005219033176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 1384489) (lf 6715398556030482104350) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 9372081013107238862932) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044949469739221000) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 16308936883) (lf 7379508369780556333096) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130494775464869902) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 747687704002871332) (lf 68727329415253) (lf 68727329415253)) (lf 864785690951942188)))) (node (node (node (node (lf 1204359) (lf 954858784151855150) (lf 1204359) (lf 1204359)) (node (lf 12282388647) (lf 7896125290236420390952) (lf 12282388647) (lf 12282388647)) (node (lf 65426781003799) (lf 137999849668628) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 140748629147686) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 1135023662652096579) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1044942876092203076) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 1843359) (lf 7896071240443822080028) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (lf 3277145)) (node (node (lf 11745452171) (lf 8265006123018195828766) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 138001863180296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1153011673955860492) (lf 139104127393965) (lf 139104127393965)) (lf 900827138327379996))) (node (node (node (lf 4630683653) (lf 1135006070465912884) (lf 4630683653) (lf 4630683653)) (node (lf 516157) (lf 7379481350381815316524) (lf 516157) (lf 516157)) (node (lf 778333) (lf 16845045782) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 9076861041537218084932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1006739465) (lf 1144052852273938499) (lf 1006739465) (lf 1006739465)) (node (lf 1581247) (lf 9298077843139431333934) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 1130531063107223622) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 88255274414891845003001860) (lf 9371900838335818137628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 8265105220901695832128) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 140747017928712) (lf 15638257831) (lf 15638257831)) (lf 3309923)) (node (node (lf 8707709974640019669132) (lf 9371900839435329765406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 17181138952) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 1062926485121859596) (lf 17114718439) (lf 17114718439)) (lf 864777994370547742))) (node (node (node (lf 4765048839) (lf 1144019869408149568) (lf 4765048839) (lf 4765048839)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1062939682415673380) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 1153049061915164752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 9297915703657241051164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926681115943860034904130) (lf 7527136372163099492404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1071971070926241872) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557309112516) (lf 9298113888429124780108) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638257833) (lf 891820483057057800) (lf 15638257833) (lf 15638257833)) (lf 3482023)) (node (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 1044920335097200652) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 936838887815544852) (lf 140753462198480) (lf 140753462198480)) (lf 774711505823563816))) (node (node (node (lf 3020005387) (lf 963882476215304259) (lf 3020005387) (lf 3020005387)) (node (lf 12953559221) (lf 9371900847131911159852) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1130531060959739942) (lf 15101305045) (lf 15101305045)) (lf 17249067261)) (node (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670170696942895236) (lf 7527136373262611120182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 2751782921) (lf 95668115193886) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947084) (lf 139652339056726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1107999865461932040) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 8929043885775664726162) (lf 7822239234749645635624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 7674737337554715590692) (lf 68727329169461) (lf 68727329169461)) (lf 918828892922937388))))) (node (node (node (node (node (lf 286725) (lf 11544059948) (lf 286725) (lf 286725)) (node (lf 16443154611) (lf 7822284270745919422504) (lf 16443154611) (lf 16443154611)) (node (lf 1098999269653364932) (lf 1044920335231418382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706483601589) (lf 8781587017975575740452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 42333143932933) (lf 1135019269370642508) (lf 42333143932933) (lf 42333143932933)) (node (lf 16980091061) (lf 9371954890327439704108) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1130537658029604902) (lf 16980353237) (lf 16980353237)) (lf 17249050849)) (node (node (lf 990895282651873420) (lf 7822230220953321111580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736542807803314182) (lf 9371810780636921724982) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 140754334580840) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 137998104625160) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 135247849783304) (lf 139104127639757) (lf 139104127639757)) (lf 3539327))) (node (node (node (lf 1597579) (lf 1135002771931029550) (lf 1597579) (lf 1597579)) (node (lf 1107989974220161190) (lf 8265096200508301541416) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 16845045780) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 8560181070686570725444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080497675) (lf 1135024762163740739) (lf 2080497675) (lf 2080497675)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 303139) (lf 109961632350236) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 936825693675814920) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 3020201997) (lf 7896107270340352737310) (lf 3020201997) (lf 3020201997)) (node (lf 16040730767) (lf 10402594824) (lf 16040730767) (lf 16040730767)) (node (lf 1648386740300070958) (lf 7674737324360576057356) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 10469531676))) (node (node (node (lf 107763146522757) (lf 918839882200670272) (lf 107763146522757) (lf 107763146522757)) (node (lf 1007679) (lf 9371729710346070769708) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 1153035867104346182) (lf 2089211) (lf 2089211))) (node (node (lf 106505) (lf 6715326497336932417564) (lf 106505) (lf 106505)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1130537660177088582) (lf 15101305041) (lf 15101305041)) (lf 3408159)) (node (node (lf 125905424130181) (lf 139648446742556) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877828) (lf 138551351017536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 114354578178056) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 7449468943) (lf 123155906297886) (lf 7449468943) (lf 7449468943)) (node (lf 5436448841) (lf 85221546573836) (lf 5436448841) (lf 5436448841)) (node (lf 16040960209) (lf 9076861010750892507148) (lf 16040960209) (lf 16040960209)) (lf 918841536971112478))) (node (node (node (lf 2751537159) (lf 963880282359513160) (lf 2751537159) (lf 2751537159)) (node (lf 2056347) (lf 7527172396562072010796) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1130538757407031332) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1099008059235991640) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291965458) (lf 7822194192156302082076) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 125907840344261) (lf 109963242962996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 140754334384208) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 100617059360903) (lf 7379472335485979164702) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1107993268392067080) (lf 7449976939) (lf 7449976939)) (lf 3342711)) (node (node (lf 532527) (lf 7084333443002902364200) (lf 532527) (lf 532527)) (node (lf 16309199059) (lf 1130534357749841932) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 891803990382395414) (lf 16443662547) (lf 16443662547)) (lf 954870334661230632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519279570988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443154597) (lf 9371810772940340330536) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269653364932) (lf 1071941932995690510) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1044925280483475492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112711552835723) (lf 963886874261880899) (lf 112711552835723) (lf 112711552835723)) (node (lf 9298023808193998979228) (lf 7379508373079091216430) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 891820488761327684) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 12819095695) (lf 7084369465202851627036) (lf 12819095695) (lf 12819095695)) (node (lf 13490512007) (lf 112162400469046) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 15637749927) (lf 7527091324072197799966) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 16844488712) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909)) (lf 774708756574732316))) (node (node (node (lf 872488965) (lf 918841538447507508) (lf 872488965) (lf 872488965)) (node (lf 1581239) (lf 117659019165736) (lf 1581239) (lf 1581239)) (node (lf 135254360342726) (lf 138004547862548) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204310323415) (lf 8707800059272789360708) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671480971) (lf 1135030259721961539) (lf 10671480971) (lf 10671480971)) (node (lf 17114325175) (lf 7527172397661583638574) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 140754334285892) (lf 1826975) (lf 1826975)) (lf 3195157)) (node (node (lf 1351843) (lf 7896125283639350624284) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 7896125303430559924288) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 1107962482066030600) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 95119232770189) (lf 7896125284738862252062) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845511) (lf 129752774836232) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 936825694213242892) (lf 17114718439) (lf 17114718439)) (lf 1135014318951071772))) (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (node (lf 1548459) (lf 9297969755648862617644) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 1153049061244076102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1225023080049508360) (lf 86871887822876) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 140754334302278) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 8412526040113757855906) (lf 6641584558137745408030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 1107975676205760520) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309933)) (node (node (lf 105015105872015) (lf 9372080983420424912926) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 1130494775330652172) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 7674737325460087685134) (lf 17248919785) (lf 17248919785)) (lf 13087522846))) (node (node (node (lf 11476770955) (lf 1135017065582231619) (lf 11476770955) (lf 11476770955)) (node (lf 4362575901) (lf 9371846803936382615596) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953199) (lf 1153055660595642472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253979) (lf 6641611578635998052380) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 116560312827956) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 138004547862616) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 8486285992611741450374) (lf 94568603549726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1044943972181000200) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 3691421747) (lf 8264925063722461151272) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 137998238908430) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 140751447654422) (lf 16309182643) (lf 16309182643)) (lf 1134999476013858856)))) (node (node (node (node (lf 1335429) (lf 900827139535339566) (lf 1335429) (lf 1335429)) (node (lf 65424633159703) (lf 109962437656616) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 90170355646484) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 936839987864404006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 112711552966797) (lf 14227767331) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362592287) (lf 9371756733043346669614) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1130517868833275972) (lf 8523620447) (lf 8523620447)) (lf 3285391)) (node (node (lf 12953313437) (lf 9371765730346996776988) (lf 12953313437) (lf 12953313437)) (node (lf 14430036103) (lf 9298113876334496874550) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 11745468587) (lf 7527136360068471586846) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 91269867290632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 7305649320498383061004) (lf 139104127590605) (lf 139104127590605)) (lf 864776894858919964))) (node (node (node (lf 1409392645) (lf 12080930868) (lf 1409392645) (lf 1409392645)) (node (lf 1482921) (lf 139649252048936) (lf 1482921) (lf 1482921)) (node (lf 53332287348809) (lf 138001863180310) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 1044942872669519940) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 9371810785588483047582) (lf 7822338317239982850094) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 108859906261062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326231)) (node (node (lf 1351717) (lf 9371864809538799108124) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 936826793187459080) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 1062952877763674276) (lf 8265096195010743402526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978771065159878) (lf 138005084798984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 9076734909961325903884) (lf 17114718383) (lf 17114718383)) (lf 878296495940796446))) (node (node (node (lf 4764852231) (lf 1135012670153392192) (lf 4764852231) (lf 4764852231)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 137999715860516) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 1098992666073038928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801122323) (lf 7895963154052764991516) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412161093) (lf 100067638165556) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 30239724216359) (lf 7527028273677414498334) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747652) (lf 9372081006510169096264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059530792) (lf 91265370996744) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3285391)) (node (node (lf 1071952929991475342) (lf 7379472340983537303592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843409) (lf 936833944040112140) (lf 1843409) (lf 1843409)) (node (lf 1153052362330144976) (lf 1098956382189322254) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 1144003926154002462))) (node (node (node (lf 7453250302387237781643) (lf 954875276826345507) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009373) (lf 9371864818334892130348) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1130517866820010022) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 1269899) (lf 7822203199355556839452) (lf 1269899) (lf 1269899)) (node (lf 8412670172896167502018) (lf 138550545711156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 17181139032) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 2751782949) (lf 7084333437505344225310) (lf 2751782949) (lf 2751782949)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1062963868517138440) (lf 68726792478797) (lf 68726792478797)) (lf 3473789)) (node (node (lf 12282388627) (lf 8264952085320225423400) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 882790748645785614) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 1153012775078117412) (lf 68727329415221) (lf 68727329415221)) (lf 878307491996762156)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (node (lf 12819292327) (lf 112161460944936) (lf 12819292327) (lf 12819292327)) (node (lf 65426780905495) (lf 107762541953044) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1153049059096592422) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 918828892453707914) (lf 1144030862041055299) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1130531062973005892) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 1581213) (lf 105563585773596) (lf 1581213) (lf 1581213)) (node (lf 44535120453701) (lf 139650191573046) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 639588113840177160) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067)) (node (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 108862053597192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 747674509863337996) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918841536836894748))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (node (lf 499763) (lf 7527055302971760164908) (lf 499763) (lf 499763)) (node (lf 761931) (lf 138004279394326) (lf 761931) (lf 761931)) (node (lf 1144050110474928310) (lf 936857580050448454) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 122893) (lf 1144052856904466556) (lf 122893) (lf 122893)) (node (lf 17248559295) (lf 9371864819434403758126) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1062958374113345606) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693)) (node (node (lf 99517413531813) (lf 8265105201110486532124) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 117660629778496) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 114354578161672) (lf 16577847527) (lf 16577847527)) (lf 3178857)) (node (node (lf 1062952877763625100) (lf 8265105202209998159902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065127054) (lf 17181925384) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203773452463) (lf 1071933684510818316) (lf 140203773452463) (lf 140203773452463)) (lf 878307491057238046))) (node (node (node (lf 11208351879) (lf 1144019866924638272) (lf 11208351879) (lf 11208351879)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1130533259848810532) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 9076861048134287851600) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47830836371475) (lf 9371702679952213475356) (lf 47830836371475) (lf 47830836371475)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1130534362313244752) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 9297915704756752678942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 936856480001851400) (lf 15638241481) (lf 15638241481)) (lf 3195253)) (node (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 15101206729) (lf 1130531059214909452) (lf 15101206729) (lf 15101206729)) (node (lf 140753462165712) (lf 114355115524116) (lf 140753462165712) (lf 140753462165712)) (lf 878296496611885096))) (node (node (node (lf 42333143932939) (lf 1008918473160097859) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1062940781927301158) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 10478164998020038606860) (lf 9297942725255005323292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172895966150788) (lf 7822284278442500816950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 7046766631) (lf 9297942726354516951070) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114897932) (lf 138553498501216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 140751447654408) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3383707)) (node (node (lf 1482805) (lf 8264961092519480180776) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 936833944174329870) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 8707755005684329529380) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 918828887084392492))))) (node (node (node (node (node (lf 155655) (lf 11543273516) (lf 155655) (lf 155655)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 120960574963908) (lf 1130531059349127182) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664461525) (lf 9002947946860493013028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42334217805837) (lf 1144026466477916236) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992669) (lf 138550008840236) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130538757541249062) (lf 14832803997) (lf 14832803997)) (lf 17249050817)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1071986464089030764) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 7046766601) (lf 9297969747952281223198) (lf 7046766601) (lf 7046766601)) (node (lf 114912724033677) (lf 85221680726024) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 17180590088) (lf 130307900154029) (lf 130307900154029)) (lf 711654507528044572))) (node (node (node (lf 1335443) (lf 1135014320159031342) (lf 1335443) (lf 1335443)) (node (lf 12953510069) (lf 116559507521576) (lf 12953510069) (lf 12953510069)) (node (lf 1108007568553951430) (lf 127553751547924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 1153030369411907652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080497671) (lf 1144031966183538774) (lf 2080497671) (lf 2080497671)) (node (lf 17114341567) (lf 105564793733166) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 1130537660042870852) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 319523) (lf 9298059818845317169180) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 9298059838636526469184) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 76971719622664) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 7315234853) (lf 109961766567966) (lf 7315234853) (lf 7315234853)) (node (lf 16040681671) (lf 16845045768) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 8560181039900245147660) (lf 17114718443) (lf 17114718443)) (lf 13087506460))) (node (node (node (lf 1105927) (lf 918841539252813888) (lf 1105927) (lf 1105927)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 1044943972181147718) (lf 2056435) (lf 2056435))) (node (node (lf 5435924489) (lf 7526983236581629083676) (lf 5435924489) (lf 5435924489)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1130538759688732742) (lf 17248821469) (lf 17248821469)) (lf 3440927)) (node (node (lf 99517413499013) (lf 9372080982320913285148) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 139650862661696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 135247849242632) (lf 15503777959) (lf 15503777959)) (lf 3178861)) (node (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 738675560435449868) (lf 6510223437) (lf 6510223437)) (node (lf 17248936169) (lf 7674584203072756809742) (lf 17248936169) (lf 17248936169)) (lf 954849988058832926))) (node (node (node (lf 4899282953) (lf 13423108168) (lf 4899282953) (lf 4899282953)) (node (lf 9224227824150015983770) (lf 7822320301741961707564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 140748495478820) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 1108015258624950360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777044238822162438) (lf 7895981168451274506268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377215173) (lf 9298059832039456702516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 127553751547992) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 1925323) (lf 139651667968076) (lf 1925323) (lf 1925323)) (node (lf 7449960523) (lf 140750642249736) (lf 7449960523) (lf 7449960523)) (lf 3449251)) (node (node (lf 368681) (lf 7379481348182792060968) (lf 368681) (lf 368681)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 936857579513495574) (lf 16443662515) (lf 16443662515)) (lf 11274616867)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 1098981675319574692) (lf 7527172394363048755240) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283844) (lf 1130534357884059662) (lf 134155184283844) (lf 134155184283844)) (node (lf 1135041812513980628) (lf 1062939679261392932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95118293049477) (lf 963886881576763476) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 891820486613844036) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3187075)) (node (node (lf 14966579343) (lf 7822239228152575868956) (lf 14966579343) (lf 14966579343)) (node (lf 127008023060679) (lf 9298077847537477845046) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1108015261108060268) (lf 15638241445) (lf 15638241445)) (lf 3440973)) (node (node (lf 15637749925) (lf 100066161770526) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 10402054152) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1152999579327774732) (lf 16980484301) (lf 16980484301)) (lf 878296495806578716))) (node (node (node (lf 1409359877) (lf 954862087988478004) (lf 1409359877) (lf 1409359877)) (node (lf 1499305) (lf 9371909852132142661672) (lf 1499305) (lf 1499305)) (node (lf 135254830145734) (lf 130852286480404) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204310323383) (lf 9002947964452679057476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745222795) (lf 16912769148) (lf 11745222795) (lf 11745222795)) (node (lf 12819226783) (lf 7822320302841473335342) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 936857584546742342) (lf 17114587295) (lf 17114587295)) (lf 3162391)) (node (node (lf 1368227) (lf 8265060165114212745244) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 140746883694600) (lf 7986798663) (lf 7986798663)) (lf 3490145)) (node (node (lf 130303739125901) (lf 112160789856286) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 138004547862536) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 8560226075896518934540) (lf 1958119) (lf 1958119)) (lf 1144000075715338268))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 1548443) (lf 9371756731943835041836) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 9076861042636729712710) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1204243) (lf 9297870667660967264284) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 114359611883600) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760168) (lf 140748494503944) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162479)) (node (node (lf 131403384938639) (lf 6420241649148895789096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712333) (lf 882790748511567884) (lf 1712333) (lf 1712333)) (node (lf 15906709713) (lf 936826793724870670) (lf 15906709713) (lf 15906709713)) (lf 1134996726899245086))) (node (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 8389140541) (lf 7822338316140471222316) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953151) (lf 9076870070726705397868) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1286299) (lf 7084333436405832597532) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 138004682096728) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 9297933719155262193694) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 138552693194836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 140750776483848) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 12282405043) (lf 95668786282536) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 738675560569667598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 17180590102) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783720904101576748)))) (node (node (node (node (lf 1597573) (lf 918829986596020270) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 9298059825442386935848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 137999715434516) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298262528114529304756) (lf 1044926379995103270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 774704907278172292) (lf 14228414548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8523358271) (lf 7084369475098456277038) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 107762542116932) (lf 6510338079) (lf 6510338079)) (lf 3293443)) (node (node (lf 15100797085) (lf 7379562406379015110684) (lf 15100797085) (lf 15100797085)) (node (lf 15503777927) (lf 9371900852629469298742) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 140754334629998) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 11611234443) (lf 7822284265248361283614) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 137999849668616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 7674584201973245181964) (lf 139104127590573) (lf 139104127590573)) (lf 878307490923020316))) (node (node (node (lf 2483134469) (lf 12080144436) (lf 2483134469) (lf 2483134469)) (node (lf 1581225) (lf 9372080988917983051816) (lf 1581225) (lf 1581225)) (node (lf 53332287332425) (lf 138001997414422) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 1098986069003272260) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11745353871) (lf 17047249022) (lf 11745353871) (lf 11745353871)) (node (lf 1581121) (lf 7896125293534955274286) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 138001997561926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 9298113881832055013440) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 78071231266824) (lf 16577798375) (lf 16577798375)) (lf 3195235)) (node (node (lf 1062944631225090188) (lf 116558836432926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999913480043151502) (lf 135250333057032) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 1153035863212032012) (lf 1958063) (lf 1958063)) (lf 878297595452440606))) (node (node (node (lf 2617434119) (lf 1135012667535679552) (lf 2617434119) (lf 2617434119)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1044925283906158628) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 1107999865461997648) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46732801187861) (lf 8264898035527627112476) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 9371765743541136310324) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1062963871671484496) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 88858040197222780681601030) (lf 7822176178857304195102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325892) (lf 7896161338824648720460) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621353596925313064) (lf 1107976775717404680) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3309935)) (node (node (lf 1071961176664260750) (lf 7527046293573482151976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085556937) (lf 1130517865075179532) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753462198504) (lf 140747018534926) (lf 140753462198504) (lf 140753462198504)) (lf 1144001175226966046))) (node (node (node (lf 1155085) (lf 954875276826345539) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 116559775957036) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 137999850078246) (lf 6241755165) (lf 6241755165)) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 7895990175650529263644) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 139650057355316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 17180876888) (lf 7315726437) (lf 7315726437)) (lf 3195205)) (node (node (lf 22542605918217) (lf 7822203200455068467230) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 9371954913417183887446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1071971067906097160) (lf 68726792478765) (lf 68726792478765)) (lf 3506557)) (node (node (lf 16308953267) (lf 98967321215016) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130511268139532302) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 7674728330355460833316) (lf 68727329300565) (lf 68727329300565)) (lf 900814494413422636)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 16577388711) (lf 9298077839840896450600) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151174) (lf 138001863180308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 65428660084791) (lf 9076861025044543668262) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7527046286980775231620) (lf 14362632278) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1062957274601717828) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 1843357) (lf 9298023790048298139676) (lf 1843357) (lf 1843357)) (node (lf 48933166964805) (lf 9372080996614564446262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 76967156219912) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 15771984011) (lf 9298023791147809767454) (lf 15771984011) (lf 15771984011)) (node (lf 14027415751) (lf 138001997414408) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 7674728317161321299980) (lf 1957999) (lf 1957999)) (lf 954848888547205148))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (node (lf 499739) (lf 7822203208151649861676) (lf 499739) (lf 499739)) (node (lf 778323) (lf 129752774836246) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 8560226107782356140102) (lf 1024123) (lf 1024123))) (node (node (lf 5435940877) (lf 6198817663272125448220) (lf 5435940877) (lf 5435940877)) (node (lf 1581245) (lf 116559910174766) (lf 1581245) (lf 1581245)) (node (lf 1585320401323098192) (lf 1130533262130511942) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490077)) (node (node (lf 95119098552453) (lf 117658213859356) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 9371909865326282195008) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 135247849226248) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 1433647) (lf 117658348077086) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 698136016963354636) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 1098955282677694476) (lf 17114718383) (lf 17114718383)) (lf 900806791725080606))) (node (node (node (lf 13355835527) (lf 1144021520621748288) (lf 13355835527) (lf 13355835527)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 1153055658985029712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47830836371463) (lf 6420241642551826022428) (lf 47830836371463) (lf 47830836371463)) (node (lf 97926681115941660810297348) (lf 105565196386356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 100617059377319) (lf 9371702681051725103134) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328511995280900106) (lf 117661435084876) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638241449) (lf 107758045659144) (lf 15638241449) (lf 15638241449)) (lf 3162487)) (node (node (lf 4362461229) (lf 94569274638376) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 140753327947984) (lf 1107999865461932052) (lf 140753327947984) (lf 140753327947984)) (lf 864783498371137576))) (node (node (node (lf 3020136461) (lf 13690830915) (lf 3020136461) (lf 3020136461)) (node (lf 16980123837) (lf 117659287601196) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130533259983028262) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 85837127663780156267462668) (lf 9371729701549977747484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1071984265065775208) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 57727112241161) (lf 6715425577628246376478) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 139653010145376) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484331) (lf 127550328864776) (lf 16980484331) (lf 16980484331)) (lf 3408255)) (node (node (lf 64324987297813) (lf 100066832859176) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1130517865209397262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 936838888352776228) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 918841537910636588))))))
set_option maxRecDepth 524288 in
private def p26267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4417c40039c16000a7ddc38f0706118a001cfb100053e6621184628007000c6f8804d1f3201a27dccfb100d13ede252846286071acc3aa83029f073e0c7d8c02f1bb53e0e026810f9e5e3e0c37f4003800637ec6ff810f1f4a3ec27dac6f71f29043e6ff8c5318a203040628dc71b2e043c7d8cdf700663e5437b876b0d4a01a47c9c04b1bc5043e286834b021d000e0978e030a6e0b140278f9302da05bc1088de31f6201a40018dff082e039c35987550e060c1c2958fb3818238140e78dc69f6306fc35486e70eb203046e381cf1c0a15947d7c52b0b453e4e02782c518a6314406080c51b8e365c6ff855f0ac2043c6fb80331f2601a2087c06b025e0b2c02082f905f600a41c7838307ce118c252810f1e8612ac0af86389ee33dc436e4fad9bee14047058e029f57013c7964223809e3e12110c2210446099a7d4c76b0e6e13527d3c12f02dd1d7e3b4875e9f4b14e41a5850d0ac53e4e352876b0dee3e4a7d1c5a30e4e1d5a7d0c17b1be13e463808f2e8d4f1a9c39386db1f213e7e70283b11b8d3e7610f816e9f370b0c01982de9c1717347054f998d4e1c9c36d8f989f23056c7c881c31c093e6602681271c16171c702852d1eed3e561618f949f2f05740ab852d1f2238127cac0331f270b7c1fa8dda9f230ec40e08dc69f1f1da43578f819f02039a7c6c6b90d893c8e79186f69f1700cc7ba4f89824e14cc0ae4f878382056a7c2c2c50a5e10541834f739ee601a27c1c7690d4601a27c0c0d11bb53dfe39386da9ef33de42a94f7d8aa63dee7968f799e261cf27bbc1c302b53dd6161850507e60b7a7b9c6a91ee31b9c3838f2c885f03046e38f3b039e07247a48391070606d41da827d0942048a181c2c50e060c0a216c42d08a210ba7b7c3e308553db62f1851709e53dae1fa82de9ed3012c073800300d13d7e01980689eab08547af40e3858a0c1c0718f550e053d9e297841d060d3d967a6804f0e8601a47b1c7270d4d3d8628585629ebf049c7ae4f279e4e01a27aec52700ae05727adc5e30c753d660738f578db23d563aa86b29d6b018475a4f53895210aa7a8c48708113d3e25585b30ce13b061588ec08c330d841db46138c32136c3094f4d8a4a154a7a5c51b02a53d2603580969e8f178c3084f458bc6145c308417185560abc0b841ab8ed21bfc7964139824a00dc0d581389e8701ac05c4f4180d6026a31ec6450c861a2a31cc63909c618f279fc54502e11e061518ec48ecf08643c086e18ece1b820cbc1b5037a065c04c4f3d885218d279dc06b01313ce607a80ef01313cde1f285ee9e6b1c043aec76b0eb93cce098819700513cc600e84f29e5f14cc796c2c506093cae162805b060d3ca6097854109e53c9e37886a29e4b12841db4d2d8192032c6964f238ed61a92790c5511e3f056c78ec6f10e793c6e37f87690d453c661a08327173d3c5e0ca81d08e2b1d9c38a476f89e6191c2f484628d371dbc34d8f158e5612e216ec2c305b93c4e3b486fe9e23049409c464d8c7e1932786c6471e193c3e16184fb06660b72786c5e508c53c2e27d83370aa53c260ca807101713c1e2548110814312bc1598676813b027400880a09e0b120c17183948ddf181c30084f2887b09dc2bd865086fb1cbc39886ee86f30de421e837c9e070a9c33b4f0181d612e41fb80fa8cc3122433046938c86197c33085e30a2213ca348c00d0d261a4277fc4bb0cd23bf63bd87289df70ac433c4ef98a1a0bd277bc5210aa93bd627e81389de70ab433944038802100c2314ef18962048a76bc071039202e2268c62509a2154a004c00900023b5a777c1f704cd3bb624183988e370b341a6853906311a5634a871b087139d673a89311dd7020c47446798c8a19e2772c2cb1dc93ba6165812d008600a2773c4e509ae3b9617e83cb05f53b8e289838d05e93b86289838d05f93b7e24184629dbb3b6c2a946ad8ed61ab23a7c7690e9d30366078c0d08c53b6e367873e9db3146c02182f88df71c9c37d46d3891a048a367c76b0d9d1a6634c86d280eb03d403a4ed789f6154c75482de9dab1d5438d4ecf88fa0d841e683949d930e8c76746c39d921b0a769c59f03ad1a8636186a11da31ca425d4ecf8742075a766c12f02e13b2e05b81d69d931df43944ec7816e3b160ca81d69d87120c2034ec18c8a12ac2df86769d7f04bc2a381709d7b0f8c206474b8ec21d2a75dc5e30c1d3ae632186609d6f1dac37b4eb58a8e05ba38bc77d0e2d3ace35c872a9d6339fc3954ead9d5a268408e88d09d5b046475646d18df61c9c3684eaf89120e6a36fc27d1d2d1aee36f87670d753ab608989208ce719143394eab8aa63aa637b876b0e7d3a9e0ca81d29d4b135c31b4ea38d3a1dda750c0770ae63a5a74fc53d0c6d3a76177840e9d37096c0ed4e99826204cc1334e97832a06e274ac6430512166c3314e838c7e3a0a749ce8505713a4637586b98ee21ae2747c13d050206ca746c2cf05a2118a745c1ef1d13065414082669d0f03ac23c80fa9d0b39fc3754e8388f2193a39ac6cd0de31da436a469f8d3e1bc2347c68f0e6a1352740c3e3081139fe3b8876e9cfb1ba473dc77d0d8539e63c186c98e621b223bdc77d0ef539de14081b48d7f1dec3be86e88d3b1a7435f4e7580fe020453944bf86c60e4a25ec4bf087612f2739c57104c2118a738c3670769) (q (ReplayFast.packedGroup 6 0x1bce19b8d488d971bcc36546c18de61b02372c7310dc91c8e398872e86bf1c9c1af46978e4e1a5a382c7270e091c463ad87108e131d6c38446ab8eb61aaa346c7710d19091e3b882468e1b1dc4386470b8efa1c2a390c7550ec500363b4800c89ab1cec26a471f8e721352222c72508891c7639084448e171c7422246e58e461112346c71f08890d7e385835e848f1b94123400d8d1a003234bc69700193b5e02d8f8884470cb41114171825e05c275fc12d1e953ad63238f368273140c09c4e958c8a3d3a745c05b1e5d3a0e0788f068cc3190c3304e098c8a3c0a703c2cb1dc538161658ee09c070b2c77c4e0180ba3b5a069c0f301a517be32385ee834304c40d046718c8a19c233ac6450ce919de322867682db04bc0b6416b825e05aa082c0ef0209054e096815282a304b40a8414d825a05320a7c12d029d05a6097816885ef0b2c17b42fd85960bf22b8c6490ae1197e321865e8cbb190c32e465b8c86196a18cc2cd063107ee09981fa87df0b441f7411181e20442331c6430cc537fe13c8e8285f30b2c17c42f585960bd26fdc4ab0849028632280a09bef018475f4df185963b626f1c4891d291d161c382f8860314941628f79060106f619b8744836f06dc12681bc9bb7112c1dd4dc78b6e1762297c057024e14bc7ab8f5c89a30cdc2684d9783ca2ac26a4c03b09a11d960be876481c7144c07146e785523a2a36ec6e70db9314e10d826698a305f40938ef703863c7a3b5c36107311d9609381c31e411d4e2928f708e8b00ec7858ea909a11c4e25686ff86c20ed2358c12f0d611b561fd86b58e561aa63b8871289a30b0c27d8f6a871f0b143a94305895a048a16fc2c305bd002e2928f2c800735246ff83050daa000c0c38411071e37ec2688df11f260d0c00544d180060d0c0978eb5042213446f186e70d521ad47b446d59a9237fc18280030a9606446f180030686061c0258fb908220e3c6fd80610006061c1a186a90dce134475f87451dee3eca268c7650e8a000c108821f1c12148c268438f80060d0c1628525009e0e3c18344d389f23d32182cd491bfe0c142698de31f26000c1a181870ed637c4005c6ff00161b5237fc0030a4e049c0c3815b0dfe3e3a3b5c12f1d6a087c70484191459134e18280031a9237fc2a5819109a6378a3acc02f00d1134e0308ddb0096000c1a18187005e01a435486e70e8a134c70485230aa9134e3ac84d28ec302bc0144753882e0c1a3a8c1271eed1cde097821f1d691bfe2938f268db313ec2908550860b0c146fd46b38a4a3dea358c5451f390c166a4804f00060cbc29282c5071e0c122d2c5230aa1134e0978003043e3cfc31c81bf0b7e199470285210b4910962df8efa871f000c19781870dfe002e3b486a31f71000e6a4800b02f6378c26986b10005055e2128f9880073804269800302ae002c10a8e091bfe0ce46fb8539059a0c6c18c84a50846380428684d3059a000c18d8c5318a203040628dc71b2e0ea40208463071e0be20e6c3af08c5055e269800b009a049c6f181cd00be371c0e081570db21d543598736839b134c6f1800b024e073435987550db23e5a39bc00b009a134c0e686b180be3f020e6ce0109a614e4166800306360c642088f808017002c6f8416f8b4613543a8876b0e6d002e6a484d300c2380429c8de30096000c18d818d1ec2381c097816f043e38242f0821102da06fc166831908223e942b181cd1bee16dc28482c31c0a380c29485650b461d443a9876b0ec21cdc358800a9f23120c2044f8f83863e7a77fc4951dfd1d263b58748877b0d8423143b98772114c1de44d39bf6000c2698dfe9f0f1d843a94f59835214041ba80d88dc7013c0688215083a3d647c446a78b461b74373875889a70cb46a440e78efa1b8c123400b89aa002c073400380061a9c02f84d29f070fdc21c46a78d4e000a793c12702f63e1a37bc4a109951abe2f186348d4f1a9c6f880471bc635246fd8533058a37fc20b83070dfe1da43518ddb005e05ec03446a780ba134e6e380c11a91000e0018d48881f04bc75a440b8816112420742fb85960bea217c45908a6109a0aec6f70ed6016c7c840cf80760fd406882df01ce1bd43b486ae800738040678003085e05cc0ae442f9f62134c26681cd1be201343538068839b06340aecfa51f59040622c842681c70b2c0208fbc819f37ec0678173009e05ec0608df11b8e04bc29d816f043e057470440cf9bf6013c00184f5099a314c62880c1018a371c6cb806b1bfe3e0c6f8812f0a7606340b6816f0ac6378c0e681c904360d4c20b826705960104080842f0052041c06780e29c170d841dd4003800603146cb40d98aca15f2032c07901b1000e00180651f4114c620886388a5f034407340658a7604bc001817302de084403280c11b8e087c6f18e0902ba37ec6ff8f9508323e3c37a415d8a7604bc0b9816d039e381429481bf1c1614bc70187050aca3e8a001cf93000638247da8df11bc63ec42988127042a3c9c0ae4fb59f623f047df8dfb018a365c0978c5318a201ac1d483af1f8637dc03486a50ed63ed46ff4fc3859a1434020834b05f20bec1c7802907ce118a7e0c0c11b8d3e560358539059a37fc7ca8df700820d2c0148319075e0fac2154f7f9efe1c127dfc0031c12013c29786ff0ed21a8c7d8804f00d114be2978f2c9f7b) (ReplayFast.packedGroup 6 0x13dc07980f5025e00a416582cd179e2f4c19085510e7a3c4c7d5904f20a7069c5e34fab9f56061c5c14fab81ea03cc7748bcf0a4204bc8298029059a2f4c1908fab1705414e07a80f31dd22f3c0158b83067615443a18f6320a301a4060804f177e0e8c5e9504f859a2f4c19083d30ff11a5620a86951f090536106814ca09b021c07e41458ac206440968029028a13ca2c0c5810b1613ca825c2d1059a10a2824c5130a221012376c46b1d261942370c6e10dd9411e324856d8ada118a822c4950c8203ac236868ca0870f8c20350418336075a81fc2cb059e0e4a81ec5890afe13ca81dc6030c1213ca81cc493092a2cfa81bc4e309ae185281ac58f073540ce236900ea0630d848118392a05f11b4807902d9d6612e2815c46d2053403c813ceb3097540962ac830f06a1408e28b82fb20430244082501f88b2114c215501d82161b0c25c501b8ef639ec1508ff70216167c05183bea033129408083bea02f0f8c80ac4a520270c242145011879e382a807c27500fe03f2806c495092e2682805c15f03a9402626b84e10b3a17627f5c28b0cbd07662468fea83ab076412a81d4a00f163c1c950059e1a0fba801c6811fff16d47ff50018d3e11127ffc2b10ced05ae2a2816a9ffb0fac0694ffb84fe3ae27fcc449085505a602e81689fd3103c1dc47739fd21dca7fbc2a1093a19a27fac4a71c1101d61b480749da7028c7694ff38a2a05327f8c14d1fdf146428a86629fdb0bfc1df4feb85163ae221ec47508793fa638a83fe9fcf16342c184f29fcb0a5c3334fe384e617ec3274fcd85123f327efc5bf1fbd3f860ca8fdf8562075a7eece850c9d3f6e28982fa9fb3102422c83988d8f1b843634fcd88fe3f327ebc51705f13f562a0816a9fa716d415881d300ba075a7e8c77b0cd13f3e1f380d29f9b1a147e44fcb87c610a27e4c5911d713f1e3bb872309693ef615086671cf2042a791cf0d0c293c6e107825b0369397637287829bcb188c33346bd8d7a0dda07fc0d701fd1af638886bc8eeb14640a6437b8eea1c441bd4d5182be07426a1cde51a86016c02c8d409a8737946a880571a853796025804d009e37926c5c04d065a14cc0348f1b060d133e2678fbd1b160e940658e5c9e3b017478e475989fa1542268c02f0eb23c8c268450587f214127e2c0330eb5352602e8d489f870e841cc4fb9805e0ce47cc4dc58a3637127cbc18b02a139be13385e703f539ae02082f6806f13f401b4e678a36010c17e4e4f9ec61d0c2664e138342099a2b7c56f0341378627e85211dba00da6ecc04d0ea1371602182fa899f37147358d8b099e0d0c73344cf9f72384c6c58de11bb201240348de11bb239bc6e28e6b0a42384c3518f630e9e1d0c26785509bc337847278dc5074617627bec1c7073938ee1a487389bc3362c6f08e3a9ee714847be4e3b9b8a39ac6c5804f1cde14847b94dc59b16032c72e80c51b8a3efc71d80331f7a0e8c7278f971cde14ac0278f739c263dca7e0c1ab0d993efe286834f0e73010439c4fb18a1a3ec20e6c3a903991d4629687509f7b37640608d8a9f73362c6f0c02f1bc13ed61918f2c86c70d8c2b846d187ea1b427cbcd8b1f2e0c8c0208e3a9f6714e41a58f609f630d2c17c4e1f8a8e05b2709cd8b1c3e06047094f979b160c6c19483231f2d387e6c58fb102f6387a7d8c1731b16061c7d88e6b1cba143c29d83d30ac53ec60658d8a9d573aac16e4037806e06947884fad8a3205427d1c2811d2d3e86287814e9f3f0f8c7db4f9d89061daa7ccc3f505bd3e5e72e8e3b0a1a1ce2368c5071e221b4416f4f958a3605427c9c51b029d1a5634a87029e0f149c783439d8a4e05fc0ad4397872e112c1ce4f8f8a66016c0e18e729f13164c2ec45558aaa0d8422383b49e3b073c2a08ecc9a93073c6a44ee39e3a3b8a1c7c059071d1c862f08f750c4a1c8437c4f818e5212e27b8c4b90d1a1caa267c4cf1ee13ad60fb8eb49eff1dfc3344f79833a13ca7bbc45108b20eea0b8c1711ed53dc60e285a29edb149427d8f7c9ed712b4088406d8ade01b40d04f699d521532787c36f1e1d3d9e1b083929ecb11fc32d4f5d88f6101a783cf071e013d5e7898e8a9e9f3adc39f84cc9dc700e477145058a0a0b7a7a6c4ad055604427a5c1c102b53cfe28682f89e7b14dc2b14f3787760d84797c06f01311abe29b86ae8aaf101c22c83948aab0d841ca44cd8aae13342aa4f27895e0442790c10502450d961b28074989f313462784629e3f096c1124f1d9d523be2783cf1d1df13c0e77c84fb00761cfc75b82de9e03014c0e0852702b53be627d85509def14fc18c4ef59efe3b5a771c3711e1d015602a8e9c9ce739cc7454ee18a260be276cc45108b20eda74ece8b0a660704739c7070dba056a6a4c54102d91da6223876898a3128430c477d8a8e0c623b8c53906311da622583b68ecb11b478047638a8a3cf23adc32f1ec91d5629387648e8b149c628473b8c9239ca39cc2cb0e89134e19584d28e630b2c7b6472f858a3d9a393c1251de910f631f843c8e4b120c74e40fb81d603ea085c0ed0215194e31f86528277049409d40fd81d603f207fc0eb01fd03e607580f885b70b0c16d42e185860b82084c0ed02110c1e162830682b7049c0ad4159824e0562335c6410cd5199e32086668c9f18fc32746518c7e1942334c6410cd1))) (q (q (ReplayFast.packedGroup 6 0x3145e7452d830e03cc07a8ee9018a2f1c01884cd0e863d8c8288145818a0512281c503030e3d3c37980c51781140e27d8b830a0605cc0be8b950a5a1bcc5c5452d8d622edc2918f688a0706ac29085230a4e2ec45db8b95043e3c74169c0bd170d06ae0de8b8a826b04d40d58bac84bb0e8c60441ab826a03145ef4139867233aa09ac139026a2e0c12e80bd035509760d4824f04c206e4230844f07322e841b98a7283570e945c3414581962f5209cc0c5026a04e40608bbe8273032c1d28bd4826b04d400a8017049e09840dc846108ae095c227845d0e7604e40e9814502e606ac0c081870a06097422e8bc717b6143c29d86b105a5140e06281aa869f1d3437d82dc85a713cc0a685ee835705140b9826104ae04e40e9844f08ae118422e873b026a005400b825d0a060b4c0d58183175214ec28686b109e617bc7b08fb3069e0ed2281cb8302722ec42b281bf17323d643a3874f0d4d051609c81350056051429681ab034e140c78886cd0e9e2ec40df85650d4f168c295826104ae2e0c5ce80c91d922e82296c261037e095c5d88565170603247ac8ba10e8e3b243a78faf173906ae5cc80431721051609c8135005606ac3f181450a063c44366874f04c2095c0df80cb018a2f545f18ec90aca168c2958bd28357098412b813903ae06fc07980f51dd2032c0628bd517c606ac764856517a614ac02785a31e5a1c143ab41ab979e0c8c0d544e78746336a0d5cbcf17a60cd41d18bd4828b03145e34143892e407209cc13901ea03c405e814301722e1a0a1c0c5027304d409c81430fc600ac5e38b830a06060478886cd0de205140d58dd9179506ae5e385030056060478886cf0e7e06ac0c68bda835714842a8834317b105161278261037203d40788c6b139d050e5f180c5176104e609a824f04c206e423080f301de113c22e80f51dd20e6c09c8ca317c62ec461783750352238c0a28143148e035c2038a6e828b275c0bd8187190233fc29d816c8273113c23080f501e63ba41cd8135049e09840dc8565028a06ac5e78b830a0204e45e5816d0a8e14ec5e98bdb0646013c0c38f72827305ec09c41ab8352139c1ba8a3d03c6275a0a2c0f501e63ba40158143028a06ac273c0c517310b861a18c96835706a407783750a023d6451e88e3148e1d340e186fb05ba0b8406b8c191716062c19d8c26828b05cc2b28b83027206245e54139838614b402686a702b504d61278261037211840798257089e03d409c81ab025a04d477484e700520e6c166814520ba06a47e28be3179e2f4c5e5905703a6070c5ed856117060c8c40a4145849e09840dc81ab01ea03cc0968029089e1184774839b01de1fec3c7814501022f7a0a2c24f04c206e4227846101ea03cc0d58ee9073604b401481350272095c7e281d3028906ae09c824f04c206e4079825701ea1e343f187fb0356074c0978029059641748318e9d1f562f6c2e98be89d3b03bc82c41ab8fc60516827814508c203cc22b80f5035604bc01482cd077d31ae0e280b9177d1f8e3f1905317bd1e3609c824f04c206e423080f304ae113c07a839b059600a409781d3028a06ac82787e30f1a2f7a3f1c1a50352316a0d5c1ab038a070464041ab88c2115c227845d17e2070c606414581ea03c405c4139849e09840dc846101e6095c22780f520b6417409c81d1028a06ac0968ee900520e6c16687e317962efc5e78bd300a63a741918b828fc706a43f1904e8357095c12782610372416c09c81d120ba1184079844f01ea1e340d481ab209e00a4165839b0fc71fec1ba8c6b03822fd23c6cbcb177e2f1c0e081a7209d06ae1278261037241740d481ab079e03bc0d4878d01021fea0d5c24f04c206e482e813920b605143ed84df08c2115c2278399076e1fec7e19062828b416c230844f02e606ac27390610b920e640a244e781e603d483241ab82e606aa09cd05d049e09840dc905b08c2113c1d28399027205cc0a281ab979605d40be8bc71f422f6a0a2c0f301ea06a43fd906306e63ba46398175000504e61d883a501e603d40a281a90ff6418c1b982cb1dd231cc6578029000614cc02d84df02720be4366831b035505161d280f301ea1f8c5e381a70ff6418c165802909e2137c27384ed0fb6051417c47e387622f4c1d28bd501e603d40968ee900522f3c831831d0fc62184833c56106a941960a7812d09ba00a23ffc29505711fee07980f50ff61ffc0145063a0c60dcc1b78bcea0c72f541ba8c92988b31140ba818117293116622817b17214186830818302fa3112830cc5702ea31e27e1c461089e41847e182f8a0c30d2c0c84f4b9e960e8465e4f4b8a66016c7a583a51811416e07980f5025e00a482d905d97be03145d6505b889e1184165839b059a3f140d385030ffe416c5e78bd3007a41745ed85250642417e0c18edd9dba1c9a82ec44f08c20b2c1cd81a70ffe416c5e7836f0b922f5282dc2cb06ea0dcc64982cb0b9632aa7e2c4dd059a0b2c0778fc503521ffc82cc0810f1d3f165e78bd3178e14040a7817303162e0c7e28bda9f57093c13081b917be152c07980f517c6176482b812f1f5600a40b9818309ba053c5e3505797c62f7c27b824f04c206e4079825701ea2f2c0e981c3209e069c5e3812d1dd200a45e782cd17a6415602d83210ea9413e07980f50fe21fbc0144fab8a42) (ReplayFast.packedGroup 6 0x62c0158033006200bc0ed8c1d013e0d3412e418b8196012426880470092032c0c582cd05ba2edc0208c9301820e8c5fa42dd808e0124065818b05ba00b407980f509ce3ba41a6800319b631cc27e830689cf1d1c0608bf4869b144c71d42dd805a076c0078f388317032c0248047005a062c007805f00a60d320c5c0cb009213440c584fb019601243a380c117e20b74183c04d0ea9062e0658049008e03040c58c2107462faa0c5c4d1059a2edc01f810f005a03bc06082dd060e148439f87431e063adc3678f6307ea062c034809d0a5a068c1d18727000513461d883a1069b03045fe43078db20b762308457089e11742738c0c85a7149c2a84049808e00b41698049005600cc018802f05ba0f04183839118390c1e07780f5013e06c41838c4885bb00b407780f503b6027c0d88c148093043c01680ef01ea0124065809900a6025c0c581a303621bf416e800283170db40c581da860f0d640714049805a003c1a6830706da012475b818b0196076a1a6c03f001e043c0d180490d9e1c9c06080cb17de0e94001404980921c0406080cb00162fe41d28cae809303d4078804f009a01246378bf9039e02e2183c0ef01390b7634c872685a7011c087802d01de032c169804f0a4a0b7466d838b00a60274015803f0346317c7e0872685bb1494087802d01de0b740ed8f39013a00ac020803f0346312427e8edc85bb1494027810f1ef61b62169c10f005a03bc6608caf0716014c0b6809d005600fc64681a3189a1b6476d872684bb06c400141db87160e44649418b89f60b720a7c5c5005904e61a48135870a37c2087c02d02e6043c09c814f017600dc183805d0269053e0c3818118ad04d609a8139821e05cc0238ba90176060c5c84135821e061c0608c04821f043c0b98047017700fc05d410f828a060435340db88c2115c38d83ba817714540d8814e80a70e2c79c402d975a33ac06d8cbd009e014c64f80bb18b600f4016831b08ae117461f8429021e0604034410f805a036c0298357197a327c05d8c5b0a0e00f418d824f089e1a943518eb71e263e2c16f8223071e342c1f88d0f0a56142c2f186af1a0e183c3368eb881b730ac05d8c5b148e335c016834d19f606146758053193e0c6c268804904b902ee05d800f007e04d205dca4719ae00b407780f507b202640234053948e335c0b68046805b014c016805d01763022016cbad021e327c0298a4719ae02ec604805f02da2f7c01680da81772eb40878c9f148e335c0b680bb17bd043e029810f00ba275a087cbad0066043c06dcc7d175a32f406d8cea821f2eb4029805f0182302206dc17b01b630fa029c135021e33ec5238cd702da327c27d8139197a0e846838053005600fc5d68c5b067606140c582dd06da056a0c5ca4719ae05b464f8eb70e7e1b62029c10f19f6291c66b8139197a0e846838521059a05b464f84fb01e603bc07a8097176e00a41d181a318fa04b46048c5b00a6071c01e817905a505b602083871e7104e60878cfb148e335c0ad8387193e0c845238cd702b60e1c64f836d021e33ec5d684fb0a4a00cc09c82dc82b7098412780ef01ea026404e803f036904e602786f51e263ed2087cbad148e335c09a8fbf193e03c4087816d18fa01340bd8139197a0c8c2998e8b12a61c1c36e815b037e02a47a18c08827331f40bd8a4719ae3efc64f826104ae0e8c1d08c091a0e076c0e3813913cd05b60878a4719ae098412b853b02da3b24087853b025e291c66b81351f7e327c65e83230316060462d850f0ac5062e13080f3049e03bc07a87e1005200fc0da83cf0139043e087818d18f9043e09a8c2b021e316c0b98a4719ae01340c586f50de21d447a58d068317291c66b8fbf193e141c5c7410f82e6291c66b8fbf193e00cc07980f5025a00fc0c5802918fa0b340268cbd0646043a5dbc0f301ea04bc0308028971f3ee467542d385a63c425c1c1b508c203bc22780f5013a025c0208392948f032c5d649d7981203045d64815893a042a3fdc4f702fe15423f1c47904f219423c6ce7d05711b6e0308e1e860f05ec0c38c7880f707044e74047808e02f40608b82808f00dc0238b83177e017c02e8bd317962f140bd807b17b2036e20b8d8a80f700bc5e04047818a2e1c0628ba5018a00dc02f8b9d00ba2e542998127058a2e3c0648ba1008e003c130824f01de115c22e841708522e2c06880350f1a1f8c36b86db0d5a1a44382807900f60c1c06d88e706360c7c1f881b91fb62e623f1c751074a2ec23c6cb95006e003c130824f02e631140be8ba91f42173c0dc474f859a0ed23a6c5b703a51d1e130825701ea03c405c83b103a51cd62db80b88df7173467146f3893a3ef2353c5cd18cd05162e68bba806f00dc0a28b8301922e820a2c0370289140e1d18c04806f00dc2818ba9018a2f6a281c5cf02690b4e39a815a806f04d401b85c505a500de01b82d38a060b4c5d0833d17490b4e1a18341199d00de28182d30d4e0d0c1978bd9006e0e8c05e8c00806f061c2308457089e11746278cc109fa00dc29086cf0e7e153a353c1350ba22eea169c50301e603d477486a717062e641908b9d07460b4a353c0f501e63ba4170c33b05c114b60248c008a0714b428180c517b114b65d28503826a03cc07a85030a5a2e0c5cc8ee91722060c6f085ef9762170c5dd452d8a5a)) (q (ReplayFast.packedGroup 6 0x19e281acf091e8606e2811c3091fdb12941da4d5984b606ca6a7cd4f1ab1338e2528ce29fd714dc31b4fe387de118a783c49b05422e2c0708f069fb312b468781109fa71a742f74e79832a074475380a30b3e205473c8ff69f8b06547654bf98b1a2fe2765c2af1d953f0e04781b29f83121c0824fbf894a0ab43188f989f7b11d41b986509f730254245876a9db33b64214416b82d637dc2164d4f9a9e05e46c44fb589063f627d7c26f0c9d3eae31886789f3316cc33c4f97832a0a142c88663041a06d2765c5b71d953e4e30d859f0cd53e2e18583529efb198c81d8f7b833a341a671cce308513de632b8e8d20753dce74686929edb37ec66d854503a516f615885bd03a6151463541bb84aa06ea76dc5b31db53d2e33d8ec09e7312ac80846618b1e1982798c26d07153cb611a81eb14613c9e25585b306991e1662787849e230f1416a83789bb316d41e78dd89e0f39e40844eff895a16dc77f4f01889211641cd4a8583d22a1277fc0b720213bee0998cfe9dd3065415885b5039e336c2a28ea69d270a5c7494ed39fee3b4c40a4ee393ae048a685c5bf1a153b7625290109937127464d44d1812a134276dc4ab0ced343e0598d0e9d8f0f8c7a84ebf83ca2b2a4a9d01106c202cc4a94e9d88f21942744c29d02151d8605a87609cfb03cc0f88e88816311e413c8e1f01f502ae05880aa9ce702a414e8c489c3f3a8c6ff4de5889604126f0c3d91f11376607784ab06c2122c2f483b49b1707a45414d5184b6074a687c0ad005102ae05580289a170ac47634d0786ce15c267fc1f10051305624182e3182a1012273c27708f2139c6064a0783ce281a67dc10519d702ec1074c678c5e319a671c4590769336e0e98cb303ad335e2a1863a8bd3191477d84630a8617a4211863a998301041ad4cbd9d323de41334cb980ba1ac2659c05d1f4d27760f581e913b92a9655281e3140d32be09e819099470bf41ad4c9f83e6099a64dc0a90215325e26d84d70c7531ce1338e99033213ca3a7c2cf0e9d080e1408c72829f0a0432282b10b6a06547538fd3036a080c0a78e8908ae19e2646c04105f927b60f581e513d932062f484f298fb0b8c1c94c7980e20682639c1b518df080c1334c6b895e0acc33c4c678c5213ca62fc19906c5316e1e5839698af0a447494c4f8d3e0ae2626cdff0be2102a624c49b0215311635c838a987f0f2c7824c2f87961daa613c48b184d30ae14380950371309e14380950209308614380951d2d0aae1558266983b06642b84c1981c2126c0844c1588b20e4a606c479201d30265db835a980b0b8c2054c018b5216bc2794bfd894a0eea5fcc28102922fd60ca81b48b630c2421645ab8b5616c42794bf18c823bfa029c34300a51fee29387fa8ddb09bc3764bef86663b8a5f5c3331e0d2f8e1908f6c948f145c5234bdf89f216925edc48920692f660c18de097a701347be4bcb80763e621afc2c706bd2e5613a8b94971f12745c74b8b85362e2a5c3c4a1170d2f1e25086dc8bdf09e42f7452b88fa14aa0a6c51902992f162388fe297830ce47c54505807614125dfc50f1f2d2eee0be8f008e5f016439749d7895a275a5dbc0431f252ec62468fea8efb01843be4bad80863afa5cec64301de0a2c33185950b0a118c1f484f297331dec24e8b8f0c3610aa5cac47720992e466f880e303652e3e1508666971712646f24b8786c20f341dd4a4785ea122c811438b88ee0e2a4ebc2af016e04424a9c3b508c61d1e2a1842306311c6e24a84b88e0f058c2d88ea68dfb1a0c70446fb892611b425c46dd88fa0f3426546d1849206d2357c0a302151a9e25c86a59dfa199a351c2a91aa11a6625782b30ce919ce2d980a08bdf11e407e452d8b2606e2295c361079a0e62281c0fd09cf1b043bc8650869b0d341dd44d189160412230c59b0cc10e76350810a871b0f3c3b5438b810203f21a6cf4300be0ed20e7c2b10b6a19ca0d5c2b31e4d062e1c0838d08c5053e0c486b0828b00cc27d875a821f01341ce405389f63da47c5404f89060d847cf404993de0794504402d81e603d4027402b809200b45d0802b01862e1a016c02d0b9e01240158ba5008e043c0168ba9029e2ec42908053173a0d340d58b9880a7118422b8fec8057011c016802b001e014c024802b00be2e745d2805d172a043c0168ba1064a3e3c2f7402b80922e94023810f01e23d0c0df802b174205145ca8747173a0c940c541458056073c0a2402b80922e94023810f005a03bc1c58053074605b404e802b007e2e745cc81a317162e4418f86d0828b01245d88ba5008e043c016846108ae2e841da82cd176e00ac020803f17322e2c5c8833107ea141c16f8eb70e7e1b640a24307860e32cc657833119190c1e1838c97064a324a183c31f063a333a0a2c1451751062e02d818a85c300f42838f1085bb164c04c425d80be1d1a0e7c0f501e2073c02e80b883b7007c798418b8a6639ca024c049005a173c024802d01961bea024c02d008e012418d80e305c20124023802d0636038c64d833919cd013e096803f005101260248047009e032c060850319a5013e0168cb9009e315c01f81da809f013c0c58c9b0066043c01680ef0a0e032c0608cd3180a0e2c1d2809d19fe068c2958fc11e21076e065805319a5062e016804107223ce2024c047005a03bc07a80490196) (ReplayFast.packedGroup 6 0x19ba4b9c44b076919be890822b0cde0ac411a90588cdf19ec88e80a30456044c341866f07820f4c11a8951225244b44a5495192962a5c0a1466f82261a0c33d911d014608ac2d984ab12a20a3c33789731d1e0ed422c8431046a44544a5912d092e042c73d86e9057209bc55d4e8f92e644844a88255051e044c341867b223a028c11582830b660ea402f8f27206a3a3c2b99131222a408c8944abb83ca0f1c55d504d937e10cc4db497392a20a3c08986830cf644740518143046a252a4a8c4ab0b661d3c08986830cf6447489080a304560a0c0778679225e0ed422c8951209a10a488a8295052625ca826c1130d0608ac11a80a312962a5e887829d05322a5a4a8c4ab0b6619ec07782830456448408986830e9e19e489783b508b2112c082904d04b64474051864512a210a41018235222a15cc898c6ed12eb07ac519495184b6044c0778683014619ec322814312e9252e4a881e503d6252a4bac203046a15cc898895192ea078c4a851318dda07ac4ae504d8cf2191413381af035a17641078429209a3d6a897d0e30a86017c7849035193e3f9a891c1e5224544b624b8295073944ae0f4896c92c7258c4a85129966a10dc592496383ce258a893c3c712a9449614e814293a707844e94973852225ca87fd10721fd448e1e483c7155928e61e38a0e93cb27940f38a38a2431a0c11a911aa23f07ac52f511d88d611a42338b5aa237446c52f81eb13bd446e0f481e7141144660f5911783d2277a88ac99d092e2c0414c810b1cf61ca425d9113165b0f1c596511388662cd2888c1e9129140760f381eb14a2296c4b1849b05324072887c497052a4072886c407221711641df5109954e078c504510783d207940f589cea20b07ac024510387920f1c5a651018926107a87fc68321fb297c0f08aa6a1f72a5c0f08a50a1f33e3460c49c7852e0a544e350df862610c274ec2790d7239fc2f78e9d00ee437a10dc2670436074287bc5190c2143ce17c840aa087121c8214e019c0208827e1d0e321e613ca081c10307263d0209fc13f1f8543d6243840699033a346408462a1e7076c01280b8a1e30ec41d2835083f717ac0fd421983da0a6410c40ff84e211cc07f476781c21d9a877c487050e023c08250ed862610b264dc29f19353fce3ba8ff30cb9018e18a8062a1d709bc32850e980823d02615c3e908c51dbe2a1876e8dc3164c61544618512118210bc1ed052242cc3708216a1cf167c86d50e58512099a100c271040242d2871c023003a02e2870c5bf21b5437e2b981b68c6318c47b745ed8bda0fac0fd50c1854609f486050dd82be0aa473c4ddb888e376a86dc15f05523a9a834c29720d1435e86b80c9019634ba86ccdd3018235f286bcdb7018a35f2769c64703f2099a010c02100260262074ce7b0ef63b4a072c0bd1029001e074800701c943561848358a1a7177c1d285d6a1a342d47518bc48e8309e43c2457d8e8215f2867cea320d5080606b820097b70b2c16790a717b543362f186369f570ab47d550cb8a7213ca864c56105c60d6a863c4890b1e0e32847c4890b1e0d848474f9d8cf619ca0e5c0771f3901c60e580708ecf0a6c31187671715431601f81518a1e0542861ce7b102943060ca8ea10efe1b1476950bf8a1e06da85ed09908b23c1285dc4a51edd42e6286840aa0c316dc83050b78a7632ca85ac27108e6035c07d50b385220ae2750c27908f21ae473f8ea09da70a847695059832a416260cc2991831416682c85bf1d4d3a862f78ea10ca13e5635c80fa8d8f010c7ca421981c2126c10c86c702111aee285861084031aec100465388f209e432985eea16306e40da90af807e3eb2856c023002a0262855cb1916fe188c5ba50a98032003c04d50a7804a005c04b50a5893a0a8408450a3850a182c2428662902b0a8440a50a18b6e404284fc19b01160d9284ec3091db3129476c509b8b3e028c0ea4fe99fd20752270c4e909c218ea84cc2e31d85425e2a2863aa0d31e143344fdd9fba0ae2820c131025e074a109c7612081064e3bd90690c820a640768e7b0ef6205410980a301ce064c0eb504183aa41040b2802884270a6c24e8b8f0426042264fc647193d15be0eb81d10a823e9a038c0710add254e63584af0c8a254a84ac6b9201d424e1f58462a103186c21843fb8e1a1aa41bb844307f50aae1b083cf077616a484041ef83de0aaa848c4890b1e198a7cec573079e3e72847c76b072642360208f489d0b3a146ff508b89060e4a844c4ad2021421e2a18636a10b0a9c76d4e1f9c3e3032329c6c10ca541f6153907c9c2731e4133407388be01cc1b38e12a107144428585d4a1030f3c1dd85af09e6160428b8392a0ff116c2268406a0fb1a0c76d507b8b222fd2826c535209941e674882b8a0ef3d0c0078f3a8e831d2c3a04aa5895a3a32103c25b040e06d24f6c9ed154941d63218281040606d4227820d0cc541ce14081471f8541c60a481b4a0df0a0430485970cb941b634385910bad41ae13c838aa0d3167c7fb4e8784f23a1a832c30b0771418e2c99061879e176a683cfe71a0e13ca796c2331e5a2d0282ec12320b70a0426850598b7e37ec2a28cdaa0af117422b84289cf30a8473c4fd380ee3f4a281c27908f2140a329c7790ca5414e5de80c118250b7616e81b2a0a3111c22583bea09f0d841df504d8a6e)))) (q (q (ReplayFast.packedGroup 6 0x231c14280a30226123433186091ec23cf429c842d209a440c8968db988d2119c0f58a189b6312c4463822b050a044c24686630c123d841068f3d0a7214ec2168d4b14720ea47298da1834e000a6cec4b1029e3606119868a997b069c0d28db094730f2451c4ca393a203146de8db91b7636846ce84f706761d52639c2850912423c848858f206130267ad85d893c7278c552cd71018a36b24f1c0cb0192349a4edc17b030e385a4e8cd551b0235ac6af8f271afd227e28682fa8fb711ac2338b36860b188c59e42a5924202045994073846a01ca081c46d08d2119c495407385820a94140807307a6040c1d7814f09621a2c2c886630c121f6c1aa82fd06c23ee418283b48fb712c40a7868b050216441e983af0cc6180c304863d0ab2081c3ed889f13a201ac7b3809893a30a040dc8fa304aa09840cc8c73154a3f0a44fc28105960bf41b083b508ae31cc12a81b5025a341a3edc281075e198c3048fb90fb5081e14082068fbf11a42338878854b0f4c081835900e60a947a483d302060ebc2e6855d185e1f6e17e8352854b01cc1e98103029e12c4152835507a604743458e050bb10a962ae85590b9a01cc1e98103029e04747d08283075e12c4345863d0cc6180c0828f4106c240fc1da902308a212b4115828301de08140698cb3054a0ad43b087db112e10cc44f47db9a961f6c0f487de854b32f44e9414796f610cc5b8407382060f4c1ac8073028e0a04258814f02060f4c1d785cd0ab206d40cc82a480e7040c1e983590962053c08183d3075e17342ac855d00e63dec152c97304f70b043454073802a005c1d7910501e212b41da8e7109e607cc4b9868b04f60a940394973802a005c4a4c2850d4f40ec33143af888e25ca1d4c9d113c6276c783894883e312543534103846607c408183d3029e12c434583a90bb216242c78ca2875312c40a7868b0c7a0c2c1e985cd0aba3e9402f83a91fc63cec01b8285059a12c4091810d016e02b474c8efb0052034c1f68c7313a507c61198309075e0ea41e9814f09621a2c14291130bb215cc2c886590caa00ac0f88c09041d444e258814f0d16040c18585cd059a12c4091810d016e33ec4e94fe389120e4a67dc015028e41d40cc903b1e3507c60f88cfa9c0b16242c782fc99f7097c0f98fe282070c2418583af07520f4c0a784b105060b3408e81030bb233ec1ad85131c0a0bf41c881049be712342c8858f1e82041267dc11d002a1a2c141903d091a19540f98cfa82070a0c16685cd1f4a401400981029a9737cc6aa81751a9537ce0c0817b1be53076245839282070a0c3459005091a198c013810520763074081500581de1a2c888848d200a198a888c0ef0d1618f42468462a21b0be400a84f2a21325ac4e0857b135913b626f84ed0b39416635c9058a20f11ac236846912654416008800f017143fe0db89d2a1d30f1c5904a9d953a43a287dcac703ca2cf254ec1eb03c62a72874c9e703ca280a639c28118e524e6235846d08ce24e282ccb2f14be2e5448e50559c7a39441978d709e370a0478d410182020ed27adc51305e932362898c8c9c1b094c124820e829f1a0c0a78e0d03563bc2706c14f0d0608d47064f2789f64152747cabb02f20122706c4b1024602dc637d1052211231e09180b713a51b0e36181088413020c03f88c682ff082463741799c1a05fc0bc81851aa905fe6a5817f1be538367068d7f02ee385a70cc5170c1d19e62d984ab1f7e0ab418c862f0cf1379612d824d041d335e1408cd699ff444c59e4cd78a1e142c78d49e583e2034a4d8c423039925d611a8562901f443c0f591108ddb11ac23489b0838311ac7d741af83c22a8a0a7c28303821a0c25585b3029e40442438fc1045603bc33d8235035e0f4c2e88cff0dda203c0da825b04aa083c33c860d1eb61ce42a1910c901f42a44e98dfb0d620752376c4ab0c8a17a61f18f9f073e10a20d7c283046a12ac2d9901101de19142438e8d1f820eec1dc8fe908b20da47a884070c1a18140208fa505f2026c2ec9065061215cc0d78fe713ca0a3c2f487df03c6203a2f4c6ed03d61fb20a7c2830382044c3418fc10146121c11580ef0cf608d466b84d10bd20f042e8814f1c3225d44a54cff9be2083420545e9850613448778fc1090e03bc2d984ab0bd233fc73884591ea2101c306860505f20d642e68559029e3f0a66bc0a30cf61a0c2d98cd719fe0f041e78de51c33267458084970532042c73d872909762cc62358469166137968958975a25a11ac4ba4cff895617a41da4cd788b20d8487484068bd312ac1d485e90699279633c8c9f19ad254674c8cff04cd070611a81c08cdf1c8c25d41c18cde16cc4a88fe1038219ec25590110456044c34189e507a62aee882912893cb3f8488e83b9220a444c8948309222a26740548aa292a312ac2d9866f202208ac14190ff1bf627940ea41c1846a19bc2d981c11fc219ec2559011223a08ac089868312a2252c88280a9154d2a5e06080c31ae1070625585b30cde40441158283038237ec0ea823513cb103c35883bf215237920e0ca97078219ec25585b30cde404411581130d0607024e9d10713ca078c4e941c1897a1ca473d911d046a254488390fb1296306455d89e502d607140e08e18957728240f18aa2952f16cc337822b152e08d47f44a97846a43fa337d121184e) (q (ReplayFast.packedGroup 6 0x68636184ba82ff151c27940db892e1adc35c8e7b0e56033608580c30975026e20484070c1a01ce02082f880db0e4464640678582019c0868071029e12c434590a30c1617442e181231ea2377422883ba80cf0b0403385b70b8604340a784b10d160a14091848d020a01b415a4067821a01c40a7807307720f3c1e985d10ba60b041dc83c109621a2c11a82850962048c246822b019a36740828a472152019c89489d90d6210b40f5897280cf036c358842d00ce0ea40f4809b141a0c144fc406783d6019c0f38a591abe295416a8a5681b707544e84073858201cc2e88071046a08ac6d84073821a01c40a780730ba60b0416684b10d160a1406d820d0cae05fc1148191025e151c7be8df682ff08ac20789d881b712c43698d9c80e701cc03885d91bb60b0429c814f09621a2c6ce82351ec101ce038814f07a641942ec856102fe082c03984470582036c09789d881b70b34258868b1efa274a039c17f040a082c1e985d90ac201c4186830901b604340a784b10776112c0d0868b00e63c820d0c36906ce117c15e822704ce3fa40d0417f80e2053c258827b088e05fa0cfc19f0ae109ee1e9814f09620eec225817f9b3a09ea0bcca971c2a032c69b410d821a19640bc82810b86065c2d485af0b6e172c2e3859f095a03c4038814f09620b0431e868b0dc60eac7bc84650ed23c6c353813d1ed60a3c55d8a9d13b635541e48bf0821b19640bc85c30b5216bc2e585c700e2053c258835b06b20e9c1408197095a0b04345817f1b7a04324e8c9d1153925ce4b98a110866284a4b9c437086a288a0ccc4f30332341a32cc179029e12c432c811912e5385654b8dce94732a744a8896292e705e4258814f0d16164403884ad050225cc1df844b1b3a08340da82551ed5258e6af89631afd25ce4b980711472174c4eb86a7046a381655d89db009135564f881e51419276e4ed8d7f02fa355251cc17901e212b4258863d029e1a2c03883bb06ce16442258d9d0b220a042ec81970a723de24b9c071095a40440bc814f09620f4c83283bb0896117c1b3836902320a0425680f10d1616441d589731472044c04c4df389ae0c626eec459089610226dec3d3095a1a2c851860b090a170c1dd8459081136c67f489d29b3b0a14331466f8cde1e0a352c6a5097536067e8872899f7078453149e383ca07a452249d983aa274a353cf4d1bed0eae14283aa804f1a2c142817f004e40120bcc2c1046a05e21d5cf790cc505e64eb89d2813703046c24073a022174c1dd83b906ce0da429c8973013501c60a7807100e612c40bc4073823212c40a780730b8601c4851868a80e30b0403841ad82ea06046a94197825a2762086c28105960434848820d13b240ea086c2cb0502399c0da819704aa33ea038c071050201cc1d985a90b5e0eac2db85c3029e12c408690e302fe048a086c10d01e201c41408073076616a42d783b10b6e172c2e385c3029e12c4345863d20ea3a641ac82351ef23c6c0d68abb13c505fe0bf868a83df1234331417fa222123416886a680e301cc03885b70b86053c25882c102fe048c15a868a82ff043407882c100e601c42db85c7029e12c4345863d050a07bc0bf8f1d0322274a6a1c29717e133ae22a845f0769287e2358469143d31ce6f8840a97b311ac236894294c309e4530428385063f0251cc12d026206ca32cc6e302321a2a039c073029e12c432c817894070d045ec41798582048c0bc868a93cb0cec71441ef81e207ba32cc073029e12c416086590d161b8e2c890a28cb30b0405b8399846a274a0bcc2831f82428c3058df30082102a0b4c179147235c47148e5106762a72039c2c100e502b6350881480e702b41408073029e12c4345859102d20d841e7848921223f8c1cc860900820bea15ac22b056a19620b4c4b113ca048c0568281029e1a2c24680730b22198c304823504563e5c1068169206a017c74785d31e7a2aec54e83c90dc6000a4f2c9e5096218f405680f1021a02dc0a7868b0b2201cc11a822b040605a450185d907462aec6394ca384da03f2639c0b7153a31cc30482f513a327444a8c9511c6a0c8c7234c739a86096c140820f1b8a06b46514a03846a12c40a7868b0b220a042e98cd71e7a158c29c83af0cc608340018abb0dc735c470a8de91bba395c71e81810dc52796039910293b304c40da4963864235aa4a8c32f0676388a470c46908ce2caa46fc46908ce2ad2463c3eb13c91aae35588e103ca237a355c1e903c223ba056c2350962053c03980ad0d563602407c5470b011aae1e78c72815b01cc05683c10146053c25889510d0e231c066c285022612340828077019a446489440cd897a1cb435587291cf603340338963101e07a423389d892c7283440a896280cf07ac0f3806714a925462588d808cb30a1432180ef091a099c1028662815b367434382850c8601cc2588db10bb215cc32c857f0caa3d6c0158a03225233ac04e8123095a02dc05680b3021a1d3c63c817f008a2542675c22b050a028c0898df3020a4414675825304b6074c65c840f085a4134881912d08d2119c0f48a6e940701cc6ce8db10bb2195432c8687029e12c446385d904560a1405181131be604148828ceb04a6096c0e98cb9081e10b46de8a39075241540f48a029b7b4074234846703ce29ba6d8c687029e12c42e68db12252) (ReplayFast.packedGroup 6 0xd0c1ed818705fe016c0968c99176e146c6838df1034605fc28f853f06da15246778d070a3e153c0268df106da016c5db81a30e7e1cf43a486f117a6036417f85c50272302a2a4ce05190615942be8d9c87b70cec17f84f707b6325465085d119590f6e02d86c7041a15221c2c33b17360c6c1c38bab0d2a2e8c02d8bb70a36098c12881390e7206e219dc33b070e0e121d2c33119d10e1e096850f1c2d0e165d5833919d10cee19d8337174d0d261a18cb6861f172c66642d3809636f20dec3a3182105fe3248647059a05fa02dc18900b506c6235898a800b15d40028fa882b30cac5d341358c8e19142a2863480b7016c5f58b97026a31b40b98159028a31c20accc77059a0cec324845f04ca1154226812d02b2321c3b78519190a3d3c5e041598a4606f460d413580b62e5c0c7826304a2146c683813518e214fc0658c7502720d2471d8df103722eb411883da826b016c5cb8135019631d209ac05b172e04d40178c1a826b016c0b98beb172e010c06280c1179a2fcc1c38f41036231fc27b875a80b705cc5f5852705a604d439e86f117762e240ac82111e261cfc3fd8bb509f22e9c02d8b9f061e0c6c19b838517350c3e5da82110a622ee42f082cd174e3adc09386490c8e1134321845b025a0c3c68384f31736101428a82c307e62ebc7d48b6f0aea0b6a187c2110a622ee413182590a7e074c5d983a503860c3c55845318c8e1914843405b8c8a016c1958f850a6614c45dc43a584c6096432281d31766070c5678623158d05660ac8ed7038638545cf413597d605cc26682d3074a2e6c5f5852702e60c6c2a784f7175e04d45d18695867a2e9a1d2cbeb0a4e05cc27d854e85a72fac16983a5065e01343a943a585a61bc439e8beb0a4e05cc32386430d2a0e942a785490682133234ac7fb173a1a523fdc6470c860e92359c4fb06763e6a34ac5270a9d0e16226845b08123712169c04d17d605cc169834306760cbc1c245c597761d4466e8cb107622ffa2a4c4f709f2343466f813919890e163a88df685a7191c32183a502e601345f5838505a61d0c7b18dbd009a05cc5f583850e7a1d445dd8ca517ee0ec47ab8c9085a72e740b982d289a713ec3238643041a146430b83f105be3aa41694385809a05cc3a8838509a6032c66e44d397d605cc2668beb02e601343598d070a7a14fc6638f55186d0e9610690f6870b05cc026875117d62eec68383850e7a0314269853f0a920e945fd454997d60134359838489a7146c5f28e3b1eae330a1c2c173009a1d44683851b05962fac0c7864908be191c1328455089a190c09687fb0a9214f43b78d0919860e14677859d09a632bc87b8d128a931fec02687511776341c2a4853f0d2a171426745499a0e152409c8d088d2b341c021804d0a923b9c1d283f118061a545fd4beb97d6063c5d58c7b02e63b7c02ac0551e4232ea02acf8f00aa3b4c6804beb831e2eac78d8c9d17d60cd466a8f21874603046034f1b831e2eac78d8f1d99760cb46744f1b831e3bd45d54efb846a2eb277ac51b018a2f7471d8edf81963352769c3a5180d3a8e2648cd09d3336646664e8f866a32c4744c5d31999394e77a85329c4f174c5de4e178c92191c16690ca9c2b0ec45d94c0b8746302a702cc7518da31c409c8c7e9aab14fc6838d549bef32dc64c8cef0a7e341a6edc3a1176536f619d8f5e9b633c4c0054d9d89ee153a6ccccad06462ef26c0cd8119320ccc6684d81866e0cf464a4d55874232521edc3db0c7a175a68ecc7500b632c2683c6490c8e04b4165851b09e5323668486d91941313e2e18cac980731dc5dd8c0297d732ec64e832317552e7627d84f9194d2aee0d38d98953b14d42a0819095370d8476f40338066140416f4a97841a42ba530ca61152e35ba52bca571c8a389c1988e4a952f389c19c8e4a94c329846c383231c71298618f832d1acd295e52b8e39063a396252bc2ff064a295a21cc417087114ce2998f2a869f0dd401c834f1eb1295e719831f1c8928e60d382e08f0b1e147f2466f892a19bc7f24a2388b2112c2024a0d893e3f2a4fcc45109951a9624a86a493b7120c20249d984fe19724e8c47b1d01262e24a826f052e12ec4b9cc4f0e65252621a84bc8b7709fc34386608b0b16ec25583b486c716141b145958b2a181c3314773978a17ec3b9480f84e203ea3b4c29f03e11b4e0be8bea875b09b41d645b98b723dea361c48d17391ac624590308d4f127480d40cf8586033a1d4c26d075119660798ed28caf12546c084b885270a5c149829115351836166812f101d13a66af83331afd134613b864e875b09d453043ab93162e2c4d043a9a0f203f2186cab103be29a215ec495092e124c4e142b58152449213dcea3087905a60548e88821b030405e80c31a4901c622a845f0775019e39584ba804f009c03382810ba2174c1e9810d029e12c41608123046a1a2c371848d1b3a3e5c523807102d1089e252842882d32aec51c4071846a1b6c7024027858201c408684b10246019c14084d1029e12c411a822b0d161b8c2c8848d1b3a3e5c2ec8105041a18242d785a9004e3f5404782fb157605a2038c06700e2053c25885c70772376c16685390582089a114c0cb01923472113c2810b9a065c2e38cd7033213a44a4868a8417114488542058032003c04b402786b20c241d683a7004d))) (q (q (ReplayFast.packedGroup 6 0x245cf800500b604b40198bab175e2e6c05d851500a62e140bf852100722e5a029c2cd000a016c3248647025a02ec28a817f09e6147c29f8be5190600e60be8bee806700cc002805b17562ecc5cd8039172e1b4c1d88b88807335240618b88806715cc2cf800507821762002c009000a00cc5d58387173d00ce0028033001200e465d80091d1100e61c38005006604e402d826304b200e40a4805518f500e61c3817b05b631ea002c009000a00e46488d55194900e60028033007200246ed80528073001401980390012014e1878cc280730014019805b0c1e0e8468980531906149c01c4053881e087c68a85230073014c677400580660564290803909ee04e402d826304b200145cd81870aa21cf4378810f029231b2087c1c3021d001601981590a4200e427b85730272016c1a7814d170a2a5c5da8f690586148409c805b174e0fcc7ba800500022ee43aa8737172d053609c84f7069e15cc02d81870db21cfc75b814d152e03040de81390a0a0e8c5f6414d8272016c1318251037205345f385051785056600481391922056436c87431ec62e7c1698c3682b300240c38b9e8073002401c8cbf0ba2333201cc05b070e00e467e80bb17ba03145d54039874200e20a2cf751d523c2a01cc05b04c6096401c814902fa056201cc039027204b46508ca50a2a05fc6368745009a2e6a01cc2cd0272016c324845f04ca1154226812d028a323436c80bb0a2a2f940bf876f0072320c68a84d317be344a0a2c73d0de204b40a28d090a2a05fc6418bbb0746303a0a2c73d0de2051416dc05b04c609640a4cec90db505160a285d118fe070c0878bae828b32240e1810f177900ce0048cb1070e33543078cdf192a13ec09c805b006631d42078211043e30e467085e10a46153439e875f0c4a10646684033801232c43078cdf192a0e1c66a852709f604e42be8c2280130514004814919aa00cc0c38ba28293002417f8ceb028a00242e38ce4828b00cc02d81450292171c0618c131a920f6c5de4149828a00cc02d81490186301c6a48c7b02f62eaa0a4c14500120bfc22f8455076e00cc02d8d49029205660c38b96829305f4019414585fe00246754033801200cc0a48ca1189e05120a4c009006614b409c805b0c92191c3218645025a15cc1aa8c9d0a4a13dc2a8873d02b21f8450b8a0f0af627542ec81490a8a3ca4654837118d9052609c805b089a190c22d85190292103416d8ca682b30d540ac43719e261bc416281271dae14cc30f86230d1e28dc2ba8a2086ab00cc004835486af14d4675435585fe32b42e38cea80670024296805b06ae173c1aa850f0066002409c805b025a15243248647089a116c2068cdf08720fe43f2855286ab0d5c28080330076002409c83550a4a1544781873f07ea3adc7878cd086ab0d5c004852d05fe04e402d8cd506de0d5450743578066002409c835719b20e3c66a85251e060fd466843578c1e00cc83f800905fe04e402d83570a960d4450883f507f233c21abc03320fe002429682ff0272016c1b885fd07f228443f2835106ae016c3248647025a02ec28a855317b90dc602d837114320fe468681450b82340a2fec05b1a1a02ec5f345cf86de28722a9c55909e510e650883f319a10e3e2e68ce486af143c09c805b0c92191c0968d0d06ae13cc29d853518fe3e3c68443578fca0fcc676415980120bfc1a8414585fe33aa019c0090a5a0bfc09c805b184600cc1a98a0e8067016c1b78371185a02ec5e140098c1e00cc292843902b204e45ce80090aa61cf4789838f18690026019843902b2051400483f3176900260198439027214940048be2806700cc64e843902b20bfc09c805b20fe30a41fa8357142110e632386430bfa00cc2e78c9d1756056409c8d0307e62f0437c8ed5087230f2307c5190a91173e2e781871735173e32386430b9e17f628c820d20fe185a2e7c52509f604e40c38bb5171a15f67b485048a8b3c4c32486470fc213cc2a28e8b18d9057632386450a8a087c31b415982b204e464c8cf30ff633c461282ff0c8e116c32284550ec631dc0ae850485b7285c50885fb13e5056601982ff06ae0562002c4fb0bc2153439f8eb70eba1acc16f82db0bfa00145d741598c3600cc17f813900b6115422d8ce9084e2e9c61d841d030e284a019c50f027215f42a48033193233c461285050dea3c4c3978c3a806715f47138139082a088c38087031d6e3b540198bc11f06307a019ce270afa186c287854904461c0475b8139194e00cc1fa8c30806700cc2e781588afb143c324864708aa1914096857d0a6e18d482584f28afb174c68d415988b61134202845505fe109c6868ca119da056426745498c8e190c83f860e87b705ec64443498386279a0acc3f3082a2daa09cc31b02b20d246f8813907b6174c6cc43db87b60ca41918c9487b72e8c18e8b9a82730c6c1a48df1027205645cf8e8f19210d260ac813906360d246e283db0a5b016c22f844d072a02ec1c9434982b2016c226845b06924314106840887b7174c74c434980b6117c2268349176e0e542e7839a8693098c128852c82b3056409c8f1d1755056609c8159065e0d220acc159173d0e1678c8ba3065e32c219dc33b070a32dc18e8cd0870b0cc418f8cb08677324464a8325193104e61c2833b070e04e464e83871de904e619d831b0682) (ReplayFast.packedGroup 6 0x532058c0b10b82164c2b983c1037a056416682cb0a9a0f241a888728a9b15343c186c90aa21f4c64d85b7104d15462a687830d921dfc73f846b0ca209dc3da8c9b0b6e1fc22a6c4950b3e3fdc334829f0b6e1eda058c3c1037a15cc2c980b10a9a04542a98551101607a442c455188d615443284553878206f42b985930162153408a81590eda1dec2a9880d10be077c77f88288aa7167c24a8669052e0a7c2db88128aa309bc13b87f48a9b05642cf87b10f5a1e3c24a846b04ee16dc32887910eda0a7c7e840b18b820f040de84b101620f0416682cb07920d44437454b9eae1b3451c4549800a06d2190c2cd059638cc72283211cb51516622872a86770cec45e451590b2350c45e4505800a098c12881b489f3134c24a8bf1097608ec150872b0f1231143e244f7859e0b2c2e485c118390efe25b83878e221cb20acc515070e14543228159095613da0acc4f90a2a056408987cc82b3141416682cf095616cc1df815901460f04896452d829e3b6a230c46117b514560a6867b0a0a0adc2588673024513be27787888a0b12ac2d986fd10a513e62358469110913de077848b1d1913be08787d282b30b3416784ab02b1134e23684690f39131614485910cb913061448fc8837b12240de438789560e1a21cc4dd09de184430a83dd890a0f6e34385911ff50ede1458104871f12a421443878c8603bc2468e8c81f73a4407d40878f36218404387f886eb186c21643718e5639fc5e2434f878e12ea09cc11f027211fc0a6c7a7021e22ca09cc14d07ba04e20dec2cf0596401a09cc1bd094204e42e384ca8677043c3d8430f88fe128c33e84ca837b0b34165814d07a20d420a6c05b061e0cec0de864310de053408f879a8677132400b802501de1e6c1e68861013202045f4430f859a0b3c25083b70272007c012811b0e690c1e24f842885a70a8c78b427b85463a9a123c47f043b127c26541b9834a36ea02dc05b05960b340dc821d0ba6298210ec951065a0d0c19c8e248373016c10e85d30372091a10ec2cb059a29820dcc2cd0596087418f832b1ac1016e02d81b8848f0b341658962843b356c19b8d6c837b0b3c168821c83730b3416581b91abe35ac18e8d7083730b3416581b9059a0b2c71483231c79068624b8299034104e6250874e821f043c0588139059a0b2c12381bd060e0f04264838f063e3322123c139059a0b2c19d83c109920e1c18f8ccc837b0b3416782cb05a206f452b821d898a13042314139859a0b3c16582d102720f0452b84c709860cec1838462816302c410e810f00b7016c16682cb048d087610e810f04f60c7419a82cd1ad509ee10e80b1021e0b3471e83231ae1087605882cb1c520b341658e23021e0ca410e4247848e356c1928d5c848f0cc418f8d68843b0b2c6af41b9866a0ca4711405b8672016a058c0b1115505fe13d8b9481630f3c05883c108f203dc32580170596009404c817f091e21e483580810d7206e45e88bcf0e563a3424884ba82ff005c07b8025013205fc0dc906b110106e61e0810f059a1ae4360872b0ef212f43f18337063e22041ba8da70ba636aa0bfc3c108f205fc39584bb088222041ab906a82ff0b2c0dc417b825204ac12340b18782043c1878437097a1cac35c80b107e203dc32582cb02f60f3c2478233024603c42568c991d1905ee83583cf05a502c686883c102fe02c439584bd0439043e087817b029a224c187d0d104390536435814d02f60d3c18780f7002e009404c837107b602c443c808107ba131c6db43db898a131c72c4371869e0c3c1b880b1070e0e3c2508e8c871f333c2648cf4870f3a8c67c4371802e03dc012886b029a02640bd830f10f202041ee8bd51b6e2f5c2618e8c82f705ec455810f869e0c3c435847906e222041c384bd097602c42488493071e0f2c087438f859a0b44214888e870f0dc4440886b05961cac35c8e7f0bde1f8c03b857318b50dc61a783710e561ae473f85ef06ea1f8a1b8c30f10d611e425d8491092612541b882cd059e0f4c0ac4371a096229a1abc0810d790d3e187813908f222ac1a785ef0d721cac25d84910926412c451434f859a0c3c165834f1c6601dc0408881072e170c2aa4355859a0b2c833434f87a621aa09cc34f0992131409c434f859638cc64a8c93037905361eb814c861f21ac1e082df859a0b2c1a942db852e0ae2169c87921a220b20a6c47d029908767968830837b130c2638e8c837339fc626417f8d7239fc74383f91bfd05ee16582d11eb905662d983b4829b0b3c165903f072a15cc0a4c0770a0502c61f983f5016104e61658cab195a1304746410f859e0b2c1688483080a422c1ca85f10ae601dc329405b859a0b2c19f832d1c41014e10e8c528087144432a8f46807300f416f40098a861cc2002c0090086334402d80050d8e07f46838bb70272113422d820d19be10246118e6707ee00e466a84f91f1214fc2a0853d196234740298ce08073010c01c800480ab105c621404380b6010c002820d0d8d010e002851b089a116c20480431dc9014e2f08f851e6a17fa004c0cb00b600245d780bb01922e1201ccd07070e0d5a019c4290c7100262b983c1000a341c00483870a7e1762004c0050782341c1ab80050782146c1658647025a30042ec40058012032c0024009800a0f040048033070e33ac2e38ccc8067)) (q (ReplayFast.packedGroup 6 0x31d2034c00504c609440da805518b233540d3836f074a299201dcd810a020014034800306de00ec0c38b9280770014755803b182d01a6280803d034e417a01cc0050c86336462e8cfd007a141c0c1833300d201c477c873f1d6e1b3c01c813b07e207f430940718a46149c267815d18fd01a600b8cfd000a1924323851d1a1a01a428f852709e604bc63f4069800a317401e814519d9015600b804b000a1924131845f0c8e09442268055025e14ec0c6815d09e617347b0850d0b8e174c0da839300e232cc108812502ee06046848c5d1a1a133c620852919da10640344181800a0604001836f169906060d389d514ca06041b78ba282ef00146258ca1034e29a2092c1db002e191c324812f09e613d40ae817719b2337c67085e119ba0014001812505861594294868f0d9a28e40c08ba282ef0cd41988ba6829b06a45e440718096174c2e3807080d300f43904055809601a42e385d30a7208542e68f611f4a098c12c81d3000a09440da81db00aa05340bb8cd1066a2e9a0bbc33906622e8a0a6c14d0446069c0bb834918fd088e22d844d080a0014623832103862aba0a6c45b089a10144ea8a6702ee0c8202ac00504c609440da8c61029a2ecc6778cdd00aa0cfc4ea4215800a098c12882590b9a074c0da8223176633bc66e8055067e1fdc10a422384be00140018c750446336212fc00501962e5c5c98baf0447070c0d387ef042b157c70b41db992a06160658b9a82ef05d40c08b9680d3012c2e3804b0ba633aa02ac00518c2069c684404b809633340348cf9186600146348055195a141c18f8bcb0dea3c4c5de800518d205dc1118c8902ba346a02ac0170096333402a8d0500d205cc2868f3d1a36001463486490c8e115422d8cf9084e10540c2886509e614ec0ba8c8880d301a40c2c04b199a2ef41968cf8819f14dc31a406980aa34140348c89031a2852034c0170096333402a8d050c92191c0348d170a6a033c43384f2819f0014634850d0a1232b42a58d1080d3012c7c78ccc80ab012c666800518d213f467c832b00aa346c20a8301000a060c6344055800a31a4067804b199a33e4195864502ba322403486390422015472940698096333467c832b0a4a1044299800518d21c143a1875880970014634804b00d23414067c185177901a60258c3302e600146348251089a097c22d85391ec2346410781ff00d232b420683f915d901a600b8c33000a31a468c81ff04be094410786490c8e113422d850d09e633e420483f7105d012e67c804b1a36115412c825f08b601a46568c43085610643be8c89044a08545838339177901a602580690a8e14e468d8d051912310c20c82150a5e30ca034c04b1a360014634845508b601a468284fd019e169439e86f1188610ac7aa877d1911033e0348d0506862ef2034c04b0c92191c22a845b0a1a076c21583188097191c32285431886012c682815d05a218d4644841100ae01a4067822f1f49033e1088cf9000a31a46568507019e30ca034c0170096341467c85430c92191c5de8339067e32b4672850d079e4432025cbbd19f2310c0028c6900620d0c0c2804b1c9e01a2168c6470c8a3faa167c29504da11b406d80fc80b716cc4a9402d802e00b401b4017802e016c4354017802e0f4c1aa81eb0fd50b3638a870e802f005c42942cb88da1c6c1be8158839309ac3ff415984da0b6a0a6c1811765005e0a680170d0e13141198438827312541a740b18cfe382204fc46b09a1007e6a78177030a387200bc139115608dc08e801708da1e2c0f3878e802f007c00b4087a12a1caa00bc1391156005c1e08237023a04640e481e70f69007e08c811d002e0f0409c88ab003e056404f401f802e0f0409c88ab092e12ec39586b90e5239ec08e82371936021c73d8815014602c4272801f03aa08b47d341c98f66072424b902683931f74807878a813f20343ec87b1092e40a2043c7f1201e1e42012c0e91da1005e05882cb002e0b3408e90a70aa9005e09c88ab05be0b3c16581c9002e38b41668e4105be35d4191886a802f0cec16f85cd023a016c00b8025013e021c6db41c98ae60b7c05885db0d0e016c16840538392014a19dc0b109d613742ee85d90d0e16720a6c11d02990c860028c5518960fcc63142d190c21fe42bd886e837b1a6c32841ad800a368208ac2630a9102ee0d68002816302c409c88aa8163167c058811501760b442698d430b3e02c408a80bb037a0b4426988470f2e12545f884bb04761512168c2cb05a243d40de80bb022a02c42cf87df02260c820dec0bb022a02c42cf81bc8643350c5f882a10f7902ee05882cf01760b7a167c3c70792218208ac1590642217c08a8687059d04560ac80b111160f1c0ac832110be02c405d8017004a04546db811d013104560ac80bb0642217c058888b003e009405e80811ba61ec408a8734864316dc0ac81e510510b3e08e833a8177056445b859f01620f0405d81bd8232047427c40bb81620f040ac859f1102214c05d88b6821f38440be8df4817711a46a140b181620db416682cf0596043c27b848b079e30741ca85c31c66391472d83210a4a13ec1a88003017605cc77c8eab0e7a00046d8410f821e06f42e58460821f02c40ac859f06761e9c236810f17e21454150811909dd0d4627d803d03063aaa058c2cf05960f040de80b1183a) (ReplayFast.packedGroup 6 0x5da02dc0f100b5114e22984cc8047120c01144d38a42367210ec47b043910ee23d81bc849b19ec12643b388f63af21d2c4890b290b762c38c5e85a3190c7b9421b8552086a0bbd04102ed016e1e7805a802f053400b42bf8a12335a134c4a704c619d20e8c4a7016309fc153867f05a202c20ccc4a5214104c60988469143904ce145867b0cc104c609885bb0266309c0cbd117141104ce23688d8826311ac50f846d11b604745058c2703d22782097d017074904b60ca86e0803b25cc25c4015803a0b7400a884f03ca207a04ac64321c9005600e8095087604bc00a8131025a134c42a81330332065c0db8249050e01dc0e88f3b0f2617bc35b85bf016e0d841d983b110b61a9c3dc413389a6215409781310ae60afc2c9885b108611d413481330eda39ec3bd83f91d961ee2099c133025a194432682730be2083c415426989a6215423a8269050e194486787928877007416ec11d05b9025604a801c83bb0ac41334095812a04bc09681dd0b260df62db819883bb04b409890ad036609240ee409583d604b404a826f04d613743f6823510710256098812d050e06cc04a81970ae6137415f837d025e1ffc22186eb110e22e473f84ea86fb0afc2b9813109da0a5c1be82b908761bac73f90eb1d961f3a276c1130fa90df60df812f02620a5c15c86e90dd61dec73f86690b3e074c157837d0f8213ae23a90ea8887110c3ff44e583da1d9a26fc47707511376144907a89a700741448591032d133e054912c899b11641d3842688c319ec76d445f84e20e2a22ac4350df511367fc84ca880b128c202444b8d0219ca223c4a32005110e3748e7b0ef60fe221cc26f18ae193a202c6810db90ffe74282b887f3205484d8ff687e711ac25c43f1892a19a21dbc47f0d0a0e121d2c001009d007640281e900390afe15881dc803b007442741dd825e04c43a641c58d023a520e1c48d076d007600e82370546207c3f481dd100901c60e281c31b91008e1ec8c7c803b0afc00e8805002a008c08e809700e215cc27387a2857f007411988050002047426f84f10c86184422f80150046025c3d4807100fe13b45f383d91e0a0e9200ec2bf026204cc00e8266874b22bc41a85fb112d007600a801d004603bc04b803685bb09f400a8131025a008c16e8196872b0f5c265438587aa1bda1bec7cf055e208a126c57f06fa19dc22384531d7209342b8437d8492095475c844b0ae10dbe08a8ef286c718b40ed42298c163a02086c10d045234d40628d8c86ab103c13d41d783ae410405540198032003c04c43518f1a04221a4c47701020ea219dc63f08e21a32199c37708860ff2072c26d0efe1e0c35c86c901ca03f20cec19d06c50c8621a82fd879212f2170c2d5068d0b7e2858eba85a306b433a42ab8926061a131c62d0c4e00ea12fc46d0e35096624b816884a30a2c246902084470d84145848d0b36378c04a8c2f148e3aba10ac59b1841084e24a84670d362f12057c6b507fd01d60ca8089015e01d207dc26d01f605620edc4a70ce106f61e886f6835b14f475c8569007906660ca86d11d4d06362b4853f0075061e23384b8830712740c141858d6e1db42f787e300ee15cc2954183854239ec3bd88150cd2028c2cf8b868303010403682fd0a2e198a00bc017033105de00b821282bb005c155414d802e30020a2c0171fb104ee00b8760824b005c68740ab802e02aa08ac01718cd031e00b8fe680f7005c3614069802e16aa030c0172079015600b8580809b005c799404b802e1bba01ec0170d2500ee00b84f28053005c014403988d612540de403387c211c43b9403188aa191422d85310065002e3098f45080d0006000804b0582132431e400180720154002803d009a000400180cb1725000601d83850306018439f873d0d9e3c4c39380010062002c5cf406183061332026c005009a038c03080031726031c5e44061834a04545eb404d809a032c03d403d807201540258069007a018403dc0051726069c5d740618096015401c8069007a032c026c1ad19b100f617f8005007600f40018ba3030613f4018804d0e4d00f6034803d0762176201ec03b000a00f4034813b1726060c03d877d0a8e0184092407b9712001413182590322074403d8b96824b371c766845508b6049209dc00508aa116c1a0818713aa06442ec80610efa151c2db8ecd024b087c2154071800a01c40a68c5c80e3069c0d28be0809b1b3436786f10e7e013403885230a9d013602685c480d300f400286490c8e190c28980e30b3a170c3068191007601a45d180c517ad01a6131825903a604940be8068824b00145cb8c471906280c5e64069800a01a40928b93018a2f22092c1a5022b032c5c2406993aa273c1a081c3176500f6002826304a206cc07181148073015401c803b99aa032c5d540398072012c00286490c8600ec0018c95007a060c2e18cdd0a4201a46c0835106da16742888cdf028a3342034c0050006060c64a803d03461c9c367873f1b021b6201dc04b0072061419980cb0076170c5d9403b800a2e4c0c1803d0c92190c29086d906a21cfc1b686cf05c2068c2ce8511176a05145d3403980aa00141318251036a00e46258ca1034e29a46c08c9c8073015401c844d08be0e4c002826304a206d4034803b0a46149c6c0807106de29940d38c6502ba311a038cce102ba))))) (q (q (q (ReplayFast.packedGroup 6 0x190407785950b3a1f441f98469025e220a2cac6410f8e16541f9459d8c86190407787cb07e611a42c0859588de309c0f488008ad31254233823e896f0c5480c43bf8f4a0efc25b88b1116a076633d81d90afe16242b44581809e21fa277c64309de070a2bec2b10a5908a62468228896f090445043bf87fa0efc08987ca87e70b2416380ed092e3dc21dfc49707e5090e1598e8284831e941fe824310fe090c2498241078e11a416182c7077e070a120c241023a0ff4249857d0c7e160442283c705920b1c08984b70f761ca4076870a8b03124c11f424191060cec456846909260f1c16182c9058a0b1c2c084b70e521cac38b870d22020ddc30d808310120a1c08284870226226c12087d08b030cec456846909260f1c16182c7077d15f619d846b08ea21f2237c33b0aa62244237887c8aa7119c23488768483119c07684930482190445d84b90e5239ec12c8dfb10490906233824087e703b416382c90c7e11ac346872b07e5090e08e8851184e07a440342418926154a11fc2c9058e12e41218729048208fc38545718ae22a6a121c2c9058e007412182451ee115c61f381248aab12ac00a4181851612340c081c28aa70b241638f70877f01dc1df837687fb22a419dc12106762142166c377059a0ff2297c5930a55128e08c87d6880f0d847cf83e301ea03cc20383151f95101e01482ef080d0d5e0c1818486770cec1ab887f1142101445a84a10946047c2aa87a482130424240c419171d0d5e19d849f0aa612041ab84a390fe22c434286dc89030cec43f840511690d5e31f833b02360b2416380eb08f212041ab87ca890311e4075826f0c7e0b2416387c3093a0f5a1abc49d0e16061219dc35709460cec34083d5099612042b8435787aa0d5c2c0847b0d0a1bda1abc11b06760b0c16482c7023e0d5c31f84750afa14bc3c3879901da12741e2868d0e3a1b1438885aa8a5f18fc2ce849d0a5d15f62be887086af21b41ab87aa8b03046c19d85810b4a218c1ab85948b4b047c2d245ab902a02f41bb45a588de190419d82c9058e1e94075859d093a1c2c35b8f308b3b0d5c3df4595823e1e7a2b8c5710f49160619d8871023e15f61ab87ae8ae321a41abc3c506ad15a61318e948aaf0bdc17a800f1be514be07682c9058e11d4800839482930b8c29785f1182a288c2b981491e09155623c855485d70c241138ce31db20fa41f585c721e20534175812486770cec08d87ca8aab0a5c075826f0c7e0b2416384990e161ba415c455186120e3a2a7c5f10ca215cc60a435785860b1c798847706ad11ce2b981ee86770cec0dec47f0d0a06f2084c0ed05920b1c22286cb021110862179022872b09bc3ff433b867622c421083950aaa09bc31f80ed05920b1c1ebc68d07ad108624e88b5072a1a0476083f783ca20821cac42108e218fc07682c9058e04842a783f710ba128c23985510e161adc835884508fa0e522a8c49b10960f4418481bd0b660eba239c1210a9e15441fbc4710c7e03b416482c7093a1c2c35b876d1d0e0fdc6ff4421884211cc21d81210aa31a0442e4473893a155a1ebc6eb0ffd0cee1eb833b114a127c2b4833b0aa20b1419d83d7114a226c1e883091c7a32d414a8473023e1eac13680bf093a22ec34083d1093e15c426540bf81da0b2416384450d961b0408580bf01f90cee2a983d706761284450856986123f2a19dc3d706760484428433b87a20b142b488a10612392c19d85b119c619b445a44ed89da042a19dc0ed05920b1c24e8ed90676028c36288148ae311248094569911a0c241628569098e392a2b4c0ed037a15a424e8681113915a623c863f05920b1c222870b0d82061479888768aaf18fc07682c9058e04842a78479088a1c2c360818520d62112210c12110910f5e24d80ed05920b1c458863f084220fc2aa84450d82047c3d2906b0bde21fc03b822b07ae42f441b90b51131155645884790aa7047c3d2442189360b2416280e108421c643658c188aa3048442b447388e6047c3d5454f823e04843ca454d89523f2a221c4ab1f3104460558110862f065412581f5036a3a5c01f802884a3057c221419d86c20a2c1d2825101de1214321846309e201a40ce83e7007604ec84f904f062e00a22a5c51f0a933acc22f45478b2219ec0ec454588ea04e229fc2c705921a32299c3cd18a114c617190f508ae0f947c580548a5f120c6ff87771fa6155a293c05f0ee114965798b6d0bf62df2291c4bb092a125c4e545218b261b7a28fc469027114562c8802703b1141e1298e9a89fb12841e686fe816314442b5803a802b005405841d1802a0742134c01504d10dbe00a836e831b00540c64263802a098a0d6c0150359002600a8008802f005400b44fb802a32020aec01502b9053600a814c828b00540a2413b802a04ea092c015024902ae00a80aa822b005408a42d1802a0b42063c015018d01ee00a807a80d300540344061802a018202ac01500a9012e00a804a807b005401e403b802a00ea014c0150051115e01184592131095e0a78672821f095c22b8676803f007c08744f98b663ce227bc46b1f8e2f1227ac14117e901460b080b503a900360688051001913ce0fa8ffc89e30f9454d44ef81de129c1f18fbb208507be14581ee841b08347d644ed81463b62275d02d216913362538630842f09ac10b41778552) (q (ReplayFast.packedGroup 6 0xbea006c0150019111600a871e8843005426a43fd802a1a5a1fbc0150d210fce0f28ab687af164c83043738a563f6c76741d7855e03c42c98281032a2fe47d18c9f0a0a024c0348e7d03ad0d2e156833b8d023b6a18bcf7707ce04ea168c195055e03c432284af084a16d42de82671d4e17ac110863a85930f040a442c78a9e193a0b7c01504ee0a8423584bb17e21ca4395877b1cfe2e3c26886510bc214a427f857702dd0b1616780bd019244b20d7c1e9035d0ae6750872a854f078c4ac4245818e0c5a120c48d07b508ee00983ee83b71644256864301e2378c24490c706c20f3c7f18f0d0a2e100c049814d002e0bec1858712839f13142c8906f0c06053400b85590ba9043e2da810f05623a9c7f081cf0c8a09f411b8e011dd10746374818d9cf61abc27c410984d60ae2075c2a109bd005600a80eb10a2275c1fb40f787c6154200ac0150f9503ae83e80150212128a05fc3cb029100560c683fd092e005423680eb05920b1c05f81db0c7e09e422286e50a7e1b043bb872b1bfe1d940e8907d109102fe05f863f03b502fe00a80eb058e0b241fe846d092e1b943bb80bf0be237fc0ed40bf802a03dc05f826d04e209e442b8233107502fe05f801501d60b1c16483fd08da125c37287770ae61f8c0edc0f7116102fe00a83fd08da125c16382c901d6111436080fd00ee102c6ee853f0e5612ec1e086e50eee063407b8eed017e1f8c44183c310da12ac2d985d906960ed205fc01507fa11b424b82c7059203ac22286c101fa01dc29f872b097603dc1b9888303a2211405f829d102e1b7c60687fc817f00541fe846d092e03ac29f872b017e12ea0e8c01501d60b1c16483fd08da125c1eb41ad8d3e1ffa0c6c0f707fa125c084801508da03ac16482c7117618fc13c84450dca14fc36087770e5603f46ff8651097601dc7de85f10eca15cc1e088891f6a227207bc24101ee0f8c24281d1054e129c11d9049048a197c300818d03b60d8c168418d835a06342134245894e09241278677208e09a211dc4a707c61214321865b1d72181c124824f04d215b433b41d1821219ec45a40f7802a0cec07b810703a20914428867f054d07461fe801508da074467b83f283a309041fe8497002a11b407582c9058e0b14222853f0d961cac25d83c103a2108411d84ec88430ff424b801508da03ac29f872b09760b1c16484450d82032407e41d187fa125c00a846d01d60b1429f872b03a212ea203c51705e90b161628ccb04820ff444c8437061221a2153c10911690746120810707fa005407b833b02460a9c0e884890612440a153c10907fa227421b830910e1091615b812284830ff44508109116a125c00a846d01d60b241638421088a090412282a7055a2144203883e8843228408488b50d96306441f82ad0483042423088b48213090408481190f9504261fe8495002a11b416482c7208a1cac25d83c10c8203ac7b886c50efe3fdc40a8b8f0b3e028c30d808b02122282120c24108de0ff424a801508da0b2416390450e5612ec1e0864101d63dc4362877f0f763fdc0848815171e167c42580a30c36022a120c3fd092a005423682c9058e411439584bb078219040758f7108421b043bf846f0b2a0f2481988410fe6275c1b085931022008c14f807b048111be1fe801505920b1c82286eb02b1114e242804b0cb5108600a83fd08da03ac16482c70c821254222440784da038424d835086ef0d8461f42d18c8a19dc087824905a2118c2b58eb8849b169c12642c385de051211fc483080d088e184836107963fb200ac01507f9067603b81c28123126483440158f4a08fc0ce85690b4a0674458801508ce11bc08e82231091005600a84950cca190408987cb01da14fc3bf86c50e562e3c7fb88150a46186c2cf80a30782022e80f8bfc80f70c2433486670b3e186c2104015916a08fc2d2819d11620a2c24684ab0ad20ddc1b0808b002a0f2c2c09022802b12ac2b483770116190c077848d06c2118c1f580150516214408987cb052a125c0e18091085a18b4229807b0416291c09d82c303ca119c40d408b8c8603bc246836108c60fac18a81c30116024401443778ad2044c3e5848d095600544288295092e0a2c32180ef0aa606041bb84590586055c2d984ee85870b0c16482c5058e322c647868d0d8a042c051820b0b0310b4229c66d03590dde2b4864301de12ac246846306ee114c277c67b0ce10dde2b4864301de12ac246846306ce0a2c3168376870f0c5411343778cf600f20cec5a5116208fc2d2819d070e190c24a80ef038601dc1bb8580870f13bc0cec8b10226070c03b87cb1142125c21a8869033a0ddc43f419da132309c228880703c20674410437785860b1c23483c706ee0e1c25d44efa02e410c7638517116222d40e184ef00e51696089811d0f96125c31f846b01da14fc36282c705921c2c39488510b3b125c23580cd852a03322b4c8a108662262298c3d90a61042616482c701da397408443bf861601520d8c3c70361042615081088483212c2198848847f09043d283bf07fa08fc2b44595878e211211fc46b092a08fc2ca45698ad20efc1fe87a50482165632080ef023a044c42587bb07e611a42338845025e21222b4c3fd077e19043d28241022615a42ca859c844707a411188008b3b1f241f9846910f6309c0f488028b2b) (ReplayFast.packedGroup 6 0x26a09cce7b0ef62e3c30d82f90859023e06c808f0bfa0a8424a860d0972050c0f886570e52028c054861b0b3e39ec3bd8aa7046a0fe2047c13901b2044c82d84b7011e085429182e12205085639487331cf61a7c12c83951599023e09c80d90226416c2b581810386180c304808f0a460f048819025002d023e04488c7011e00a410a8728896f04e406c88c70226416c14384b70a460f042e4910308924274082808f027512de11a87291cf61dec40a8b8f1fee028c30d859f07f308ac80c82f9881e0fe210ace7b0ef620545c78ff70146186c2cf84b682730364089823503d6256a06cc0d902720be4233846b09de2dcc59c81e5042a2b0a09cc2f901b204e2237c1e5152908ee3b687771cf61c8c2ce41ad835a1cca09ccb47184e04e40d1c1e5159d04e60898b6715ee2dc41e385230e5639fc2378bc51701036617c80d9184e0426234846716b1036617c8c270c2e172c06c810915d22a441e384ce82130a5c0f281091571036630b85cb01b22bb457483c70272350c89687290e5a167c051877b0e122e3c30d901905fe0c24060823b15c9036630b85cb052e068c13580d908de2d944b9813888df070c04780750b6e164426e85e503de3eb41f485e700a211ba30bcc270b96044c30b461f83ca25ea30bc297135e2614084c1090271185613590b28c1f430c3b645bd8612338a06cc5bd078e03622e5c5cb05f3410c61390ef1d8e145c80b82f88b97172c61388e08b972b7c59a85fd054218340f881430152186c32b859f0146406418a8213168a2a9c03a81c3011e172a306d12905c30c2417045ff820a124604484908bfb044c4ce45e58b2213740f785190c29173e2c88e968b9700a41f580d304a63b12277c46709dd17262528107044e2e6418487292206148a2e2c1f501290b862528107085a089c30d84590de61a9c05187291db20f04291423b886e0b8206cc0c3102a1bcc36286c91cfe1e0c0e090eb178a3fdc2f085f90aca036443a8529047516f624b84bb0e661a7c1ca45b595de10dc1848ae68b030724549456d827a13722b5c59103dd06ce0ca81b28a2b119c23489aa89df11a45ae4461892a12ec084c7330d3e0422212c5fb13090fce0ca84a7056216d42128fab0c4e18b466d80c709ea005a1dbc3d300f50bae1e982ea857b0af406d810f04fe164426283b707e63a5c54b84dc87e7172c1dbc237021d0b3e08c810e857b036c343810e857704740874231857608c473742a7a11a3d9a087c0db076e043a0ebc01b0631043e0878b7482c70d9c025415d86c23c340ae410f967a118406d8163167a309c08781858306048a087cc270b1e12241c681db00ee079408782cf12f1060e6f184dd0a320a242c78e97007e065407881d7055e3eb404a87070bce01a416e803a82c72cf42308b3d0306058c0c281e5021e2adc0d7cf311d66147a0b1d0fb01b616442db81af03d6058c1e083c70792176450d85611695058e2db80db0512164474b808903de137428c803f032a044c24a84bb0e5239ec3bd89bf01d20fe412985151f5a01440b18029002e179406941af88d22d7a0c1cb3d035e036c0c18f4b03d22a020d7c0db09de036c15382bd035e0f1c1f942bd81b616441448e9702b617245bd41af835e0af40f28ab712f2020416744ef8a8e2dea153cf9d1f8a0a9a248c08f00510af647b84cf119506be23684691259036e06d8b78830b3f140914183835e16f206dc0db0242036c87d8491167a0af449f89bf088e13bc0c1818489df2dec5af808101d5139e23c80e5171d124608f80da857b046c06d42a783ca2b22087c91b03ca23da06dcb75057a036c087811d0232124483e8581054e0f041e4893f205e139c27780ad16f513be884904d02922692153c8e712d602b4540410f821e29f40f08ac4821f046427740db857a171406d82a7021e2b12153c1e3046e28aa06dc5c5057a09f406d8233023212442b583c1078e15b206dc5c5057a046483e8237054e173c0f180da8b9f23540568a2e854f0a9c4bc40db91ee2b24056c49708d60a8406d85ef019202f405645cb958e078c51645c5823a0af62e282bd024516ae06484ba857b0af459e846183d229fa15ecb75167a0a1c2d580ef0b8a172409681eb0b960af4230846b0b6e1a2c4df82350b9e12ec1e38b5e8b9f11ac14387290e5639ec73f810b038243ac05185770ae607548778bf5177e175a2e5c46104de28bc50d89730a8917260ca8645056216d41338ea70886088611085eb212d16ae0d785bd0b56171459d8aa31332096473d87291676266424b846b184e2cb425d45c593ae43ea2deca4103ca296a2d5c1e5158d169e8358eb30a89169613880fc8b2b096473d8729092e11a41a745778aee2bc2161c645095e2a6c1f382b30585043e08c893d137a043c8608b76821f1a0c087458188d6046424884bb0e561ae449f8c0d14fd15de2fd8b6a8adb065413e856d0b2614840da80930b6e371c5df827a8adb24b44d6907d21822d822b5c46b127e0ae425d449189220af43418ffe8ad30d7c210455387fa10822a7c46b09763ac421e44ef958e153c4df84ef14fd153e08e893e89df13bc12c453f879240aa277cf8d206513b624b86a104b1060e5bd8183137d137e2bc84458b463e1c22244d58c8e3bba251c13d1ced11be069802888c30a5c14a89c284771d2c22240158476))) (q (q (ReplayFast.packedGroup 6 0x88c136846d000e08ac12a81db03ca07ac125425589621a2c236829303ca09541e790630b3e098c651807721ad098e35b877b07e22b3a12ac26d03d60794236824b95720f1c1c58eb30976125411a89f08447023c25882230245090e1e98309071e338c21683e904563a7a111c08f13ae0aba10ac2b30a5a001a0d1c925086e24da0aac46d0589052e235846d123d04fe1778093072d03de57c8b73216a251a027caf702962dc2003c08f0962048c00380f7011e12c4027812281a70d841e783b4809f04fc0698007000203c4027808f04462cbc5a38b450b4e247209fc0f10002001c2528155027e12142f4413f82aa0f040698007000203c40278fc5011e441c10a813f0345055600381550447164424282890cc6181c3008017062615320aac0d3000e0f8c252808f09621a2c7a98fcb062605547a6862b0762005c06385d5210642e20aac4a51f960c4c1f18f530c360004078804f1f8a055486686370bd63f3c11185db04860494205804121ad090e2528e830776092412a8b911445088e1d88e83049209541118b910815088e2ef818f0369084659780811239034e2d98c6b0c5a189c00b8243000e3efc13180d307461532069c2390abe1762003c2f1000e0f3c2c98361094a03c40698309044616a42d7838f085a112422d84fb05ca0e4a069c00703b6184c7e283cf011e12c4069868b042209a412585828423084410a84b705ba2d441e482e085bb084c868894484970f2472f421583ca2a42108c4cf15ca0abc2c081c7a1a22d42069c00703b6184c7e283cf011e16cc7df805b04860acc3898c6b08920c4c31382dd028a034c13491290b060f2472a40d39272085410880d30d721b043958779097a12dc1e481c68423084449b824b0bf610e4488424b83ca23f2069c59304da034a10ac2150d821de425b8437038f071c5a842159272164c10a826b055e034e06980fc842b164c2da82150bde034e03b839701a637141258d58842b240c21b8904800f023c25880070245041e01f8f3a800f001c10a84c108921544083421585d6041e04781072252041425e872b0d72040c56f891d08be203c06b8b2a820f001c7ce8fc5011e041c88184bd0e561ae425b821505c312f439586b9216a0abe0f288fa842b084479881e5151d08460f288ec829742d44a241078206440c26782e1092a12ec39586b903ca2ab447d845f1519001e04784b10246052c3398613011e08541e9800704d20e7472f8587078e11ba003c21507a63f140a58673011e0844184831b020e1044725838f000e37ba108c211078e12cc23782af052e0c42237cb6515d243444984311855e24ac5ad874100f50846184831b020e1044722838f1bda001e2168ce307d2001c1088e9e842b052c309821504d244a473442159f8a023c188912304290fce0f28acc8623133c6cb414b8962023c09184b10d1616cc31e808f091e03c41218c6b1362052c1e9902308b20e3a0a5c08f0962123c31e80f10d16090c2d98c6b136218b4313801704c6184c0a54215897a1cac35c8e7f096e071c57a90b51285071e0f28bc51521052e078821519c6052c2e9831082e30a7c08283f317e210dc0f88e590c3610b418a83a31bae05c40e38e1a842f0f1c2764155a20e055424a8fe50f061c8c89184ba82ab0a4c10b846f06922af458881551441085e47f890b11ba24540aac155042d161e5958b370b4e24622c1cb23122e2b648688b268b030794557439d96722b8c1ce89208a3b078c50243f39642245c2d38b26873b43445a44311836e39ac28e4303878e268a180c48506ce012c20442f18962023c09142e79b8a06da16ec28301260e8c1d8839705ba0bc401d405981e6424a003c00700b20c0a170cb2903ca2aca157cb3903ca2b0a026c04d011a00a20eec645032a07720b9c2870bfd053e24b839c811f023c2a3808f094e053c24390ef184e410c76382af05ce3dbc7e58f4706220b820a7c08f050e05cc613911d02260fcc0a785b30a0244a488184cf060212ec24b89a68a030f4c2de44cf886e12de0f28abe88c310944db43f9878e26ba0b9c113011e0a1c0a7817307e6309c180911d097a12e41e38497135d0c06399869f03ca0c021b1c5b31d2a0d8c31380c7002e157c2eb430192f60e542c04173829e184c0898269011e3efc14383f3184e08e40b98301078204142b090d4860339a4613841107f2360c72a83a3220a0f4c2e885d31c920bdc7328e61065e38dc280830087f3360c0608dd4829f023c143814f0b6614b474a836304aa189c0639071002d09a656f8b450bf62cd2131c2b30b06163413182690b8631aa1b2c313044d0be680b82ae803b0a5c24a801c855f0abc82142e1850e231c2ff42af9fae3b1a141c5990b0e00ea026c04d005108a61f48e9e842b04941f581cd044d044615781108417411c16e404d809a0d9209fc29708c104161e490e881b30654143813e811f036482d808f020a11ac23484ef04522da2082c08f168e041406c808f046a07940f589f0820b0364089905b011e041429181d5878e2d9a082c0d9118e08d4089808f020a0a5424b87291cf6042c05181950b6e41cc0ea8177081e082c1134105934208d404dc1eb12bd023e06c905b050e023c232810501360854470409b87c6026a10ac0d920b6023c11a8db8811f036482d808f07c6121c141809ba02a) (ReplayFast.packedGroup 6 0xca4723419b833615ba20ecde9083a38f2160c2c108510ef632284ab077911de23483c70a4511be1b083cf094a034c1a6831300aa0e32229cb49124205fc53141cb8d7239fc2f781cb0fc510c61e78f6684cb04bc132823e885b2a441198aa703d608d44f7425781c20682013c257004e046455342578232095c0138ade856f1cac10a425784ae0ada1cccb3d086a2c9215bc02702322d1c15b829f0732001c0f9842d04560c12216c46d03e21a9467f843507820f1c3718b25165e05245a242b782320ada1ffc433126d0ade089891c82c3058457d41af878e40aa0aec43315d905362d78361041e053402a82ed211504f6244815d2121009e0f28a9103ca04f40138257159e076c55c851f0e561ae479883fe804f095c08982b70d5607a45228027035e28f209ec25703ca2b3415b84b10d162b3c09e83ff822623ea09ec297092a0adc0f485a714862ae40f5804920c604f42cf8e9d1efd0ff60f488e487b711b42348930850b29dc21b8a68804f0a140138660875b2a1c8198942874310cc5ae436586ca00261d0800906f50e86198833d067e35821b3cd7320aa0cac6b4436589d235c20f7c5970c0e07ba0f6c4850c02022a095cfa50bb104560fa8fce814319ec1268699014214f4229404b8cf609341b2804a80370a8473d877b102a028c8058f93003501c64fa81ed13f9006e154801a80c30a2c2468fef00e1012e126867b08a6012c2c4811500c104a61b3873a822b045475a40e7825204ac073439d85aa368a1c7c527077508c623d8408843704dc6cd4107832a0a8c13e864304821a1c1ed8591041a1314227810704060084858821b04610e261e9800286ff11dc65141638c86058c2014207840e42c21bdce2b1ca20ce46b943758512165c27a436f832a0aa42e241dd81de0a1c0ee436b88d643aa1b2c4d70b5a0dba0cdc19b0051095613f84851ff6197c2c4857f0c0209540254305860a2c021a8cb8b131d0c465c588c4810f021c25e42e18a26145c4ec42d3854239ec3bd881501461e04169859f081e0dd4335415f878e153a00dc15f1e3e1a8a002c00500350b76137826d119d0b161248ea0849719ec12542c38b6e3fa212ac14d04a90af63c1807a855741f44a2415b88d2056a14dcad1087a291213dc309048509562ac85dc84871dec25286a7171e116484041cf87a6073a114c0f10585085621982aa841f191c278408f84d6023a106c2890b9d07ce00382bc833f0654351418984da0ffa0b8c29506a1022e14485910cc502163bf86c5171e3fdc40a861b0b3e028c045407d9bfe17842f787e3010a01f42ba85790aa505ae16c82d70aa50586581843d14a1056e2a7843d0af611041bd415399f62aaa0a7c36b033d01c60a9803f0385013625283371e45011e1d680fc803706540ad40178e0e06540c4816103662fd42488659018d001e003820f002e011c1ce801b045a0854116842d197209ec760822880370a8c0ca827d0f020b4c2a08255046608b42b7840f085a006c0fd905704cd011e1ce8017009a001c02382a3032a09f4119822d02e20854113404d841e005c76080070f020b4c1ce822d081e08a200bc39d00e2083c003827d0486164c02690d3206a42141e790630b5e08b402f814f002e158c1f49014829f129426d850d1d3e0b847b3404d873a083c038800703e60d94829837f071208b4252816b00b20132038c38f000e0464280839d023a083c0389077220a0834881814e841b1644262820d036d053e03880070232083c1ce838f023a028c1168ff5220e0b1416e831103c60a6c0a7897a80e30e3c00381190a02083c116839d02d63fd41fe83c100e20f6c262906d20a2142c1d04071823a441c16280710861116e5b38b8120d6251221ccd87018a3702218cacd1572169c47d43fd8bba176c1dc850906120e86189856285830b0421643978abe00ea1c7c397000e0e3c11683b104510e3e003822d072e0e3c1d08229885a08a4113439d846e001a1cbc007041e4212101c50504050e3e1078365a1b2032c0618d3a848b029c05283fc82b705940fb802d04cd041e0ca827d020d011e01580470ae6056a0fbc1f702ce09121aac16505a50cde32184851f3d0c4654c84ed131d0bc628490be85d7171c28042e1889210c2031c4db1d490136049806300990b764f784ed12b50b164e584ed159d0b061f48636847f129411f429383222a74766428380161022083c6df020e06d212ac64705061412121c119000d08561d88354841f0b040034071853e01c45f841f383e634ec0628d8e83e7030405e8d2e82fb354c0be8d7282e3116c2f68266811f09cc138891e80130d0c19b8d5c800f05c404784b10012023c258812304aa001c0b8867303e505c604784b11dc6023c258812304aa05c410a80070ce6083c1e482431649083e12a8673000e0f3c10a8243225239620b8c4b1011e048c12a8673011e001c11584a5042a090c0b884c50982083c301844906ca18da0b8d1290ce6040c5a38aa70ed2161c30d90ed02e1098e2588ee284ab009c003424b894e3ffa111c0590275005e2528017029a0c4c069420fa0de131426086030892437c00b420b8a8614dc1ac400989060f8c004812283e708ac1f1828104863d4c2a685430c6e43340f98c73041d002607884a904160f8c7a98ec31f2200242a64215811e12c40918fc5042a)) (q (ReplayFast.packedGroup 6 0x297c0d580ef02d204bc0b48197002606ac066900d009a04cc4ce87db097213a41348b450eda027a0b4c197002606ac066804d031a04ce806836d0e521cac73d877b033219044ce80ed02d220548528b8f1fee028c052859f0a5207440998531164a21345a283c902dd04ce3ed868d083604ca0e8c5670b460d7c3ab41998e5639fc3948e7b201a122c4d08ae3169205a42358bc509a22aac59c85f10812102c39283e505da01a4095c3cf062d01360cb81ab019a03bc095818d025e01320c6c10f042a2cd42988b2507320bf2095c13d0356004c066900d0e5239ec3bd8169031a20547fb80a30b3e3b743bd8ff70b3e2e3c73d88150146163c1828aa706c20f3c1dc900b025630720c6c0cd168d013614590910b1e122c0778361079e013435882e5183904f600980cd133904ce76e810e819b06ac0f480cd027a072424b818d0a6204cc0cc418d852a125c0c641c983d2004c4b6418d831a1ca20ccca69079212ec2358a86827b004c0d581e9019a07244b68295092e14c405b826b03ca04f43748e7b0216028c5218a6903320f244a4810e827b07940f580b70c2a2a245218a5304a2277a066c1e9002603344b68497052a074416740cd83d2004c0e4896d092e0a5409e8501019a2a2425c84bb0d92131415e8284827b07a40e4801312da0a5424b81ab01de0a2c16786e91cf6042c051813d094a043c10a8a76859f02dc30a81eb13be08bc529404d86c20132066c4970a0203320e4c1e900261ccc34f896d03d2065c0e48a4a83f70dc410a41f9829a0c5c1a641df85420a7455541ab80263bc20c7c913178a243a0bfc497024b0f1c1df41058efe1b143958047097102de0cb8a4a816725844c1817f130d0286009899c80f739ec3bd804789024292022c197120d010e46680138232044c08285b31f3a028403d8197013a0a340d580430782004c2de910280270acc2218f9d0026063c0928fcf022a07e464b863b1e8e0c2c6ee858480270acc22180b701663e74257864501e2004c08a80450249004e64b81df1e8e004c8794043832e01ec08281ab0566110c7ce80b7014216cc76d84af05b6011c16783e3085216f431381fb05d2010c35d85d885d3102c7708fb10bb107ee0cb807b020a06ac15984431f3a0a3405b85b305b602840138047059e16f4266809d0c8a03c400981fb04ce31e426c8f4718e6000c73a8d9103fe36ca023d107092612ec355872b1cea1ae402342db80f604140d58f9d016e009c05083d30746153416782db086a0c341cc40458b66110c322801303be19e43178629075e0ed4738803b08b20bcc206851900890b6e2499107096a1cac35c86ab08be40ac539418f85d20b6c022818f06b50b6e174840b0eea0112050c11900f6044c078812f00f6120c08282b3095e03c40cb89d704520ef410783e701420a34221864509f20f3c0ef8f670c5e0152050c105014201ea14dcf011d85077e27081fb1c250446241840908160f9c17781108143163c050410582320b6c14d81df00f603c408784a902260f8c2148f6f0a86405c180833707920f1c08281e914c90cde883861b092a12ec33790590e550a6e08c89d70536298c0f28a4485370b6c078807b03be043c1f184a908523dbc2a1830113ae044c19b90330d821de41fe845303ca0a6a1fec1e916650cde0f088fe86030f8c180833685b7077c03d80f1025e0b3a0efc11303bd0a7e2a08b0c83bf0a7c0ef82db078e29ca16dc1df053e0f1c0f4811913ae078454f41df85b6077c14f8493032e0ff4525854b14e50ff6236819714ea293c1dfc54909750b6e47481df892640ac08c81de853f01ec14f83fd05b60f041e481190aa20efc2c7845714d115460a48a551dfe079451d43bf81e20efc53544179516052453642db82320ff4236849309761ccc34f829f032e292c1388a8905b6297a1fec8e9053f046403d829f07820f241fe81e9164a115c0a4858f16890ff61e483c100f607a40788917077f12b41b0820f029a0ed41df8456853f124c81581df83d224720c3c91d02a7150448840fb9bd6395c20b8e4280f7044c03d80fb02322cd207dc9d703be01ee08c807b13ae43f203dc55100f6275c01390d103ca3e74566407b81f6054c1fe811913ae061c24a81df14b22a84819902b053e1adc1e083c90ef601ec5914187830e2ce21fec15301f60ff408c8a59207233fc81743fd81f6275c0efc1e903ca28fa0c3ca7b03be2b0a0a9c0fb02a6046448c415387fa03ee233855101f6054c24a8553216a1adc35c877b0e5608540c384bb0782275c16781190ab201ec14f8aa68ab30464894455393ae009a0a9c9d70232054a07dc55108ce275c01380d701f6278a2a8c9d702321aaa2a7c921171624322a0cb8b0d7e1852019c433006514f631189108a7703cc1f383bc8a5b072c3954523886a272405f89a68a2f10d44924505932227345c589c08a0311ac2338a7889f708cc4ce44f587fe24fa278c2a100f513a6894827b168d065e11a8196898b131453f44cf83ce22fa262c43314ed129e8178942847f08fc06d41978466129c0cb44c181c205c20cbc233032d0a662078fa70a760d620b0c143221e0a640b044b7962a2e2c5b944b388ce08541f086d4894f079c88f42bd87820af207cc46d205a03e2111c4a506c2088a1c9c48313b6288c1c983e500a9123e7ca872a8913) (ReplayFast.packedGroup 6 0x125c043810b878e409c8354085a0fa0212069c19711d625bc0bf8a4c816f010c0238a7280fb1ae473f807c8067010c0068033008e02dc1e0868704aa0f1c1e48a64816f010c0068033090a1554023811d00260214025849709761cac35c819714e623a422f8a4a810b065c4b088c112ce152c4b8404b88da11a4471404780660214025800d20fa034c24b8085016e021c23680330086065c0238377079601dc0a48417149a169435b86b900f63c52023c49708da29b4535852d0972072c3bf86c5008d02ce17185a500ee02cc60285110535034e04280b7010e00cc009804312de02fc4b240b780660c6c00080b7010a08fa05bc087001a00cc02184550e5616ec0e58a86810f010c006811d11d102162dd800c808700340218497010a09d4043903320560f1c35b8e7b04b22ae483e82a316ce064c1168b0c810f00cc043800d032e16ec22b858b0167301484c83e50c210216021800d010a02cc08e849702be24c2059c00d023a02cc33282aa816700cc04383d9010a09dc23582c70eda1dec73d800d023a115c2b9864b0086251401c80470095021e02184970066003404380b3206640ac81786b7078e02dc5a6907d16a601ec02540b78166021c0218497001a40ac1e385bb169902ce02184970a7e021e006811d124a02142358043001a04741e487a1025e0aaa042c085046e0032042c00d023a0214006811d032e021c0f388d2810f003413f8687023a16ec0cb8ff3013a236473a821a810b079c46d4003997a000a021c00d20fa003411b80330086021c059800d023a004c04284cf139612542a5902b059226ba059c00d0066047400981971186261c05f80b2810f003411b800d0066047400985bb041202740218687010e121413f81971fe2366c09b88bf12be152c4aa4043808641f40064043801a047400988cd134e010c4e5408583ce2572025c26501b5010e1e48495205500ce0068033008641f453d804b008600cc042801312d202b453c40858066004c0218969092e065c524800d0b7629bc23483c709761cac35c811d08be2392025c11d11c9010e019800d008604740254043801a04740198043001a16ec24b8467016e39d453988e901fe01761e390268097065c5258a8721a223a2022c2710095010e009896d0067003408e8033001a004c4db804320fa125c49b9033205640bc35b86b907822dc403d808501b5010e83e85bb092e24dc819902b205e1adc1e09103078e027c3bd8b5d09e22d5a019c00d023a011402e8033001a034c0858bc50eda1ddc34e9033008609ec155410b80660174022800d002627241d686b720fa09ec5c040d388ce0034009819701a6042c483900f0d6e41f413d8af68217230c2128e1e81a7065c57a4045801a047402e80db01a607ec2498433205e0112069c0db092610cc253405d801a047400685bb0d0e00cc233809d01a601740998e750216125c2dd84f51262085c1e388fb097608dc1258729045a04e44a24133801a16ec04e8687087101760198013001a16ec104809d0d0e01744d7410b81ae364a069c00d0b761a1c0098087092e00342dd819715d206bc4834087813a065c104898300bb0f4c1e38db68067003408e800d0026065c01984370346269c02e8497205616ec8814033832e034c02e80d308ce0f240438043092e011427b803281a7119c006801301a616ec04e810b205e021c24b8302821716ec343892301063702069c00d08ce1a1c2dd80d30792021c04e8e75073a24c2069c5bb0d0e0b8417a404b88ce035c02540a19d5a0c44465406180c206a455d40618372383a02ecae5038e2492026c05d0531012e24b848f097100f60748f808067125c49c894309d62dba017c985136e26fc46689c901ae00ca006c10b14be00f424b818d08d20f1c25d872902be06ac026810b001a004c5a281c3005e043c821804105f100f608580a0805f39ec4ce849702be2d142348217154e3064580804b03ce2d1c00d8a08801b042c0268013001a26745978497225233fc47083c7042e057c25d8aa7168a1ca43bd824b027a2d1a006c10b009a23840098197031a0034309826901060f1c0ad84bd133e1cac73f81e7141608bc6c180c102c100360c68197002606ac085804d11c201840b484b90e5a1c24395870d0e5239ec4ce884d166a020c1e3803d168e0a8432b90a5102a029412182ff06122c940cc816f03ce3c441a28347005e003439e84d280c30634085804d11c2004c09984b90e5639fc21e8b45021601344708013026612e43948e7b021e06340d5819700c20604069403d8516123401e4181933a2b7c60c83c7160208bc50481370711034e0c0810f15be2cd459281990106034c25981ff1bf1066659a82d516490636085804d165d05be59a80d3164905a60ec900c827b0a841db41338926125c4cc412f892e13b40b7410b809a07a453981c9092e11a4085834f04d606b2085c1e9016d034e23483c305aa10dc069872b096a110421f82cc81a71c343548332819b079455c403d849a19ec5d89037007a3a5204fc43316b1013602681ab091603bc00980d30356027c066818c813f01340d5848b01de004c04f80d3877a16cc7df83e91bb211ba04fc7290e2e39ec02680cd0356122c077810f092604f425583bd09f216cc06983df01460bfc02f810b051e110c30d8747083e14c467f404d819a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c25680f1021200cc01780230302009a097cb2b0a962462084c023024a009a019c3cf0b2604bc22b813f2112000401940ff80b6192c04380db092611ac5b3810b128903e602d864b010e036c249846b16ba042c49d40d782fe42d2042c119004501e602d846d08d224d202ec05b12420a94599846d00ba1692022c49300b6248459c82a501ae10cc07c402f8226008e011897b010a008c00681f300f200bc07f88cd08d6192c2498523008903fe00681f3092602b2017c00d000e192c01781e509f502b623589af0216233203cc02300f227242dd81e5133901e6011800d00f207cc02d89af08ee0794394899d0ef608b41a8407983e60214011805b11a2273403c89b30b7606b203cc59108da124c02d83c703ca020425d89a10e560f7434389d90d7226ec2f880ff08660fec4c482d5039e26a2024c1e5133d01160e58f14804701240848045092e00340f98023085a02bc1508acd08d609cc08280e71cfe147c19084bb07822ae416381cb11e1008e00681f300920424022849701da0a7412c859501521b1473d86c90e521e0c19081610c821bcc33486210c3a16840e0846b056a104c346835d00f202b42c980230a2d01e673f86b904f217bc6ff87e302f601e2056c595015a24c20e0c00d16ca164c22b8b5082c3096473d872906421b142ca800d00b605840e08593039604da0e0c5950373016c5b3416180b62da45aa81438b26115a082c497020901260a1804881cf09cc320849701da1ca4395877b00f6039c73f86690cce00e432786210c3a15942fc84448287003408e8c270b2a07945974109808a04240a18161035f0f74006416191f605545534143801a01140f9859107ba096473d8729064207940b08457164904260428049801a04740f980af1e0e012455340af80b62b3a042c145023a07940b04045815e0214006804503e5021604280af12720ad4084859512720ad412c86c50d72050c3648783092e0a7433485a101521bcc29486411cfe03b400681f30c3a104c3468b6f07fe22542f78dff0fc601e603c84ff0ad1050e02d893b206629ec0038146821310cc0ad40af810a051404380db015e042408e842d223a02bc1508143156a20645508ac1078e08ec1b581c117e21a942bc85750bea14a42224143885a06ac21981fb031a2aa2084c08701b60a8408440afa23a016c057842d15a207ec56140af80b616541d082b4810b12c404285bb015e048a06ac05b08da119c49d40af828a0216042800d03e602bc022c42d11f6011455f40af801a07cc0818595013e0ad2042c0870576123424b80ed00b60034120808b010a17c40d78641021210b446f8abf15722074553843307c204cc05783c7221e19bc32b8f7105ae0b6406a86210c3a159c122842082131654054809f0212050a0d7c08700b613bc0a382b5159d06b60f289a083570a84320849701da119c21983e103e2050c32b8f710c4202940e841a3885a23f40fd88f4831b11a405bc26b0039016e02d80b7032e0a04003818d05a2009a0c6c0b70afa016c21681e5016e065c83e84b120ba016c216907d02c102de02d80b7031a009a05bc05b034602dc4c28155120d02de0d5800d000e02da0d5c05b085a07940d1c05b20fa2b7a0ccc5bf05623db20c9c15512110636685800c808b10cc02240af842a0f8421980ae824b021c087849307b624740928b2e8303247459a800d216a07cc0bfc6b9056d04ee486845f15f5016e09d8f9d00b505a62f8847306f104ee006805b0a8e04ea021cdfb0b7e010c0e94145984e003209dd07d1de1021e003800c80b70034003805b010e02de14381dd01de0ac40b4408780b602dc83e800d000e043c249846b0276021c0a28931078e12ec399869f0c2a2444870816f83d623620a2c46b0216055468589ae810f016c05b907d001a001c08781fb028a021c49b41458276016c05b907d001a001c08781fb02aa051468589b6828b0034043805a8277016c05b907d001a001c08781fb092611ac59a891d02162cbc043c195010e164c7ef83cf027e04ea02dc16f0226016c05b907d001a001c087849308d605140f288fb02162ae20a2c16f0566016c05b907d001a001c08781fb03ca23ec55f813505222a640a28442826b07ec55f81350642164c22b8ab082df016c05b907d001a001c087849304e607944bd84c100932a640f5822f0091016e83e800d154e016c48e8c270226058659785951339016e83e80b7001a001c08781fb166a124c235810b165e120c0b0899d0b26016a0a2c4af01e2083c1b082290566120c08a814501260e6c31780c682c311ac15a84ed05920e6205bc00d02c202dc0f28d0b159902de0b0826b20fa001c08784931392130458d82ad03ca2b340aa894303ba16fc03a80b71d4d05a66fd85bf00863a9a0b0d07d1689052e5988c270295016e22b805a82bf272475088cc82b707cc006414d80ee148209cc139127d04f67fe802881a7034c5a341398a7a251209bc457125100960ca849708da12ec01282c50e5504d61388972804b12542368024807b1254236803c826710cc259412f879e0532083c25b040d034e2088304816f05940fb4043826a010a019c4ad0065021e241853a810b0a540ef404b8b76041a023c0f306dd005e14380168087096c110403381e215c2006c043001a004c08e8047009600cc05b80d3010a) (ReplayFast.packedGroup 6 0x284236803c8143056c002818680f30a2424280a0808b0114006802f07ba0034144802f090a004c03c80a19bc60e943008069004501e60068039005e121402782970512001400983db0112195a027c005123900e601c804580260034236815b007b1bec39586b90b4a01dc1064039805e001402d815b007a1ca439980391cf61dec34f89150c2a30642a7811911a100f60ad8493001a001402d84b9064201e42cd8136807300e400680050026016c0f588dd06ea436c0f6806880730034002805b07ba2482017c0050026016c0178939007a011424a84b90e521cac399877b0d721a7c027827102b6169485a8b8b00ee12dc00680390ae6056436f8afc809f00140178939008a125425c872b1cfe1ca43bd803d031e2e2c0ad403d800a00bc49c8045092a12e439586b9009e42d4138803d003a028201ec013001a06540028939092a12e439582a904fa00f47508119137102860028180809f0114017804e810f03c4154819504fa1b7c1338093011a07d405583550051013e0028939016e0014027822d1231013e0028213045a247a022c02f000a016c022815b0df61cac35c804e808b001402d893b128e07ec0ad402f808a02bc043815b000a004c01780b508da028412f40b58a820014009890f08ce0854050c72b0d7202d2017c013014211b406b86fb0e521cac3bd86b91716169457e8077005e0032050c0d501421ca206ac005042a16ec48c40a1802600340ca8411000a016c3bd854f054603a408c80a0810f004c0228087014d031e0028ef0815f056c00280d5092612e439586b900b6013a043c27f001a06546f1859b045e42c2022c005010e040c02280db092612e439586b9015e02dc0098045000a040c04380db092612e439586b9015e00340ca87290ef62e2c73f805b018e0a8c116827d031e03a475080e782321412063c08701b602bc002812f01ae07ec48f40af800a016c07b81fb01f101160028103008a02dc05740b5801a083403b85a502a502be0068013000a012c09240a7800a098c0094045800a040c009800d02b6124c25c87330d3e026c0228615015e083426e803f03d63cec0cf80a6815f001402d891501ae2c5a053c00500b6237406b8a28813700340258012810b0d847db40338aca1112017c59b0dbd0016009800d005e00140968033001a044c0ad80850dda026c05380af078e260c11a81eb224d02be14b84930026065435284bb0c461cac4bf89911cfe0dac0f585730946253a053c09b00660a5c009800d02260214376822b13060f1c0f58bf121ce253204dc03302b6003408980850a8202bc4c881b1131902160068113010a026c23485150dc6260a04dc09b00660a5c08983f90226056c35280a58c46263a04dc085091a190c019829700260034089828701de1b9c4c18469078e2fc4044c59f00450216019815b022615044c781fd091a003400984dd0116083401f822f1f5900ce0a2811302b602d408e805b132a0eac77e851e800b00bc089805b000a05144d94005805e056c2498013001a044c0ca828700b611a41e384bb0e561ccc73f869f023a268401989cd06d63ebc2b985f11d2e02240da80051312128c04d400580260034089828702b603bc02d861503f6264c4dd80050a36102a019c05b005e004c006811302b611a424983c7097604744d087330d3e0a1c077848d09ba022c1068519011207ac002895f132615b430a8988805f004c006812d02b60034019846908ce11ac0428f07005e2c2c587811d15f61b8c14f8ad2805f00bc0198085001a004c86e81eb026100be009800d023a00cc0a588e103de00ba042c03308d206e2019c085018e02d40ad803305423c1c00981bf161a2c6c28f80e703d62b5411a89fe810b031c05a815b006604143868f070c8203b42498b0d078e147c6a1866f225a1ca4294861d014e029473d807b214a037420d870b0ace063404240c7816a0034009815b00663c1c063815b05423c1c00981bf161a2c6c580851f0466039c56a40c780962c0205ac00d015f011c009408582b600342b58b0d107a2b543058b1302d606740b481328067004c006819502b6016c01980af008e021405a80e103420f1c0f58aeb046a288205ac05b163e2b5c137823b0ca215cc0f584a314010216009800d0066011c042815a808f0a1c0778046815f00cc006828702b603bc009805b091a083426e808b011214640028085015e03840ea81a0815f004c077800d050e083404484dd091a022c28c800500b62b5c2b681eb14010216249805b04d6130458e4005832a0aa426a8069000900ce006828701de004c019804780ea16dc002403382b6047402d8b33160a0f1c12b4005832a0aa426a8ea702ce001406381b4805f12340ca828701de0aa402384d5012a05cc0348165016a141a013c1651cf1008e2c8808b032a436c858401382b602142498135004612b407880af0216004c01981090046009c09f802f021223bc47981b111f9042e09a802f004612b408480f100b62b4447f800d08d6042c0198abc815f008c0848027001a076c0578161027f152c55c40af821202ba09ac15b00460464017813f001a008c084802702f6068c2a580d715422b0455a8297026905ee017813f0212008c01381db02c2152c06b8ab482c300bc08488fa827f0424011802700b62b0c06b88fe821302140f2802f001a)) (q (ReplayFast.packedGroup 6 0x17c4027804503c6026c0028201011d013e04481e300f5008601e8027009e009404f80170b220a24057820d09ba065403b8019004200fc8588f3b0336022c1478465000e0ea40f58088813f00e40f38086812b047402e404f807a16ec04a803d004e013c2dd8122809f16ec0ed804e804f00bc11a8237004d01461ec90c8809f0144027408381da020c04f40db805e048a06cc0d901ce036c0748d6a820728cc51385fb13ed004e23e836100250256012805c8107020c03f809481ff14e480440f99c06302207bc47b1f3d03c62ad839681df132467140ed81023baa017c11b0232001c4eb802e81d3039c1938d7e81cf036406d833d064a35b206dc341067e122206cc36720aa0d0c1968e3e81af09240dd40d5852e1e12063c0411e7d02fe18280d3167d02de7ad82e6816b0f3423e82a70a5501c61028ef70a6500b623e8f66805700dc0168261049e00ac2b98b82804f009c0914005800a01c2059c0050a4902be00289ec815b00145b140ab800a2c62053c005136902860028b74813f0014538409b800a27d204ac005125d023e0028a248113001446b4087800a28c203dc00511f101e63238649007501d60028b7e80d300144e24067800a250202ec11f004d016e2e085bc80a300144ee400986ca0024028837b066a38d2028c34113c9009e00b8026809f00145038a5c808f00145a74017823a047c00b404388c2272200bc043032a008c15d8075008e16dc11c80d900a204f4129801703a501160028aca8087001c017c0051d7d008e006811f0049003608f800c80271284231400d803a0474002800d000e004c1398b190226271424d84c0801b0034011812d004f010c0034023800a001c009864b004614946c58005022a00341548287022600bc7e089c516fe009c2484023800e008c021c1e9007300145414023800a001c0098273022600bc4e38fdd08ea2d8a009c113007200f400280131b16001a009c0050932199420880230026010c13589c70f09010e0028aff09ca266a01ec00516f9008e14380ef001a0aa40ca84d5091a02542b5859109ba008c083814100d100e60028039007a2a145a1403d800a2df47a5800c807300145bf802f801a07741588195050e10440778042804b0014796401d800a2bca009c0052155003608f80051596079408e811f000f2d04002c013000a065c7e280050466031a002c01d000a004c006815b092600e4012804b000e046401780a12182057429180ac805f007457a4007804a004c006827d009600e400e805b15f2001c05040258072004c006803d005e01147e2827908da056c249800d003a004c012829702aa07ac4a6804f0efe1e0c35c87230b5603f2027cb8b07e2439c4bf40258b4e056c006801d002606fc4c0802503560f041e48add02922b62022c5a7003a004c56d81551f8a260a017c00d003a0014009802f15c2064c7e28986805f004c00680050962061401e801d005e1ae4395851f15d100be01c801d005d00f601c8013001a007402d8ae302aa3f144c44039800a0074483402f95d23cc456f401d807200bc00e8005002600340ad827d092610d45ec803d000e0114027805d21823a843bf872b171612ec1e081490002269c5848593010d01765a880b30d6e01ec08c89c8809f004c006827d007a001c0ad8493000a013c86081190159013e2a58b64808b00740ad8433001a004c0178b6f218204644db4007800a056c5ec843509260034003801300b6051c5a980451702052475083c100cd00f6002815b001a001c009805b09ea145c4a18945007a15140a18930807b09f4394872b00f604640af4039807a00e401784b100b61a2c00e8013001a056c21a804f07ae001400981250a9605544eb89ae809f016c5a98b81017e0116002805b01fe2e0201ec04f00b600140ad894502a608bc0b74039803a00e4009800d02b6001c2198cff02aa275c4db4039800a0ffc0ad402f813600e4017803d001a056c2a080050026054c2a58155161a060c4c7403d800a004c258800d030a049201cc01d02b600341448039005e004c01e8045090a022c0f680230c0e01a2022c4330a96055404f8183136d00f600680050026060403c81248073056c0068289003a00bc0028013123a0ffc242807907b624c41e380891a8500be017801300b6275c4e5402f805e016c0aa8b46805f001402d8944803b00bc01c80450026016c006815b000e065400e86fb0e521dec01e805d0546028407480e680bb056c00e86fb0e521dec01e8b8b0e561ae473f8005002612c402e8dff059617c4047813a80bb056c00e86fb0e521dec01e8b8b05962c0a01ec01d02b61bec394877b1cf60034003805b007a028458f8c1901cd00f600e815b0df61cac35c87330d3e39fc1388493000a004c258803d1bfe17c41c5805d011f3e44228811102450176002805b00ba1854588403d80b62d2430a8b1e803b056c2498013001a065400280a7003a0a8c01e846b09721ca43bd80e917160464462403d801a004c151815b023200f200ec0a702b6124c002805b011e02ac23584b90e521dec00e854e8157247c2a08912814f056c249800500b624544a3846b09721ca43998e7b0d3e306430a8eac8143004c0f9827d05721bea022c22d014d00f60098195000a233c07487290a3e0c844998143124d00e601781af00720114009800d02b6) (ReplayFast.packedGroup 6 0x15466980a117410156075809b175101360268ba4804b047c0128094809f013c7174033806638a46ae80e71c4100ce02a8033015e38f202acd69015a35c2027cd7900663952026cccf013e339a01fca5f087a2cba01ec03d1c0600e201ec47b090e036a01cc0391c7239640768d86807300e471980eb1acd00e604480331af900d603484c900de00d407380e91cc500d66b78e4d0142392a00ec4031c31005e07d841d083210546f3400798de00140038017020d001e00e8007000a00d431c8309093e082c160401d800a0f4401a4007800a071401a85b1021e0f4463782c3000e00746968d7b018a36d200ec03903d6034a003c005023e00bc00e90771bf6001a00ec06b000a047c01a801d012e2f1c23e83d10b2610c401e80791bc100f62e38fa509f900760028bc707a2047c0498cc10b9a02d2003c005006a0f442d8810f023e00bc79d804d008200fc11c801d007a00e402780cb1c6237ac72b80071bbd013e002803507a2351c6c28d3f1aca001e1fa8006807b043c0f580bb1a9602fc065804f02ea3532003c02f000e00d200ec01d1e76006404e8cc1007e10ec78485cd1ced007602682e306a63e2c004825d072615742508361041e0072003c071000e00f42db80e10b7a043a025c31300a9011e1c880a8806b00d403f8047004e001402b8aa500ca012c6b480ad1aba14342b185350a6e35ec20a810f093e0402025c10d1f4a149c29c80870ac63b3c178804a80cb031401980e71b3e3e946d240578196032469380b30112348c7d28d20806b01fc02380c1021a01a41d8803500ae032c693809b1a51015e6d68d25014236ba01ac027019203146a9817d1aee049c11c8d4500f607f402b80d1006a1d4436b86ad00ca0fda060c07f081e01a203fc3d50009011e00283d5008e001408f802f00fe41dc04e8f3b008200fc00490b706fa00140178047023e01fc250809d20ee3cec01f8041001242dc06084cb0a1217041d785390ac5030600485cd06f901fe002847d00fe010421883cd178e02a62e6800880ff011c002802f00fe017c1e68bc709fa02662e3806880ff11f40358f4300520f34000822300fe0fb41f380990a4e0c6400484d7002902662db84fc808f0014013811f005e011c084406f9b0e362406c8d6e808f030c06083d5174205e45d1810b003201bc0048d5d058602b44a58d6901521dc429c808700e2011c54f81eb13d1021e7b083b280df00640208e6b0132021c03780f68217030406183d5094214cc8509011178e103c4a585c7015205f44f74109800a042406583d51b9e00cc07380a11b9637347d28dd08213001469b83d51a6a02cc044809b1a6634c47d28d38804f0484002c0270009008e01182ba8087003402140a7814e04245048fcd222d042605381eb03ce3f3452f4107888e274a053c10303d609a2043c4a1010e3bdc79b4087894218647978f2480e3041c0f281eb13d500e64ff86231469001e4fd81eb15f9001604381eb03ce001c002803880c3019c183403d807a01844cb403d814e047c46480a703d207944b48977007a111c4dd40618242029a01ec0a71f9a018401e89aa80c301842c989b900ee07940f585ef12ee255c36081950ef2128c0218dfe80c314bc0534003800601840598070820f14745504033867200ca082c3c5006503b619a803281d70cfc01940e9865e00ca073c32d006503661958032816f0ca401940b3864a00ca057c323006502b618f803281570c7401940a1868600ca04fc3410065026e19e8032811f16dc095408b9cd602da044c3310065020e2528e71062a16e40a780b880ff03cc009407b9a7a032468f404b9a4a2a9403f807b1aba047c02583f51a7901fe0128095010501ee08680f91c0601e61d88068801300241ad803280eb2dc42fd8af680ab162c02a8079185501c60388d95034e36a2038c1a5035237f2034c35901b200ca023c2d5006501161e680b50ed601c45c3403380f62c94019892500d22d4c0238075134e011403f8a691f9a0d5c5a8407f80f607a4592407b8242011a03ac11b008d01a6034907d164901a602384471b2d019e22489f880bb127c226404f9aae10646a0404b81da24ac03f8a6e808b00cc4928b4d1b2e0204023844701d62d4a019c11f008d008624e826f02e1007624180790076015420184be802f06540cc4005a0fa00840198025002e08b4002811900d200740228075046e127427280a105a61adc22f85ef029a02b2019c22d015500860f18237010d005e012801700cd006e3428246801b012c01080b304d200342fd805d128607ac51983f3216a1ae437586b704d6111c5c0849d003642cc58d400d96de00340198576801b2dbc059804f00f62dc4006893702360d5c021407b81661014027c04f00f641f4134407b96b2013c0598447157e003449b8f310d6e39ec739844b0085013e5ac8b71009600341348937007b0a5c1a44033816600cc059804b00ba24dc5b7803d16b210141ab8b70807b012c134805d126e02cc04081eb020600f40758b70807b1a047608363157e078453b402180960084059803d022e241a010c04300420174483404b824202ca01ec0b3004200ce08d8042804309a457a8aed0bee17cc238826f106602cc0f28a91088e2bdc74980e509ce3fdc3f185290065001601e8027004a027c2c8801700421a1c1ee804b13b2))) (q (q (ReplayFast.packedGroup 6 0x1de47398c4918322a9c0518b010b6e0aa404b8ec5007d001600080bf005e003c01281eb000a256c1178014800b001411581eb000a08bc005802500550016007800b004e0094003823500220074000856107a6002411a8613001e0034016806d000a1762008c00b004e003c0038235052a126c012801904de01d40b8818901c22452005c02f0002003c012800b002201441178235002a005c00d801d847a09b413587671201006e00d80371636086457a401b89360e5401080d51e0e1bac06f80dd0272188441e807d1619005e00b8014803300dc58f821915f1005e58e90f908b5005616e89cb0932029406a401183d600bc4ad81eb146a000400781eb07a600540088a32802b00940b7401183d6079423c84e70096052407286210c3a28747fb87e70aea137a007c00b004e043a002c59f0121000e05f800180fe002c002800300220024000808b015e020c2ab400180160014013800300220134004877d00f600f4000800f0026022428983810b86062c00b81910776017c18c84e3003a0054392808f13a5005e77d8bb68027164c044400f801e007a008c5270219000e02980690016009c00280790b9a004c0348033021e37c47018003036e00440828a72802700ec1c680a90b86022a008c01700b6033a002c00b000a004403480130b8e0152009c0050116004601980c700d100160058023000a004401d8045008e022a002c00b00460014008c01906321dc426b807300110016017800b0076164c0468093010a02bc000800501e600a402f804d0b8e382a002c00506c2021400981f91535002e04380610036004401d806f000200e4005803100820e0c046889f00b200d418a80288063004403780310111002e00d8061002201bc01c803b00620094005838d1b8a021c04a807100de42340208205113e4284705829313a50046012801b00c2004400780651c0639ac03f8069003f015c2ec40118022006c0308df11c06101c7358f5b0186007c0278e7500ba02b41598e0d008501766958dbf0142370a027cf5b1cd637c406b80ac803f0184005801b05ea018c03f805c803701fc00d802f00ca01840138009003e184c021804e80cb01fc01c406187a640542de90d50b8e019a02dc3e50bc602ea02ac361010a0e3c05440138112004c02082fb09b6135c0eb83ee80a7014c02a8d6f016635f202ac0eb01ce3912029ce591b0e02dc7254011810602ba007c00f0b9a00d2007c00f0b9a014c02a8001009a00247ad80e308020734086400f8b8601ec2e6805300aa00246f88f5b1dc2038c20480990022003c7bb877d063203fc02d802f0171016e0d982491d4d00ce01980650066016c6af80ab1ad5016e01980b701da388a00fc01f0a7225d42af850f0a16007c29c800b00b6018c6f28e0d00ba171c15f8cdb13a5016e043807900d6113c053855f0a1e142c0188de51c1a080c4e9401f803e01e4030401f803e021c02d85370581016e0438427085e019c2e38fec803f007c0304039807202641f18227013a01e400d80871ede150c866822b1e89012e28187e3017a183a01cc3e3018100c6018805b21aa00c60058039009a01a4004801b010e012c04190bb07c6026401882830a8618140588402809700240268069010e3d6c7038381009500e604385cd0b82027404a80f9007100b60168db3018a35e2016c0cb019234aa002c02d0009030e7b2800480c3018400240c19eba001205fc1bd000901160228004817708c4002406780ce001200dc01b0009017602e80048027004c00240b586960012057c385000902b619d8004815313f400240a7888e001204fc4050009027610e800481370c3c002409993a2001204bcb870009025636e800481172f1c00240898a560012043c49f000902162508004810711ec002407b8d0a001203cc681000901c6344800480df0f34002406b8996001202ac4c90009014e2638004807b130c002403b88fa001201bcb810c462c6a01ac035000900ae4fb8a3311b24344513401f85d6002e00283d50016001409084a500562f1c265805d08fe08ac01e806f1e8a3714117821f00e2007c081402b8016001425284c7000200ec183802b009a002404284631eb60e9c2ec402b800a129401d842b0c560c1c00084c7006e003c00581210b8e1734342802b02520b7c04281cd01e203e4029822b014d014e02a81788077002c0028121005e11641f480530b8e17340778bfd01060c4c01d80f10456142c28680a7009f013c02a80cb1b05014e22c8005006e003c008800b0242009401780690456108c0358bfd0172002434280531f12022a029c2a908ba000414680531aa20892035c009008201a402bc3b1021900de002803700ce015c18a809919c5015e115803707d600a4002806707d2116409080790b8e2ff40bb80570b9a01ac0a890fe80f3002c01b83eb0052001403c8373011a0484117911a80f3002c17b8008806f0e1c03c803701ea03cc0144079800a12940058121178e132c17b806e80e339b4734809b1cbd01be01e8008806f0014252842b060e0e1c263800102ae0da427980288017001401b822b217618cc23d8a0d07c612944e88f5d0016058c1178fb3009900de85d800507c60e1c23d8a0d073e00040ab8f5d02da00da02ac055009d019607580b30112356a02bc5c70b9a053c078405581d602246b1404d809a) (ReplayFast.packedGroup 2 0x17bc14e80068017000c0538025055e001400180a7013e0334004c003014e003c040837f0d6e39ec60c8e73016a2a62002c003014e00bc30f802f004e2672001c005005e009c012899d168e24741508003168a09e423c8007181a41ac07e8a5f165e01dc0094007804e000c5a2802f133a003c35b86c11cf6)) (q (ReplayFast.packedGroup 1 0x25f2003c00500020f4c001809b013e0094003894300122d92003c0050002000c1e9809b004e2d12002c003014e027c0138025000a002c48e8211154e) (ReplayFast.packedGroup 0 0x2f0002009c1e98003014e026c00280070092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26267 : (runProg 6 (evenMask 217) (s26267,get4 s26267 0) p26267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4343,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1330 u28 28),Z5362,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2170,(R Z6142 u108 108),Z2170,Z2170⟩,⟨Z2978,Z7540,Z2978,Z2978⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4612 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1531 93),Z5498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u80 Z711 80),Z5115,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1786 u39 39),(R (R Z5660 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩,⟨⟨(R u24 Z1001 24),Z5236,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1956,(R (R Z5872 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u120 Z2763 120),(R (R Z6865 u68 68) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4411 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1401,Z5389,Z1401,Z1401⟩,⟨Z2211,(R Z6202 u74 74),Z2211,Z2211⟩,⟨Z3016,Z7733,Z3016,Z3016⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4683 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1569 29),Z5535,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6552,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5147,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1821,Z5708,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6721 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3738⟩,⟨⟨Z1091,Z5267,Z1091,Z1091⟩,⟨(R u103 Z2009 103),(R Z5998 u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2802,(R Z6994 u108 108),Z2802,Z2802⟩,(R (R Z4177 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1472 29),Z5425,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R Z6276 u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7771,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5058,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5570,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u80 Z2470 80),Z6586,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3458⟩,⟨⟨Z922,(R (R Z5184 u60 60) u124 124),Z922,Z922⟩,⟨Z1837,(R (R Z5744 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩,⟨⟨(R u24 Z1154 24),Z5301,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,(R Z6034 u74 74),Z2030,Z2030⟩,⟨(R u120 Z2867 120),(R (R Z7021 u64 64) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4556,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6388,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,(R Z7820 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z531,Z5091,Z531,Z531⟩,⟨Z1737,Z5606,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z968,Z5209,Z968,Z968⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5806,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2673 120),(R Z6842 u68 68),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3854⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5325,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z7285 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4363,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 Z1344 92),(R (R Z5370 u60 60) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6150,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2990,Z7544,Z2990,Z2990⟩⟩,⟨⟨Z281,Z4619,Z281,Z281⟩,⟨(R u93 Z1535 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z6448 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z747 u16 16),Z5125,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z5669 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R u92 Z1017 92),Z5246,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1965,(R Z5960 u68 68),Z1965,Z1965⟩,⟨(R u120 Z2771 120),(R (R Z6873 u64 64) u68 68),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1441 92),Z5402,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6212 u74 74),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3038,(R Z7741 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4699 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1590 93),Z5540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5156,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,Z5716,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R Z6725 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩,⟨⟨(R u24 Z1111 24),Z5276,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2016 103),(R Z6006 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7004,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7779 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5066,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5576,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2481 80),(R Z6598 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3465⟩,⟨⟨Z927,Z5193,Z927,Z927⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨Z2626,(R Z6798 u68 68),Z2626,Z2626⟩,Z3811⟩,⟨⟨Z1186,(R (R Z5310 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u8 Z2048 8),Z6048,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2872 120),(R Z7106 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4231⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4579 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1500,(R (R Z5470 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R (R Z7831 u64 64) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5099 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1753,(R (R Z5622 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R Z6632 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z983,Z5215,Z983,Z983⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5816,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6848 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z5331,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2121 109),(R Z6098 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z7370 u75 75) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z7556 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z291,Z4655,Z291,Z291⟩,⟨(R u29 Z1554 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6536,Z2382,Z2382⟩,Z3319⟩,⟨⟨(R Z776 u75 75),(R (R Z5135 u60 60) u124 124),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1800,Z5679,Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z6688 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5256,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1969,(R Z5974 u68 68),Z1969,Z1969⟩,⟨(R u120 Z2775 120),(R Z6909 u74 74),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1450 92),(R (R Z5409 u60 60) u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2241 u75 75),(R Z6224 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3044,Z7746,Z3044,Z3044⟩⟩,⟨⟨Z343,(R (R Z4723 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1594 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,Z3425⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5162 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,Z5723,Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R Z6738 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩,⟨⟨Z1140,Z5283,Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R Z6014 u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2820 120),Z7011,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4543 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6370,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R Z7797 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z5072,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6604 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩,⟨⟨Z933,Z5197,Z933,Z933⟩,⟨(R Z1865 u108 108),(R (R Z5786 u60 60) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2651 u56 56),(R Z6809 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3820⟩,⟨⟨(R Z1195 u88 88),Z5315,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),Z6064,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2880 120),Z7146,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4587,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1506 29),Z5476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6416,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5105,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1757,(R (R Z5640 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u113 Z2519 113),(R Z6644 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩,⟨⟨Z988,Z5221,Z988,Z988⟩,⟨Z1937,(R (R Z5851 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2731,(R (R Z6856 u68 68) u108 108),Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u93 Z1286 93),Z5339,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨Z2946,Z7493,Z2946,Z2946⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4393,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1383 u28 28),Z5383,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,(R Z6182 u74 74),Z2199,Z2199⟩,⟨(R Z2998 u124 124),(R Z7614 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4663 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1565 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),(R Z6544 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5141,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1815,(R (R Z5699 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z6708 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3724⟩,⟨⟨(R u93 Z1077 93),Z5262,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R Z5990 u68 68),Z1974,Z1974⟩,⟨Z2779,(R Z6952 u108 108),Z2779,Z2779⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5420,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6264 u75 75),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),(R (R Z7753 u64 64) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4730,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5556 u60 60) u124 124),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6578,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z906,Z5176,Z906,Z906⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z6742 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3769⟩,⟨⟨(R Z1145 u88 88),Z5296,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2026 103),(R Z6024 u68 68),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2829 103),(R Z7016 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4548,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1492 93),Z5457,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R (R Z7802 u64 64) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5085 u60 60) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1730,Z5598,Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩,⟨⟨Z958,Z5202,Z958,Z958⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5799 u60 60) u124 124),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u120 Z2660 120),(R (R Z6817 u64 64) u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3825⟩,⟨⟨(R Z1199 u88 88),Z5320,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2068 120),(R Z6074 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7165,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z4252⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4596,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1510 29),Z5492,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3263⟩,⟨⟨(R Z693 u16 16),Z5110,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩,⟨⟨Z993,Z5229,Z993,Z993⟩,⟨Z1947,(R (R Z5860 u60 60) u124 124),Z1947,Z1947⟩,⟨Z2751,(R Z6860 u68 68),Z2751,Z2751⟩,Z3879⟩,⟨⟨(R u93 Z1299 93),Z5352,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨Z2964,(R Z7524 u108 108),Z2964,Z2964⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 Z1335 92),Z5363,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2179,(R Z6144 u108 108),Z2179,Z2179⟩,⟨Z2979,Z7541,Z2979,Z2979⟩⟩,⟨⟨(R u8 Z263 8),Z4615,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1532 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u80 Z712 80),Z5117,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1787 u39 39),Z5661,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6664,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩,⟨⟨(R u24 Z1002 24),Z5238,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1957,(R Z5954 u68 68),Z1957,Z1957⟩,⟨(R u120 Z2764 120),(R (R Z6866 u68 68) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4414,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1404,Z5397,Z1404,Z1404⟩,⟨Z2229,(R Z6204 u74 74),Z2229,Z2229⟩,⟨Z3018,(R Z7734 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z300,(R (R Z4684 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z6554,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3351⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5148,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1822,Z5710,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z6722 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩,⟨⟨Z1095,Z5268,Z1095,Z1095⟩,⟨(R u103 Z2010 103),(R Z6000 u68 68),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7000 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4518,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1475 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),(R (R Z6292 u64 64) u75 75),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7774,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5060,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2471 80),Z6588,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3460⟩,⟨⟨Z923,(R (R Z5190 u60 60) u124 124),Z923,Z923⟩,⟨Z1838,Z5746,Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩,⟨⟨(R u24 Z1155 24),Z5302,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2041,(R Z6036 u74 74),Z2041,Z2041⟩,⟨(R u120 Z2868 120),Z7024,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4219⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4563,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6392,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R Z7822 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z534 u12 12),Z5093,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1749,Z5607,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6626 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨(R u109 Z1905 109),(R (R Z5808 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),(R Z6845 u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3855⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z5326,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2110 109),Z6086,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7312 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4364,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 Z1346 92),Z5371,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6152,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2991,(R Z7545 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z282,Z4620,Z282,Z282⟩,⟨(R u93 Z1536 93),Z5508,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6533,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z748 u16 16),Z5126,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1797 103),Z5673,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3668⟩,⟨⟨Z1019,Z5247,Z1019,Z1019⟩,⟨Z1966,(R (R Z5962 u68 68) u74 74),Z1966,Z1966⟩,⟨(R u120 Z2772 120),(R Z6876 u68 68),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4128⟩⟩,⟨⟨⟨Z35,Z4426,Z35,Z35⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5403,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6214 u74 74),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3041,Z7742,Z3041,Z3041⟩⟩,⟨⟨Z340,(R (R Z4700 u60 60) u124 124),Z340,Z340⟩,⟨(R u93 Z1591 93),Z5541,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5158,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z5718,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z6728 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨Z1114,Z5278,Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R Z6008 u68 68),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2817 120),(R Z7008 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4183⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1485 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R (R Z7781 u64 64) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5067,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u108 108),(R Z6599 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3467⟩,⟨⟨Z928,Z5194,Z928,Z928⟩,⟨Z1847,Z5755,Z1847,Z1847⟩,⟨Z2628,(R (R Z6799 u68 68) u108 108),Z2628,Z2628⟩,Z3813⟩,⟨⟨Z1190,(R (R Z5311 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u103 Z2057 103),Z6050,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2874 120),Z7129,(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4580 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1501 29),Z5471,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6410,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z7835,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5100,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1754,Z5624,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z6634 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨Z984,Z5216,Z984,Z984⟩,⟨(R u109 Z1917 109),(R (R Z5840 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R (R Z6849 u68 68) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),Z5333,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 Z2122 109),(R Z6102 u74 74),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7375 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4304 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨Z2192,(R Z6168 u64 64),Z2192,Z2192⟩,⟨(R Z2995 u124 124),Z7559,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z292,Z4656,Z292,Z292⟩,⟨(R u29 Z1555 29),Z5519,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6538,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5136,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u103 Z1808 103),(R (R Z5690 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨Z1042,Z5257,Z1042,Z1042⟩,⟨Z1971,(R Z5976 u68 68),Z1971,Z1971⟩,⟨(R u120 Z2776 120),(R (R Z6916 u64 64) u74 74),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4457 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5415 u60 60) u124 124),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2243,(R (R Z6232 u64 64) u74 74),Z2243,Z2243⟩,⟨Z3045,(R Z7747 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4724 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1595 93),Z5550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2440,(R Z6574 u108 108),Z2440,Z2440⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5163,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z5724,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R Z6739 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩,⟨⟨(R Z1142 u88 88),Z5284,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),(R Z6016 u68 68),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7013,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4544 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1489 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6372,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R Z7798 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5075,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6606,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3496⟩,⟨⟨Z934,Z5198,Z934,Z934⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5787 u60 60) u124 124),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),(R Z6810 u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3821⟩,⟨⟨(R Z1196 u88 88),Z5316,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6066,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2883 120),(R Z7151 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4588,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1507 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z6418,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3259⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5106,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1758,(R (R Z5644 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2521 113),(R Z6648 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨Z989,Z5223,Z989,Z989⟩,⟨Z1940,Z5852,Z1940,Z1940⟩,⟨Z2734,(R Z6857 u68 68),Z2734,Z2734⟩,Z3876⟩,⟨⟨(R u93 Z1287 93),Z5342,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6120,Z2150,Z2150⟩,⟨Z2952,(R Z7494 u108 108),Z2952,Z2952⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1388 92),Z5384,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R Z6184 u74 74),Z2205,Z2205⟩,⟨Z2999,(R (R Z7617 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z296 u72 72),Z4667,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6546,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3331⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5142,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1818,(R (R Z5705 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3729⟩,⟨⟨(R u93 Z1082 93),Z5263,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5992 u68 68),Z1975,Z1975⟩,⟨Z2780,(R Z6958 u64 64),Z2780,Z2780⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1468 29),Z5421,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z6268 u75 75) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),Z7761,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4731,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5557,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6580,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z907,Z5177,Z907,Z907⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩,⟨⟨Z1146,Z5297,Z1146,Z1146⟩,⟨(R u103 Z2027 103),(R (R Z6026 u64 64) u68 68),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2830 103),(R Z7017 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z7807 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z481 u12 12),Z5086,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1733,Z5599,Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z959,(R (R Z5205 u60 60) u124 124),Z959,Z959⟩,⟨(R (R Z1870 u68 68) u108 108),Z5800,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u120 Z2661 120),(R Z6839 u68 68),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3830⟩,⟨⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R u120 Z2070 120),Z6078,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7207 u74 74),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z4254⟩⟩,⟨⟨⟨(R u8 Z250 8),Z4599,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1527 93),Z5493,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z5112 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨(R u24 Z995 24),(R (R Z5232 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1948,(R (R Z5861 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2754,(R Z6861 u68 68),Z2754,Z2754⟩,Z3880⟩,⟨⟨Z1304,Z5356,Z1304,Z1304⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨Z2965,Z7531,Z2965,Z2965⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4358 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 Z1337 92),Z5366,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2183 u108 108),Z6146,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2982,Z7542,Z2982,Z2982⟩⟩,⟨⟨Z265,Z4616,Z265,Z265⟩,⟨(R u93 Z1533 93),Z5502,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6440,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z722 u74 74),Z5120,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1788 u39 39),Z5662,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6672 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩,⟨⟨Z1005,(R (R Z5244 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1962,(R Z5956 u68 68),Z1962,Z1962⟩,⟨Z2768,(R (R Z6867 u68 68) u108 108),Z2768,Z2768⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4415,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1412 u75 75),Z5398,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2232,(R (R Z6208 u74 74) u108 108),Z2232,Z2232⟩,⟨(R Z3023 u60 60),Z7735,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z4687,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,(R (R Z5714 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R Z6723 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩,⟨⟨(R u24 Z1107 24),Z5271,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2013 103),(R (R Z6002 u68 68) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7001,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4519,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 Z1476 29),Z5430,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7775 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5061,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6592,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3462⟩,⟨⟨Z925,(R (R Z5191 u60 60) u124 124),Z925,Z925⟩,⟨Z1839,(R (R Z5750 u60 60) u124 124),Z1839,Z1839⟩,⟨(R u113 Z2616 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩,⟨⟨(R u24 Z1158 24),(R (R Z5304 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2043 8),(R Z6038 u75 75),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2869 120),Z7029,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4220⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4566,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1498 93),Z5464,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6396,Z2329,Z2329⟩,⟨Z3211,(R Z7824 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z535 u12 12),Z5095,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1750,(R (R Z5614 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R Z6628 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩,⟨⟨Z979,Z5212,Z979,Z979⟩,⟨(R u109 Z1906 109),(R (R Z5814 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6846 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3857⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z5329,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2115 109),Z6088,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z7323 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1348 92),Z5372,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2187 u74 74),Z6154,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2992,(R Z7546 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z283,Z4651,Z283,Z283⟩,⟨Z1552,Z5511,Z1552,Z1552⟩,⟨(R u109 Z2365 109),Z6534,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317⟩,⟨⟨(R u80 Z758 80),Z5127,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u103 Z1798 103),(R (R Z5677 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨(R u92 Z1024 92),Z5249,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1967,(R (R Z5964 u68 68) u74 74),Z1967,Z1967⟩,⟨(R u120 Z2773 120),Z6893,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5405 u60 60) u124 124),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6216 u74 74),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3042,Z7743,Z3042,Z3042⟩⟩,⟨⟨(R u103 Z341 103),Z4703,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1592 93),Z5542,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5159,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z5719,Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R Z6729 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩,⟨⟨Z1127,Z5279,Z1127,Z1127⟩,⟨(R u103 Z2020 103),(R Z6010 u68 68),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2818 120),(R Z7009 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4541 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1486 93),Z5441,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),(R Z7786 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5070 u60 60) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5584 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6600 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩,⟨⟨Z931,Z5195,Z931,Z931⟩,⟨Z1850,(R (R Z5758 u60 60) u124 124),Z1850,Z1850⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6804 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3816⟩,⟨⟨Z1191,Z5312,Z1191,Z1191⟩,⟨(R u103 Z2058 103),Z6052,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2877 120),Z7137,(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4583,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1503 29),Z5472,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3242,(R Z7841 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5102,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1755,(R (R Z5635 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6636 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨Z985,(R (R Z5219 u60 60) u124 124),Z985,Z985⟩,⟨Z1924,(R (R Z5844 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z6850 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨(R u29 Z1255 29),Z5335,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z6104 u74 74),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R Z7376 u64 64) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1380,(R (R Z5379 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2197,(R Z6178 u74 74),Z2197,Z2197⟩,⟨(R Z2996 u124 124),(R Z7605 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z293,(R (R Z4661 u60 60) u124 124),Z293,Z293⟩,⟨(R u29 Z1556 29),Z5520,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3324⟩,⟨⟨(R u80 Z806 80),Z5137,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u103 Z1809 103),Z5691,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨(R u93 Z1070 93),Z5259,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5978 u68 68),Z1972,Z1972⟩,⟨Z2777,Z6950,Z2777,Z2777⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4458 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5416 u60 60) u124 124),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2247,(R Z6256 u75 75),Z2247,Z2247⟩,⟨(R Z3046 u124 124),(R Z7748 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4727 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1604,Z5552,Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R Z6575 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3430⟩,⟨⟨Z883,Z5164,Z883,Z883⟩,⟨Z1831,(R (R Z5735 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6740 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨(R Z1143 u88 88),Z5293,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2024 103),(R Z6020 u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2822 120),Z7014,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4546,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z6376 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z7800 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z469,Z5082,Z469,Z469⟩,⟨Z1723,(R (R Z5595 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨Z941,Z5199,Z941,Z941⟩,⟨(R Z1867 u68 68),Z5788,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6811 u68 68) u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3823⟩,⟨⟨(R Z1197 u88 88),Z5317,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6070,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2887 120),(R Z7155 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z4250⟩⟩,⟨⟨⟨Z244,Z4593,Z244,Z244⟩,⟨(R u29 Z1508 29),Z5480,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6420,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5108,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1759,(R (R Z5650 u60 60) u124 124),Z1759,Z1759⟩,⟨Z2522,(R (R Z6650 u64 64) u108 108),Z2522,Z2522⟩,Z3632⟩,⟨⟨(R u24 Z990 24),Z5224,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1943,(R (R Z5854 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2742,(R Z6858 u68 68),Z2742,Z2742⟩,Z3877⟩,⟨⟨(R u93 Z1292 93),Z5347,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨Z2953,(R Z7500 u64 64),Z2953,Z2953⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4409 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1391 92),(R (R Z5387 u60 60) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2209,(R Z6194 u74 74),Z2209,Z2209⟩,⟨Z3011,(R Z7622 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z297 u72 72),Z4671,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6548,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5145 u60 60) u124 124),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1819,(R (R Z5706 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2574,(R Z6713 u68 68),Z2574,Z2574⟩,Z3733⟩,⟨⟨(R u93 Z1083 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R Z5994 u68 68),Z1976,Z1976⟩,⟨Z2785,(R Z6964 u108 108),Z2785,Z2785⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4501 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1469 29),Z5422,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z6272 u75 75),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u124 124),(R Z7769 u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4732,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u92 Z1639 92),Z5558,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6582,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩,⟨⟨Z920,Z5178,Z920,Z920⟩,⟨Z1835,(R (R Z5740 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R (R Z6756 u68 68) u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩,⟨⟨(R Z1147 u88 88),Z5298,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2028 103),(R (R Z6028 u64 64) u68 68),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2831,(R Z7018 u108 108),Z2831,Z2831⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4551,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,Z7810,Z3206,Z3206⟩⟩,⟨⟨Z525,Z5087,Z525,Z525⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨Z960,Z5206,Z960,Z960⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u120 Z2666 120),(R Z6840 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3843⟩,⟨⟨(R u24 Z1202 24),Z5322,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u120 Z2073 120),Z6080,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7265 u74 74) u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z4256⟩⟩,⟨⟨⟨Z256,Z4603,Z256,Z256⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨(R Z695 u16 16),Z5113,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨(R u24 Z996 24),Z5233,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1950,(R (R Z5866 u60 60) u124 124),Z1950,Z1950⟩,⟨(R Z2757 u56 56),(R (R Z6862 u64 64) u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3881⟩,⟨⟨Z1307,Z5358,Z1307,Z1307⟩,⟨Z2158,Z6138,Z2158,Z2158⟩,⟨(R Z2967 u60 60),Z7534,(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4359 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1342,Z5368,Z1342,Z1342⟩,⟨(R (R Z2184 u74 74) u108 108),Z6148,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2989,Z7543,Z2989,Z2989⟩⟩,⟨⟨Z267,Z4618,Z267,Z267⟩,⟨(R u93 Z1534 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6444,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u120 Z3305 120)⟩,⟨⟨Z724,(R (R Z5124 u60 60) u124 124),Z724,Z724⟩,⟨Z1789,Z5666,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩,⟨⟨(R u24 Z1008 24),Z5245,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1963,(R Z5958 u68 68),Z1963,Z1963⟩,⟨Z2770,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2770,Z2770⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1440 92),(R (R Z5400 u60 60) u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2236 u108 108),(R Z6210 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,(R Z7740 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u8 Z305 8),Z4692,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1583 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z6560,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5155,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z6724 u68 68) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R u24 Z1108 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2015 103),(R (R Z6004 u68 68) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2815 120),Z7003,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7776 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u8 Z366 8),Z5064,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5574 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2477 80),Z6596,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3463⟩,⟨⟨Z926,Z5192,Z926,Z926⟩,⟨Z1840,(R (R Z5751 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R (R Z6777 u68 68) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩,⟨⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u8 Z2045 8),Z6046,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2871 120),Z7087,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4227⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4578 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1499 93),Z5466,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z6398 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7825 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z5096,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1752,Z5615,Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R Z6630 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨Z980,Z5213,Z980,Z980⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5815 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2693 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3861⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z5330,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z7362 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4301 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1358 u74 74),Z5373,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6156,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z2993 u124 124),(R Z7547 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z290,Z4652,Z290,Z290⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨Z2381,Z6535,Z2381,Z2381⟩,Z3318⟩,⟨⟨(R u80 Z759 80),Z5131,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩,⟨⟨(R u92 Z1030 92),(R (R Z5255 u60 60) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1968,(R (R Z5966 u68 68) u75 75),Z1968,Z1968⟩,⟨(R u120 Z2774 120),(R Z6900 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4442,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5407,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6218 u74 74),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3043,Z7745,Z3043,Z3043⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4722 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1593 93),Z5544,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6570,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5160,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R (R Z5722 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z6730 u64 64) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩,⟨⟨Z1131,(R (R Z5282 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 Z2021 103),(R Z6012 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7010,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z4187⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4542 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1487 93),Z5442,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),Z7789,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z406,Z5071,Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6602 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3489⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨Z1856,(R (R Z5780 u60 60) u124 124),Z1856,Z1856⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6805 u64 64) u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3818⟩,⟨⟨Z1193,Z5313,Z1193,Z1193⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6062,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2878 120),(R Z7145 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1504 29),Z5474,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3244,Z7844,Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5104,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6640 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩,⟨⟨Z986,Z5220,Z986,Z986⟩,⟨Z1936,(R (R Z5850 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩,⟨⟨(R u93 Z1281 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6114,Z2133,Z2133⟩,⟨Z2942,(R (R (R Z7382 u64 64) u75 75) u108 108),Z2942,Z2942⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4387,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1382 u28 28),Z5380,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2198,(R Z6180 u74 74),Z2198,Z2198⟩,⟨Z2997,(R Z7612 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4662 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1557 29),Z5521,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),(R Z6542 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩,⟨⟨(R u80 Z807 80),Z5138,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u103 Z1810 103),Z5692,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),(R Z6700 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨(R u93 Z1076 93),Z5261,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,(R Z5980 u68 68),Z1973,Z1973⟩,⟨Z2778,Z6951,Z2778,Z2778⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4459 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5417,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2253,(R Z6260 u75 75),Z2253,Z2253⟩,⟨(R Z3047 u124 124),(R Z7751 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4728 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1606,Z5553,Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R Z6576 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨Z894,(R (R Z5175 u60 60) u124 124),Z894,Z894⟩,⟨Z1832,Z5736,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R (R Z6741 u68 68) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩,⟨⟨(R Z1144 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2025 103),(R Z6022 u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7015 u64 64),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4547,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,(R Z7801 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z478,Z5083,Z478,Z478⟩,⟨Z1729,Z5597,Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6610,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨Z957,Z5201,Z957,Z957⟩,⟨(R (R Z1868 u68 68) u108 108),Z5796,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6816 u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3824⟩,⟨⟨(R Z1198 u88 88),Z5318,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,Z6072,Z2067,Z2067⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7157 u64 64) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4251⟩⟩,⟨⟨⟨Z247,Z4595,Z247,Z247⟩,⟨(R u29 Z1509 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),(R Z6424 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3261⟩,⟨⟨Z671,Z5109,Z671,Z671⟩,⟨Z1760,(R (R Z5651 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2523 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩,⟨⟨Z992,Z5228,Z992,Z992⟩,⟨Z1946,Z5856,Z1946,Z1946⟩,⟨Z2743,(R Z6859 u68 68),Z2743,Z2743⟩,Z3878⟩,⟨⟨(R u93 Z1293 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6132,Z2152,Z2152⟩,⟨Z2963,Z7523,Z2963,Z2963⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4410 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1395 92),Z5388,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2210,(R Z6196 u74 74),Z2210,Z2210⟩,⟨Z3015,Z7625,Z3015,Z3015⟩⟩,⟨⟨Z298,(R (R Z4682 u60 60) u124 124),Z298,Z298⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6550,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5146,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨Z2575,(R (R Z6714 u68 68) u74 74),Z2575,Z2575⟩,Z3735⟩,⟨⟨(R u93 Z1088 93),Z5266,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2004 103),(R Z5996 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2787,Z6993,Z2787,Z2787⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4503 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1471 29),Z5424,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R Z6274 u75 75),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u8 Z357 8),Z5057,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R (R Z5569 u60 60) u124 124),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6584,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z921,(R (R Z5180 u60 60) u124 124),Z921,Z921⟩,⟨Z1836,Z5742,Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R (R Z6762 u68 68) u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨Z1148,(R (R Z5300 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u103 Z2029 103),Z6030,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2833 103),(R Z7019 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4552,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1495 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R Z7816 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z530,Z5088,Z530,Z530⟩,⟨Z1736,(R (R Z5605 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩,⟨⟨Z967,Z5207,Z967,Z967⟩,⟨(R Z1894 u39 39),(R (R Z5804 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2667 120),(R (R Z6841 u68 68) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3850⟩,⟨⟨(R u24 Z1203 24),(R (R Z5324 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7270 u74 74),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4270⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z4611 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1530 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6432,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z696,Z5114,Z696,Z696⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6658,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3642⟩,⟨⟨Z999,Z5235,Z999,Z999⟩,⟨Z1954,(R (R Z5867 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2762 120),(R (R Z6863 u68 68) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3882⟩,⟨⟨Z1327,(R (R Z5360 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2159,Z6140,Z2159,Z2159⟩,⟨(R Z2970 u60 60),(R Z7539 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4336⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26267 ok26267)
