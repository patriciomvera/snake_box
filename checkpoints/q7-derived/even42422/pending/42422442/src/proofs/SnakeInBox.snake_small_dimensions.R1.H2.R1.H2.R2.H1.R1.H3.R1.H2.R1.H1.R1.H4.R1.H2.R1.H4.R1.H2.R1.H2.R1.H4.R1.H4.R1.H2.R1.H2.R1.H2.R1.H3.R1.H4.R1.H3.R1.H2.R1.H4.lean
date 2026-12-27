import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 963877535526600768) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 118756785979406) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 8264925050528321617936) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 738675560569667598) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 900809545872900120) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 7896071238244798824472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 140748495478820) (lf 1712329) (lf 1712329)) (node (lf 1684411689229533238) (lf 9003056033251550101540) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 86321931657349) (lf 819749701120606252) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 114358336749576) (lf 48934106603545) (lf 48934106603545)) (lf 3416479))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1302683) (lf 1008922877850550356) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 8265006136212335362102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 91269397528596) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 774698303698001936) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416508069) (lf 7822320286348798918672) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 828747553519894548) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 129754720993336) (lf 893035) (lf 893035))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 532525) (lf 8264852999531353325596) (lf 532525) (lf 532525)) (node (lf 8929188018558074372242) (lf 936856485035114564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001717) (lf 8560226106682844512324) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8265096195010743402526) (lf 12953526455) (lf 12953526455)) (node (lf 119311441666201) (lf 1153029265873731592) (lf 119311441666201) (lf 119311441666201)) (lf 3490067))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 6346382602065745772560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953868501719538221060) (lf 698139315229851656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852564549) (lf 101165136543766) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 900809545336029200) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1044920335768289302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944145) (lf 135253218738246) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697059469) (lf 1008895937198424092) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 7084360458003596869660) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1044949473161969744) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248887001) (lf 8781695128555888640080) (lf 17248887001) (lf 17248887001))) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 100615985504407) (lf 100615985504407)) (node (lf 516123) (lf 7822239236948668891180) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1152999579327774732) (lf 1728667) (lf 1728667)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 7895918111459421437968) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 7969822184643240591382) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988683) (lf 878288798956634136) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884133) (lf 6715398552731947221016) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137731724) (lf 15973179502) (lf 129757137731724) (lf 129757137731724)) (node (lf 7852564565) (lf 17181769832) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944596496403) (lf 900806791725080606) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 7969624018563054534664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17181819070)) (node (node (lf 7896026205551489900678) (lf 878307492667850806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 7896017207143898185774) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1153011673955860492) (lf 6510338079) (lf 6510338079)) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 119309428007049) (lf 954873083104755784) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 8264961099116549947444) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 8560027918612425900046) (lf 827459) (lf 827459))) (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 7822230214356251344912) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120437257) (lf 891797947900542990) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 107763280150566) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 954846689523949592) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 8265042148516679974936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 972868789379727398) (lf 15101206673) (lf 15101206673)) (node (lf 16577880279) (lf 1153030367398641702) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235077) (lf 900814494413422636) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 7379517371482252951582) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 135249057988616) (lf 53332287332425) (lf 53332287332425)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 33537050976269) (lf 5756068777307456864272) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750441922748) (lf 8265105215404137693238) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 783715955024183312) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637880999) (lf 8265096187314162008080) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906183) (lf 972862741596012564) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676909) (lf 17181376568) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 819740898585133084) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 7084324429206577840156) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 1098986071620747332) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001705) (lf 1153049061109858372) (lf 17249001705) (lf 17249001705))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 7084333445201925619756) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 1153030365385375752) (lf 119311307448473) (lf 119311307448473)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 7084252365015470014480) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295834821) (lf 828747552714588168) (lf 14295834821) (lf 14295834821)) (node (lf 16443580645) (lf 118757322850326) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 7822131139562495524888) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156182241290) (lf 11007123492) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 893033) (lf 130855843250256) (lf 893033) (lf 893033))) (node (node (lf 936828446616682632) (lf 783713201077731358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 7379517370382741323804) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 140751448268880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760913526968) (lf 1153055659521900632) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118209782161559) (lf 900818892459933748) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 7822284272944942678060) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 6789077436038792790028) (lf 794717) (lf 794717)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3162487) (lf 1543626759) (lf 1543626759)) (node (lf 10773132750418740527108) (lf 6715389541134645952528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 882790748511567884) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 7969885235038023893014) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293082253) (lf 783709902542848024) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7895990173451506008088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730767) (lf 2097179) (lf 16040730767) (lf 16040730767)) (node (lf 16443662549) (lf 135256305746036) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 7379472335485979164702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 7969633025762309292040) (lf 119311441649815) (lf 119311441649815)) (lf 17248821441)) (node (node (lf 31337759301653) (lf 954863182198366262) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 7822239238048180518958) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1153040261258608652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 7969822186296669536392) (lf 963880284506996808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 876611) (lf 1153012773601722382) (lf 876611) (lf 876611))) (node (node (lf 9739988966106397196292) (lf 123158389325859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 7379517363785671557136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333810761) (lf 1062934733740933134) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908937) (lf 127554489745446) (lf 1908937) (lf 1908937))) (node (node (lf 9731956871) (lf 1008895936929988632) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 140748629696550) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1153055656166457382) (lf 2023607) (lf 2023607))) (node (node (lf 117110136348821) (lf 963864889196724268) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 7379562407478526738462) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691760790363645214744) (lf 7305739390291907379208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 6641512492847125954576) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 7896161332227578953792) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 819734300642795536) (lf 13490004101) (lf 13490004101)) (node (lf 15637717129) (lf 6420169582758764707864) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 140747891441684) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958123) (lf 127556503011396) (lf 1958123) (lf 1958123))) (node (node (lf 1140973577) (lf 878307490923020316) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 972886381565771846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577798329) (lf 1153035867104346182) (lf 16577798329) (lf 16577798329))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515701) (lf 8264925065921484406828) (lf 1515701) (lf 1515701)) (node (lf 14564270233) (lf 8560262102494514708488) (lf 14564270233) (lf 14564270233)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3260777) (lf 10000375941) (lf 10000375941)) (node (lf 104464276209806) (lf 8264843985735028801552) (lf 104464276209806) (lf 104464276209806)) (node (lf 15369674949) (lf 972862740790706184) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 17181098006) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887580933094851559428) (lf 963877532305375248) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 6641602569237720039448) (lf 15772016811) (lf 15772016811)) (node (lf 14832771213) (lf 13154607172) (lf 14832771213) (lf 14832771213)) (node (lf 7986913395) (lf 127557845188696) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941221000) (lf 878300893987373086) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 140751985139800) (lf 48934106587207) (lf 48934106587207)) (lf 208914994790460)) (node (node (lf 100615985488007) (lf 963869287243235380) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7896107278036934131756) (lf 1564827) (lf 1564827)) (node (lf 761885) (lf 108861046964236) (lf 761885) (lf 761885)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 7895981161854204739600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 1044920335097200652) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1153040261929697302) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 878300893584719896) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 130855843971214) (lf 882795697320525860) (lf 130855843971214) (lf 130855843971214)) (node (lf 16443547829) (lf 1153012775078117412) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 1008893184392585246) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 6641611579735509680158) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 82472499068936) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 48932092846103) (lf 1008906378532118582) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 7822284274044454305838) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 82472901722126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 963886874261880899) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 8265105214304626065460) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1153055654555844622) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277830) (lf 734172510832263184) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290311) (lf 7379562399781945344016) (lf 12282290311) (lf 12282290311)) (node (lf 99135164195684672269221896) (lf 9932333076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 108863999754296) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7084261378811794538524) (lf 4362461201) (lf 4362461201)) (node (lf 14295916691) (lf 972878684984377400) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 7674737355146901635140) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309074) (lf 1008913530458210348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 7822320294045380313118) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764505) (lf 7305793433487435923464) (lf 119311441764505) (lf 119311441764505)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 7822104113566684741648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 8265105225299742343240) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7969930269934786052116) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 864770297587589136) (lf 13490135177) (lf 13490135177)) (node (lf 127554490237064) (lf 7822122132363240767512) (lf 127554490237064) (lf 127554490237064)) (node (lf 119311039013001) (lf 882790749182656534) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911023) (lf 114362497499206) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 954848888547205148) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 7379481341585722294300) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 1107994370387132486) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985273) (lf 1153055658313941062) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301523) (lf 963865983540813870) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 7896017206044386557996) (lf 12953526425) (lf 12953526425)) (node (lf 778323) (lf 1153052355618258952) (lf 778323) (lf 778323)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 6715326490739862650896) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 140747891343368) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9076536757075279380502) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 702645109250031640) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234853) (lf 7822194189957278826520) (lf 7315234853) (lf 7315234853)) (node (lf 15906414733) (lf 14496235547) (lf 15906414733) (lf 15906414733)) (node (lf 1108019665060905138) (lf 135254426697816) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14161191059) (lf 864777994168983582) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 8265042150715703230492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1099009161364930670) (lf 65426780905495) (lf 65426780905495)) (lf 17249001711)) (node (node (lf 6715326495144419672198) (lf 1008905279020490804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295240175770) (lf 6715425586424339398702) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 129751768203276) (lf 1810645) (lf 1810645)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 12148056197) (lf 7084333429808762830864) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 1107970729880502284) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 864774695634100248) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 7822239225953552613400) (lf 3154436111) (lf 3154436111)) (node (lf 6510223433) (lf 1062939682415673380) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 810742494416699427) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 7822203200455068467230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 1153003977105915912) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3285391)) (node (node (lf 48932092846089) (lf 954868679756505152) (lf 48932092846089) (lf 48932092846089)) (node (lf 12684992669) (lf 7896107279136445759534) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1153003977508569102) (lf 141302345474257) (lf 141302345474257)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 119307280507017) (lf 1008911880586788928) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 7084369478396991160372) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652176) (lf 127552879132686) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 6715425569931664982032) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 747682759824424974) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 130852890460196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448974183116652550) (lf 900803493190197272) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843409) (lf 882796796832153638) (lf 1843409) (lf 1843409)) (node (lf 13798700558169410289718) (lf 9076843009546522525732) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339658901) (lf 864785690750451747) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 7822230222052832739358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 118756383326216) (lf 53332287348809) (lf 53332287348809)) (lf 3449251))) (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 1269907) (lf 1008923975214694486) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 7896107283534492270646) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547))) (node (node (lf 10268778631) (lf 774708755769425936) (lf 10268778631) (lf 10268778631)) (node (lf 11208532105) (lf 7896107262643771342864) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013063) (lf 882790749048438804) (lf 119311039013063) (lf 119311039013063)) (node (lf 893029) (lf 130854232637496) (lf 893029) (lf 893029))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 11745222791) (lf 11745222791)) (node (lf 368657) (lf 6420241642551826022428) (lf 368657) (lf 368657)) (node (lf 1744981) (lf 972885282054144068) (lf 1744981) (lf 1744981)) (node (lf 16577896681) (lf 1153035866970128452) (lf 16577896681) (lf 16577896681))) (node (node (lf 17044108140563) (lf 819750800632234030) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639129) (lf 8265105202209998159902) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 7674737322161552801800) (lf 14564384921) (lf 14564384921)) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 6420169578360718196752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 10402988040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 107762206408726) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 900799095143686160) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 1071941933532561430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909417) (lf 17181491270) (lf 909417) (lf 909417))) (node (node (lf 114908697059465) (lf 1008892084880957468) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 7379508363183486566428) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1071971070926241872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248886969) (lf 8781713142954398154832) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 864790095440904244) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455200006170) (lf 7896026213243641315372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14765670554) (lf 81373255860236) (lf 14765670554) (lf 14765670554)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3228021) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 8264852992934283558928) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 738675560435449868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 8707691947592964833302) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 774708756306296856) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137633420) (lf 16375832692) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852564533) (lf 135255768875116) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465171) (lf 900827138461597726) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 6641602572536254922782) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 9076428662987640897544) (lf 119311441748167) (lf 119311441748167)) (lf 16510730430)) (node (node (lf 7896026205551422750854) (lf 900819991971561526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532541) (lf 8264952088618760306734) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 1153012773467504652) (lf 6376054815) (lf 6376054815)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 828746454143238280) (lf 954873077803057219) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 7379562419573154644020) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1153011674090078222) (lf 827427) (lf 827427))) (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 7896017190651223769104) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 936833944174329870) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908967) (lf 108862791794726) (lf 1908967) (lf 1908967))) (node (node (lf 9731956875) (lf 954870333587488792) (lf 9731956875) (lf 9731956875)) (node (lf 1071952929991475342) (lf 7896161310237346398232) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206729) (lf 1044926383417786406) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 1153035864956862502) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136316053) (lf 900827139401121836) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 7822239229252087496734) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 17180983304) (lf 53332287332377) (lf 53332287332377)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 51129237020685) (lf 5829855753602429288464) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922744) (lf 7822320312737077985344) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 118757188632596) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 878297594512916496) (lf 9731907717) (lf 9731907717)) (node (lf 15637733513) (lf 8265105194513416765456) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833233580) (lf 108864805060676) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9346855575561) (lf 878301993364799516) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 7379472334386467536924) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1107993270875504708) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001689) (lf 1153055658179723332) (lf 17249001689) (lf 17249001689))) (node (node (lf 30238650327059) (lf 864786790463569966) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 7379481350381815316524) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 7969930263337716285448) (lf 14564368537) (lf 14564368537)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 7379400270195359711248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369576645) (lf 882790748243132424) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 954870333050617872) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234443) (lf 7895918115857467949080) (lf 11611234443) (lf 11611234443)) (node (lf 14832771269) (lf 11141341222) (lf 14832771269) (lf 14832771269)) (node (lf 893009) (lf 134154378182736) (lf 893009) (lf 893009))) (node (node (lf 936828446616682632) (lf 878297595452440606) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 8264961085922410414108) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 1044953871208480856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913395896) (lf 8781713156148537688168) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 100615985488019) (lf 900827139937992756) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 7896071249239915102252) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1153003977374351372) (lf 6510321693) (lf 6510321693)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3211639) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599370608674) (lf 7084324422609508073488) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14430036103) (lf 891797947766325260) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 1153030366324899862) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537279629) (lf 878297595049787416) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877763674252) (lf 8264925054926368129048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 2097307) (lf 16040648847) (lf 16040648847)) (node (lf 16443662517) (lf 17181868148) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 963857187447791646) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1152999579059339272) (lf 135804250415255) (lf 135804250415255)) (lf 17248821441)) (node (node (lf 48929945346069) (lf 963870381587324982) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 7896026214343152943150) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 1153051256375050252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 1008916274136809539) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 9076626824669780443150) (lf 942147) (lf 942147))) (node (node (lf 79791760533807327459983364) (lf 734170311808974864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 7822239221555506102288) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 1071941932995690510) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 135251071254566) (lf 1925227) (lf 1925227))) (node (node (lf 96217938927759) (lf 1008889885857701912) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362461229) (lf 6420178592157042720796) (lf 4362461229) (lf 4362461229)) (node (lf 5839167571) (lf 882806692436803640) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1153029269094957112) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 963864884029186092) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271937314840) (lf 7822284265248361283614) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622509781) (lf 7674674271766769500168) (lf 123709622509781) (lf 123709622509781)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 6715299469142098378768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 135249863294996) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 819744752043212816) (lf 10268844169) (lf 10268844169)) (node (lf 15637880969) (lf 6641530511643681980440) (lf 15637880969) (lf 15637880969)) (node (lf 128107668906181) (lf 10403102742) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 900805692213452828) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 6641611578635998052380) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1044943975603830854) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577667257) (lf 8560262136579375169606) (lf 16577667257) (lf 16577667257))) (node (node (lf 47832446984199) (lf 900815587818102830) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 8265118743802991411352) (lf 1153040260990173192) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 855771350710796430) (lf 6346391609265000529936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295801989) (lf 1044920334828765192) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 6125057705276382412822) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652990688889487364) (lf 1008885487811190800) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 6715389545532692463640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513037) (lf 13288128539) (lf 15906513037) (lf 15906513037)) (node (lf 16577896691) (lf 129756868477016) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 8265006121918684200988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1071984265065775208) (lf 65426915254343) (lf 65426915254343)) (lf 208914994659388)) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 114358605185036) (lf 15101305045) (lf 15101305045)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3309943) (lf 4765048839) (lf 4765048839)) (node (lf 12148121765) (lf 8264916043329066860560) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 1062934733606715404) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1153055655092715542) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 819744752580083736) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 8264952076524132401176) (lf 3154468903) (lf 3154468903)) (node (lf 15973613710) (lf 891802896575283236) (lf 15973613710) (lf 15973613710)) (node (lf 16443416757) (lf 9076626836764408348708) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840614172431630340) (lf 783720896249823267) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 6715398556030482104350) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 7305586267904576503816) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3219847)) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 7896071250339426730030) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 6124994650483552600078) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 221203) (lf 963886881576763476) (lf 221203) (lf 221203)) (node (lf 1564847) (lf 7379562420672666271798) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 82473304375316) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277828) (lf 702640711203520528) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15503515783) (lf 7822284257551779889168) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 10403086356) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 10671480971) (lf 10671480971)) (node (lf 532527) (lf 7379409283991684235292) (lf 532527) (lf 532527)) (node (lf 16309215443) (lf 1071957876786708536) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 8560181070686570725444) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230218758660702340) (lf 810743593928343587) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 7896107270340352737310) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 7674728314962298044424) (lf 15101272279) (lf 15101272279)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 7895891089861657165840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1153035863748902932) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 864780748316999696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 7895909108658213191704) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035209) (lf 891797948437413910) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958063) (lf 118760544075846) (lf 1958063) (lf 1958063))) (node (node (lf 5435957261) (lf 954870333855924252) (lf 5435957261) (lf 5435957261)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 140750776483867) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443580633) (lf 8560262142076933308496) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615582834835) (lf 963877534318641198) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515673) (lf 8264952087519248678956) (lf 1515673) (lf 1515673)) (node (lf 12765570287955020955674) (lf 1153055654153191432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 7084261372214724771856) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 698136016963354636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 1153011674626949142) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731940491) (lf 878287699444989976) (lf 9731940491) (lf 9731940491)) (node (lf 7315234829) (lf 7895981166252251250712) (lf 7315234829) (lf 7315234829)) (node (lf 129757137731780) (lf 14496784472) (lf 129757137731780) (lf 129757137731780)) (node (lf 2007157) (lf 17181638744) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1108016360619688046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248936127)) (node (node (lf 7895918115861830975622) (lf 1008913530995081268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 135249326424076) (lf 14832803997) (lf 14832803997)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 15369412773) (lf 7379481334988652527632) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 140747891376140) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 864780748853870616) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468967) (lf 8264961083723387158552) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1071946881670430756) (lf 53331750363153) (lf 53331750363153)) (node (lf 65427854778423) (lf 1153030367264423972) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 7895990176750040891422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 101164197019656) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 963875879145439267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864795044384964764) (lf 8265042160611307880494) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345441489) (lf 107761669537806) (lf 141302345441489) (lf 141302345441489)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 119307280490633) (lf 1008911876090257472) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 7379517383576880857140) (lf 4228309039) (lf 4228309039)) (node (lf 140752589619408) (lf 135249460641806) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 828747553117241358) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196806) (lf 900827138058944536) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384938639) (lf 7822320290746845429784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 891803996086911014) (lf 1712273) (lf 1712273)) (node (lf 1684411688424226870) (lf 1153049058962374692) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 117108525703317) (lf 864785697394393132) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 127552476479496) (lf 53332287348761) (lf 53332287348761)) (lf 3482023))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 1269899) (lf 1008923970718318659) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 107762072190996) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 774698305241579536) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637733541) (lf 8265042144118633463824) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035271) (lf 891797948303196180) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 134152767569976) (lf 892973) (lf 892973))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 11745353871) (lf 11745353871)) (node (lf 532497) (lf 6641602571436743295004) (lf 532497) (lf 532497)) (node (lf 64327403610181) (lf 1044942876092203076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896665) (lf 8560262135479863541828) (lf 16577896665) (lf 16577896665))) (node (node (lf 30238650343447) (lf 819750794189783086) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515703) (lf 6641611587432091074604) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 7969885227341442498568) (lf 15101272277) (lf 15101272277)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 6641530507245635469328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 738675560167014408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 7084261376612771282968) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443769480) (lf 1098963531296833558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909393) (lf 118761215164496) (lf 909393) (lf 909393))) (node (node (lf 114908697043081) (lf 1008913529384468508) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 8264952078723155656732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 1098992668690514000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248755897) (lf 1153055658985029712) (lf 17248755897) (lf 17248755897))) (node (node (lf 100615582834823) (lf 864790088998453300) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1153002877862707212) (lf 1810525) (lf 1810525)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 6420241635954756255760) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 747682759690207244) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 1153022669743390742) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 774702703288090648) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 7379481339386699038744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730823) (lf 16509747227) (lf 16040730823) (lf 16040730823)) (node (lf 7852433461) (lf 17181802604) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509587) (lf 954852741804097566) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 6715389548831227346974) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1152998479547695112) (lf 119311441748119) (lf 119311441748119)) (lf 2105569)) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1153030365653811212) (lf 1843297) (lf 1843297)) (lf 3178809)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 6789149494732342476814) (lf 942183) (lf 942183))) (node (node (lf 40133315338247) (lf 107212852977692) (lf 40133315338247) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 8264952072126085890064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 972862741193359374) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 114360350015526) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365063) (lf 963853888912908312) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 8265096191712208519192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027399313) (lf 1071947981182058534) (lf 14027399313) (lf 14027399313)) (node (lf 2023655) (lf 1153040263003439142) (lf 2023655) (lf 2023655))) (node (node (lf 99516339626117) (lf 954857689941966892) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 7896026205547059920926) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 1153011673687425032) (lf 48933972287513) (lf 48933972287513)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606868) (lf 6346364587667236257808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441906360) (lf 7896107289032050409536) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851))) (node (node (lf 10268778629) (lf 810737552788455440) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 5829873772398985314328) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147913) (lf 1071941933398343700) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 864780749122306076) (lf 1140973581) (lf 1140973581)) (node (lf 16308936883) (lf 7822194192156302082076) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 140750642962500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001657) (lf 7969930297422576746566) (lf 17249001657) (lf 17249001657))) (node (node (lf 47830836371475) (lf 878307492130979886) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 7822203208151649861676) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 8560226073697495678984) (lf 15101272265) (lf 15101272265)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 87421510402190) (lf 7822122127965194256400) (lf 87421510402190) (lf 87421510402190)) (node (lf 13490495621) (lf 891797947497889800) (lf 13490495621) (lf 13490495621)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 963859940119330832) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 15906513093) (lf 12349300792) (lf 15906513093) (lf 15906513093)) (node (lf 860241) (lf 135253889826896) (lf 860241) (lf 860241))) (node (node (lf 114358941237388) (lf 810737553727979550) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322458773) (lf 7379562406379015110684) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 1071975468972752984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1108019664322756792)) (node (node (lf 118208171532435) (lf 954862087988478004) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 90169349013516) (lf 761941) (lf 761941)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3228023) (lf 4764852231) (lf 4764852231)) (node (lf 10773348923200854310916) (lf 7379472327789397770256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 936833944040112140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 7969930271034297679894) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611021453) (lf 810737553325326360) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15973613766) (lf 747687708499165220) (lf 15973613766) (lf 15973613766)) (node (lf 134706483601589) (lf 17181884534) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465157) (lf 963877533244899358) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 81372987424776) (lf 135804116164807) (lf 135804116164807)) (lf 3162371)) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 499741) (lf 8264961095818015064110) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 1153055654421626892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 1008916280780783688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 548899) (lf 1153029266276384782) (lf 548899) (lf 548899))) (node (node (lf 9740205138888510980100) (lf 684626312694005776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419399) (lf 7896026197850478526480) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 1098963530759962638) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 17181229094) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 1008913529116033048) (lf 10671497359) (lf 10671497359)) (node (lf 3154485265) (lf 6641539521041959993372) (lf 3154485265) (lf 3154485265)) (node (lf 14430150867) (lf 891813891691561016) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7969885253729721565240) (lf 16577781943) (lf 16577781943))) (node (node (lf 6641530511650192507012) (lf 1008900885470511148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 7896071241543333707806) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 7969822176946659196936) (lf 119311441764553) (lf 119311441764553)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 7084234350616960499728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 8265105220901695832128) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 17181081620) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 819734301515366416) (lf 110511187435657) (lf 110511187435657)) (node (lf 101166211170440) (lf 7084252369413516525592) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502109321) (lf 738675561106538518) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 135253084520516) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957263) (lf 900827138327379996) (lf 5435957263) (lf 5435957263)) (node (lf 8929043885775664726162) (lf 6715398554930970476572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 1071965573368102982) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248985321) (lf 1153040265150922822) (lf 17248985321) (lf 17248985321))) (node (node (lf 84022336846697872777953286) (lf 900827139535339566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526425) (lf 7379508371979579588652) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 1153049057083326472) (lf 778333) (lf 778333)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 6420178585559972954128) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 1071941932593037320) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 6789140491931134230550) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997286160605188) (lf 1008913528579162128) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 15906611397) (lf 13288824902) (lf 15906611397) (lf 15906611397)) (node (lf 16577880275) (lf 130856380121176) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 819741998096760862) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 7822320292945868685340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1099005862830047336) (lf 48934106488855) (lf 48934106488855)) (lf 208914457788476)) (node (node (lf 118209782210711) (lf 963877534721294388) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 8265096202707324796972) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 118756651761676) (lf 1843421) (lf 1843421)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3342711) (lf 9597689991) (lf 9597689991)) (node (lf 11611185285) (lf 6641611572038928285712) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1071941932861472780) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611119757) (lf 819738699561877528) (lf 11611119757) (lf 11611119757)) (node (lf 3154468879) (lf 7084369463003828371480) (lf 3154468879) (lf 3154468879)) (node (lf 15973531790) (lf 972867689868099620) (lf 15973531790) (lf 15973531790)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 7084333437505344225310) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 7674521149379438624776) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227907)) (node (node (lf 48929945329673) (lf 954868679756480547) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 6789077437138304417806) (lf 123709890961617) (lf 123709890961617)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 221195) (lf 1008922875703066708) (lf 221195) (lf 221195)) (node (lf 1564831) (lf 7822284278442500816950) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 6124994653782087483412) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 878287698908119056) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 7896071233846752313360) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 738675560972320788) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857723322538) (lf 118759604551736) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 385041) (lf 7822131141761518780444) (lf 385041) (lf 385041)) (node (lf 14430134419) (lf 140749837656120) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153030369411907652) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 810743601377476654) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 8265042151815214858270) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 7969876220142187741192) (lf 123709622509721) (lf 123709622509721)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1153040261795479572) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 864770297789153296) (lf 1138699) (lf 1138699)) (node (lf 127555698213000) (lf 8264843990133075312664) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262142083443769540) (lf 936833944711200790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976937) (lf 127556637229126) (lf 7449976937) (lf 7449976937))) (node (node (lf 5435957257) (lf 963856087936163868) (lf 5435957257) (lf 5435957257)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 140750777180230) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443580601) (lf 1153040265822011472) (lf 16443580601) (lf 16443580601))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 7084369473998944649260) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 7379409277394614468624) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 698139315498287116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 7305739397988488773654) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 734173610880778264) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239304844) (lf 15570526312) (lf 120960239304844) (lf 120960239304844)) (node (lf 7852679253) (lf 130857453863016) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 8265096193911231774748) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 140753864188020) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17181884654)) (node (node (lf 7896026205551489900690) (lf 864791194952532022) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 7379508373079091216430) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 17181016076) (lf 1810589) (lf 1810589)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 15369281669) (lf 7822203192758487072784) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 698140415144149006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 118758262374436) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750411) (lf 864774695835664408) (lf 25840603750411) (lf 25840603750411)) (node (lf 7449468943) (lf 7379562404179991855128) (lf 7449468943) (lf 7449468943)) (node (lf 5436416017) (lf 1098968479434702884) (lf 5436416017) (lf 5436416017)) (node (lf 1684411689229664342) (lf 8560262117887677497380) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 84122774184073) (lf 963875884313002048) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 108861181181966) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 119309428007061) (lf 1008913531800387648) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 7896026217641687826484) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 17181032462) (lf 843877) (lf 843877))) (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 882790748645785614) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 17181212708) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 954852741401444376) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 7896107267041817853976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027399313) (lf 936839992360697894) (lf 14027399313) (lf 14027399313)) (node (lf 2023667) (lf 1153029267886997542) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 130851011411976) (lf 48934106505241) (lf 48934106505241)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 8265096208204882935862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 108861583835156) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 878296495001272336) (lf 13490004103) (lf 13490004103)) (node (lf 12416508041) (lf 7896161305839299887120) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 936833944576983060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 135252279214136) (lf 15906726061) (lf 15906726061))) (node (node (lf 6420178585566483398790) (lf 810737553593761820) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1071964473856475204) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896633) (lf 1153040265016705092) (lf 16577896633) (lf 16577896633))) (node (node (lf 47830836387863) (lf 878301994572759086) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 6715398563727063498796) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 8560181037701221892104) (lf 14564368585) (lf 14564368585)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 6715317483540607893520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565910645915652) (lf 747682759421771784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 114359276273686) (lf 15906709733) (lf 15906709733))) (node (node (lf 765696608578928779) (lf 954852740864573456) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 90068884478223274941366282) (lf 7379409281792660979736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 140747891458070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726417) (lf 127557308317776) (lf 7315726417) (lf 7315726417))) (node (node (lf 79724123619464) (lf 774706001822973982) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 7084369465202851627036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1107999867945271376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15638143161) (lf 1153052360986968152) (lf 15638143161) (lf 15638143161))) (node (node (lf 118207768879239) (lf 878307492533633076) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 7379562415175108132908) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 82472767504396) (lf 6510321749) (lf 6510321749)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3309941) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 828747552983023628) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 1153029266813255702) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940485) (lf 878296495538143256) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877763674276) (lf 7822203197156533583896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027382927) (lf 16510050422) (lf 14027382927) (lf 14027382927)) (node (lf 13724904574675183108148) (lf 135255903092846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 954849988058832926) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 78074452492296) (lf 135804250415303) (lf 135804250415303)) (lf 2105537)) (node (node (lf 13745439023113) (lf 954863187500105782) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 7379517380278345973806) (lf 499765) (lf 499765)) (node (lf 53332690018385) (lf 1153035863212032012) (lf 53332690018385) (lf 53332690018385)) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 972878684850667668) (lf 963880277192015939) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 7896071253637961613364) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 9076545759876487626766) (lf 843843) (lf 843843))) (node (node (lf 40133852274697) (lf 98966985793588) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 7084369458605781860368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1044920335231418382) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 118758396592166) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387271) (lf 963877532842246168) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 8265105198911463276568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 1098969578946330662) (lf 15101206673) (lf 15101206673)) (node (lf 2023639) (lf 1153051258119880742) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670533) (lf 954857684640227372) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 8264961087021922041886) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287234073) (lf 1153012773199069192) (lf 53332287234073) (lf 53332287234073)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 10478164998020038606860) (lf 6420151563962208682000) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1597507) (lf 8265042170506912530496) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 130851816718356) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 810727102260609040) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880997) (lf 6346382606463792283672) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 1098963531162615828) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648378493627318318) (lf 118760409858116) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 864776894858919964) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 936857584546742342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577798361) (lf 8560226107782356140102) (lf 16577798361) (lf 16577798361))) (node (node (lf 30238650327047) (lf 900815587817930787) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416622745) (lf 7895990184446622285868) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 1153035862943596552) (lf 15101272217) (lf 15101272217)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 104464276209814) (lf 7895909104260166680592) (lf 104464276209814) (lf 104464276209814)) (node (lf 125907571875973) (lf 936833943771676680) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 135249997512726) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 963849490866397200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 6420241640352802766872) (lf 11745452171) (lf 11745452171)) (node (lf 14027366541) (lf 13153894427) (lf 14027366541) (lf 14027366541)) (node (lf 1657385143260479568) (lf 17181573200) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114358941237384) (lf 810734798842003486) (lf 114358941237384) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 7822284264148849655836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1108004265991782488) (lf 1761367) (lf 1761367)) (lf 1153055660596461752)) (node (node (lf 118209782145171) (lf 954862082686738484) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 7822320301741961707564) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 107761535320076) (lf 6241820701) (lf 6241820701)) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 7822194185559232315408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 972862741059141644) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1153035863883120662) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 810731500307120152) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 7379508360984463310872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13960265870) (lf 828752501791981604) (lf 13960265870) (lf 13960265870)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509573) (lf 1008895937332641822) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1153002877594271752) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 48929945346057) (lf 1008906383028650038) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 7379562416274619760686) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 81373390077966) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 963886879429279828) (lf 237595) (lf 237595)) (node (lf 1564855) (lf 8265096207105371308084) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1153040261392826382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143286557491204) (lf 878285499884830736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 8264961079325340647440) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 140747891392526) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 107764488110136) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 734173611149213724) (lf 11745239183) (lf 11745239183)) (node (lf 385069) (lf 6715326497336932417564) (lf 385069) (lf 385069)) (node (lf 16309199059) (lf 936849887965347896) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 7969930289725995352120) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822122132367603810436) (lf 1008900880973979692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 8265006123018195828766) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1153022668803866632) (lf 14564384981) (lf 14564384981)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 7379382255796850196496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 8265096218100487585864) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 7674674278363839266836) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490069641) (lf 878301992559493136) (lf 13490069641) (lf 13490069641)) (node (lf 127555698213028) (lf 7379400274593406222360) (lf 127555698213028) (lf 127555698213028)) (node (lf 128106595131529) (lf 747682760361295894) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958119) (lf 17181474884) (lf 1958119) (lf 1958119))) (node (node (lf 1140957193) (lf 954852741669879836) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1098987171132375110) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985305) (lf 1153049061244076102) (lf 17248985305) (lf 17248985305))) (node (node (lf 84023517546404981246148614) (lf 954858784151855150) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581241) (lf 7822230229749414133804) (lf 1581241) (lf 1581241)) (node (lf 761939) (lf 1153051256106614792) (lf 761939) (lf 761939)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 6641539514444890226704) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 1098963530357309448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 8560027923010472411158) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 734172511369134104) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020201997) (lf 7379472332187444281368) (lf 3020201997) (lf 3020201997)) (node (lf 14832672909) (lf 13959913552) (lf 14832672909) (lf 14832672909)) (node (lf 16309182643) (lf 134154915053656) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 878301993499017246) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7896107269240841109532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1108013062084804712) (lf 65426915254295) (lf 65426915254295)) (lf 1711431637323710524)) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 127552744914956) (lf 15101304989) (lf 15101304989)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 15369347237) (lf 6715398548333900709904) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1098963530625744908) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 878301993096364056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 7379517368183718068248) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1044925283906158628) (lf 1712209) (lf 1712209)) (node (lf 1103514964915290292) (lf 1153029267752779812) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 878297596391964716) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 7379481342685233922078) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 7969669054559328321544) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260675)) (node (node (lf 48932092846101) (lf 954868685058244672) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 7822320302841473335342) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 9076473702282449567758) (lf 141302345474265) (lf 141302345474265)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 1286299) (lf 1008922871206674499) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 90169885884436) (lf 1876131) (lf 1876131))) (node (node (lf 9731907719) (lf 711647910458277904) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 747682760227078164) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 127555697705016) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 774704902311346204) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444817) (lf 7895918118056491204636) (lf 4362444817) (lf 4362444817)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 7969930296323065118788) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 810743594935025710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 7896161313535881281566) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384969) (lf 8560172030501967134728) (lf 14564384969) (lf 14564384969)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 5829873768000938803216) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 698136016694919176) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153055654958497812) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 878307490117713936) (lf 1006739467) (lf 1006739467)) (node (lf 127555698196616) (lf 6346391613663047041048) (lf 127555698196616) (lf 127555698196616)) (node (lf 7969930299079227113608) (lf 972862741730230294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909421) (lf 134153707094086) (lf 909421) (lf 909421))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 8264925057125391384604) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 972891879123910736) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443449529) (lf 8707908152260916215888) (lf 16443449529) (lf 16443449529))) (node (node (lf 87421443301511) (lf 1008901980485607470) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 7379517379178834346028) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 7969633027961332547596) (lf 1810587) (lf 1810587)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 7822131135164449013776) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 698140415009931276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 7674674279463350894614) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246859) (lf 711652308504789016) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125925) (lf 6641611576436974796824) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332327052) (lf 15838961772) (lf 129756332327052) (lf 129756332327052)) (node (lf 7852679221) (lf 135255500439656) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 900809546275553310) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8265105201110486532124) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17181884606)) (node (node (lf 7896026202252887867526) (lf 864791188510081078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 7674584201973245181964) (lf 6510338135) (lf 6510338135)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 7895990169053459496976) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 10403037198) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 878307490654584856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 1107975678689460260) (lf 6510223377) (lf 6510223377)) (node (lf 1684411689229664310) (lf 1153040262869221412) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 117110136283283) (lf 878300894926897196) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 108860778528776) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 101715094462613) (lf 963875879145463872) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 8265096203806836424750) (lf 4362592311) (lf 4362592311)) (node (lf 123709823844560) (lf 114358739402766) (lf 123709823844560) (lf 123709823844560)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p29579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2854d0a9102d431626b85c2a00310ec33984a92001430e333845ea1831c1c31850bf80ce42aa82ec607208d21a643c88688137204482d4005800a06da04cc66d20b9000604c8001013542ce21c90b2a17b19bc823504b8f621eea382d04b10091c06382860d0e0142ee01d90a4a17309643368367052142ce02c90b2a16f19ac82350b584b219bc14850b38966115a828c25903da0d848288098a1630be414750af8f2642b63f9881920b542ae219866b0aa61182849c41d049d1f361b083410f9a424a854c8390fa918d631a8686a14f0bec14750a5886219042928444a07310ec2509038a14714542bb50a18da61954318509f8a4e111281dc6550a7240ea7b8c4391ee1377e01c80351bbd4276335855908c11e4641c8790870319f403d846c86ff0dfc1e68380a047095c811509384b2424a84dc7d10f3f21bc3cf50998ad211b284bc019002a076284ac259051e413c04b50938cca01bc14850918a1217fa1acc70f0e2207721aac359078e0d52847c4650ae542362e985fea11706142ed85469f8f106c7e341e183c2388c0fa8e9c83c307cc0fc8e2a83bb078401081dca1133bac74383431c69421e8438e2b1d3a07a47245087a10e388c0f88e1aa10f07dc0f58e40a10b055c0ca4f79804e037c7bc50838cc61a1a840c659050941fe29b85c2a0fb030c07b507b823600c283cc6ad09d941de2098378a0eb18bc018507382ae076a838c76b0c0941be3288fa88edf199403982dd8d0e1dbc426426d84ae00fc16e826ca0db06441a9506b87620d42834c0c3024d3e3e1108f8f0b85419e0be90668fe30f0c40087f08fc721dc3f150678bb63d42128c41904a141962948af08473087c11c5063876e108a830c5170db1218643d8860a0bf098c1658030a08f019c823505d86c60a42407c78b0edf1dbc407845ea0b719bc22fc43308bd4166219807308c1415e3e3886590ae219282ac3cb07ae0b92829c2610cf618c2828c291209f3db43c54d63827604f46b1504d812a1f0e3e1904b90f61e32824cf6d1099411e219845f208b0254821c80f10f21e2a820c52d207f220c410c877104140f635d812709dd40ee21c84b52073013c22b487f813a0542138c2571f6a09c23c0c87f0f0240de41e85eca06b0f8421044438862110a22dc6610866116a819c879101d40c62df84dca05f0024069502d84ae09b2815c077017540a603a807b09dd1d461f38750a04f10c431c8487088540963cc87c4a0470cf431d804304dd408631c848b0d0d1f361c787cd10f21f9280fc2c9018a049a80ed01d027604b46ff501d9b7a04d46e9501b82ae065a129c1c304a5406620e87609ee710547b950178bb2112426e50158e3e1d7a809c219080e0694121501188221c1c807c7670ebd403642188450ff9093e110824ea0171da4804c4110ec1401e2af842d8f061ef20cfc2170bda14a41164199833200640cf442b885a0f1421547738f1a1dc600987730ee14016383875e8f5b21dc3d6500388361d8a7f1c63b04d91e9621d8fe28efb1df43d250018ace11b27ffc5d909c13ff6379874c9ff710ec252867508d93fe6194837a9fef01640cd482d9fca1f9a3bcc779105a16423f4c8570fd13fc621c8ff09feb10e412f805b00613fce28a85c29fe3140422b4fef8bb2170a7f6cfe70d0d3fae2b785c29fd3324c2e14fe79fca213a405c83910153f9643d87c29fc715a4251846c8f97149c582477f8efe1f2a063c225018d3f8642b882c9fbf09d40184fd789ce139418647898f7e17bc3c488468f733f5c3dc467f907617ba14fc29f0cf619fc3b14fdd84c20a7a7edc15703b13f661fc82369faf222c41d4fd5831e05f40184fd382f206240184fd185920c3211bc5db046d3f3e2ec85449f9b13a42758eb89f9720a42f74fc9876a3e7a128c221024a09427dcc21f1f713f1e35d87609f8b0984340829e9f870fcc2144807900e1e6643787989f8316c42f94fb7843e3eda404c17310121e8e42b87a28fbf1e243ef4fbf90f620127dec83b104b222c4124fbb8f6220f2414cf6510791e0e3c188289f7317747dbc3f304713ed640588390f913ece34884c68f6b17743da4fb1877608527d7c2c91f253eb6402887b109d3eae192831b14f53ea634b86aa9f4f1f7443b88829f4b0b241844fa385921aa413b82e69f431e1c443485b81921a7c7cb41938326114c2a647858f0a216a7c3c3e91f0d3e7e1f884229f3b0ed421143ab87563d5a7cdc0f104713e66131826507b13e5e16482ea9f2b3df421047d98fee1ec644087b0858f1dbc3ec82c69f2709cc7c8c3f505c93e3e0ad824e8fb722043ed4f8d887a170a460c8c5118200c27c5c0f304fe0bb27c4c15f0db6151a7c3c5d10d4a1d527c2c3291f070b241fa83d89f03085c2e8822c9eff0c841928a6c9efb3d943fb4f7b87ee060c7a84f79847208d41fb819a9eef17443a94f75831608527b9c2210382093a7b8c65508ad3dbe3e08f6d90f21f323ffc7890ffd21263b788490c2d3dae0ab80309ed308841284f678a2a151a7b2c88110fd3d8e3fa8f6191161ee27afc0c905d53d762118f5b878e0dea7acc3a91eaf0fbc2114f5587ee0d427a9c3f505cd1ed610f80f507f208e23c3c7870f6908de10f8185046d3d4610f82369e9f085c2e583e104593d3610c85e10806090a2f9c0b9042917c62f985b50be1) (ReplayFast.packedGroup 6 0x45128a9c643068602448a8c7c304dd436e32290da8f1f1e3c3f4838ea29f1e44048514d904e156a882c49d2209452e31d9128a29300d482351478d360b4a874c03500c243a28a2c05b2195450e2b185c2a227444c13751418c8a445a7b8c0591ee144fe3219128a14f19a4853513d85ae034a89dc669107144de19f9136a27322243ab51378c8609ba89ac645088544ce33380350272411a898c32906f920b6416838ea227444c0b9512f8cd20a3a896c76d22571e54069502b840640aa445c06b111544a601f82d72059449e0229125867a09ba891c06f06c243aa445c0bf025a222a7cbc3f51f2d448607684dea23f06f40ae511d881a3d6288dc0470c8a445c19e9119901a1dfc13751178a4e111288ad1110f813c162458645205a3ed422241a383461db2551caa3146e069c52e4815879e0baa3bac7990ee91de678285550ef220527f6d0230c763fb2889c7a30f8d440e0c190f787ee17747a850db808e1114137852321ed11060228440a04f18e486d9026a1c70c14864c67b1fb906d60a981e903693c1603890e2884b102c2124f038bda1e8441e481380da430c17e88129e030cc48304efd85a218c2777c2051ddd000e0019109055639fa77cc41108513bd62078428900f18f405f804105b6034c40384428883149c2204eef8a46065a741c41707b1395e3d88f4e9c130f2411c42ef80de4322082c7ef0f5d000e74186911d0639ec884846f1c123bbc4408ef909423bd42558efd056e02e405b82ef1cae3c1409a806b2162041444587cf00063efc8528f0122061c9c781510386ce0e9488142ef9dde0adc05c82ef1e0b19b4781872d1e090bbe7048eef056e041411e82eea22340cc82d48378d2e20da887c17f02b9443631b8686a04f0104813510b8c821112884c6cd1cf5441e7b690eaa20b14ec865479f8f3e040a881ca33034e2a52445c2f91115041609a8104a2031d0421550ff87e63d4287ec40f04953a0e74184eea15b0d8485650fb952206c45514e8380f6426c42e8e82a1c3177411a50dd8c0e110a3cfc79f0ee93a0e7418e7aa1a319442704f718a823dc2854c07b10b93bce67985c29cab39541b38ef29cb30d841b18e58a14301ac870509d8cca0a3a84dc67908d9041603582f9051e426c0824f5b9eb61092440c06d110121ee43d905a9d073a0c73f50958d1e1cbc39d86d90c613f8e209837a9d071b0474140d781ae00c27cdc7650c09222e081909b051d220682d866f05f221ee40c87d7051d21e620e8f6890ef1e8c00948718d0211b242ec67508d9067e2e5819e88af10e422b485780ca4252425c07321510a7e130829e908b11fc86e484380c2438241cc0652161182e037860a906f10e4850483588664272419c07321a120c612b8fe2832717640c9422d842e08b211fc219047d091610c8244900317747cd426b84ae09aa134c25704d109be12b826e845f085c117444188621102223c431088d091e10c824684870864121424184320902146c259051911862198460851f096414744638866118a2b3c48b0acd1efe40087be8f6f20043db47ed908a1fb20aac84502a91fce42288428f271fcc3c944c9907213223bdc8390ef5205e41c88168f5320e43d4479b90721e6a40dc85d10351f7643b87dc8f4322043d0477791021dda3f7c88b0fdd1f8644587e0905f215c438479790f61e5a3b6c8790ed9185e42586168b7720dc2dd481d906616ea3f7c82f0b751fb641a85ba8f4320c42dd44c9903a13221e1c7ef07851dde3f683c282ab1e840aa40138eee004a3bac77500251db63b680128ef71dec00950d58c4e1aaa402c21f1009430e03690c2a11b164c84650b580e642d285fc481217d420612f908084db18fc136505b80e6416a129c22104a53e7e2068f9e8f4b02143d2415d84460572169c26305a508ce10f8232846b087c11a423b843e08ea142c25f050911b621d846c866b099419a4521887a1482126c2210499092e110824a9eef0fb47bb467d8cfa435280ac41720293f160438fc4a1f30f4c1e7837aa09306e40184fad89163eb2177c3a503b90a46332825920920a42174c2e907920bba84fc15f041d159e022909e870312ac21d856707013e162098f84a1ef0cdc0cd47d78fe61f5a87ad01b21e703ac2ee84e0a1e31a5c2764fad808a40847d6909ea093412434342dd8c72198c16e4f798bba3de240fc881103d427e2188639213d43be13082baa1c710cc87150ed82b2170a83fc53f20fd11162188444a1d7096414850c984b2199486450e982560252873c66308bd439601b81f5012d047608e8030a1c7155423050a784b2429a870c6652161437e09b8094a1bb18dc84150db9f5a420a86cc6bb2005435e8278090a133021484c50d5887602142b8846ca1a717642a3445780b2115c29f85c290df190429586e68f3b21e43ce485590de2152859c64b0a7642ca3f5c88b0fd60f0a858c259216142a62aa90a88f571fcc3d5445d8f261fcc40c843308b942a6219866f215243461b090b4a19f081402580baa19b1a4405d50ad80e642b485a454d8e2e0dfa2a4c5490b7a1532856d0ad0fad432e21c8456a15342a4230481382061e7c40948058bb608d204dc80510f601cc04d47a790f21e9a305c60b0c0e43261b08290a15f42bc04b409984b20262863c34b0331426633a843b09524262312c6230c4a)) (q (ReplayFast.packedGroup 6 0x25a84ac6470d55189611182250c4933e600d801d07aa170434b9094996b1f0c04840cf819e337a639c06303ce02424bbc0bf025a034a067c977019e310c2df804f09c518f666a847519b9033e67c80cf0c7a31ac272924e8c7b033c67c8977196a316c3648c710c7a1204637874118f518f601981310d9231c403380950f1a3efc7f2863d18c618fc639463d8066088c1128ff500ae31a462e863d22ae442c63792538e7631da65ac033100e1b2463884e918da11f40338095208e1e34303866f1fca31941528c7398e640b46314807827a13a463640cf99f225dc65a925324b6033c36484e9191d033e0338433026e0b6c01980bf0d92201c692805b00b233dc655825704da1f043e287c90eda1e643c880cf02c20242403c13708ee201a92dc4e50d9234ca68ec49509d634ca65ac5bf09c232d431f91290f921e4467c89770066139468e916921d2019c2748c889a3b496c31f91290f921e4409b803324ba019c23b8481012234746918059195235440f987431a3134763a385bf1a3a07cc27180590e8232c268ec7411a3949761e582db07ae0bac92e925f8e8234f292ecd3704ce0f2c2df83d50b8234c42468d1f00b20d5c6528547068614a45db525b8c7e44a43e487910f8a1e6409b82db0066034c00480bf22d2024439a873d0e76354424081f91a2a13ac6425245a48a34bc2498d30a48b11f42408d3e996b088c2df8225196a491492d4caf8dca05c4657525b81160ad43a18d008e0b110c3828094996b496c67c813705b625dc01982a524be320405f925d1969497e27486cb1cf532d60308033012a32d48b8525d8f1a1e5c0694cfd9a021cd467e525b854a0aa4677525989ce350a92bc5e1242d32d60f981f903da327467a8cb500b24264678847719e5495603290a6a49308941109248a47b05843bd4cf98d7e33824bbc5bf044a088c9228976992331e43918c7698e733e491e8c7292ef32441e583d705d6088c1e885bf044a1384271843900620984184924724a225dc67c925718e533e616b82db19f1494692882fd05f23432928c5bf0b82320c17d8fe8a48f08941108505024d324611185bf044a3244922cff509c532461e883cb07ae0bac9239251060e324411185bf044a495c92a9244a4af319462d8c6305f20b644bb525587a20f2c1eb82eb248e49441838c9124a60b6c4bb831d0a0a228a929c5bf09c149462df84e909c1493e3658c6ca49b02dc260524ba09e0252921c403084132461e583d705d6088c1129243006231cc12f8cf905ae16fc270850509d2228c0968c90a48716fc92152498286049a923c2230b7e089413092458062490e21c84e2a483198c823523f8d8631d24bbc223044a25dc4ba8030a47b0b64631523b812e45c40338c5b09ce31aa91cc29307460af291bc18b075e084291ac43d087615d2919c5c91f2a1d523fcc7e30ff148c61318261060d48be2e59186a45b07340e98030a4570b3c18652298872136a913c41503aa093a912c5cb0199488e0e1824ca443070c127521f8b9603347dd85eca43b172c066921b9f7617ba90cc0f10475485e12292158f7217b28fbc59923ed03361f480cd045d484e7908dad08ee3cba908c11108d613c2907c29906fd48362e686e50eae40fc904520b813e053a904c5130b0214c2903c711082e1d7a902c2130e560dfa8cfc3c9078a0a548cf52038a0a1372900c6bb061547fe20d830f8e1e1d7a185c30f079e0c2a8fec1bd0b4615da8fdc185100947861fb91e0a3f31c3c86c51e38e3e478a8fbc1850a8947d614990f9061147ce3ff85baa3e3175c7bd51ef81d608d28f6c40d061147ae2068f9ca3d311ac27751e5877247928f3c3b9239547963b58426a38b471444151e383920df28f0c1830465464e0af9192a3bf10341d551dd8816108a8edc6d50a4147661b780831fb5475e1f78426a3ab1da430151d3875a109a8e8c3b70855473e3b38fc6a39b0f241e283c705260c243ac837aa3970fcc2134fb981d63ee28e4c7650c01471e3728fa6a38b208429851c38ef6185a848c5a52121470616491bf822e0c1a8dec3e70dca1d4a8ddc39d084546d607291b4a3730b2408b86bb08360c328dbc273069d46d606c8030a3671d948c851b18216031a8d7c273056946b60598214a3571374328c6512195208e1a387df8fbe208a8d4c29906f1469e0768150a34b062c2a34fa787ce3e9c3a951a38fc61ef28cdc3f92335468628c815ca33f043c183519d8f6e208a8cdc5d722f13f262088fc8a3330fb42e8869f0ea9465e1398350a32b14542ba51938db60d4a8c8c5090c09463e03f8030a31b221c3f985e8a31710448315189810a3f6a1d0c40b0742109a8c3c16704593e9e7d38346a30b0f4c1735183879e0b9a8c0c1911ea114b6410852ca2ff166c300517d8ed645ee2d285d30c010ed61da842aa2f303a411c517788160e547ab517585260c1a821c40b073e109a230c065090219bc04b904308c145ce3229128a15312b4854482da26e0cfc416517180c204c4048516f83e6449c3e1800088af192c22b4f6b80fa3daa8b6c13d000145ae337828ea2d344a409b904ca2cf181c14751658f2200028b1c07f21c5458601c8137209a452a8afc1f922bb04dc000510b8a56442a8adc6650d0d456605f828d0ee303fc0d58770a2af00dc2469116a2ab0cf413451458cb2) (ReplayFast.packedGroup 6 0x3f7a628c3cb07ae1a4c17281a307a20a941849246989b31a46358c6f217642ac648480b806a00ec6344693819e13343498c770346033c26686930a020f5c1e88c4d06120c341528caf055231444058cea992b334423b8cd498af3dfc54c480b8e821ca44054c5187960f442114c4d989a0f2c1e89062989b491c0a38c4b98960c6c18b8a6a989729941908a7898932eac1908bee988f34dc6ac90c31929199e33390469883319c68a8d1319de019c3229168987f31e4695917319fd202e2738d4f10163dfc5e383231531202e0948ce719aa159c66d46938346033c3238c3d0d561a4c11282230c5618a4018880b0e6a31625efd02501a5202e6258c5507ae0f445ef880b187e0c3417e8c409017139c6268667054a315c32080410862311412b91290f821f24424880b0dba111a620cc5707960f5415282a9188a31241a882d7067e2e925efcc4b18ae190462a83d707960f442df83d50b82311c18482fb248e30fc0358c5100ae0abc620854b06a62f7c6244c51988e31148948f6f214d2f7e295834117bd068e0678697034642546284d4f9a9e120423b8d229a9f347c2468d30995f00e401a8c6298a3002466e480789d6323a0d1c009034633722b3c067208a42fa0d1cc4300120f2c1eb82e50346159c628872f100d314627283d10ebe1d046378d311a9e00d409b90b68acf00241e583d705ca068c1e8857d100e1d7c2e0857d0ce2089411183cb07ae0b947fa80cf0ca6097c34b85bf07aa1cd42a186d90ace18c2409c8d10afe232a2b3c01d0e6a0f5c2b3480780120f2c1eb82e5034608941118ff504be16fc2e087230a8609d401885679f26088c10f819d0d2228344e58caf1269068e11282231fea13940d18c4d1896314c2398c510e8231620d1c1a308ee1234699925f1a61068e68f8d250902348c3a08d2c8013033c004805d034613341a5c4e50ace123c241834a8acf313423a8c4a834701740048223044a128c7fa81a3187a311462782d7007e452c23d87c5189a1e642758977187d068e1e583d7044a088c00484a31fea0b9402e846f0442125c24a8483198a34fc6368ddf1cf634bc12b82d7229613ac84d87c10f92052c64585690f22229452980bf00c232f40d191708947128c24784951a41128e627848718950dbe0a8812680bb1b0c670400980ba0dbc4038567006a04dc409800924824082004c81300ba00241b788070ace0894111825f087600c402b813707ae0f442738fd7218e1e2c7b687a722be128c3618c9300c2210c686868110e21e942a78c93195a330c421815303ce34340db835b1fb9457e3618d4ca1c701840318c8d0f4a31f2863c03522ba43a404a81e5191a018c9308c7ca0431b0c69a481380ba0dbc4038567006a08941118ff510260d2c31c84e909ca3224874878d1f7e110a409c05d06de201c2b381371025159e11282231fea31a43618c750076159a403c36f00ba1b0c8108c6318ea00e42b3c4e518d649044038566a0431b0c1b7805d006a04dc81084e519c10dbe1b790a58d9a31b21b7c5bf044a088c1b78fe79fea137268dd26119710dbe02e8cc50012204c1b791091a363f9a810d24106df1a142df85c11de64584361806500c2018c69a8d05191232ec871836f057d3f9e8b086c300c235342758c8c9a37452c8b086c30f920184031879122ba07949308cc309d631f2662c13d026e31b263bc13718c1204e01a92408acf04c409b8c5a80bb01743618c5486e302fc096881280bb017462583710d9a313a1b8c4e5189a13a416e806d187d017661e8223044a0dc2004c223044a01740048c3d18960dc67fa8c4522961b0c7f28c55109e08941118ff5188a18ec841926a80130024668434b89ca347a004c0cf0446087c1128ff50012318c31d803906e2213c4298fe50f2209bc1a5833703ca07bc0fa8c5f18ba111602c908486e308941118ff518c618ec36190830d9a31d463584e518d90026004822504463fd436684cd1cf50d367f3925c869748ec1a54009826e00d416b914b22c21f14004879901a50d2e000915d027a31b202ec05d0f1a1e447df885324d2408202ed15f069a18e402e8fbf109e1b0c810925d21061b34332834b088a31ac69a8d391a0a43a41b89163191111162228c6d1a8643a42758c8a888b13942738c7521d2324a1a5cd1b1a2a139468b405d807618e421f8567088a42942918ccd069604dc8ae809503ca0174032821f1a1e431c64f405d869604dc04a806722ba07bc0f28223044a09841508c77194a01749374c77843e0884662434b843e317463b834b033207940ff809700c6317a662d1d903320d2c662526d8446087c02b8196a2bf0d3461e8c4922be199462382a1188a452c3e4880b24d1457e02086390446087c3438fad109e31047df8fe5088a42948b9852318ae31141a5805703390d3631c8223043e457c3438fad109e214c7df8fe50f2249b461e8c41008245cc22290a5188a148c62b8057069a06728afc65f0cc649c43c6915f24da49ae62686cd24d549c67df9268a4df10ec018526d807607e4000915d027a48ec636515f98aa457c63a52698cc6197c31c86cd24d23154626926b89ca313a934c03b0885499e34b9052a4cb34e469e87211a6d498e12f8261056d498611182210ad2076a92ec6610d0d496e13f82e4a0eb088c112862d20e9493e033915783f2))) (q (q (ReplayFast.packedGroup 6 0xf4402682e504ee09d413986a704be0ac4156862520ea18c421d863d0846345411182251182272c4f98ccd01660e34482463d819e002462284cd07960f5c02682e504ea189413b825f20ea1a9c318843b055a0ac41e884231a2a0c944f9404d819e002462284cd04460f44112863d04be194c02682a305620a14018843b18923d6468a89f3063e262a624c43b099a088c1128c491a2a2302624c3d707a2050c63f83071eb2345466582f9189118f60678c45099a33440048c45019e13346308d3707ae0f440208cc905ae45cc3e2879912ee18f269bccc919a2201e02388068c7b31fc92484e909ce0c24155863c80bb017466e4cff9a6e33fc23a848b1a6134de68f8d2508fe348a67fccff1a65345631e8cd099ff11cc6a54cc588f6121c68f4cb5806210ec2774ca582d648321b7c36f18c1327e2df85c118d60b5c7794c779a161b0c6864c6999960bec6704c53991e0be46854c4f99da0be46404c4587ae0f2c62982e5019e311430f862b0d55311600485bf09ba088c1128439009e00c21b7c2d719910d2612f804d0061068e1eb83d1044a088409384eb0611059622c84ec813332d48aa40098346026462781651a5e019c6228cc518da00241b784ed18d242f468382a5069239ea634c1a302ca02646978c4f00120dbc06783d704460f2c11284770eea34847fa82e498c742f46814c45844608946578ff5101502660d182230b7e089404c8c631fce3112631c165034613b41e583d704ce0b940678009034605941b787758c8e3ea204cc0cf0012068c0b2836f0c8e0f5c11183cb044a026423e84891a3e3fd417290791f5234d204cc1a3198a00240b2836f013231ac0338223044a1dd46318ff5101631a45e7c0950f1a3efc82e84428eeb033c32383d70796099c17286c51f5231d204cc1a30b7e13743ba809908720f2c1eb826705ca068c6628223044a2f3c018815111452f3e1e583d704ce0b9401a81a3198a059410f8059089a114c5958bcf18ee32940b4817100021f0c1344c77806a019c1a44099834600240b2836f019e0f5c1e585bf0b8202641728ef30c8e44cc63b4099806a068c662800902ca0dbc11182251fea327c68f82a5055e341468a8065012a1e343c58fbf1eda110c04c864124c9327e0d18035198a019c8228067034608941118ff5006a3314004816506de02543c68fbf054a416c22f90dd1a051dd616b82d50346033c004816506de191c3ba913318a631de7d48cfa98a7088c2df82251fcd1dd616b82230b7e08947f38cf286df31c46298d411a66331411185bf044a0dbc7f38cf686df019c23e8035069341748b44165834600241b78d4102ca1b146a94165834616fc26e800906de31c4112822308760d24130803103460f5c1e58ff505ca33dc12b82d700b232ac6298cc518e200cc10f845309d6052c6478a6f1482229403080bf12ee05943ba436f8692033c1eb83cb0c8e0dbc34b82a505ca1aaa62bcc571a46122469f4c57891a124c690436f834616fc1b784dc987b344c0fc8d2286df0894111843b0692098401881a307ae0f2c1ea8ff5093e0164172836f187a315c154834f19fe19f41088c77193e0b5c73d86c519f533fe1e88762993f087c5958bb515ae059c65481f9194131de1e583d5069e318c62e8c6703e6317e19e8aee98af0f448008762987b068c1a483cb07ae08941118ff505ca0dbc662843b04c200c402c8033187a31b46318c5d092631bc84c8c5f00c6079c8a99252987b127c2798871044a088c21d8261006201647fa803307960f5461e8e7b194e0b5c62b8d3f03ea31dc154834f1a2e0cf45338ad1022e07247e24c7798ae34fc0fa85c1197a15dc03191530e46351262bd099197a018c0f391530e76351261ec49f10e20894111843b04c200c402c8ff507960f542498c3d1f8a0aa41a78c5519ea32a468c82d703e60cf456881c9042131561e883d5200242641be4c3d893e21c411282231fea045c3628cfb18ee353416b85a314590dbe1b78c4e8693068c1a48c4f06de0d2461e81a3189e04ec67f903086df1b1462a4349834616fc26e834906de319403281a3198a088c1128ff519fe32bc63a8693812a413c853434986de31940d18c6d198a0d2411182250912124c6348c6f1fea33fc8599099195e31d462e8c5f03ce31421b7c1a3198a0d241118225006a1a4c62b8ff506de341c67684931a1242cc84c8c9f196e018c0f391530e76343a1b7c1a3198a1a4c1a48c5719fe00d4032836f1a86124c6a68c77200242640488d5b19861e2c3368367220d33fe1e583d7044a088c7fa82e503460f44275814b060e0ad41db8c4a98ef35348599099195a079c661436f87ae08940d183d104421ab41b74c57834640c21b7c30906de13ca628c06521ae429a349c1a30b7e1a4c26e4807a2e63ed489a4693834633141a483d704460f2c1128ff505ca1a4c403806518a1201e4038c519a0e1b146864807806a02543c58f6d044a088c7fa90a719f645a432182b50e7a3562349c49f09d6052c15a83b718ad0d260d18009044608946388c531a82342c34986c51aa6019409b8035091202543c6878b1f7e3db422186071072201a103c223043e015c1a482070329068e00481a319b91a4e6928ff50571068e62883d703460f2c34982e518ee13d2648cc651a1a34141b88c8298ef097c11182250876) (ReplayFast.packedGroup 6 0x34a439a8d2c9087348c67a8d19106f19148b748318c8a449a3c7c78f146205a4522478f82e205ac514469381120054004808d1996337c02882fb19521a4c1548ca08d270054004805300a2327402a8ca3006607e400084a38f1a3efc89a434b9a42329c73d8d17223634fa17dc675002a0f448008cf90ec50a6e00a800900a6088c2e082211ff60ad41dd8731074a1d1c0ec8576811b022400a800900a6014402a808b0536123404682fb1a120bf63a382b485f71234044801508de2174004805300a2015401983d707960f441ea82fb09ca139c7eb8fc505521c5c1a78c5506fa323467a8ca91a9a34640e482fd067a07cc56f42fb8912315c6538e7b21321d1c3228cbd1a2e31cc3e19126811b122466f84d3194e0234047848908de21742a78c571cf6400484c86451a8e32f40a987471a2e449c1b287c10f4e06da14dc0150012014402a8ca31a06079c14d813d02620bec69041e783ea079c691429b802a0024029805519e20144651808900660f5c1e8829b18ae0aa42738fd71a26321c7e2833d22e20d6c3c7429ba13232e403191530e7634a2044c08b19be022414d84d91062123c251834b0d25079e0f281e71a3520c614d808919be1364692848909a6350214dccdd0112337c366829b00760402349c6c31a4d0bee2738c8685371a4c366829b05f61394683806509ca13ac64581312496210a17dc6930d9a0bec14d480f89a6337a17dc80f24a20bec0308831106b04c404a48318f163db484e8c76901f03e417d46938d9a0a6c349880f02620bea407c4eb09ca1dfe0988c8a8d27022414d843b199a01443668693194e1b0c2728cac8d270a6c04486cd19be1a4c3c68fbf0efd1a4e3408095000201840fa869309d60bee36182fa8d2701848718c8a85f716fc2e092591fd10a6e0448cdf05360bec332c03b09b2334217dccdf043e089433286cd0d2604a426980f70efe0b54171880d05f639ea349c6cd24821a4a3bfc83502011a4e66f84d31a5d199666f801501ce19947df88350d9a0402332c6651022439c66a4665844a0884033806500c234146448305024d0bee3bf883085370224103ccdf09a613b2080c4d309b23482044c009011201fc0808c770012022403f810119be081c6a5829b05f600d491f42fb8012017c02680950f163db484e82fb0cca01348238d348537002402f804d18e2342c6a980350d25040604484e90012022403f8207009a040414d8d3318e2342c01a90bc8537081c0448101009a0a6c3319047006a429214dc2070d9a34ba080c8c11a82120c6974089840e002402f8025009a337c14d8653011234cc6448c6b017e350c874878b1eda1e748508d05010632ec080810305fa34d434b90530532017c2e084ef106e15ec282850121f50226004805f009a022424186632292198c2418c5b101e318241ac63908850226004805f009a337c6388c8f006a32ac04a878b1eda022466080831a160dc633788388113337c6478c71001232ac1b88d530d2e013402f8035012a1e2c3ce9033017e0a6c3298207004a022c0d088350112355c829883789de140438d87190a0a43ec080429b840e002402f804d19be32bc6a580950f1a3f9414d8d33193e20c4679429b809a32bc66f82071a964904004808b05720a6c041804d00be32bc66f82071a9602543c590330f1a3f940118cf718e2323c660917322d20dc441a8d250c86354c6ab88371aa9352e6a58483195732ac23e8d409a9734cc6a1c495091e34bc2668d1e9957120c23b84cd1a4918f664090c319f5081e004808b010e0ae40048081010e021402f804d01160af46a184e5040e18f464986c3191d18f6630878b1eda31dc421913b1aa5081e66f84cd1016352c655848f0c7a340c65c82071086328c3ea879118e532ae6a5880b18e233046858c531a4a02fc2468caa9a97323c2478c869a87022c0048087057a0204042805f002a01346a18d4b191e12546454d4b88de022c66f8d4b092a128c24b8cbd18da341c3288d3f006a02fc17c853b01fe329c3c58c729a9731c46608d0b18a6350401a80bf092632ae07f8d4b0f16081c6398caa9a870204042808700be41346388cc1191e342c6298d42a09b017c043808501021b3469bcc8b197a31b46838c61006a02fc17c8d3698c343a46304fcb9f961d52822cd0705f2322a42ac50109dd1abe42a86ae95e314a41a08af0a04b07241075021827e00227f3c5ad0bfd3f7e0cb83569bbf088c11286290c5600c26adc07509dd356681480088c4318843554d458c860d0c8894d43806a43a405f8d3781fe1e2a68ec2f903da0d848b8904f0519026e04d9134999b088c1128261010e00c2624c645008e3116826902c8693019404a41ab844608941a440ff84b21e747b6828f051a03fc30781ab0ed9230623e8d1c917f350c8538d0690ef17441f6875490973d8c210463d891e125c69144a78b0e069c65f436f90ee05ca148c83b0bd5033e387857281631204425405d83de1554230404d80123184096813718fe01d4621400981620024622804d0976318402e812d09d231fa058c009009a02dc05883d704460f2c11280cf0062097c172836f1145033e6228009009a129c06784cd017202dc25d846f112e31846688cdd19aa18e469b83cb07a20a8c1568ccb0846333403988bf07160a42026c0cf0012311426683d70796)) (q (ReplayFast.packedGroup 6 0x1364269862508da15a41c083d507a20e0c103813f09e633740768774840f18f434280a119a2335c11080b3090e257c4f18901034a32ca050c0bb04120ada046c0011886081c66f863d011a028400484d9096a0d2c0048cdf09de045c0f384a8896b088411284ef2042049a1a5ccc51a5e11d469040a19ab60236050834b19be0f5c1e884cd09a60234004807900ea0c1c25a807518fd12d603c8d1519960be404f8a7a840f0d2c66e40a1869611bc04d84b5097218f40508d330cca081c68584ef20421f2c27642078cca089411080731102323c8108207024d199603c80751a162204647463d802a012400440a18c7a028434941e7843e089433240a18142079c004469399be087c1128d590ccb0b8c07b463d9ab211bc0f384a88acf347c6818881190d12a610f822501ee0b54252863905fa4422252c6cd1a41128e68f829b1a05110e2df85c11de633b414dc07305350bf602384a885f7442c1a1911883cf04fc27741659a4204d464341019cf604d4640409b8002310a044c0470c8a40b202fc07509e9000666f800100be022404d8165020201fc27a41658da6040600484d909a6079a04dccdf0112000402f81010116026c369877505f60022080cd4f099a491204dc05f09da337c000805f099a3252046c4d30099017e0448cdf01360024040856709e610ec0468ccd19be022400084cd00be340c2468d090e82344202fc089000210ec0468ccd0136013400480850102337c1e883d7060e159c266810102ca017c1a582fd055e0edc82a850518950bf617e848d1a4e30f462842fd997e347468c4165990e320c6498c7d091a31440f68c8d0e8e321204dc00119be136421d808d199a02240458223044a026c273808118ae00c412f82fc8137000466f84d901120f4404d84e50ace315c3a090010ebd026e40784f28003023466f808907ae088c1e8822501360404000843b199a1294273830709ca49444d8803100be021426983d107ae0c1c92889af13660f5402680950f1a1e2c7b6879d02ca429c6328c83196e344431e874306f22f9a0b2c5bf0b8231d46868fe922b2330a04dc09b0003000466a409b8136023466f843b199a13643328443034604a43498cd10876333411282230062097c251803b012a1e2c7b690a709d60592349c0651995110e21d808d199a110c03280611905110e1e8843b011a33341eb83070efe089411186650062026c0448cdf09b2110c6438d0305f21a444d8444384be337c26c843b011a333401d80950f1a1e2c7df8f6d094644d42218c4f22cd199604d808919be136421d808d199a017c04280810efe159c9288665055e1d6401d80950f1a1e2c7df8f6d08861a4c3038735051e34423acccb91a06349c689866920a11a4e01d84430c0e19041478d0e8acf008c33a843b0c8e159a332c77f02ca1b1469088bf0076492a0b2ccfb02ca349a251cced1a06059601c84a2813702340008009009a026c02f80251a5e333404280811a6d026e0048023004a01340468cdf0112191c04583d707a2059404d8675199a0204183814b14f649442b3c6970d25026e00480010112337c369809a82cb40c4004805f009a0004044849f18d600d404a878b1eda026c42a807f00fa341465d8d3d0eb242e469c409b8d8a34d2000c08919be019c04d8035006e04040b2804d101632bc62e8c6d21660abc6378c6703f200043c59033215631e43628c750eb231ea0b2ccdf0cca026a080c4cd09a6202a04dccdf0ace134c0b2856708b2337c04486470d2e1aac26984d905aa0b8c076877109de1f2c41c813d1a0e026c080483980ce312463147cb844a0884182807f024d1dfe09e877e8ee3019c73d8cf1027a2f3a31ec0bf0ee1159e004808919be1b4c0b28cdf011200243698067009a02543c58f6d099a1f2c41c8067012a1e2c81982a50c7a1e347f28fbf08b20aa46209137188e1cec3918c4d187e45cc2b38d2290731164648925122d51f2e033804d012a1e2c7b6800900fe33848538cca8da7008c01286470d2e19c4349c63107a20f542e087070ebe1cd436c44a988863ed481642fb8e8e0b8c15a420785e20a6a046c0150012023417d820686971d0467542fb99be022400a82fb00110a6e337887a83cf079c23b84891a5d079e68f847d1a41023600a800900aa02240458cdf07ae0f4433a808d050e0a6c0f39001213212a467c83090696335c2448cd086970f541e88287070631a46738cb306ce2f9a0f3c0650cea014c02880550066006c00a801d19be191c62b81e706963274653813d0947128c04a434b80aa315c032803306961e343c58fbf1eda429c221805319be191417d8cfa86970254872813d1a7d0bee323869701e61aaa0f3cc5700ca337c6518cf11a42348c0f3813d21ca31448a9878b1a4e34a47b686970c621b4c695866d107213ac643408d81120054004805300a201541eb83cb07a216fc1ea85c1011a332c17d84a51ff6139c7eb8fc505521c5c1a78c550aee15140e48693069633c46898c3d18bd1a4e00a800900a2326a1a5c34b108604c4646434b83ea1f2a17dcccb011a022400a800900a6014402a8cdf05f61a4c09e82a906951a4e66f8089002a0024029808d19960bec02a80330d260aa442181f500021e347df8fe51182344c8a08cee91830054004805500a600cc4608cf1221633f2460c831226e) (ReplayFast.packedGroup 6 0x3d943d885d1096a1d54064869f1f2d33c635d8cf09a7b3d943d88f811eee057c36d8cfe9a73060c8db4d378b8a3dea69ac3f505021bc41a84d33837e4122697c1211ed134b607a82329a570a0437883549a531c4465a4d2783724682090c12120f534960648ffe9a4317443aa41238812091208ec1230239347e111832b1f05345e2e883ed1a2e08b268ec31d17e933de34686f10e99047e08f8cf69a3709fc0c383549a33063490c4c9d81f6102464e4d179f423dda68ac0ef0061344e0bd818d0061343e1fb906c9a1b02e40d082109a1710042018b7c9a1317647c6429f853e01fc7b44c758b3e31d2681c6f10d1a340a683c0c909693416348874c9a070a043548c8099ff09cc1aa4cfd8b8a3e32666c3d307920f5c6664cfb961e06c45664cf987a60f241a84cf7823200c267ac24f1f1e077a5c7cafb1852069c5c74cf3865a1b624ccc995133218c2678c41b024a3f42677c70f200533b619580308e931bc43a44ce387ea3e0c7cc832d0c6132e62ec8cb899c3062c65b4cdf82f600c2666cf991dfa0f62665c40307fe2e3a664c319063e2ec2662c05320f9330e20083ff17d9330620d8fd098f30cb41ec435798f20d5a65ec84b202532ee01381de8dab1b543184cb98892136a65bc4490b52152265ac41d0ec532be0c8823a995b1ae431849b38bb626ca655c2cd0d3932a628084de994f03cc0184ca58e224362651c3ff1f2932863ff8420993f3dbc8754c9d8bc6091264ac4030489324e2809016992314042704c8f81f6069411f4c8d882a0f6261fc3f7187d322e0d885e3048532261fa819101ea08ea643c18b0a91321613d82be819b17440664c8386520a4c1bd4c818896196a63ecf870ba23e840664c7987a60bb238ac70b0e2a18c263bc3f71ea131d6232857898e7010c8a94c7180ca3472637c3e3246531b6032915698d712049274c69808e3c12633c47b204d0b7623a82dc98cb005c7bc48bf8bb622fa0d1ca7b0345017e321805e98c7105c8f14c6187ce329262fc51d23f9317628a91f698b7043c9054c57806e31ca62ac3e5230d314e1fa919698a3010c8aa4c4f808a445a10dc06b2161055610d8154858f096c16344c9886a13223e6c1e90f9912d61f684b4895717542554c4d808e44d2624c07322d5311e2e691bc98830fe48bc4c3f8bb6460261ec05922092f3e2078f689003087c4004aa387e608da1a5c653069529ee21d8ccc90e3021c4384a2980b642024f1c40f24410a5e20d86b9052e3e924d9cf510472030c7ea49b187da17443d88f65045a464c7bb49af8b9a05a41f6822c92bf0a4c83b49018a0613ca460c419024a092a45fc1910de6151a455d0d109b921ee07491e0908703ac8fd4399882a0ca40e0839910731c441be480f8bbe172c2f6480b8baa140c2fe47cb86520fd48db477fa00e090a1b7c0bf007a0dba3b8c5e3034e090a3acc5850be11b4e08a8f688d27104c8ba4671883a1d7a332c6f3234918f60e0841506f118961e983c704e60b9a2b3c309061a030c8c744b987ea12e226ac3f5076209cc25cd185232d12d62e8822e895b1adc386875c8957140c27044a9845e1edc4448754894f1c3c3ae44a580b241fc32844a38bba08e2221c6b10c610e0638690c08697014c171828485fb170c26584f285f713542e142079f7e3f9486d41e7a152192c0d5c1652071068e325849f010e432c42e81658bb23fca080c07702ae07f40ef405f868609ba001c449098d00060008c430006017c046c0752041017e66f808d0006017c04f863d044616fc112800909a613642ff8101087633340188cd719a20f441eb8307090a323468482f909f226f2080c1011a6234bc2428d1e8203040469184791a41040623984711a7d029e6688cdb08e6335202fc0030c7a337c1118225013e002426980b7196a31fc1e88261246226c417c8cca800718f466f8223044a017c00484d309b2000c130803108760aac17e40038c7a089410f805f001203dc16a8cdf09b2079c001846f0442029c83481a305e2110c17d84a2814f017c004863d19be079c001846f09b2089410f80f705aa134c1eb822307a20c1c0538101189e22a445580308203000c2378cdf0c7a017c00484d309b2089410f80f705aa081c17d84ad094a3492053c16505f6040202fc0a7000702340018009009a0f4403c83d700ea0c1c0d5805f00f6170403b857519be0884629834b0702028c5514381996e0be463e434b99fe1334822847b092234c20d5c07b0b8201dc2ba822114f629fc52a80a3094e28ba02fc0030012337c369807b00bd000e31e808d19be170426981e709b206ac312807b00f201d403b85750006081c67f867109e9081e112821f01ee0b5417d85668357337c31e84d903ce134c0d5820701760bf421d8ccd07760ada17eccdf044a087c07b82d503ce023467f84a919ee349417dc64505f9081e66f84d3205106ae31e8cdf09b2079c269808d0356081c36984ec840f023466f863d09a6079c26c821f03560acc155822307960f442df83d50b82088405d8ceb0e6a1ca42a183510ae60dec0ce81e3041d06ae31e83d10b8201ec23680bb0e1e15dc3af81fd0e6a336c6688cd71992326c67184850137191402382fa811b023404d863d00f612ac312846d0356168c05d41ab8136023403d84ab087618f46668225044600c40d5800919be)))) (q (q (q (ReplayFast.packedGroup 6 0x45d614991be9df3071414e837e99f734747e38ef922e92e3e67d8b8ea1c7101c8714fb59f6a20c262ec5db18b9493e04b87c32059492e1d2829321f21a4a86ed24921613be61f98ef899f7437467d4d578762355a0c0c5db0a8903be07781810465401e20e9007061e077a924c0270042049a36acf8d0daa170a923c3af04f202b415a52458d1e02b413e82ba86db0c9c203836ca4830eec10951d7842e086459042358bba060411a430383760c0a1d4c3a923ad34b61fc8d2ca47f1764648523b881e093a8c7c167231d0d1e1ee8346846b03c411a523397c60e1c5f6523187c61d52904c7090a3615ca69fc1211a7e00c28e1c16b2411438e3de87e31fad3bd61f98ef49faf0c9c1c48fd69a5f186432990b89003087c7cc85dd10023e3c6974d1da1c6470c68e9231064a32940268c1116a62e5c61086bb080e0c9c20d8cef1f4a30d41438c8b03621eec3de913b0fc60da23fcc32707fe445c3fc836aa463438c6788d1ca4333d8c88b520d874618f28fec3a506f547de89d87baa27339d47c0d1391f01478e101824e9a3b0c948e18d1ca3bb038417651d9882e1b5c3588762a2d71c3c8b551c78e221d8a214c4110851470e871918b87e2462a38ac69f05d11b5e31887150d6e1d8a19ac6d70a3a0cd28dec33106f546ee14984131f4946de28f86d8a3531cac39b86d89bcf379c09d813d1ac9433686682b49bcf379c09b8daea34b0ccc1ec4fa78dca17340b58fa680071a442d38002a347102c8dd51a1874a0fc48ee51978bb2457e7c08f7702be457a8c9cd5505d9463e0b58b5ca30f44cc7d08c46a30b0e343ec8c54a30309d405682be994344ec650517989d2092a8bac3251a393e762078f9ca2df0cbc1be516b8b2e428a214c3f10851459e38f90d8a2b302e41084857890219bc42b4ef3882e3bca871d0e306462cc28aad1590d25438e87191cf22a9457e36d909ca2ab31f48aa4f5b85260e7420587670e223d6a8acc3d312bd455e20b8711201d07ee0fd87b2a2770fb489d4303865e257a062c3030189455618e8bb0a2a71d9c8e85149853a0c1a8a3c6e920c1450634f84dea2771ec47b28f8106823dda89cc3431eed44d6377874ea2670f942e781710459449e2e88171238d44663fb911787fe108242dc3ed0ba21ec47b2885a9917101c645485b896a216c3aa51138f6208b2885c7b30fba0d121b6c1b10bc60db48d18242a2131bbc3184e0d8ba20fb470684b4a20f10f421c85429eaf014c028834e85171764271404d87620134871828b08363d5a882c1dd1c8143ee27984f50a0219f2874c2cf01be031a872c64d0c920d52871c32506462f3286ec1a9034a2e8a86dc4491f9d193e32786aaa1af098c1308308a18f047486350d18ca61aaa656c6b51959432628a85950bb211242a150c7861648ac14e8030a1870144029835485170ec414540c5818a451a68cc5dd07ee3462860c51d0b8534be7c68d2e8f5b1ef40fdc7ad03f5337e4008cdf18ed42fe36d815f241142ee10f85dd1f19343e3798d0ea16f02140ef5021882a4082646c3291919332666490b717e93ea63278fa8a1730adc15f80791fb942de18c83151799414e3298fa885170a2c0268cc88517414c68e428985160a248e150b180fa0762852c767200d414e1f79052a13b165c7b350538822414a82ec41107553df67be8f769f07176426d4c638652318a3b9c773012d38363db91388fb31f64210477f8bc61dfa6f9c2c905cd323e2e78c8e9a7f06fc1264d158b9e0f84647c16904591d5e00e802f032d0136026841b07620c940268411083a105c61083cd07ea09cc629834f0db6323c192804d08220f3c1fa818b030634546198b530f6e17341f688890eae1a7c1734d3d8242093268ac15f03062d4c503c3ed1f0112a670683651be50eb628d87090dd633ca026c3b1213a0c941d68a03140e4174254829d009912a682e86bb064a41741d6909d05920c342548b971842101c6778c350bc634f2254ca03140e08847c182951a2a12a45a94d3d972e03e412287bb1a7e34f284ed05d0d763e92840ce9506c63aa283ec5a30af13e7e23a8da2875b0eb47cf507b89d615e269fc3ed1a7d3e7e7cf905ca0f30ca41bc505d8762417268ac3d30656345283ac24f00fa3da2836c3f5031a03bc11946258242092a254c27307ea0fb42548c53069e1b6c0af8f771f423e02254c5d107da0f4c3128f930d3e12a2831c46509d9417619283f508463472644c5db191141562758ec2a0a71d9c21344ad8a42170a221c4ad08861d82828ced31daa1af4768504d82be08426acc24f1ab23da213fc3f504fe06341a7504983da36ca822c3290e220dea647c32517ea2e5c2048b03191e1eec6538d3d8f6a2d4a653c3ed1a7901367c28d1f044a329c026501f80fa407a81cc281097134567c980dd1a2940a603c90c8a04f012c1aa502183a246a2359c41b0d65401e3888670a00310647c14fe981ea0b927ebc1a506d93de60d0824e995f176c6574f0587fe0e2c210429f883a0a7a77ec3e30ea53bce38f87629ab7458c2764ce38de6062c1aa46b38d721acc6714d59837204826abc6f104f60d526aac4e319224512168c2d10d39354e358869c9a9f119425f4d4d825e3b3a6a5c07500fa0832278c46509e1351e0d083789a8716f42714ced84ca33b2254c0c9095135067d084b49a7f) (ReplayFast.packedGroup 6 0x244006846f09ce19cc00a84e508da15b417e421d801a139c237867d099e4b64391872f0e5237a46f68c7b1b9637040f381f100d2359410e8de3054a068c6f08059026231cc6e2421d899e1cbc3948de925b211bc006867d1b9607c463d87231bda0d84048803300b620b46f040918d1e1c8c339872921961334265907f213a3fec01184e50da9003626792d90e621c8c39787290122087415884cd05d200346f68de51bc237ac6f1833f0c8619bc16c826b0f823db4624821b1b82050c215831b063a29aa006c68f08de087402790cb099e133415882e90e521cbc39192d9012200347888ef11e1e0cfc01f82d704da1f143e387990fd225dc7088075028602ec0f28ce307260c94533400d843a0ac4027846f25b21cbc3948d6b001940be70b81f11bf135ae0f28e871d863b6c01f82d70cde07c43e88e511c0e01dc0a180ba801b08741588729001a00fc743400d8d1e11bc10e804f21961ca439192d91ad63bac291833f226e1f1c3f488650f461f143cc87c11eda3b0c1c9807318920c640064d6b85621ca4743421d843a35aa77dce1709d23d1a006c00d051e181c6dcc60d0dcd00361c7835f06ba0bcc006421d8e521cbc76d84811d8500361c983e30626034c06a821d001a17443f581730f5e08b26b5c7291b151f4610d89770f321f42048c4cf05560a9477d92eb099a02446c581f91db502466b58039226e1f143e487990f2236e424080671bd204dc0484db98072379409b82d71b6f40bc0484d6b9aca36dc13682d7007e1f14416879906b625dc6b591630d7e36e2975cf491b76120479c52e9a5d24bac79a847d1e794bae24084931e614ba66d98daf08f236a2973d2e71b6607dc6b752e783f207cc71e4efb9b1a3bfc2408efaa247448c7988f1d090a3cd2972c48d00763c346388e70a5c73c742468f34a5c3385c2468e14a5bf4b7c6d08db3090a36ba96fd2df0926123479152df9e4e122479e52dd807220b2967d2cf1b6611dc79352cf88e612046d05123a2463c9c2388f3ca247116423c91228ec34b3c77f46d58bb21b5434e83cf0ec1437e01a90dea5b700e404a52d98e521cc475450598cde4162891cf2308e63cc2789cf131e563bdc7338f0703e20d8419f838ea0af1b9c306912284df415c1374e37868638da96bc57f101d45fe2ea917ea5ab17642a1427184e2111a6cbcd9703f212347894d979b42365c23981f11b5219f46bc52d381da0ba2968c47703da3cd433e8e70a59f3bec2398ef69ecf069420392888b27174c2c98f6686af0fd41398356a59b17442f488291eed41c62d79070a59720f48a0c7b11eca12d443b80c922814b26503904b04854b1e62a904b0ee14b1620c8879049e06e408f522fa01a17c28e2c22102c946de62386e5238941161f2822c9a4f0e6c8224c6b807231aa632c21f18c9091e203824686070e8c181417982f2349a02fc04300bd1ad61f2922e86670ccc8db42d18d6a0b421ebc3d700021a7c1e582eaa58700e473d4567a1ae159a07fc06901fd3f2e2e48fcaa5834b04615858b15f94b062c7858915fd4ad61f092b4a34b088c8d2527f87fe49fa324c649207136fe2b48dbea57f192c24f90ca9b3b36742438db0a57b0d447b8834ea5770f141be52b987b61d5295bd2b7142215fc5064ce38766338a95bc5830b12286a95ac7d9045d447e0bb911ea56717242f652a788061dc27afc9b1096a0f4c7af5035880640d2830c0fb024536fe042846c8f731ee42f74dbd8bc21ebc3d88f61107a359e12281350bdd357e6af8d67026e36f26b4cd611ad204dc6df4cbba54e32ea6ffd0611ace04f46ff4d61825a04c46b052b1879a0f141a852af82b2065a954c25f25514ab62d884c4995f0fdc657510f8a32443a376c32d0dd93c7e2478f1e991b0884646528381e64a0c26f4cbb997628da955c3e1045d4aa613182e6a54f163c2c48a38a54b019c16e52a38d3e000288fc51d223d4a86324864d06a14a7e32590caa53b09cc1d882bea53709e402c8354a5334a6457f858518614a662c5857f16014a5e7e282baa507016c94144ad86560cb4256529587c6490a949c1a1251143be12f90eea517097c94540e781ce00c2887c32b221d447e195911ea42b178490a8240a0c304c409a8d808ddb1bb48304127802e00540935291996a107433e824ea51b0f143b1528b84c20ad2796cf2d1e76120c6d54dd3870a108238dc4170e3646f26afc131025a357a097d28b025e4a346e9528f83624a22946c12b1b0104be09781331abd1ee63dc8242a51737fc6de81391acd4a262f0921504853a0e1948e82a50f177c2f6528387ea015402c8356a4fb49f49415285a50a374c09b8d80a50b04ec09e8d5ea0f301f403f9078a5072d9c5ba831514b54a061e68762894703ac251527f871631ba93ed27d16c20c64529527d86260c7c52a527b8bc2091293cc5e1080649de2f792758f720912939c84b048949c62049256a42f17842019216a4df1fcc2f84cbb8b162a8224cc58f011e13ec24c455b8bbe156a00fc01f197549ae059814709d20542911d1332096322a884c11524450bfe204821905fd091e2f181b1048d1ba63749108a4d303b42828ffea4cb10543695261822a21e292fc3c50ebd496620487709a430fb43d88f65096a34840648714a4a7103c36942ff9ec21f843f5823f05fe0da2928cfa11f0d)) (q (ReplayFast.packedGroup 6 0x23140b28a07063228340b489f313c62412658c5e10a06285264bc43b188a175450a85e112c613bc1288115136a0c74462498b8ba2325c27b898b198e17d450a85ed259a32c441e85d90f6228342958a068beb17d47c64cc789ee16fc6588a150bf633aa658c5d1087210f42f692cd107a1b6c3d88a0702be14ac2a58a0c9317262c64bc5d1087231142ea8a15259617b24c5c98b142a17ec578498b89ee0fb421c85f1259a20ec41e86db1ec21ec47b28a07096a21dc0af80c90d3e0a2c5069187191e272c48285a30766284464b896319162794194835307ea0b6c4c54c9787da13dc2f8883d0f6210e47b288770d3e12d4064828b141a323c482918713960ecc74b8eb71ee61cac4f28eb506c63a2465a916310f131ee21c8eae98b3148c2e488630b164adc41e89050bde178491a81c312c5311621c922909ba1a7c603c0c90a4f350443b45258a4a149c68b4af188723ada570c439087a17642a18f8309ba1b6c34f80c91c19218e7b287b108723ddc50386db02be14a42a48a0c801318fc004456d9cf64b0c89b4045808a19147da844684df190c023826f0ad921860308133092a0252405c063101520b603380391889202e01c81ed012d1fa61f586a50b921d523f3c3f313651eb63d68ed11d8a11ec75d45538aa639142ab8ec08aa715542a98e4e8c1718fc30547e58b5615223d6c7ad1d8e11fc75c47ad892211e475e47a787da3e5443b476180da439a080c35b0a9e0402381c067006e07cc04b400f90be218c4248799001e034a22ec45d012d1b5638985728ce70c7451a460d8cde086c7b780888c170b6481645fd8c7211d4841459387e608ca2b6c5250c821b9a2acc5530cd61c0a29bc0710ab2118a22bcff310e10f2e8069116872713fc07d839287570fac3528fca872717842e4927687231fdc3fe87b11eca1fcc1c7c19f1eed0c2e20e83aa84e305a45038fbb25ad01be208900e8067069480983890f590036322827080130b6492740058e52001400482ab1d290026004846f25b21cc43978729001a365c79392d11b650036394872f0012003496792e31b510036394872325b20024002872f259e4b7c00684e71b1600ec24692e11e923c348b882a50f1a3bfc7f29136801b3cac7838da11e3a0a942738ef71c2a00e48b887c3226d001639480091d6e1ca4397872325b200243988005001a11bc23980330cfa3b0a019c7290e5e1c8c96c80090e620014006848d00de00cc1588d8a81230c9453b406f8e521cbc39192d900121cc4002800d08e612341438f391e8a39cc6dd84e706c201bc0f890a91c32139438b82f906160a3457087d301661fa453b8325072100ce394872f0e464b640048731000a0034239852500661d84735833f071d00ce394872f0e464b640048731000a00342928641091a00cc023833f226e0e3c3e087c71cde3db443284e70dce37e4306821a80671ca4397872325b200243988005050e396c6808e7b1b1a0d8427390a91c16139438b82f9061605945f4400d850e11bc7938f491e7a00349678db31e6a19f427392e525c100361588eff008e44dc3e08f6d001a19f479a866f00e6086c8538efa801b44dc3e08f6d1ce220cc1b0806f1e6a20b414684e705f240ba002c46f09ee4b7c89182b1055642a433e854f001a00147938f491dfe39c4023836100de44dc3e08f6d214e0a347a382f909d6385a002c4851e563bdc7898e670fca0d8403781f10f4e0014416400d9e0e1214786400988de4b6439887230e5e1ca4004800d079600cc7a48f0d05560a949748db31dfe19f404881a303da04f4031805918e638f2019c3cb08de11e42498457006614dc33e809103e20e4a29bc2b1054a363a22bd2e905563c221c9c393055634440f34393892611bc6c78d8d10e2068c19f929b00b20e4c6b782110b2641921e5c46f1e7a3d1478582ab054a4ba46d792c31cf619f40d181f9226e024402a87c900c6379c8a7400d80121ca40068ece871f07c410e400d8e521cbc76d8729001a11e4761400d80121c8c3978729006600341c78d491aa2340424982b118b10e3e394872f0e460024019800d08de19f404892d903ce0f2c6d98eff03da4514291821d06820e3c71e43cb8e521cbc391800900660034237867d01224b640f883cb092639ec8a28523043a0d041c78e3a8797079c394872f0e460024019800d08de19f404892d91b1a4514291821d068235bc1c7c53708ad08761b0838f0fca08747b6860a80673d247a28d5d0926079c6dd400da5b21ca4397800908de19f404883610d1e0cfc321800d0796079c01990cb0a4608741c781f1209108763f387e510c23db482b40919cde39c4663849303ce35e2006c7230e621a3c237828704ce4b6404883610019024694d835506a2432c29b83d51fdd003696c833f08de19f4004868f0e621cbc394800d215200cc865880b012208741c9907f07aa0f441bc4393a5ce084427c8af2843b3cf46d781f125b902466038c0909f2160c79e400da5b20cfc004846f0d1e1c8c39787290e2e15b400681e70066432c83f90d2806700cc02c92e7105900362df8d490bfa13e46044009843a0034273846f0cfa133c96c87310e461cbc3948091198e325c1c981a31a2219cc62c807b001119ce01a8c708727354466381f11aba16fc2e0929b00b2013c1088cb10a8e2bc2048c46f001a) (ReplayFast.packedGroup 6 0x215405a862d022e24ec07c88db123624942c59270814f175402080a702c2140c10182050b5a4722102c0a7126a175c4cc85fe8407029c0b0843d0c0a16b449a85d70b85058610f89350a1616fc7f340a7887610e40534041887610e41208041014f058410180a719aa11c42fa4203840610f410282090bee170a104c43b000a1eb2102c43d0bf2170a101c16108763b0c3e984730bea3b6a0b0c90b087610e475b8eab19a211e44cc8eae808310e4020843b1d5609044f180051d6211fc10285f1107a1ec450384831afa3abc2378ead04de3d9443b8f770db605841048e970406390c3e68e890682057c1518d2106aa0b6c4bf41618d3e00f40af80c9087210ec755842f004a007405d81431bf60b6c03680bf0c1a095c3bd816302c223c41ab88e684af096412b8558840b09bc020843908763aac12089e3000a3ac42418d7d1d5a10bc448820510c6050c6fd806d017e02cc48a860d0a7a389401e923c8a7b090421c804108763aac0028eb1090635f423f8eaf040a218c059826f0192089c3ab853d0a9518363ea87c92142452c2acce89054639da102c041087210ec7558241000a3ac423f8eaf090635f41138337230e288410285591c490816017801d040a06522acc1670b562452137c041087210ec755824113c60014758847f1d5e120c6be8ead08de009400e84b51b9e1ec43db8145107a222486780bb0be23ddc712820910c60d0474b40418482278c002846f004a09bc23b847308ea3b1c7688d850ab23a7c02080c9028a12d486787b10f6e38b441e88890be23ddc1a0886280830904137847513c600142378ec708e63b4423b8d850ab23a7c012801d1bae010432090cf205602ec7168e4b03ca054c306883d0be2188c46a460d998e44ec404860c8c830904137847513c600142828ec68c1b3d946638f770c82111a2acc025003a082405d814502860ab41538dd71c0639fc74882d70c1909be120846f0876278c75c80051d7a3b0c2478d7f09163aec21d872b0e8a1cdc7608e991d7e1b443308639044e10ec1378e7905463a2c2ac843b004a0074867902b1c4e1f347224559887605140a18dd1111637f2137c43b005e0074023833f226e1f1c432886f0dce3bbc7134005887615645138ec30e6a00143a087431d7e3b0475d8e990da212346bf82b11cf20cfc1374a278ab211dc2398a271db6362c002873b0e8e3bb47758ea905620aac7438e952102011c85a8f6f226d289e2ac847308ee001439a87410e86360c76b8ed91d3a19ac15882ab1cfa3a3c023807306c6327c89b4559887610e475b8eab0e6a00143a087431d663ad47578e970da219ac2408d7d05563a2403983630ab243aa4f1c241087610e43e989690e82278c75584791d5d278e24284711d7525a621d843912d23aac23d8eb092d311c42438ebc8fa710ec21c8eb708e23b0a2acc7d3105e15623c2c48f1f3d188e1138d1c8a9710e421e85d90a96138c0af869f0c3b325c50345a784b609743bb4525934e252c3b38c8b061e26ea1c9c4090725130e3c286ce8483090430e896913c6130c2d38a21230e14944318a270c462884113843b005e007421c84bf016a24540cb81691c71289e26189e30b4e187412082270c46289c71485b10ead289e51081690b622452311c9e30b4e130c510918710c6141c12045f58bea335c4cc8ece8b4f188c12044c38482169c2614a1b8872176428684dc898710e421e8fcf13e6130a067c43b087a033a4f1c9690c3a09042e889e30be217bc2be85250bbe286c2808ae0943715f421d843d019e286a4f1c241087220f43d88f65096a21dc064869f195118b6283862c92d3090428089688987176488340b9887610e434880b90985242e4858af1087217e46688f8c93b7057c50349698c3a242e21c8eac8c47142c485461d84820fb42e889db0c3a188c2be859f0b5a16c42d38a27122a28842898968933317dc7c6462d887618b24b4cc8f02d2232e3d988210a5d18b608a84ee8c47276c2be85d10c4620f42cf88128c4713dc21c91408c3b09044ed84f70ba210e430e862d0c464b2c2be84f7087617b440985e10b2a25a4277811509fe232a316c4f71215188e51085d91889187612089db0afa13dc1f685d10c52188c30e862d0872461c663883d13c6167c2d8881310c6245464787b7111221dc34f91210d4a2662409c8130bd9278e2d689db89ee10e421d86910979242e2ea8c4490c7235402689da9027177c2f084f7087625b4277811509fe23422fdc8131436162c27f85fb121d204e2bf8585121613fc2fdc0b5102509066588a150482231427f8cb1142a278c2e8843b087a17ec2f785df019e28422fdc9e3087220f43d88f6510c6281c7bb815f0db615245068cc718f509066588a1513c617441208a0d0bf6218c41e8c590bde13dc5704c979f4221da62cc5e124c2258a2fdcc97107a17642fd4241996228544f185d1087209047578cc7107a3162663c7b11eca281c2958f76992f32c450a85d118b317c42f684f7192d09062918cb1142a278c21d843d10c6162c95b8c590f76241427b85e709de15d488480f9034209044b14cb18baa140c62249f38db6057c68b49e38afa262a2fdc439087a1ec47b28a071eee057c36d854a8beb17ec67585f49317262c64b84f71962258c11085f5142a177c2f88a11107a094428287b1136a))) (q (q (ReplayFast.packedGroup 6 0xae00e841d017210ec21e870f0af6075485d82d30082095c495401d817200bc01280fb0aaa007401581d9114e10bc148820511fd0a4621785e108760a447b087f50a0a13bc08b84bf0872278418d89a6897f271c18d89a088730e2444b83dd222d10be470895712a225741c483dd222e1fdc3d886b52176246a102c8f711e2243c101c38707ba4864645402b8056481a067d2a71ec6490a015c555194a033c2f280b9005e009401581db0e22105c07d843b0872081410187450e820df41ea8d09101216ca101c005040624140d38a10840b17842aa8ca5017200bc012802b03b61c4420b80fb087608147b0883b085e00142db85c90bde17ec27b84ef097e149448244bf89ee10ec21c84bf027e286a2dbccbf19fa17b2217c57d0e8a17b41be85c507aa3e32102c5e11e9a090c20489ac819f252c18d895c8057033c3a0859f01f642ec2ac850512d210ec21c8ead1d7211d4763401d817203ec0178025003a00ac1e283f7040a1c441cd87ad1ff2076c06790150b2e167c3a08737032e15641aa8969054614144cc4205817200ac1fb82d3005e00940ec88a7040a2272169c04111b500ae05c85b70056081402090bb11b500ae314802f004a00ac20b871107361eb47fc832903b6033c2cb873706a60d4493682d31d05081605c80fb087600bc012843903b2229c21782050e82204c3de8e451c8611d47254813887610e428384c109de04fc6e38e451c86392c6338e46840b10ec21c80050f7a141c25f84ef011a08147c647bd93ca258c4098a108b6f0ec42aa80b9005e00943de8417083607642db88a7887610f4387857a913b10bc728489792ba28044f088138b0a1f8e2e48f668f7b0c3c7e38025017200bc0ed87ad0aaa16de2db842f005e00940ed8e508b6f23fc18d88ea885f10bc4f681a712ad0a468098291080627822aac025017200bc3b38411061e076c8ab855511c2255c2178e508aab1d9c7e3915708220c3c05c85b70aaa101c47345b7921e23dc2afc1b11ca115562f0806f0df21d9c208830f05221ef47b087e30f0620ec1d485550b0a069c2af85b70bd915564f68fd713a914962c28a108523404c3b889ec81f702e44f185e1113a288440984110ece40248ab806f061e13a437c8525081203ec44b88b711a2404c0d285850efe3d842db82908a4b204c03786f90ece3f1c208830f22ae22744f185e10172149447589bb134e3d842c281a7080e20ec2f585b70efd03ee44e85e101f610241228f611076009401781d9087631fc6fe8df11f1a17142f58555121e10bc4f64813913a204c2a5489d89ee2882409c9e30bc20c9402083ab113a1ed445345258822481c7e385248797204c2f840b9879602e2446c411139514de3b383b487970f2c44692610a6e22342d884f90afa262c49a45378b5625fc1e5857d127e10ec28284ed09de1aec07c85370bbe17ac41d8f61136a322c12284090806269c8ab89ac8a6f25b44dd85e1081249d42f543cb8b6216ac49f8a15118a42ec4bf83cb0bbe15f429b85ea92ff172c2e3893a8a6f42ec41d8f6113c6322c4bf8536944310ec012802b207a13b24f1d0bb136b010448d497f90763d844bf8c9d12ae455c18c895c92ff25fc39587111f8e269a4bfd0d900de0c944d648c58b6221e451084e913c6285420e91e312fe2314092831d1369288680c872b1969285627f84f9118925fe21d843912fe484c23a8a0d8906366a4f1c7410e5e19c24e5c76723cd266621d84391d723ab423b8d8092ff10ec21c8f190f0a3cba4a2d007049d24fe2d180ce9263401c8494925a01a108248ac2211f19242e20e830e91cf10244d348d588124b1a448c6f30b56321a298d133233a14c2446c4390bba03ac901486f81d632ba431c04121762512424c1a51c3520e628281509013141c926442587ee08ee2ee80eb04750e561ca84248dc30fbc37047d3883a48823dcc5dd23dd1eb6194841710711d5e74c8d7b09063a7a370c329072a0d4a36ec3e31e090de6194839508160de2335c40f23a519061d88cfe8c5b3eec2f8462388723adc017801d032e010449d852b1c6917e627f85ee8a97152c0208931043e3e320c0ced71d3a0cfc73e40b98c5a02e400285f8817302e40538005087210f450a8041019e24d40c085c90c46283431ac83d1eca311a2fdc0050c4610ec21c85ed0bde13dc2fd84be8c5b440c0208005017224d22fdc5fb256d188e50892b7250d0b4e139829305a5183620b8d268bf302e44e545f783423d322a5c5dd0a9517d62ea91c88ab3010449a454b808224c229bc041113906060c28180800b14dc2ac847f0a9610e40028eb08ab310e42a5843b1d55152e29b8473091610ec0028ebc8a7b175c30045378a6e001476845378a6e10e423a8eae8a6f10ec75d450b8cd614da217c1a5035225b2006c04700190f2e020893e85373abc75d84771b0509be2f084070f71095e18780cf0ece15f42cf8931126a13e41c583e3079617c2120d0ad1d4d08262d885230e8210e41048eb10a56090471642098b620824291843b08723aac2958e27048317743ab42098cc61b74370846f008210bc35085dd111a21244268634840b17740b04203887610e428380b7097d05862808041014e25140b0843b087212fc25e843b1d7211bc05b889d063a0a6c1558e8c82c3171421d843909ee13fc25f889d0bb2) (ReplayFast.packedGroup 6 0x18ac30f826104be1aac0c0926305720e9405b832112f5260616c8dcc92f726044c491170b1e13e4917418184be1a444bd8a151d5239d416c87411312163c0c04a1584be1d0c3a38e871db60b642c7898892f73b943a18ea0900b0c844bd423f847e0efc7d3473d864e3e9a37bc26104ca105c8fe4541a2a6150493187350e463aa44988c9f11e5150639c873d0e7e1504317d15311451506130825f057215040a28ee10d9a3b3a2a0c61f0c5e1bdc291825f100a15047438ddd1dc23b6c75b82d718d127762f09012937b172477e49919efa1082466c22111991f661f087d91a2926364ca83131379106620183ff12a5044e13082630832044a4b7c3dd07be25ea17fc9d713de2444665896f07ba0f2c1938559034a1fd4511870f05fe43644de49758b16258a466c41d1f3117d646685f5120d233657888cd1399228e4ba83250642228a4bac8bb06462612479ca1511e524de4c288e307162602479c9c113ba0e344794931926225d419089a892630c5c18d8984918f0fac35284f91f95218e2f090608227044c183484984c609941f892a925460f622fac8ed02e2235a2ebc0fb0b5b1dac8e840fb98f6006c01680fb0bae066c3dc8c7b01f616b42fa45d781f616b463d85d70beb17d444945d781f6175c84840fb98f6187c00d802d0c5e065446386f71732212449389cd02d2218c07d4849909205ac466c167126d2126011802d1c621b943b29207126207644f3884912c9231e2e985a5239117d62eb801b005a31ec2fa85a503363d441fc859b0afa231c4bd898d040a2642463c6a50f7222b44638c611199218e3b289308537218c14d45ad8252180c2fa8c7b0036008c3a285ad0e8202ec87746038a0617543014b9998f62e644834931804600b44984cb18baa1382656c7b11eca44ec89c4ca9870e316264fc26104ca3f8a64bc3bb2359321e1dd8c7f81664a2a63dc5af0be9319e2d791b298b3348488c49518f623d944a84c4584c2006c011825f219a498a50dc76512150e0e193912683ab0984132841503aa1c5c1c1499d874a341211fca1b188d03ee3b28b990c3e18bc29186f7005a006c0ca823f01f6249a11fc261004600b462289c3129a345420187af1ec2481c4e081d9034a387411f82f91f8e2672622c6e50c3e18bc29186f71c7d2e66476918711ad2bc60b4816b124d15360e4854c95c3178c13082651916090c6a389c0944f0b5c48e4a2187ca461250dc8890ffe0f2a50aca1507120e1c47d4a1591da0e2c4e14a11803600b4132825f06a20d3c3798196923b25ec47181671239280616d82d71d0127b605682750569238618688e1060d215623288549097212c12149e58b9a1e824e3c76522fd18163ae91c90c0a16f44e349e3834e161494449e1822a09324eac5850bd9239e7b4907511cd1c762ef89628e331c7438c8630939716144074801881e20024e3c4e50ae526ee3b484110ebd151e35d8cc08a871ec47b2915e888b151c2228542936b1a447fe49b39ec23d324d6c515211d269e1ee85d1230926863d88f65140e3e243a945318b9e05c429842df8d6e1ac431840af85be0b841ec40a5815e029401849998e2e072483e470580761224032870493170b6c069497f81860144002496d9ed20f1411c42e785923e941e282e6906b018441a4969a142413c8b846978d2e19e431841339d9a38140998d8892c7171c2f6495d90fa221c7b08787048a0dbe503836f096912ae2e892b509561e9a4abc41d1f1d113622680f109b9254625a88770957032434f84aa92971ac4279494588fa45b2002c0051ed51f9e00287e6927f0014962493b800a337a49ac00519d924ae0028d128dd30014374491b800a34fa48ac0051a651b5e00286d6921f00148ec4905800a34f247fc005218d23de0028cac888700142214625800a1892478c0051ab10476002811c82430014090411f800a047a359c0050d6523ae0028ccc91cf00144d94567800a159a1c0c00507012386002926691b7001491648d1800a3f4a462c0051fa922de00291b4914f001482f4631800a18c2018c005006111b600786e6835701ec25081ab08d9227631b8db92219225e099904690c7218c6bf84731af9218e24684811d55215e2e691b6840f055c0fe804b040d20b609a810290270e1c88b480983f2215a3decb1b1702461c5cc471b8caa1d32316c06525b518a63308fac8c4711f441645fb82b23e3c1e28f508aab175c10f80eb0aaa1ee22dbc40307c2172c6de822e8ab30e3406745558a0a129627084a509b9152e002841305920ca47c28d1f044a0f5c7ab803120f24522292c4110ec5039e1e983c9069d038e00280db01cd035e00280e301ad10f694c843c897f001438d8cac887b30cc61a8581160510ee28384c6887313fc2f8442f9cae20f21e5c3dd071a10821cac3f11f390b4e7498ee706023812148c0e905c9095e1f48c8e841311ec24a8d98840b1734289816b236d05861f7839481f71b9471f40b98c5a1ad2020cda1008236a2053c7650c05010623a8db4805f1ec4683402b87d20b6c117402587e647aa00ec3f3084500160538863005e009405c801d083a00143b38944800b152c85d801d0056001448a81610ab100ae85d801d005624542ec801d122a17142be83cb107a3d9405c83e30ea6188c2ec8f650b8a17942d9804112760f8c3a982090ea9)) (q (ReplayFast.packedGroup 6 0x101c7eb40fb8a0a05942778225044611ac071803108a640c207bc50509e502363fa83ca805b10443b3830e804724942f6401b8c0a006c01183f104c6097c17280f504c6097c1f882e501924aa434f8527124218f418e88988047006c302826304be008c95482e91ea60fe401681130a8622ea016c2ff005a0c6407680f704be1c94424402d81ee097c016402380361814011808d0636150c454408d84be098c148863d07ea0bfc18d825f04c60a4407b802d8e4a07544d140238d3e1814046869f00361814131825f05ca0fe41fa892d1386174443b88870f0e315447d8543190e22ea00dc60504c2098c12f8023003600b407d80ed05ca0f148df411384be4b4a07dc26104be03ec35d82e681f722ec34f826104c6097c04682e5078a0fe4184892d0d5a348443b8859110e1e1c25a813b0d9e1a141dd9262811b032407a8527125900b62a686048037008c302801b04c600b412f808d044e153447d8d21107a03ec3db888910ee3ddc34f86db1ea6270c0ca918713ee17642eb909d1406272c4fe40fb8ba2098c12f84b518aa03247c889c2811b18142a680230c0a098c12f808d1259008e30280fb0046044c1c28c448227044c0c083c507fa4aa434f87a68303098c13086bb0611044e131825f01ee02361fc8fe88047098c12f829101ee097c1f080230e2e0f8412f82630226316437b895280470e1412f82630522044c20f82610036008c016826524c64a2c0c088f3032a1a4c64f90770b4a04fc046872303b615ac2a4851505f60ba20c0c38507ea284207dc605088e03ec12f8263052206020d6c41b07b103ee12f8263088e0a4408982611a4218f407d87bb078a0fd418381ad01f21c9444784190bed223e1d38c7e888f097c3da818107c2111c1c28c59064a0e8c45944478302097c22381ad0e4a0c94424c1d511651c961f08ca88e2f490c69087f685230fe41484605a2a6181237bc41322e918f6131825f01da0b92302c0291309180601f8bdf205917de4a9927b13dd16fe1c38327068d153620688488a870c9418e89a885ff06b44e142558f6220f44e541d58e221bda0d6c5a50a4603ec07b841f04be275c2a182ff107620f47b087b103aa27440d688ed254e25344668d2107f506b62ef888f04aa0794302894d080609147a68069035a0dba17fc5430a4615342df86db1a2e0bfc4de454d84c2006c016815f032a3d3c1d386050f5e15344a68f6113a2100c20b8ae08b7f150c30087af1ec207544e889cb0b7e23b20eac1d50a2a165c38b894d0bee15da300c5430a460f847a7860105ff223c130825510fa3d8417f81e5074e18142a6894d13a2100c2f082451e9a01a40d6895c85ff21f47b0888911da272c4e881d5129a0bfc0f48f4c8c0318f447689cb232e27422a1c41f1382150c1c2860111e518f68cb85bf13a1150e1ff85cb07c2445c3d392b50fee1ff434f80c90fe6176414584490a8627244e885f58b06203a2dfc80f0b0632dc4e445a581ee16942df89cd0c7a17d44768f4f04e21ec44e887f7107a1b744ba89c10bc207544a6463d8e4a253430289c107fe0f8431e84210722177c3e989d08e4b0f8420185e10722108431ec3850c030c9463f88ac8b7f00b400d819d230e16fc300460584c2099490646018b9617d44838f4f14421ec420183ff107a25944f389cb03aa285a2dfd18704c209941dd85bf22760e1c3dd883d13ce153431e8a1712ca203c2c18f4d0afa343450445bfa30e0f8413082650b7e490c88b89650c7a279a2dfc3e104be32b43fb45a581f603dc4eb9187143916762ce87650e1e1812223c3f5088d0bfe1f087ff0f6e490c50388dd02ce253207dc76501ee0bfc20f80fb0b4a16fc1fa9191114516fe7cc85bf0c010bfe20f80fb078a0bfc1d9844685ff0f1420f82ff01f516963b285af0b4a497c44945a5803600b412f85af0b4a065c39248939422006c016826504be169439f8fde8e4b1ccc3928354900b0e5c64147398a1e32c2223c26504be0d361a889f3069d0d0e35287a681ef060420f80f701f600a41fa82ff8762284207bc0f70302235c131825f12820c6c01489210226245c20180ed1f260ba4493869f071a31ba15cc70f1359060664380f7864a2262022c38707c6328c3a94029a2a600a41dd8c7f114500a6130801b004600b412f80290302011462280f70762065417f87390e5a1d0c15c80bb08de0d0c7188e2d1c3e38cc6e18643069a44fa1a1c91d063e224c456816711310bfe016801b032a097c7438e35144e3772022c18104c2006c016825f025220140ca82ff1d0e3a5471a891d0bea010c16b82d90a46377477284d309b23b3c75b86450e0a01142238d8b1d52200c159813f1eda3b848508e0685ff0604402826104be0d0c93182b9074a02dc17f434391c60d0a39cc7350e72498a17fd15301f625bc19082fe8687454c479802d00360654011825f0e861cd43a089310226076471190871cea3a941a188ec91c70e9493187290ded20160c083b114220f148a9826104c646fc4984541940226046ec42ff91c624dc4bd8994830306041d883f7094631120c0c62f22a603ec12f8181122226544eb838d05fe0e9473a82d90a810bfe8a980fb13ae24441c682ff022626322a0c62b24c6425475041818a8225bc40281810642238a4c0c2db130110661ff84010832044c4d14181871a) (ReplayFast.packedGroup 6 0x1b243028ee3099a3b3202fc16510e1010e7198ce70086381403a8ec103ce362401b805f1d26011c742820b010a393c63882af1d4d017e67381e71b1200dc04381a3041601547428ddb05ae0aa4753805f18a21f0c8b840758086381471980751d9a133c6ed803d026a3a4c2678ddb017e04b42668ee313161e6c3e482a504da3a1209ac4cf1bb619bc2668ee305b61f4203ac07501330aac7498093808e0ac474240759c66010c702806d026a024c6c4803708fa42f474980990e8e3a9c381805d0f1a181c7f280748133010c27b814f1b1238cc17b8ed8812711bc25b84b31b123b6401b90bd03ea3a4c049878d0f163f94819845f0c0e01d615482a51d4e4494742405d88fa225a021ce33008601f403a808100fe393c6c48ec11d2600dc02e80988087010c04cced90e823bb2021cce700863a1410580991d81082e24f885d02ca451204cc0431d0a0ac46c482a51d2638cc0fa803700ca120485740439c66011c749820b1d9a133c2738ddb1d820b5c02182ab1b1204dc03382a91d4e017c04c420b9c66011c74980430c960a3c16c8ed909660aac6c4813d05523a9c02f833d041614e486580551bb60b5c13487c50f921e643c88db6841738cc753833d1b12099c774835518e628c4033820b21323b0216cce33008e3a4c14782f305b20bde2be808b027a124c0fa8a3705520852179c57d1c660a3c021846f096e127c6c48ec1027a07d44a286670f1a3b9c7f28305055217cc7538a2f062e314216cc2ab1b110a3e09484f7055636240a8805509b2068c7718ec10c7e0b64311409ba2223b0202fc1f903e63b648598e32808f339c02f8ec1013636240238eb503ce0a3c76f42658d9a3b32044c2d91dc501ae27280498d863b9a023c04700923b32023c0471c0a017c76086c509d63b9a024c0471c0a017c2738ec0808f026c6c482651bb6012403582f9008e017c760807b05e63b343668edf05ee11cc04487c10f3a20b405e86cb1dc63bb400d86470e6a1a5c199803088e70b5416c87751dc50bde76686c51dcd0bce1328ddb00d6017c76084e51dce429c3e78fe50c16134c77142658c8a086e16b812d01ab02fc300409b80be3b0401c809b1d6a0a3c76f867504ca12342448ed91d9a1e942738e4f1c0a086c09880d51bb5099604d8eb50c8a00e4032805f1d8209946ed821b1c0a139c766813d0e09086e098821a851f017c760822b8d861b3407f8ee68137019402f8ec101363b7c11590a721423b9c2758e04845700e43e78fe52296182c114cddb09b23b8a04dc03900ca026c1148e0505f220d43c6878b1fca3db4305828f1dc6181c26c91291bb508a602f8ec109ce13ac766862d1dcd026e02f8ec1093e192c33a80650136381427384eb1d9a3b9c09e8493214e3b643ea8c3d1b7e1e447198c571c9d026e1148ed90926026c766422980be3b0424f8675007236fc7278c710e8e3a9a10dc05f1d82191410d860b1dc6134c3828ecc843701943e087c91eda1e4485388351dce122407fc4e51d99035602382f922e602fc07f87c08137017c76084e71c0a133c6ed809b01431394773409b8cd2222a02fc2670142026c02f8d8909023b643a382870569017e04d80a10cde01cc02f8eb5008e11c42398ecd1db20acc75380d50f9e081e7f28101a26e1cec77440d5a14e086c77384e91c09017e04d80a10cde01cc67282070252040476684791db240ec8598ee91c66010c02f87c10f8a3db43cc828f043643ac17b82f31c0a04fc6ed82d701aa08a411582b31d4e0d743f8888904831b2c3aa42078142192c04d846f009e432c29182071d9a11e476c902b056640ec8598e4f1d4e3ba4719804302a607a46a242078cde01cc13384cd099e3b8c6ed898104da00fc3e887c11c0a3db4853814589d23b9a04dc0a10cde01cc13382071b12051476681010976026c75a84cd099e3b8c1748ddb130209b453687c11eda0c74147409b8142081c6c484590482026c1598ea6840f00e43b78ecd040e376c09b90bc8edf00e409e90bc840f133c75a911110063132050cedf040e3b7c3378267050e11bc241847b08ea11fc6c48ecd1d6a3b64080876f009e02848a580750f8238147b6821a8edf3b7c6ed820708ea133c75a42078c761dba0a2c1450d9a3b7a0a2c1451bb644443e08803189a3ad425b84d91dc60acc31f860b05b23a9c021826b1c660cfc7b88ee8828b1b3476f8eed0e6a444477487c1227d040633781450286376c70282d7007e1f4204dc1011c66026c88d8ee90e763b62080c66f00e6081c3e7881121d6040482c42419d820acc1208e4e8c5b04f4316904f24a91eb67198207109d1e160fa81ef1c6625fc727470b8e160cc41be47618a2e3fba392c68f226914d610f8515218a3172265d0cb099614d42e14723803200540ef4717988e2c7212ac2550d691b5e36d887d1df91b3e3dd8f611eca20ec91886cb0bdd07ae1f087f50fee3d843d88f4d03d608b2256c3dd095910662098418889b177422646ad87ba1562335c3ef0cd51a4e11090008ccb121c3c2464980ca437a31ec39b0f59181623d87608bef0f3c47545d78eca481a2d2c6a7195515361f6915e851309641444543a0ea33d2256c3870ff1111e1f28f808833435c47f430787ee24ea17fc3d509590bee20b86d685cf191c6974265807e45a20eac5ab0cc9060632386488227))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd603480bf0f3d002601a8edf00123ad401c84871d9a11d40358ec0807300d476f8039007e099201cc0491d82002475a80391b1200ec01a8edf10a61e4402180471d99010e429879100923b0400480431d6901260048eb50072362401a92a51dbd011e4308e0509d6079a01fc0091d6a00d476f863921061a1c01f8ec0808700e46c4803b106a139c702403f806a3b7c32f80a0807300d476f80391d82198c01f8e9300123ad415182a71d0a3a9c02185fd1fda1eb2021ce4f00e200d476f800905ba3ad201fc0391d8200fc4408e04807f00d403a4039806a08ac76f4035806a02646c4403580723a9c01a82af1d0900d601a81f4807300d4749806500123ad401d803f00721f543c8881718da025c76c81ed1c9e4264030403f80123ad401d80351d2611dc24684891d823b64766909909ce00fc7274039806a3a4c03280091d6a00ec01c8803101a1e4c63680971db207b47279099013500fe6388e04807300d474980091d6a00ec0218e05007231c47274039806a3a4c03280091d6a00ec021808b00723b0402e84e5026602543c5879d1d9a381401f8e852132021476c8047088238ca023c25f006a3a4c02b8157006202f417c882c808700e476080351d2613ac92a8ee6807300fc742825f006a3a4c03280091d6a00ec4198c49216a393c178835b008620643c98039012e025471981e50252015c0ab804702424372023c1311c09010e01a8042807f00fc023878d1f7e0122030d05b1d8101767498ee705a644ba024c009189a3ad2023c0351d26002475a803f007631b44058ed91c9e426476080351d264454080403f806a3a4c03280091d6a00ec23b848d09123b0476c8ecd2132139c727873b06c23ba489b87c11eda0a3427282d2806b002475a82ab054a0aa46c48e851d4e00ec01a8477091a12247608ed91d9a42642738e4f1c0a07b48b882070f1900d60048eb50556362401d82a91d4e0a9474280350f1a3f9489b8ee90e6a3bb201ac0351c66002475a82ab1b1200ec1548ea7054a3a14130883510163814727897f100e376a01ac0091d6a0aac6c4803b05523a9c1528e8503e620c43e4879122e2381401c8ec109ce3b3401a8489106d00e623b8702806f16c410a40359d9a04f46c4400d8a560032004c0351b12002476f803705563a4a01bc0091dbe00d40498d88801300d46c480090962099201acce7007e3b7c01c8e85008e393c01a8ec1010a082a01ac037007e3b7c01c8e85055e3a9c6738059008e393c1528e9300ca09648598ed903f2097c0af8ce5086612040248e0512fe00146ed80bd006a45743b9880908c21e343c585510f2e3db485a835f06ba055483f9145095e3b3409c80d101a60fa416183c2809300e4742803f1dbe00dc1528e9321663b6424082af1d4e07e41b8813122ca1f52023c037007e3b7c8598ed900723a141578ea7008e3b0405882a51d25011e01b803f1dbe42cc01c8e85055e022c0d082131db23a9c0fc864b00b2339c24f820b03463dc486580211d263ba4291821d066e28a43da8194807300dc01f8edf0c96016467380391d82127c0304039806e00fc76f90b31db2120403384590072011c727855303de1172023c0471d26098401b803f1dbe42cc76c80670072022c02c81570552020c753803118d6012405e878d0f163ba43cb8fe50f3a3dc42578ecd00c63814099805d0206181c18b902c80c709844bf8ddb1ac644f2030d07f21950126321803918d60cfc8a8403f807e3b04331800908de01846ed8035026e411a01fc135001300dc02c8f711dd218dc004803f1b1201247428039226e3f9442780630ca23b8c35e8ee701fe420c363808881ff120c24a808981fe3b02031c0491d0a002401b8f711dd200fc6c48039226e3f9442787c710ca0cfc291853b113a125c76c4049806e3dc400483850d0a451429d874c807f051401f82a31d0900fe0318ed9028a002401b8f711dd218dc67380490a7e00fc7f2884f108a115c760403f806e3dc4774833f226e09ac01f8ddb09b20222024c03700b20122031c03700b2018a0a2c037028a3a4c29d9145008e3a120a2c009070a1a1401b8f710e99002601b8f711dd218dc75380091d0a097c8a285230a760ab41508ed91b123a4c24b915b0d86213442888531dce3db47f08791214219247028ddb09d625fc3c285530b210026753803700b2011c749800900c714ec024c651009100261538d890072051401b8ce71db207fc727806303de4584004822883ff098402c815703fe020c018907f00b2319480d4145828a07d60238e92828b339c1538d89092e120c24a8ed91d823b34438856309ce05120f3c6c11dcd051627282fc8087416c7494037806e381402180759dbe1b3476686c3028900de01b8e8500863b7c03a80611bb501d631d821a80c31364024c6c91dc500de0218edf1c66018401e80371bb636241518e9321421f5440b80491d8218142678ecc80c301846c482a300c236240218edf1d2642843e787d50f2e205c0248ec10c0a3b3426684cf1dc6376c09680bf131501260218edf0cb2339c0d586790091018632c805b00863b7c7198ce7026201840f981f51d4e3b641508e9321421f543c8886106923b3423784ca80c301d40308ec1026b126c132406180ea11bc8b8878b206601848734075a2e21e2c81989691d26339c8a2805f1d82) (ReplayFast.packedGroup 6 0x13e4499885501f2485c2e285c712721654131410d821a08e4497410d847a2f3c849841f006624f4179894308660dcc27f8fcd0a4a15ac2b88eba806710cc086825f125e00cc48c909310f2068413087671a7613ac80c4033821a097c4978411043206a417989430bbe00cc13081a1036224a41cf82d90df20df41e387672085098608681a905e6250c2ef82a084bf043417989430bbe097c0d4813084bf043448c810d04731074192829083e71ea443986fe8353043417985c91285043601982f30bba098442180eb1ef61ee411a8175021a07cc4b8825f143e276410c81a883e7057c20a8378821b08e41e28107049606fc0f980fe820f0434083803086f310dc4b38857129d098601983790bbe098417bc219078509861308fd91546106417b895b063e251a17bc18505ed10660c2889f05ef08dc11a82f684c31064464910304c222ba20cc4190882259c3da8235131e0c7c21689f888830de420c87b5220608d42208261138a10b44a744418b920b7c18f897c885b103c04b441986f2105610c85df078710d421b85c91e050de617988d304be0de44b882190786287c0d4910313b10f0e1798aa31fb228141e0c31f132d0de61799103046a27641308a1f030a08dc17bd1fb078e037c0bc80ff00620f142d5826b9a96092a130c5cd05bd097e2ee82f30bc625c443c823512ae024a0d4c431086e10d42e686e504c100ce17980331226172417989130bbe097c0d481a12125097e17989130bbe10dc219855d05421e0c10c883f11be17a493084ff112906a646f8131886e10d410c8f028067097c0d38033123206a449484151ef102061f181308067153c01985df04be09ac0d381a901020de42188437086a17241f18f0302620bdc6678cd903d214ec64c43798342256c4ef8415049d0b4e1698fee826310dc21a802307823c0a040c3f3034e06840408f510bb60de2040c1a1034e02040c78378810306840d383f30352177c04090fd12ce25542ed90671f6e037c01892b3086e10cc41d88250ab61be41ce920e81030684040813106f348ec4b3408183420084040807f0786066c1bc89e8878710c42198eab0a763aea12fc25f00650b4e28c809280cf019c43c425f8b9210cc21b85df0aba1e0c41f85ec806709ac1798943143e176c61f89d9078625c416985e304be28144158fb721fe1efc028815f02fa3ee44698033193a27c44df86bb08310f0e179841d026e0fe44cb83bd06422812033c10d00cd0ef61f9840f026d0bde17984310866336466983bd199d09ae13585cd05e610dc21982f712e2177c16f871d129e20ec412855d034206a431e8954877b12742d942f785ee19c437c85cd05be0ef421b84330ab63ef438e42f78ece173416f8431086e0bdc297881f107a1c741dec2f30786276217bc5cd05be0bcc21b8433086a0ef44e289d907c6177c4b18f031076211c1e088250ffe0bda1dec3c30bbe0ef44b143c385e6013493088d2877b10dc21984351076211c41287ef0ffe15741e083bd034206a40f484210c7a277a1c0c73323950b6621b843305b10dd60d3877e820b281c2e8810486e7226c497925312310a8621b843305410d7e43c84eb25210d7629a91fa80cf041c03387b8867b0cf40b243499fe6145411282230692071c2359194869301ac01884530a890cf61118225086210cc6988d2308d60c1e2298030860b26944dc8c63133d0bee28785d5014d0be625182df07ee274a17bc55d03d2108216ec2dd14150bce3b2860285bf10c421b8c470dca410216ec933055a240a16cc20b229901ee027807b01750b4e2f1825f085a4a9a161c31b0642248c8dc891e855b10c421b85cf02d2232c68a42a799721a7c60390168543082c413855c85231b4c44d428f8ba210c421b8169119626ba135c5e3043210dc21a858113ca09aa146c219086e10d42dd87bf048509ae413825e84d31c3c8474265816a0522131c433127a098c28a8d310b85098e232893c84c314b440e425f886e10cc0d3855c84b31b6c7b289bc845708ac79484771e6d08ae24784831e3908a638b8b14843b43b47fb421b8bb6087c7f9420b886a10dc3d04207882647d20ffc3ed1f9507d62c58c4710ae221c2dc87f312e907ce06b8e09018d060634582731ea6060425c82cd0dd6018a0f3c5dd0126087c2fd85c283470fcc40041958986221207dc0fb032a2adc0b88b04832b059c0b58b5481f72d0c57781691825006e00d80fa82ab006c4bf40a5803602920a2c01b05bd04f600d8718826f006c47341358036152a06bc01b01ad038e00d80e28267006c25f400580360012098c01b0fcd048600d893e823f006c183411d803624aa081c01b0dd1040600d891a81ff006c48a40d180360bea05ec01b121d02c600d89048143006c47b409b8036110a04cc01b0c49025e00d88f0812b006c08e409380360482044c01b023d01d600d838080e3006c46d406b80362342033c01b1189019600d88b680c7006c3184031803600c2014c70f1969006e014806304c6097c148862b0c3e006c35580eb04be1502031c7b50c5d00a68a9806300360b540144063925a18ac30f825f00c6261435586a51402149a031c2d5003501861fb84a280bb1414879405789fe0eaa024c3f51d05011e27f8ece808707c40f68d82807f14542cb84690da900ee1ba837307b100e60a980690ed9)) (q (ReplayFast.packedGroup 6 0xab2082c033042e10dc21a8104831b0f840d885e3109505f628d8cf282631664086410785e604c4469810704a226fc8a98319140905e62288453028a0b4c04c90fb196904c6930810785e625c48a98a050262178c0838a24826300cc1799153140a174421a8437042e1fbc3d78a0710fa1fd41f68efd24861d5436d83410d3e00ac4ec84d5132d04362ec8348816302d40a8408d88ca1404276403385e606dc4a1808d143e00cc0868a250b02244c4468a05016225c410c8435086e17342f187ef10fa311c91889d90d4a060c696899681e31774078410d85e606dc0168a05020f47e409840f18a1a087c42a844d0b86042c088851d006102c617981b7128603c487082f3036e250c078808d143e00cc0af8107079e05f44ec818302f6063448980b10b02092451280c700e1041e0af82f3036e0434502808d143e250c2e682df13b2060c0bd818d12263da40bc810711a504360db82f3128603c40468a1f081e164c7b4907502be173417981b712860b7c4ec811b023903c617981b701e2063c502840f021a2f3a0c7c2f3036e063c48981b705e6250c0bc80eb11a5063e17981b7128603c4118815f011a287c21884371ef627647b989f10b9a1b9429987df0b7d05f62e682de81e30bcc0db808d143e250c2e685dd01e2037c7a88c77078a276416f816b122603fc127417985e606dc0468a1f009a2764130823e811b0bcc0db894302fa02344b880330afa063c4898237078e0f148fd8179046a037c1bc80ff04d5063e0db82f3011a25c40be8943006615f40c78a250b0e284c2ed90db0892140428c84dd089a0de4049846709dd063e17981b70436250a046c17d036e0bcc4a185db03220bcc0db817d1286176c04688d31ea20fe41e0408d88060ae40db82f31286063c65789d9011a0bcc0db8943043e3d84953816514490ae60db82f30572244a161c0ad0606028c01842b985e606dc4a18aa3140a3f644cb82b9063e234a15cc2f3036e210c4a14191a1fe28120c7c2f3036e03ac4a1417d85e606dc4a1818f02fa06444b8809310f106460db82f3032226fc8a9831b1409064617981b7128606444ec83e7030a244c1798fc723f21d9c5128559140906de2e481b68543140465c41b7836e0a8448c82b9036e0c74128892285430ae427f8437086a08642f082a0857306dc15c80330afa0b0c4978411005a0ee43b39011127a026c2bf872512710b0e0db82c311350ae60db80330afa23642c7858b0b0a24cc49c82b912790e8620a858b07411056484858514310fce4fc858b11f90de606f80f100610a362ee850110aa1134831807d0062051406188aa836f00cc0db8379051a0ef61de858b0b0a00b450c43bd921200b41d0c57f12190a361bc828d11fa1ed420c428d8b160a344fc43798b920de41f984150b0a0ef4016876712d633a41d085e1041627ac3dd9012882b0fcc0168767121a33a477a83a10bbe082c46f88f50f76322a1bcc379082a23f420e813707f2106619088e4882b161420e813707f2086c4ff832113250f6e387851506be15ca1bccc3f0436172421b8435073e08642f087ef04161fd43dd837911fa24347a68c8b0aae23d41e1c71100110e7e46f858512d50de62c289ff13a60e3494a42d989fe0b6446743738bc217242018d6686bb1df443386e6836f06dc01942df886210dc3728c47207e14ca0dbc35d06e606dc146c7b50642263a0dbc5c90afa10c421b85890afe06dc507910313a61b946238883104214cc0af83bb0be506de1ae83730afe16242e4857d0c26183c21987d30e1e002437e88750f5606dc2f085e712c211942808eb8836f0f8c0f28431086e10cc21a81b712c2440c4a78c4710fa1fbc6698ccf09420b7a0dbc011001610dc21a821908061fbc14687f5036e0d94210437386e61f4c1bc85e1005a256a1bcc7d30b9210dc21a802d13f2256c3da91030432261c4e287ef07d61b9443e875286e7223417c435d9fb22a8c8fd835d130e14d442189ff117a177c02b435d846e0f6c0c285c90afa10dc21a835d04321784201828d0fde06843fa8dd3041d0d761ae8237078a0dcc2ef896b046a025a1b9c1850b9215f41b9832510861124467858311850dce2188437086a333c2a487ef0dad0c1e4b5857f12cd0be64ff857f13f10116372804485ef060c88f91e101ae071c04e820c85bf10c421b8219129e311c3728883104214cc0af8fb085b313fc0b288c885431fbc33f42918db61b82131c431086e171c297426185e60e341c389131ee627c2086c155049d019e0b289ce8067043401982f300ce0984512802d140909862e4826113fe1d9c11c8ef512d5098601685c9086e10d4130895b043217843f7887d0fd21ed44c342618e1e00b493090d9117a0c744d5406785e60c9403388d305e60c844cb831b237226fa098c31b137d019e09885c900ce098444f821b12ce0b7c030894e84c349843da87d3244e229444a88b50d4a49fa033c96b119e019c17c8a1884bf04c44b58439107a3d943f48319132633c44dc4239886e10d410c85e11e0506a60b2801b044a088c6688111060d0436019893d021a00b449741318bc20bda086c10d1232100c17989430bc200cc49e81a90be220ec7b0824501f204c444d906123f2248a098c10d12320bcc4a185e1006624f409885c7003624e20d4c10d123200cc49e82f31286) (ReplayFast.packedGroup 6 0x293c0408a9d08060c6c53f819f048a03e435d8900833f0fb43dd8f610f623d943fa8a07096a3ddc43b84210682032434f8f9715150206527808112a21eea040c08f07e210442eb91e501022a520c8c08f031e29fc2e48107153a100c367824501f2151a0c7c18f020f1d9c08340678f62019a0c7c31b1539041e083808f063610a454e41079f8e29fa082ca7f01631d947e3408f94e2023c1908a9c811f29c418b91cf14fd02068098a3a80cf001c1f685d1140e08bc0a9803d225900ce018802b914e031a008c5d10f5e21f4007c02b10ed002e11e800b151647c451d85d70eca2a540ee81a507160ec4732400b87c6175c3b28a95070e490c3fb8f65188e45ec553400780160044033800713f20c6c12889b6800f002c019818f001e002c3e98006806700cc00580070e1e32d41f68067083a02040e182530b4641ea040c011020e00cc47e83f3191e05a40c8400781021be40478067000e002c0088107016200cc1f68011020e172c10b8437086610d40828f030fde1e840af857d05f20e843d7883b10fa209c7bb819f143227a42c18561222e282c0d0838522b102060058033020e172c10b8437086a32d41f680810fde20ec43e82410bdd020600881070bbe27fc35d8080811f023c033800b0022041c019835b0e2232d40da85df143227fc48686bb230e0e9c18d8304836b00cc0058067020e172c10b8437086a3c0c7b983a0811f019c003800b083a004401981070b9610dc21981e5011e0e8441d883d104a1ec440f8c55036e273c4fc8a19036a177c2ad89e90aba1be41cd81a12261019e03391c5001506d601980b987c23c12033c00b0022041c03380b18bbe27fc1288081863626e2033c03307da041c2e58217086e10d43f787af107621f4118400f8636094447440078016088401981070b96085c21b84350fea020403380070fde177c0b2890c800f1fdc3d88033020e172c62a87fd0fe6272c05892ab01920f8403385230ff6206c7b286150c2610c4003860f0c1218442198f770eaa1b9c34f80b91f0e003c91f8499141d02e63078613020e00cc3fe87f31396182403385230fee1ec42e58c551eca3ddc373885f10d21bf438780088163019c04087fd0fe61fdc7b287b10022041c01988fd139627fc2ec854c80cf02043fb87b1002200cc1f6806713f2323c47e4067820e00cc2e5808100161ff43f9808f0fee1ec4503815f096a03247b283ed0eaa1a7c7bb86db044202c44848c551f0e019c1ab898e8163041c01985cb0102002c3fe87f3011e1fdc7b283ed0eaa1a7c7bb86db0f62281c3878cb5044e063c899852911de17c41d68f8709f2051447282dd0d1a0a04640408f8022041c01983a1101e28644ff818f1219020604087f71eca1ec43fa800b083a00cc08385cb042e10dc21a8f77140e1fbc2ef9221001600440838a1913fe14a4930825f119d02063fb8f650f62002c20e8221006616ac7bb8a070db6057c2a48fef196e114422987610a32024c0a2809909ea19f465a400b816200cc08385cb042e10dc21a808f12d6177c8f980b1020e002c047896b0b062584183839f006600444ad83e10102255488b8387129e1bcc6704081816200444ad871121b20202047c0b1011d002e058800b12d6023e008895b23f2020618d8948801700cc058801112b6041c2e58613001610dc30784330bbe203c040883b107a20943d8855d0ab63d3c1b281f3036901ee0be8062802301ec08380330b9610dc21a8217017200b400880b112d601ee2088f6908661d9c82a9018802315f4019807b03ca041c2e582170c26004400384370c1210d42ef857f020a1fb44438f770db60ee43b3874f0e964b641a0835d02e501ee03d824900660fb408385cb042e10dc21a808f0b761fb410587b7110e20f4118c4b50eaa17bc064869f04c5023e03d8249020e00cc2ef82310b1e00b40478a0e80f701ec08380330b9610dc21a821701733c0c2ef80b1005a25aa03dc07b020e00cc2e58437086a085c78185df24a608e405c802d121902e608380330b960fb414784ff18fa02e42f8898f139e20f416cc7b11eca12d45038f770eaa09ae064815f0db61a7c1ab4239820e00cc2e58437086a085c78185df005a233a047c501054d01ee08380330b9610dc21a82171e06177c0588231047225ac05884310866059419e81a90b2a227c4b08cd519a2023c03d8c428473041c01985cb086e10d410b8f030bbe0fb4218843304d600b42ec82390be220f442087b11eca206c25a87550932032434f8c91141d09ae08380330b9610dc21a82171e06177c110925302ca233a11cc1070442148c2ef925305b108c608385df016224348e288de836f041c0db8032816300cc08385cb0472041c2f080330b96085c21b843504d60fb42dd87ed04161edc443883d045e3ddc3aa85ef0192067c11889f9049213dc08384ff09f223240588a0a8573192c0a242ad834245aa135c03307da00cc10b8435086e041c2e585e10fda221c8cc8033020e172c2f08435086e085c2dd87b7045e0324105883d0bde098e27b8ffe846300cc10b8435086e041c2e585e10fda221c7bb820b107a16ec3db822f045a1ffc3df86150c26001c30786090c22100c1b98231084109862de84e084930ef408342378de64322118c341005611b20dbc16904c506463d9882104c5063e08380330b16))) (q (q (ReplayFast.packedGroup 6 0x1c044358fe50b923bcc35b9227034215a42b281d7039e08a41d081d9205600c401980e101f213a490a84df228a1ef427d87571d9615b46c04229866246a20ecc6b7028a0e8422a82830cb505760cc815d197601b4715415d8e3e3bcc35b815d0aee15e41de851b0a3a11ac27284eb028a0e84019845509b50576779871f244e459c0eb81cf01f605742759069241215cc0a285bd1155057601980f3203903ee27284e900e71064019c03301c200c2006c00d08ca1c3c2cf91f918ea423c904815b10aa437465a809309d21ac40a2844f06de12f2006c7b50332153c38791f9001200342e48cbb00da38ac71a87410e6e1d147168e311c46198436886fd10ea21cc3eb881700e6386c28582ef1c4e3f1471040739c56153c0d08569081e389c0228463053e01cc710406d8f1e293451c81671511003638787b50332172427f835f00da15f42f8883d0f623d940ec815d0af616f414d800d01f213a43b183c5079e0ff41f9822907da1d5425a869f0192464a020d1450ca20bb2006c19902ba0a6c387857b0a3647e416a84f50d6e05141d080410e821cec326864b1c6a3adc7439089001a3baa020c2fd099e010481482770cb61cfc15b4041833209dc32d8737008203ec71a42fd8b7a3554174429b89de356c14d415da3f21c3c7e2846908d6158c14d84e709ca129c3b185a50e821cdc1e683d102ba0d948a182fd0742018c268865b050600ca14dcecf1c523a3472387410e6e1d147638ecb0f9a3a6a0ecc06d0f6a066427f835f23f2437484b85690aca40ac27781d90b8633ac64d8cd518861d0407d848319b9076684b902b21ba13446af406d8f6a066427f835f0e1e00248fc854f00da15dc2bc851b1f8a11a41d081d9082a39247628e8f1da6139c27283670cda380476a87010d2a0c04357886c83b33f140cc80fb1c52386c71084e709ca0d9c6f78e2f06022f9a036c4ff23f21c3c0cc90dd212e01b47008ec51c5603ec1b8857302b6076403b8d83053604ac2678dd486e3336c0428feb017613446b0406da12e47e486e84ff0e1e00240cc841501f638a46f784290ae6389c0ad806d2156076440c808300ee1f5c71083711ad910a664d80851fd602ec2688d6d0256370a1afc70f001247e443c890b053e046c65a835f212601c420c87370e8a13a47468e291d963a6c1a0836317b20c6c601441981e61adc38792090ae605141d084551a8510562c4858f15920e4c57341ad859206b215cc46520c6353c15c84c487e30fc4696440fa512100c2048a78808b011452d43f38bc249da1f8c21f0bba03d425243cb9d8a3ab471486291d8d011652f8a59008a295a1e0c69f0db613521dec5bd0aed0e8635486a700c50e7e39b874506a50e061e683b11a69074e9098665141a3c62015c1d3005601c21b9d0c101250dbe344868d00c508ae23487130af107d60b581f4808308ac020436b88a24b521b2c51b235215da1aec51b0db10d5e28d908e869b0f744094349838e0d220eac5150bb207521a4c1bd00610c1e1c4873c83370fe469c40218bc21e244314015804200540cd430585260e8c8de42f98b4a018a13fc15b216d04ee1cb827306523234073902104fe0b2c0bd8030807300e409d800b05f2473c18e8323175d0be68c5813b80160c1c18282f906920c7c5978b6d02762f5a1a4c32317950cf61f1913b24850be60058325186a0c1c5ca85e1060a0be42e48b51001613fc0ff85ef0d3e20f41688d2104ee01d486c42f985f2002a09dc5d1027616da182c00b06461ed418243078016094417c4305864a2f2a17cc31d064a2fca118c3e5045d026e377809b028a08c216fc61b21a90b7634f8d42852341c4274900a851f13a483842898776083a01ccc7b007109ae20e809701df0fe40774263849e0daa0bccfef0a321d8420e8178849b43648ed85c2848313241204239847209020f3c7b11ebd020611a85dd03ce0934040896c84bf412c91241078ece0a7c0839245012d00e61798100800f001c01c4035800e00d2129c00706dd093e00382888027001c0094249800e1db2120c0070c2d08e6003877a844f05a496441b78ba23152080c227020209440db800b063a2fca044c08921d108c63908cb4844f0c9400541b7836e094408041b78202068c00581b7231631f418e8bae836f0c7459e4113896a281c7bb826b10ed04060058101036e2c3c61a8ba3009a100c60c831918020f2c3fa87e121b2329437c8113185106de0058325036d07ce1c58cbc836f002c08081b703e617842e48b0109fe17bc41d8f612026329460f420b8bc2015a0f9cb9515961aec86c8fc7194a2e34396872907163a8c3618e9e836f002c0f98325036d07ce0058b9506322dea0dbc39317e504ee096813b24f106461538c2c82030404005876719f504068e7800b036e04043da8190820304042f085c907262cf427f83ed0bde20ec41e8f610f623d94809822d18aa3ddc5f5815f05222f820dbc31d16f506d6208876723a5067e19489b0832317841c98057175d04061c98ae881bb41b47bd91e1030616f406e80ff049e0f340ae8100803b102c1ce801c831f438c809400b80162984128818f14fd041e3af8707013504161fa827306520d32047d26f110d020606f80fe8017002c2f08aab020e2a7418d810480170644555808100162a74208876913760e0429e4081811e) (ReplayFast.packedGroup 6 0xca41cb8273069e42fc629411d81d20e5c1398f9301ce0b2c08e809f053246ba1e8c3d307920d4a1e5c3f5033f0e6c0cf43af8812278a0f9c4f90be107ae20181f283d30f842e585e1080607ac2f6802303d24a221d2c3ff0fb10e467b287e8871f13fc90e438390521fa21c0c3df07ba299a0fbc321164d04d61cd813483d70f840fb81eb24861ebc0f889b283ef3d3c1f081eb03ee490a1bec32116490dce05b8150811f13fc04787e8824f049c2c7858b17ed07a60f4842e82770fe409d418d880e06320c0c3b103010dc672c8e5483d7172c0f5423f871a08fa14dc325053506f636581bc82f308840bc430588260c120cdc3af03350dae1dd8fc086cb15fc38e42698b3e09a2102c58104090d7e0068038836b0fbc0da4359882620121abc3e113210d26201884a867f0fb41c8433588064a2209ac3f502690cc62e585ea84c3172413043019f7625d217ec5cb07c2008a177c16725910bb6232850709dd0ba60d0863c80271e8c00942e58a0e13c214dc31d06462ea2144c3ad0de2018a141c7450e820ada130c3e30045079e7b2919903cd073619f8e368057092c0e6802a849307b473642299a864b52112c6c31d910806779871f06ae05120f0c501074232e20ecc1e11ada35ec0fb8d8281c3170407041d78f763d843d88f6510760e3a0e1c1bd1e7e1b0c7a141bd8d7e1b247a0400d805a00320cbc27319f23e4a093cae70b122b9208dc5bd077a46242b940fb85d6194c17240e1866a0f6205dc4970916366a038c9751f7626ba01dc3f51f1500368fc800d00760eb4387875d0ebe0e040a2403b801a00ec3a2870f075a080408d800d00761d043a287370e1e168c2cb83ad0f6a01c49248127032d01c62cf85a30b2e0eb403880bb01c213d42bd81d9028a4abc69540e188d213942d2876300c60a0495840bb8b46165c1d68569041a13d4695814480e313bc279846b03b2051405d8281252d00ee01d81d70076071c006911f0e1e0eb41fa8273037a061c1a488a701c20b9201dc00d0e1e0fd4038851503861bcc8b5808521a6064c0bf803a80e31ed400680710e1e0eb41d881bd01f60834100c329040103ee3878579045615dc07d92ae841b425c80d42019a6a02f20cbc1970379072637a836a810b14542b98085214500ee45380311fb6089401d860c838708842cb86f30a2a434c83f92d4837b0fd41d882731aae0d3c0a29280833b0eb46ab814482370034038c3ad0e1e21e465a811b09d21adc0a283a10de2424c9418070825f09243ca410d8b96171c5a740ada27620f203fcc2b169a44cc6054045907a211c3ff833c801b00342cb851504d200348b585970f6a011408685970a2a0d640b285d907aa0f4422291470ec61bbc0a240458b2e0f6a020c1bd038e0d2445391dc801b003402085c900fe02b423289990b464824022870f18ea068409784f720c60ae4358814504020dbc38d84bc825f17842f7826f107626cc54740ad8f6a01fc00685a30082075c0d081c90b9201148fc840f015a162454d812d863629f2056ca4b1542461c543407f8fa60032020c00d0b460102023c2751cf501060568041001a07943da822b008e48242bc85750742147476d8e511d8601fc0ce8e35041e1c9c3988eeb1dc214a423f86630ef101fe079807f1a85011e056822b008200343da8465025e070c62f81fd0e120e8409684d1008d04b66ee812d1c0e139c26f914505d1070e0ce82888273024c019412f845603cc07d8709025637740968e0682570e8407984e709d6137c2d2845500c503ee07983bd0aee04bc28d84550742018c27084e50b4902b60068041025602b4387834901c206f40e385730b7a48243ae80fb02b904ae387800d038601040e381bd041902b60e381bd015a00cc2738046815b03cc6ee80ad1b1604ac09c8e0709ce3b3a106c0f31bba47e43ae812701f635347034041801a01040eb41fd844643020ebc70f0af208ac38785770a360e842e083bd18be11ac0eb8033012a139c1b9906909c1075e387822b01e601fc097c3bd0aee138c28d83a080ff013c02c820c808300340e1804108ca21542809209025e0d24070826900e716f40ae40418f6a00340e181c7037a01fc039901f025e0254834819d1f62482438785730b7a05742748763078a01041728d4305620a8c34183a082bb13b44558144825f47e4093407380e613d203fc7b5001a071c0de856f0ae211a4004807f03fa02b41a48033114e038427384eb0ec60f341e2804109be0e8436c873509fe0f2a03fc5710ade070c0e381bd039201fc0ce8fb080ff11a48fc80f31fba049c09784e50b4a0eec13a82bb0e6a1a3c03192810db101b61c38382801b1ed4006806d08ca11bc38f80091de61ac41ad81990a9e167c904870106de05144358873105e3efc7f2881710a201fc716845b1c4d01fe319859f08de00241d2874d0cae195403f8ed11cfa408c74e407fa4ba313c758406d8f6a003438f8009082e489c779901522ce0d6c0cc854f0e021724439881702ba15f43a087370e8a01fc03681d7081e0684285870b06fa389c0ec832f08d613ac01941d7947e295c8c38a5e80ff003480a87b502ba1d1439b87410e3e3bcc35b8417244e459c0eb870b06fe0df419783a103b208a427584e900fe15ec834826084530a6401941d7a02a1d1439b87410afa1c7c004854f06b6)) (q (ReplayFast.packedGroup 6 0x3c5b88bdb080602642168be08133007c5ed801f15be003c5b881e9166617741908325174a29d4015c32d1a59007e0da801f15c600ac5588325145e040404c402b803e2b8c1928061145d007e00780bd01e2095c01583f5003e16142c7858b019a07a459e8b39046e2cea066cbf317de08dc5f8401f803e07a4066863d0b92068419a401f8bc22cdc2e4801f033e40da015c5e10056049c59b81df0b1e068c23941df8b921e040ef4257801e02f4078841507ea0d7c2c281a704ae100c2e4928884af178453c8b370b92007c27f8257066103c65ba8b1301e20c845b0810181da0962078cb75020203c41fa835f07b61d645b98257833e20f20ffc6cb10ed068e11b8bee805700ac093c1e90101045634f805c81e313fc52a40bd9a320fdc10f800f034608ec437817b0b9202f40ff812701e204520ffc5e10bda20ec41e8f611eca007c31e8e830c1a06840418f4d114e077e3f48ba8803f17842f6883d1eca3d9c5f2801f07360f044de40bd87ee08ec0bd8d19043e2dd40ef8b730c7a3a0c30687110106229c05e41df8bba0f6c1968b7a83471ed420a416f803e2f92080cb7514aa0c7c5b040dd836209ba066cb130fc62cd204cc321159d00ae5ba8ae317e200ac2f0830081030c84591402b95c62ea45f88257166d007e1908ba6801f007c0df801f001e03740158bdb072a0374007801f005629d45d2808118fa2cca040c081003d00ae18583b314f2440c59b85cb00560d7c2ef84ff090500ae53c8c7d1751007e06e800f003e00ac9298bda8057494c0308b3701322ea4015816f17e100ae571827100562fca04ccae30fd2221c3c3816f04ae2fc200fc00f013229d400f81a31666462c63e8ba4813306d400fc00f01ba2f6c57180af007216142ef841d14f213fc11085f1107a026459b909320ea487c5d483f50092007c3918935076226c204cc0390bbe107453c805701322ea2057c00d0829003e93080af063a003c06680dd072a2a12066c0af0515003e05780dd001e0c748c58a84801f02bc06e829f019a28c453385c9150a2914016800b139620f43d88f65001d033605780dd053e07fc14f85e50202177c2e48419107a1ec47b282dd019a09c425a8877176e032434f81de85bb015c5924101820200b45d98c7d16810a7e0d18a85062a2eca145c31d062e299a0ffca3115a231f455940af815e0e6414f841d248e025a057d261015d00ae20e8029075a00ac378814482df08840b2816e805f172427f81ff0bde1a7c41e802f1a8502be0da80ae83bf05e4145413b896a21dc06482dc815f037420a80af2126003420e90750092077c0ab835f0bbe0ff4219831d149201c454d40af883a1054006809982760fdc1108d190bba03d46968c890b8605ec17f80930a42026430d86eb216e13bc7f884e3015e41aa241c5ef194e20f206ed26101b911fe7d087e888e711cc286848308fe2ba2241c5850b1e2fe208ac1150b0a162c5fe447388e62ba4153847f8b062b92239c5850b1e0a9c5fc427fa21e05fc0ad90d2822b2b9c2bf8ae88057045428284ef08d20e8401540ab81560542132c58903e509661d880e6805703b408a8505250600aa0f3c50d054d05be20e85d902de09fa0dfc115221227840dc81bf0a0a13bc07184f304ca426a06ec25901ba0c9418d8a7481bb0ecc239835f07ea0374192831b1486079c41e827306ca338c53e4473883e1052236c7d308d911be1398ce288db177c01c440f863628ba12cc41f08661724192831b14ea0c84532835f07b6106453b883d04b2103a1edc5df07fe0f8c2e4838b07b5118e84280510096051a05ec5dd01d6017416f80bc861317dc18444618b32409222fd2690ec20e8213bc5d91ffe41bc26e41bb882e1c441d381bb22dd052628291b104ee052222ec5dd18810da62ee836888b7177419641d18176074222cd0190e5232d205dc459017610d222cc4850922124c6cf424b9b5a3cb423f8da283a336746d541cb81660542003c007225505be20e8115049605bc0e881cb01c50fe62828151089a038a1b4c32d04750d0622984dc84ff088408a824b0a0a170c13f84ee82df14140bc84dc806b054c0b78034860b045c182432d81d6087c28280f1094902f628288ab01790c1635d80f686070f4c19688e084ef044401842338d1e09dc15f40ef859a354a074c3f9016603bc074823304ba05d40188111028d09f620b91c6840f0e9c3888ef90166492c1498303056a0c14103810904fa00c20c3c1450ec500de05a803682ef05dc0c3803084cb141c13242cb83424132162c3a322a9093e1f6832702c61b7c1a086e30eee0da4162824e82fb04f40be425d859646c212dc25b04ba1faa22bc4e923a9115618d844f862e2b52226c1112415110e372853088830fb44d040e784e63e4c0cb89f301cd10e61908325145910de3628edc886b3c8479d848d1b5910ce2198ae3064a28ba219c31b0ce510c60ee855e84a7054c129442f8eca47fa0fdc1fb18a910b62e489e28737172491840d18e220d62024c39b065208842078049059a34d437580d083f7059c0fd429d853a41ca214c6e5238510662ef89d4882b0a6c625441386422d82207c22100920e6c1398cf887fb1bcc320413787f204da00fc2cb0092007a1f9cc8b17790f7e08b83de84fb09f405043df8526480209bc41d026d0f6e2c2802287b3) (ReplayFast.packedGroup 6 0x3362e48337032609bc0f480cd179616147b380d1177903362e487e90756221c27b87f3083203342f64109866e064c0e381b504a609bc2e4810916da2d9c1ed80d116c909be2ef8305007109663f4887d1ec227741908257994a2d1a129c33723f2064a11bc5971ff904263f483ab118e221c27b87f312ea10645cf8b1f054e2e6a063c2cf0212036c063410f821e0c0a115d1131079084e23e8f3283ff09e481341df829e134c0a341d785920fd492d41c7866e09440c941af8bb2044408580e3068200c20c9c1b5007e007c0078193035e0c6c2a785e5158a23e41c98a35038e2ad40338583087a079c57e41c7958a1724204854f0bca30fc21e9289034206c431e8af4835f0c6c3da85c9075e106458c883d07da0b620d4cac519162bd20c9c03f003e003c01b819308a9068e1908ad8832717241d7403f836a00fa0c8c5cb02df17841c185ec829709dc27940738222042c039412f82aa084a047c08f147d006e28285d90352006c0b281fd087e0444071903082570fb42f09257251217b47dd809c824f0fb40eb41018bba017407591aa81ef2dac2c48b68815302cc1fc40918b96171c58e403f807e007c00780910636102401c812913f617240548b5100ce15f428280cd076603dc5e580ed04ba04046188ce311221bcc13f887f1fe9040601c8409025227ec033857d0b92141406683b301ee2f2c07683ed0bc216246168d03016a049c3a987550db61a7c0778c9100ea16f43a68cf306dd03de2f08039118e1fa461680b5024d03362f28b01087a163c0c840a9881200e42f2886f22062c0421e92891ece068431e8c1e81230c6c5ca4073815200c201fc01f063600fa020c7e9162100fe007801f019a02bc20483ad025e00fc2e48073223e0ecc2d180dd0122010407b8b4f02022f2207bc589169a04045e34041875a168c1d9911f007e14141fa80f70d6e1ac40a2828907420a0468d8041034503de076825d0a0a03dc90884ed006211a40954101881217843f480b3024d02463878505075a4a2492b81a101f208ac1de857701ee02444a582890b820514071874d094a4392039c073007f1c3c1d686f30a2a165c01f8165032602140e48ddf00c501ce097850502520eb408080ed02962d3c4fa8067258209a42328072829710241d681290a0a04bc08080ed0b92096455a858b25123d9c0d0863d168d04060808b4f13ea052c5e441018bc2040403888f915aa052e03386a52582149c1348465019201ca080cab502022ca2097c3f706d1049e43e88871ec21e1c12182cb140d04061c18974804313fc01040dd8b46141c09340cd819a02bc58c831702022d9a066c061015d019e2e584090bc24a2492b85ed00d203f441e8f651f0e019a04cc32116d5024628291e8806f0c6c18b8b66803f000c00f80370a6e2f6a01bc0030132024459983e10b9604a401b800f16e2100c2f0899b003e07943678f4d048a04bc04e87b10f6e20f444481ff0bdd0266001832514e900de001803706be024459983e10b96003c5b884030bc2266c00f81e50d9e3d3412280990fee0cfc3d8809c813300dc1af8003001e2dc42f08091166603b420185cb0d9e091407c8f4d0342007c5f085a3252a0e1405982110296057c27b921b140d024622e8037801e000c5b885e1003e2e940488bdb0772026453a88c70fd22f744438fb9006e1e1c4ed8b328133000c5d2800f04162dc2048c00306422e92001c1b5000500ce27f80dc8007003c00f800302de026406681c7006611bc5f44033803e003c001816f0132071c04881af080617842e483b30d9e3d341228c8b034203e45fe910f031616ac3798193006608420d7c70f003e003c001816f0132024406681ae838f024443d80cd0766071c0ef40cd880617842e480cd0c79077e0738b34838f024443d84030b920ecc0e381df0afe4a3a0efc0e71679071e048870f06b606be2f085c907661b3c7a681a120fa3f1405991ae81230d7c2e480910afe11bc1928a7c8123100c94481a1036218f40484099813221ec59b83b301cf03b4073419b880e17842e485ed2512495c41e81af0f62019c05f84b4813305bc1af809914f217842e483b309fe17bc137883d17ca329c194819b166d05be0b7846f16f105be1d9816f16f60d9441e8ca70f6a2c4a0b7c70f001a168c17b8b13223e0ecc0ef81c702dd077e2d182f71626447c1d9907d08d605be03280e6813306840d8863d17c9000e00f800f0b9205bc2f08003080602642d58415016648dc066c1a10d9e090a04cc16f082a000c20185c903be026411b80cd0afe4a4c31e423786422eba04cc1290006168c17b870f0131077e1908bac813317842e4832101321b3c2c48f4d1756068463a41a387661c3c83e874d077a138426d90c3257d000e2f08ba903462fc402b83ab118e29e427b8bef0166000a0d1cba90bc2068c5d481df0afa15fc2c483ab17e62fbc27b83ad024d068e2f0805714f105be5b0832116e904be1b280358b96100c2f0883b107a3d843d88034824f02d415c40f1825e25da01acf4d048a3d3c01a92aa819b15fc94481b102dd02f62e487e909f2463204ec06904a608b2019c09d006502662f085c90bda20f47b287e90f62077c591897307c6485c19a822f00d202fc033401f8132007c56f800f16e202f45f085850b923d9c8ab8bd8817b00b404cc01f15be)))) (q (q (q (ReplayFast.packedGroup 6 0xc1be89791e9e4aac01e815302e602fc0094041860a024408680410136027403f8b4f179249445e4809b172617840dc8c31000630341f2904502be041a0dcc855118e30aa083c09b17262fc428284090bc2000c2c18c2b016a0eec7d98691042228a495682bb03423f141bb8243133a1eec36d8f650ea501fe04e85890afe041c001807f0f6e22240dc88551f0e2f1a0dcc7e9179501fe03f913310aa303a083cb4d10aa2d4204ec10d0252000c083809d13ea2d3c0338bf0813b17842f6883d1eca1ec4001809d22663e1c5d94135870e04d2048c1b1008202440dc8321230e0c1418d8bac837306e40018321176e15fc2c48bb910aa2ed20dcc3e10b96100c2f082fd251217b41c281a1107a1ec484f822c812306c40488321165a15fc2c48b2f10aa2caa0c4c41b20060c4437c82870959024604881888363026c1828037806e104a020c041021a15f404d8003020e17842f6883d0f623d940d881b922661fa45e441b98afa17842f6883d1eca000c3f48bb2836315f4020810d0006026c083809d8bc217b441e8f650139041e58c80ad96fe461c5c940418afa041c02084030bc202442e582fd015a17b2048c5c900450106083809b012215f402081b1101e17b40dc85a316d906e618985a304de2dea0d8c83d108e1ec43ff9133069a2e2c5b58313040e2de2020c09b163a01041b28265163e168458d4041813620f47b28040820f15f408384030bc2000c0c485cb242e17b4944883d00d21ec47a792ab02a600f405f832112f203c2083c09b00062e0c5b1838306ca09945c285a11701008e20185e107ba4a2401181a1070e041a0c4c00306f9041e04082c503ed026e083809784421d8420e809b083a025c07fc18908a61f92044c235118206e404480fe820f06fc23681b104a2075c20e822317923dcc1dc8106844706fc0d881d700ae14dc54d41d7836206fc0eac321064a29ba0d8c7d304a2003c0df8039031718d41b24147869a2fac1898bc2813b1fa4594408186360202047c117028d00d611185190b85000e0478337006a003c0da80370005023e066809d1a6e033404e81830f7206c42be808f0316033404e8183076600d40ea8337007e000c190857f00422a6a0eac6f319c6224465788bf1a1e0f4413d8517079a13640a2869d00ea1d8a0c5c0cd111a02762e48337006a000c20480cd007e177c0478259036215f42bf818b013a075c0ea81a10486083e1c887ba83af0c845a7418b866e00d401f81b10afe160c12c808f000603340eb820f03160dac52583191699083e5a783191499075e066820f03ae062c1b583211531075e1898a9a813b0cdc01a803f0afe000c20485df019a07941f6809d0fd106c619b8035007e177c2f6883d0722023e19b803500061024066803f0a9e06c431e871103424a242c19177063615f41d9808f136a2f1a0d8c337006a000c01f80cd04b206c42c181d703161bcc18d8cb7178d075e2bf85df0a9e023c0eb8bc08363102494481b106362ef212cd05d0199094e1b58a6c841f097c64e41d5816648da04ec87d110e3d843c382431ec20864122825b013900d60668251006a075467185ab0de60ecc0c5820f1eea01dc151827f0c1a078a0d6ca6b033717242fc416f94d600cc5de4035806a440c066408f979215fc5e5408d86de1d3201ac08f011a00d4128830514a503de1f98bca806b02340478035060a290201ac08d011e17241788337019a079407b8035060a15f4537857f0b120ecc00581ad14d900d620183ed0bc208642f69217251220f43d885a7006a027207bc08d019a03dc2be91df17920ecc2bf8589179606b45e340f787da1784046808f0b9217b441e87b11eca08b43a9815f0db60c144508a6b03361b84534408d84a205bc04680cd23be0c8458c408d84a203dc0b7808f060a297c3f488870fe6203c13286bb0016023452e416f81ee17240b740f7811e0c148e78321153615fc8fc800a811f023c19280f70bc2172412985ed10763d8409491f90072322c8e78ca51779094e07b8129064a47e401c857f239e2f2207bc20b011f04a407b80cd02520ecc047825118fa15f458e857f0b1200e40d68b1a81ef0944047857d019a0ecc5b580f70afe00e40d6c3ad0e1e06b4677408f84a2094c0478b1084a74474129921f0bbe071a129c251064a2d9a0e3d1f9007106b667b80a0826b06c41a440cd819a0cdc0c980fb019a0cdc0c98135066e064c066911d06be04240e385c9035a094c57a80331469094e2e483250bbe28cc0ebc6cf191506b6562810f864a28aa084c0cd066e064c07d835f0b0a00341fa81c702120ca47c28ceb19b618f4306829d073d042619b8193019a03ec3da810881f7106c68f83f501da03ec1eb81ac8213071c066800d03ba0d7c2c283370326447420d8d1f07ea0b247d780c901e6159c35c8109034e32cc7288e4918f21acc39b8745074240e2084c5c9083220f43d8810925560f6c58b410990b62c6207dc3f5059203b406381d705d603ec087803081a32b2c2c18ac6819b033487b817b187e177410f8337032647e412640cd836a071c19b8193019a1724129825902120cdc0c9826f01a22b6c56a86cf19163d341748ad284b32ab455f8c7d060a28aa084cab506422aba068c32118fa0c1451a40cd836a0cdc0c9825304de04242e480cd04b22ca459786cf254d) (ReplayFast.packedGroup 6 0x3600a800d22a647e420a401582b600548a98251026e105200ad15302b6066c2f2843d007206e42ef8337002a062c02b8bc8802b177410f85c31a5a03d400a81590272476c7fb804b196a137428084e902e5066e135800682b7087c0ad816522a600f40df87b50336436465286f90396015c56a8b67031e2ef20e5ca5b146a063c547419b807a00e40cd84ff0b920eac5b380211751066e52d819b146906fe0ad8fd9000d06a63da800682b7454c0ad80afa3f202ba0adc5dd22a6087c01c81b90396454c2e4803d0bca10f42f6883b1ec2170c0df824d21b23f1c652815902b61cb439590870351072e2ee821f22a6001c6968175049a06fe2e4818b172600845f841b983162a6a0d8c325147d06be10e9202835b001c0018ad11462082c5614133a3760a4c099419b8b920ebc20c838314c9064e55d82a7160d064664591f706d905f603b81da82e716cc6b4416fa21641120aec3c72575054e2898442814b0104052414b871a10041304107821a2abc0a58ad881a3043456084010316177c2a7810d155a2b2408392b303ce03420a5c10d020e17d40f38ad6829304341898aae825f0c6c558412b81b2003c5614127803e461c5f841238806172c2c185f5008a04aa046c5ab0119010607685050bb249a401a88ab0d4e010403a84f30d6e051422f83d5228d04360808006821310042e585ef020f0f9441e8ca1108d040e28291a6820303b428281ca811b0e9c388827d0d621adc0818f01011903f62e484030bc208641ee92790bde0bd441e88470eee3d943ff8efd0672490a05dc57d017503de30d817c81e3173421440358bb200d206fc01f17c503760f2810881b30cdc0c9403f866e00fa05fc0d904b902f62028262816b088416940a58bb2141401a81af0295027627f921a81370b74522407f825e0852035c5e1045617b2003c537000d01a60ab81e2807b177c2f08b94806f168c232920901b900460599240800f004401b8039000e00f404d8b6714d60e4c8fc8ba8806f00f400385c9002229ac04d8b6702de0e4c38890d91751001e003821f00d2059404d8007002200f403480370706177410f85c30a3601ac0fe85a108ca140415c815d01be0292035c06b0bc2066a035cb9304ca2e4201bca5b0bc2231c01b8a9880d30e0c01e8011000e00e42ef83650336177454d80350756231c0c284f71532324c65b82a106f2193c23390f0807b0c9403480110642026c52985e1000e00f40c285c90bde13dc2e4809b14a6100c2f086cf09f2091453682a101f232dc7d484f280d30044190809b14a6100c0018a67070220ec4238f610ffe3d341a68421034229a41c2871106fe0a4c20a403d864a0c8400880070136294c53785e1007a0d944b180390b1200dc536403d800618d45334037843e17742e1851b03fa1c3c1468c7480230044003402396f2311c00f401189460f243dc8175046a03ac4218505236205240528100800f00dc0088007013601ac01e85e100d2008c53581ad072620ec5d48f61194a47e407b402386460eac46384f7004501a604d8007002200dc03585d9006a010201ec09b000e004401b806b16ce0c8c3f48a5b110e00f403487f303e62e42035c003015a01ac5d99187179101ae07c832300d6045c5429187153501ae0359187062e2fc2035c5e1181a007c0938122808314140d7403d8a0a042c08881af00d611242d485191f9d00de008809b1632178459480410136004458c85e11652001c07c8117166e102410782448023004403f803d0bc2001c07c8403048a3d843fa9035070a1eec3d88f4f02be20ec19280370006299c899834d14de29a4230809d04a5004601e807f0bc2001c07c8403048a3d84008403d806e026c93e809b006e0c84529800316c601fc2e584ff007a1fdc3fe87b10fe644cc2f78b6b026209ba01ec09b00062d8c1a6803c813b17d401c403780fe001c01b81170806178407c82451ec21fd43dd833d01230c6c00f4037800e026c08b803680ff01fc1908081864a290203fc007022e0202011c2a71531001e03f85cb0046026c003800301222d9c5358bb30bc213fc01085ef175220ec41e8f610f6244cc5e48131194a03da048c07f0046001c04885e1071e17840018a85075613dc27c8a99230e0a9c54d409180fe008c04d800718fa296a03fc09b00462c642f08b29000e010602b8a4880470c94011403d994a2d92011c00700060c8453384152402436414386f9052612b453440138642294a003c007002601040118505003613cc5e5858301222f1a011c0410046172c1f4850509e609dc064847f045d008e00380130082141400d84f316a2160c0488b4c800f0c140118013025201fc04e85e10b9617b441e87b10006260c5d98ba904624114204803d24ae4a2407e8006813b008c0c8807f8046004c0208b290a0a13cc03f8091816a11242d482a10eea10ea03fc5e1017a2d32011c0130082026c58c802300d3006c5ca858303ce2e42011c09b00262c645b3804100362e541c1880e80270c140d8801300820204190802300d2079c00d8bd080d3172c2f084f9063617bc022801e804715f42c1850509e601a405a8449004501a618d8baa8027010418281b10a461724009402385421dd426340138bc2079490b83350bda01a441e87b10642004c0118f4f25560c6c0b68163017e25cc078401380d2)) (q (ReplayFast.packedGroup 6 0xdd200fc00d22a6007c5bf8251000d007e0038305001a454c2e485e1000e2a1427f820b0bde2ecc41d835f1ec2322c6528c02802b1774696821f01da14140d7901707e1004e18f8b62800f001c0068090801f0c9452b4007801a007c0079153000e043406c8b7f15da17842e483af181e1c3c00d8c0d00e22d0422d8d2d0095001e006801f001e454c00380dd16fe0e4c5424007801a003c8a980070bbe06b42e4801514b62dfc27f85ef107a1ec47b2801302262c6200ac00d003e0084006800f035a001c00f915311721ed4524809d00ce1404153857f1535001e0069153007e0d7c0038aec802700340d4812a801b004c182801324c20054006802b0b96288420081e90d6a1edc44480130046010420940158026498400a802b001a1ad43db888904aa004c8a987e90082006c5e54015801a00ac35a87b7111221dc34f81f50f5e3d840b3825507ca172c00981e5066e454c0568c310fd227740358bc9183a15f496085052242112c100400d8052004c182800d0056005401780130066010400d8b3d062e2cba019c02f071a0f740fa8b1d16762d6c2f0840301fa49cc27c80f905da2d52017c5df0d5a16140a58b12802b454c0068015163200a69308012802b00348a98013002a0c1459b4015802600ac00691530b920ebc0fa8b5100362d3a009c02b03ca003419b9153005e0e34009841d212621e40d080150b9609540b386b5144207ec01c835f0f660efc2be858b0052489c1fd80c50fba0d1c0ea80e10db617642224015802609448a980350056004c20e800d22a6079443c802f0a9e00cc2ec80b502f2150c694801501e61052019c1f50065004e017802b008a07a412a835f002501160158047005e003402281c6808f00bc8a9802b008e07a412a835f24f9011e015802f001a454c01a80458d5a06c2017c02f04a2454c0158045001a454c524831d166d00be015802f008e09540e34047801a454c015802f0b922c6452485e109fe17bc41d8f6113ba095a017d153005600bc022c255006b0d7c20a402fa2a6003458c8a4907262cda015c02f04a200aa017c02b24c200bc8a98432805f00ac017800719e2025c086800706be0c940c5812c80670c94526402f8056454c086800706be177c67885c907ce062c0178217012e06e409389f509fe17bc7e5883b107a1a8c35087e10f623d9489d90450462111c3a9816d02c60cec06586df006a00cc60e4035883a34a40e08879037645e402380928067101405e824f0df606cc11c402fa2a60434003835f0316003404b8b4e805700ac086802f001a00cc01a8aad1596461c00d8ac8806b003408685c9060a17840979187008a17bc2f08505021a1b3c27c8c9501f200d400d8192806b2c2c1768b04806700ac017818b0066003418280d1008a203c20185df021a172419086cf020e3d340208557078604e2019c305021a003455c8ab100820522015c02f00560d7c0038438805700bc0158ca50066043c2ef83dd026a0c9451940338056062c0178033064a001c16490d91f8e1c8465286bb14be296407f8035012a0622019c02b21b21c1c3868ca5005e0c942ef83dd026a001c0c5800d148e2a4c45881e102462a42015c02f00560c94207402b801a00ac192818b0bbe297c52a8a3f021213dc27c82a714b900ae19285df07ba04d4003818b0066011440785f50bbe0f7409a85c90d9e3d342ab80090e1a1c44383802b03c22a42019c00d1486293452380fd011a13e4525402f801a454c0178099021a2ad48c3803281330d7c0038ad5146a082c562402fa2a6062c017810d00672bfc0869153060a01042278ae2805f454c006818b005e106c7e390d90d76329437c87210e561ca40198ac51726001c07f803500af02547e8403380ae062c1f385c90bbe00cc27f85ef1f9620ec34f8f610542414464585831835015e5248191151d00ce0dc8033183900be8a9800d03160f9c2e485df00ae176404c8ac51632296c4ac80070b56085c27f85ef1f9620ec41e869f0d461a843d88f65088203bc11887530a2200bc28b80cb0dbe1fbc22882410cba018a04cc099146a0e4c57140998b5602640648c93013a2cdc5f785f50b0620ec41e8f612276322c74e83a717c902762e48021149222e40338583153102662e485df01322cdc53c809d096902662e48021149222e403385270b061a7c1508a9880af2fc40dc80211725003602b926100ae03ac0528137001a051c0fa86ad015e026209bc05724c2015c07580a5026e051e02b85dd01d60434006821f066e0c1402e81af24061a7c696906f0736012c13e88890e1e1ffc0a3413780ae03ac052818b00ae1774086800d1592310409b413987ba2b2409a8af880af1ed402b915304a21052057c5c90bbe0f741c68585083234b407a8261107a057c1df87db1eca0d143aa82670e29015e00687b500ae02bc009c325002502be003800d0bc210e41ee838d0d5a0d24156803880af454c05780390bbe00340c587b5026e297c02b8b6a826f001c35681a28057062c015803d864a297a015c18b0bbe0f7409a83251525003601e821b007a1c3c006810d066e00ac025c5dd01d6087c02e81af240608ec837928c805700f400685dd005500f60069261001a03ac0529153001a04342f2843d0b9200f419b85ed107a3d942ee80eb043e01740d7869f257208ea00ac4e909b9) (ReplayFast.packedGroup 6 0x4c0b980ad00ea052c02083ff06850376190814a802702b4005841d06423d640a5400b801605b48a9800f8636052a005c07507da004c06e91f90d76473c005827d0296178c0b9800f026a0332007c321001e02b2009c0750ba2082403880dd002600b40da800b258e0332009c20900e203740a583ed0642269c05680cd07ea0c6c0b680130256064400585e30ee207ac3dd819f02e506461d68cef0a2a165c0e480a08027269c066819100720eb4009420981ba1024203840302da05cc7ad814a840f0f8c1f5809a80fb424c03e887883fb0d9c6fa41fb81c202f40499223021d071e20d80a1061107161fb821f06523a0c38f8ef321f219ec34d828900f60d420e1c02903ad07060a585dd005217640eb40e3838207140e181c71b49031e0638c5b01c602ac01841f7873a103421183c90ded07d60fa8e691e2a07b46d241f583ea39740f78d9083eb07c40fc8d7283e70e2c1c6813683d302f40878307025d079e8c380b5060e04e20f0c0df063202f20edc1690189075e05e8093230e043a0e9c50d06e5051e2e883e30eaa18740e9888902be1ffc18d80b9028e07561cb87ca83a718740b381d18636037a0e6c1670c3906560ca88768397397c6c981ef1e2d071e0e2847b1b6107160e081c3092211e46d341c3892a124c10941c184963cb424b84811e5d06e60dc81d30cca08220dfc1f91c9106f60ee90b10a3a09a20dcc1d3037212242388da68373367c23e8f1a83670fd41ec41898636062403589a701bd06c606c831b02b105ae0b5809b0636058a0d7c159062e05e20b5c3170642017a078c7b11eca12d443b80c90d3e1ce204ac76b0cd502060378b11012a02045e7900b0ed210740788385084e0fbc59285d7164e0e241478aae81e30254040806f162203c45578291179d03c604a808100de2c4450d81b522fa175c5978b25165a2c9c1f386e5064e03c40b5882281032ca40d78080831f04fc03f406f80de2abc63d809480df063c594802d00de2cba0c7c0950eca02540c7917f165d06be17d8094831f02543b29207164e4a9c1c58f610fea4a52037c0950eca481c59385e300de104437c818f07522c920d6c767003d06a630c8620834f02540689187013105ee0bd842480f709ec03d41a3837a070c36286cd1e95068607e8c8b025d066e25b804f2195064e2e984568323178c0d382268007000c685418d8006463a0c5c003171d06260018cc2830b000c566417980062b720b9c003152d05b60018a8082c7000c5d8415b80062df20acc00315d5052e0018a9e8293000c61d414780062fb209cc003169504de0018c088267000c612412f80063082096c003186d04ae0018aa8824f000c5d0412380062c32089c003184d043e0018c32821b000c5ff410980062f5a083c003187103fe0018b5e81fb000c61a40f980062e72079c003164103be0018b8681c3000c5cb40dd8006298a06cc0031605034e0018c2e81a3000c5dd40cd80062a32065c00315e503160018c168183000c60c40bd8006304205dc00315f502d60018abc815f000c58440ad800629ca051c003178902760018b6e8137000c5e6409980062f5204ac0031661024e0018b528123000c5ac408d80062d12044c00316b901d60018a5080e3000c51e406b80062cfa033c0031801017e0018bf480af000c552404d80063052025c00317f5011e0018bd2808b0e8c09991cd1f4501060018a9f152e0e1c546403f878a205201ac05f228900be001802117ea04040174033816614140a7402f80060c5c5e640218006498463d8021005e2d1460c8b8718120c840c6831b19162eec1c280df0f7602cc14b82331eca216c6908f7705c2467c13a86db05a2031c0318075066600c2017c003004231ec93091d7025200bc01a91b9006500d600183e316be2c845a585e3026900ce0018ccb00660e1c1908bc48067000c1a1803516dd00be001926118f60084017803306362cfa019c00305aa332c8eb8129006600d418d9232806b17441f19035256a0d5c3d387f50fee1a843d88a0702da0cec3f580c101a61e5418d82c68067000c18d8b7c804306ec63d9207194a09f4017926b00420192017c00306420c6c5d84023804600342ce80388047003401c87b523f2008a015c41b0d760254915402583a202ec012843509123c92012c4951e3d008e01180031991008e0018a9f14e60c4c540400da20631ec001800d00462234608402380060c94546400d80460094006401f800633ea006c00d064a003400187b5064229ca006c0030f6a2f3454f83e70046007c352802b18420c9c0448b97005e21f4623875118661b6c0c285ab196e422c3f28c2f0a2e28a422884fd0142400c396807505a21334006402f880e086420d8f610fd6091c16080f90d760c32015cca5004500a6001804c80471ed4446841480430e9c0e282990146481200fc00319f62a7a006c1cd1cf5001e68b86db0889000e00680cd0006001a009c3f504e60a5c1d08df28007000c007c41b1a3e3f1c86c86bb07661c8468d8056801b001c182800d0042007c003800f04a206b400981e90bc2026a007c01f000e008c0068cf1001d008e1af85df001a172400f80070d9e0c946458ca5150500860038305043e007c003800d0f6a177401082510027004c52b4021801a007c003823d080606b48fc90d90b8600e437c85110b0a))) (q (q (ReplayFast.packedGroup 6 0xc8c0d3400d801a00e200bc5af002d01064388040802f005c069812900fa008c00f80dd064a168c2d58741007207ec91c812e804f0c8c192809a802f04a42d785a301a600e400685ab00fa15f407180170586033419281fa802f009c00b40e3825201f40f080e30126054c08740e3863201ac8c3810c819b033409c40d398f609440698fc901bb0c9418e805e81a70c741918162819b04dc8c38112818f3a8c6c381ed1c99030e6bd8e9d03de390205ccd25013102c63768353255e33ca01ec03d172616b4093403d807a0bec09340af87da0fac04040ad8a2a434a055c007021100ee244803a814f161c01d409588fa00ea042c477007501ee23a803a80f311c401d402b87ca05ba00ac0e90029005e00b802a80e7039405540238252008a038c62701ed00de325819a805b17442204007938e001c01b83250015004e03880ee800f00dc005802d000e1ed4191809a800f00b401b800b000e04c40e14007805a004c0eb802d002602f404980d902ce00dc3878597214614540e0800680e306144d380f2809707cc0254037a3f200da032c5cd0ba2022201bc03724c2004c007831b006f00dc009802d0e1e02f408080d900e23bcc032810f188e221c3c381b7002a024a032c5972146145404281cf0ae6019427584e5029901c601680d90026006c0f44037805a05aa007c00f01bd004e1d889c7002600b438791f9006e1d8c1e683c5069e09cc0b54037833a004e4e3801300fa00dc4e380130b3e01f4930870f19ee0eb42cf8201028a1c3c17281bd18e9004e8fc801280834514020406780ce072a009c9c70026141403e40138e1e01cc03886b70d620a243a683ad028a02543ad8237002601ec053865b00b20a0c64290b900f244c487a90ce814f1d6c1738c85226207140ff901a80e301c4039c9c7012a00b4387873500e61d8c1e68c5302d501ce1d680a68027271c1d68183002602b403980a7242205dc08584f280e7271c0c18013223e168c1d6870f0e9a1bc47b8814509e601cc01240ad938e060c2828012814f1a3c0a24095875a1c3c253830f079a0f140a292a10e91024604880951bee0d84709409586c607f2048c4a91c1d021e2c6803a80fb00a4005405b85a20a5c0314035810e01f402d8a7b006a126c32c8681035602440a7800a8123016c53d80350baa127424d85fe810f024426c805b14f600d40e9805b14f600d403e8087093612742ff800a8123016c1528a7b006a126c04840878baa135c043409189d6068a043c1d3001501f602d8a7b006a126c32c868103564a14094805b14f61a04043865900fa030c01884d7012233142e1851f09d60be2048c07d09ae021c06180f5023e28a203ec05b14f6196434081ab006a126c6ff407582aa0762038c07500e1019e03381f90491009601284c7007501d6366822480e310dc76340679b5607c46ba40578202002a026c1ad00520c9405e404b81760e1c0654049898a038c01d4041898206e401d400b80821ed40054041815a454c06e403b8076010417980d2808301043b5860300831d9c0d6805724c203e40258041080e14dc057804900ce1744208830f020e4b1c1d4804c8097012403381ad00ae174493080f90a6e02bc0fb804b08121d9c80a8107258e0584026404980e201247dc81ad00ad01c62d680498076034c024850f0bba029a024c03b1532034c28180491f8e0fc414d404980761d94069403b86360244033807d24c201d401d8b77080601244a884ab0fee0e1403880e717b9024601d855500fb3eac03ac0b1007501c601d834d00e1011e1cb8104807700ec1928056807700ec0808321008d00ee01d83df00e900ee93080af00fa019c02083ff071602e43fa8f610fb204b401d801b020d01f6057804107160f8c93080f9222e07ac3fb85b51eca045491840758636012a037c06f016a032c0b8812280df06340ed808c80cf019c5a68091012a2c6c03e8067169a024404a8b1b179e01d45ab900b00de2adc102819316a902560488c7b00ce2d34048823d00ea2d5c04a80410ed210c204ac5d7012101f604a8b4280eb271c048406780ce0c94525406f98f60242033c09100e2498458d80910a1e019c3fa87f71ec23d946458b5700de2d0c623908d16a901be9308b1b00ea0c84037407581f60c6c59c4067a4c22c6c048834d0636019c5a180fb1671019e18d929506422eac5958f7f070a143c25187b900c2031c1e38bb502ae05d41c3838d12be2bda024c32106362eac02487bb00ce01c62eb804080cf322c2178bd0809303c47bf4041826601240338c1b00e22e240208af700ea308c95386ad06421eec6028bbf233609cc6908b4880eb04cc2cd8f9b009214240994071a4c201260248c1b00cf16b40994049864a2a42020cc67026500ee64580f8802700a4005400f801e056420f8013021a461c03580230bba31040b54013801e056419b801302620084192816c8027107c4218022801f056c00189a70d5a01ac033823f04360432005c00b002600ec1ca803b0082004c0058879001e05b409083bb230227b48b18458807701040b98013001601d4038915302960ffc1c5887900fa00ec18d816c8077052c1648119134e1e9c066869f0d2600ec49a404180163dcc020814b0026002c03a807110f2012409280cd02da10044d34041a342004e00980ad0016429406e4013a2a6) (ReplayFast.packedGroup 6 0x440348c968027009c0b54005802e0014016800f00160acc059800700b600648c587b50042011c8dc818100261a7c0a340198e22006a00bc0170d161a3c00c816b083640140e34019a3a2005e007800b002e3ee40028729002e1cd4007800b013e1a2c347816b038e0ccc06b841b00321ca439a82df228e1b6401b8d42803300b400282b30e52005c01e800f001602cc00381dd0316033410f809f0d161a3c1e383d30092035c02282df18f200ac00c8e6280930f4c1e391a5008b071c0b5403d801e002c059802d00370dfc20b800706f60cbc0be40178e5200141598017001a102c7ae4017800a003c00580b3019a0014007800b01660acc3a0872900420ac439a8017007a00b400d80450092012c04e4049800a0ac415987290e821cd4007800b0166005c010803d00360114025804f009218740af816706aa0342024c0c9000a0ac415987290e821cd4007800b0166005c01e801b008a1b2c31f826d01aa1f04003876701223db485480190136050c0248eb8809f17441f6822f0f5e1ec47b087f7000e1d9c64586dd01f9012e35282d70a4d01161b88e52807b028c1908767025d005e016807703ba3f6c1aa80ad002d00667328dc90e820b6c7308691014e0422004c02d1f0e21f47b0832103420382002c00500121d0c8e84009801205ac007810300150026002800f001600241578019008a470200cc005003200b404e83bb07620edc0bc80d101361ab40554019800a00243528ee50e860012004c6470836002414b81c70e864012004c1a900310016004800f00160ad400286470d160064171808e80330b7c0e34009803200f48d7800880531d04014403d82d6006615a80050032414c868869923da003c0058fb90042077c829842b0d3e1a1439a8741007a065427b815100fe06bc01880c6807b003c00581df1f7200b428283f902a20d2c03f83ef22ee0cac13f81af0d8a0d4c10680668033003c00582b5000a0b8c41c4005856a003c0058103000900263da800f00160034003802f008e016a002c005220200143a08019000a1cbc74a8ea9001205ac1b18359025e0c8405140058d22003c005801900c21934016850502a2053c02980db00fe045c08883f9126a05ac21583ef22ee3d6439483cf0e6a1a2c1a980b104fe001403191450d3a136c275811b035e012c01e40198c9a003c005828500320fe2023c02d001e002c015801b000e441201ac03501c10106016809d03d6028a01fc69f017100e6007803e804b00942d585b1008100b600780d2804f003c02b4023a53e013c02a400f835a04a40138325001e036401180970385003e007823d0059003e0948007035a0c94070800f083a07940e08542805b06b409480268053022c06181ed037d009e014800b0f6a009a014c0070072002c0148021001a0c94016812f017a038406c818b080e178c177403b8076011a02ac05502a1010e0ee818b1c8a392c03d8e42807b07d401e8067012a010c6ca400f84a2003a026c10f040a02f2007d261214a003a025c087014e0522024c38b216a3a32023c0851e4501161e29182807f1414005403d9cd239b404a8d76807700ec03c80951b4100ee6d4803b1e3900c609f8074803f058400f8020801b00c400681bb01510036018800d001500c665280038042000c00fc04702d5004e02f80e101fa10243b887bb1eca329c7c3809a8007004c001801f004200c41c681d08063174407080070069000e0018013a4c2003e06e800a800700c40108007001e03840018012801f174401a831b001d00d606c805f017a235407e4031804201f400392610062036402f80fd01c249643dd8f651f0e0f2c04d403187da000c21087f7079605aa010c03f24c200f4040803f020202d401080f322a6024c09c838b07c6033c01a40218042141401f4021807e00f40408101008a113405f8073006203cc05a8007007e00f40409153012603fc01092a7011a1eec0ea817f103e022403281b2808b499401fc00b007e01ac8a98319012500fe01f8ca5027100fe0058029011a454c049803d010200fc035800701fe080c67880f2807f454c0498319001500d600380fe80430cdc8a9809301fe008435680b4804b012401a8024807b454c19080928057012c02280d88037498401581e5007e006c00b803d02d2345c30e86db0d3e1a9426a809c803749840f2801b031500fe930802b03ca062c0d2803f02d2006c089403f834a498401581e50316187435280a301da0f5c01f8165002d00fe30e86a501461a7c076803f25a6345c36d83f505020bac1668071027a061a015c139034a03ca00bc017016a048c8c380ca802f01b4037802b0132023402689af00161ebc9308f61002e001c060409980de01b40f3802b8112044c06280650c3a0c9c1c4802b0d3e1a94133809925a606b4005406d83ae012c03680bb0112044c06283ff134d02ee11f8137074a0232036c0b50176048c03680ca810b36bc0428f3081a7498400540cd85e6007e00f915301b20c840bc401f80b6002c00f8767064a036202dd1b9231606c2022c04b025e0e2405e402d835a003606e800d003e0114013400d8252001c01c832500fa008c069812f03f6024c0708c8b0f761ec42ec8f65001a00b443b80270a2e04ec34f8d210cb2016a006c5a30019005e0778c8b026d0036094800d0b5e01f400b8fc90b56)) (q (ReplayFast.packedGroup 4 0x3ac02e80a50b860b7c026817b0a41006e00c801b0d4a004420887671f860ea401081cd01bd006e18b80198026026c007800b1f72058c016809d081200b404e800f0022002c28280190f761dc40554019815e008400887b11eca12d4647803f10ed005e00783050015004e20f8011005a05ac190809d040e004c02085e323f20422009c41f02d6003c1ef800a8023001c0668005001e002c1dd80b3057a0afc01c8024800b004c00282ab055200440168007019a062c0ee8e51005235c2009c01322ee004c0028293001e002c00b801f023a05aa00bc0130652001415282a90e6a3d540064013800a0a4c009816b0f6a0034009c01323a21ca439a8741001e002c00e8021000a0aac1548011234607640ae815f08c642140cc861d0062016434f822880270334008c00f0016004c08b801300220e9c007800b0d22005c3a0873b0b56006428280228033003c005842b000e001443882ab007605040b587b5032e00ba00bc011074e001400982ab001e002c0c7803902a1004e0078033001500460028677005a003c0058013002e1d0439a8729192e004434781570106078c7ee840d23d60f1c1e4835d00320144050856680330014007800b0cee005c3a0801101063f74155808e802f0ed4009c0131f8e00140098295000e00b4007800b0e82) (q (ReplayFast.packedGroup 2 0x440f2802d004206242e8803480070004007800b01da3e4c1e78f590022079400083f5005a003c00580ed1f260f4c1398017000a000c94e83b1000e02dc15b92bd1f8a010a001c001001e002c08e800c8003005c00c801103ca006c3528001000e004c01080030011004e009800701fa0044007800b0bba) (ReplayFast.packedGroup 1 0x186030001000e3b28001801e002c00080032342117400640038002462c000800f001646e400180070002003c00580150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29579 : (runProg 6 (evenMask 217) (s29579,get4 s29579 0) p29579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h56 h62 h64 h80 h84 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z4532,Z599,Z599⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7075 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4821,Z927,Z927⟩,⟨Z1827,Z6114,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4082,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6398 u64 64),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R (R Z3022 u60 60) u63 63),Z7554,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨Z2246,(R (R Z6785 u16 16) u80 80),Z2246,Z2246⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4656,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5658,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3989,Z174,Z174⟩,⟨(R u84 Z1017 84),Z4861,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7439 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4134,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5068,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2133,Z6538,Z2133,Z2133⟩,⟨(R u124 Z3079 124),Z7742,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z512,Z4372,Z512,Z512⟩,⟨(R u124 Z1446 124),Z5293,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2277,(R Z6847 u64 64),Z2277,Z2277⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),Z4753,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1734 u38 38),Z5962,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2530 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1867,Z6270,Z1867,Z1867⟩,⟨(R u56 Z2846 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z383,Z4170,Z383,Z383⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨Z2182,Z6606,Z2182,Z2182⟩,⟨(R u124 Z3095 124),Z7804,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨(R u29 Z1475 29),Z5447,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R Z6900 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4778,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z6042 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z7346,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4056,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1139,Z4967,Z1139,Z1139⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6334 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u62 Z2963 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨Z2215,Z6724,Z2215,Z2215⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z563,Z4472,Z563,Z563⟩,⟨(R u29 Z1503 29),Z5515,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z6958 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z611,Z4562,Z611,Z611⟩,⟨(R u29 Z1567 29),Z5593,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z7089,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z953,Z4831,Z953,Z953⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,⟨(R u124 Z2662 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,⟨(R Z1196 u88 88),Z5016,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2065 103),Z6422,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3028 124),(R Z7604 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z500,Z4330,Z500,Z500⟩,⟨Z1416,Z5248,Z1416,Z1416⟩,⟨Z2253,(R (R Z6791 u16 16) u80 80),Z2253,Z2253⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z688,Z4733,Z688,Z688⟩,⟨(R (R Z1656 u80 80) u88 88),Z5693,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3994,Z178,Z178⟩,⟨(R u84 Z1024 84),Z4884,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1852,Z6206,Z1852,Z1852⟩,⟨(R u102 Z2779 102),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,⟨(R u93 Z1281 93),Z5091,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z6558,Z2152,Z2152⟩,⟨(R u124 Z3083 124),(R Z7758 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u84 Z1450 84),Z5420,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2283,(R Z6855 u64 64),Z2283,Z2283⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,Z4757,Z767,Z767⟩,⟨(R u102 Z1749 102),Z5986,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2550 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z4023,Z247,Z247⟩,⟨(R u93 Z1070 93),Z4930,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6294 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7464 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4199,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,Z5128,Z1347,Z1347⟩,⟨Z2186,(R Z6626 u64 64),Z2186,Z2186⟩,⟨(R u124 Z3100 124),(R Z7831 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z548,Z4430,Z548,Z548⟩,⟨(R u93 Z1486 93),Z5457,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6921,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z904 u20 20),Z4801,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1808 103),Z6062,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z7363,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z287,Z4067,Z287,Z287⟩,⟨(R Z1144 u88 88),Z4973,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2013 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2975 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z472,Z4228,Z472,Z472⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨Z2224,Z6741,Z2224,Z2224⟩,(R u127 Z3300 127)⟩,⟨⟨Z568,Z4487,Z568,Z568⟩,⟨(R u29 Z1508 29),Z5525,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R Z7021 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z615,Z4568,Z615,Z615⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5603,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2500 49),(R Z7106 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3954,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z960 u20 20),Z4839,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1835,Z6150,Z1835,Z1835⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7417 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4102,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨Z2083,(R Z6446 u64 64),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3032 124) 127),(R Z7631 u64 64),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩,⟨⟨Z504,Z4346,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),Z5258,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),Z6830,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z715,Z4738,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5732,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4001,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),Z4907,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1857,(R Z6230 u64 64),Z1857,Z1857⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7447 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4148,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6574,Z2159,Z2159⟩,⟨(R u124 Z3087 124),(R Z7775 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5426,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2288 124),Z6863,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4763,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u102 Z1755 102),Z6002,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2554 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4028,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1083 93),Z4953,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1965 102),(R (R Z6310 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2895 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4204,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨Z2191,(R Z6650 u64 64),Z2191,Z2191⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z555,Z4446,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5467,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6937 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,Z4807,Z908,Z908⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z7382 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4072,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1148,Z4984,Z1148,Z1148⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6362,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u124 Z2987 124),(R Z7500 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,Z4235,Z478,Z478⟩,⟨Z1395,Z5222,Z1395,Z1395⟩,⟨Z2235,(R (R Z6764 u16 16) u80 80),Z2235,Z2235⟩,Z3319⟩,⟨⟨Z575,Z4495,Z575,Z575⟩,⟨(R u93 Z1528 93),Z5535,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4651,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z5638,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z7171 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3978,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z970 84),Z4849,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1840,(R (R Z6173 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2714 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4123,Z340,Z340⟩,⟨(R u24 Z1209 24),Z5062,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2116 109),Z6506,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3037 127),Z7733,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z508,Z4352,Z508,Z508⟩,⟨Z1442,Z5270,Z1442,Z1442⟩,⟨Z2272,Z6839,Z2272,Z2272⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4744,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5774,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z7265,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4005,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4914,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1862,Z6254,Z1862,Z1862⟩,⟨(R u127 Z2831 127),(R (R Z7453 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z366,Z4163,Z366,Z366⟩,⟨Z1311,Z5105,Z1311,Z1311⟩,⟨Z2176,Z6594,Z2176,Z2176⟩,⟨(R u124 Z3091 124),(R Z7795 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z539,Z4399,Z539,Z539⟩,⟨(R u124 Z1458 124),Z5437,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2302 45),(R Z6880 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4772,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z6026 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7318,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4051,Z276,Z276⟩,⟨(R u24 Z1108 24),Z4959,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1969 102),(R (R Z6321 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2942 u125 125),(R (R Z7472 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),Z4209,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5152,Z1359,Z1359⟩,⟨Z2209,Z6690,Z2209,Z2209⟩,(R u127 Z3242 127)⟩,⟨⟨Z559,Z4451,Z559,Z559⟩,⟨(R (R u93 Z1499 93) u125 125),Z5509,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z4815,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1823,Z6094,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4077,Z300,Z300⟩,⟨(R u24 Z1154 24),Z4995,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2047 56),Z6382,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨Z489,Z4317,Z489,Z489⟩,⟨Z1407,Z5228,Z1407,Z1407⟩,⟨(R Z2240 u111 111),(R Z6778 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3324⟩,⟨⟨Z585,Z4527,Z585,Z585⟩,⟨(R u93 Z1534 93),Z5545,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R Z7067 u64 64),Z2475,Z2475⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z600,Z4534,Z600,Z600⟩,⟨(R u29 Z1556 29),Z5587,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7076 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,Z4826,Z928,Z928⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨Z2626,(R (R Z7407 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z323 u39 39),Z4083,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6410,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z3023 u60 60),Z7555,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z497,Z4325,Z497,Z497⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨Z2247,(R (R Z6786 u16 16) u80 80),Z2247,Z2247⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4674,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5666,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3990,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),Z4862,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1849,Z6194,Z1849,Z1849⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7440 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4135,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5088,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2136,Z6542,Z2136,Z2136⟩,⟨(R u124 Z3080 124),(R Z7747 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z513,Z4374,Z513,Z513⟩,⟨(R u84 Z1447 84),Z5298,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2278 124),Z6848,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z4754,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u38 38),(R (R Z5970 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2531 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4011,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z6278,Z1868,Z1868⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z386,Z4171,Z386,Z386⟩,⟨Z1327,Z5117,Z1327,Z1327⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨(R u124 Z3096 124),Z7808,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z545,Z4426,Z545,Z545⟩,⟨(R (R u29 Z1483 29) u61 61),Z5448,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R Z6902 u16 16) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3845,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4779,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z6046,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z7348,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,Z4062,Z284,Z284⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6338 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u62 Z2964 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z465,Z4216,Z465,Z465⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨Z2217,Z6729,Z2217,Z2217⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z564,Z4474,Z564,Z564⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5516,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2395 45),(R Z6970 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),Z4563,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),Z5598,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R Z7094 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z954,Z4832,Z954,Z954⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4096,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1197 u88 88),Z5036,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z2067 102),Z6426,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3029 124),(R Z7611 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z501,Z4332,Z501,Z501⟩,⟨Z1419,Z5251,Z1419,Z1419⟩,⟨Z2255,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2255,Z2255⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z689,Z4734,Z689,Z689⟩,⟨(R (R Z1657 u80 80) u88 88),Z5710,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3996,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1025 84),Z4889,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7444 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z354,Z4144,Z354,Z354⟩,⟨(R u93 Z1286 93),Z5092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨(R u124 Z3084 124),(R Z7767 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z524,Z4379,Z524,Z524⟩,⟨Z1451,Z5421,Z1451,Z1451⟩,⟨(R u124 Z2284 124),Z6856,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z4758,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1750 102),Z5990,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z249,Z4024,Z249,Z249⟩,⟨(R u93 Z1076 93),Z4931,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1961 102),(R (R Z6298 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7465 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4200,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z5133,Z1349,Z1349⟩,⟨Z2187,Z6630,Z2187,Z2187⟩,⟨(R u124 Z3101 124),Z7833,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z550,Z4432,Z550,Z550⟩,⟨(R u93 Z1487 93),Z5458,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R Z6931 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z905 u20 20),Z4802,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1809 103),Z6066,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z7369 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4068,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1145 u88 88),Z4974,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2976 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z475,Z4231,Z475,Z475⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨Z2225,(R Z6747 u64 64),Z2225,Z2225⟩,(R u124 Z3309 124)⟩,⟨⟨Z569,Z4491,Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5526,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2457 u16 16),(R Z7030 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4571,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z7126,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z163,Z3974,Z163,Z163⟩,⟨(R u84 Z967 84),Z4842,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1836,Z6154,Z1836,Z1836⟩,⟨Z2681,(R (R Z7421 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,⟨(R u24 Z1203 24),Z5059,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),Z6494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R Z7696 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z505,Z4347,Z505,Z505⟩,⟨(R (R Z1439 u20 20) u60 60),Z5261,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2269,Z6831,Z2269,Z2269⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R Z718 u80 80),Z4739,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z7200 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z184 84),Z4002,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),Z4908,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1858,(R (R Z6234 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u127 Z2828 127),(R (R Z7450 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z360,Z4151,Z360,Z360⟩,⟨(R u93 Z1299 93),Z5102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z6578,Z2161,Z2161⟩,⟨(R u124 Z3088 124),Z7776,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z532,Z4383,Z532,Z532⟩,⟨(R u124 Z1455 124),Z5432,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2290,(R Z6868 u64 64),Z2290,Z2290⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z776 u111 111),Z4769,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u102 Z1756 102),Z6006,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2555 113),Z7307,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4031,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1091,Z4954,Z1091,Z1091⟩,⟨(R u102 Z1966 102),(R (R Z6313 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2921 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨Z2197,Z6658,Z2197,Z2197⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z556,Z4447,Z556,Z556⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3856,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),Z4808,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z6082,Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R Z7396 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4074,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1149 24),Z4986,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z6366,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R u124 Z2988 124),Z7520,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z483,Z4313,Z483,Z483⟩,⟨Z1400,Z5223,Z1400,Z1400⟩,⟨(R Z2236 u111 111),Z6770,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3320⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨(R u93 Z1529 93),Z5536,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7055,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4652,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5653,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3979,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z972 84),Z4852,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1845,(R (R Z6174 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4124,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5063,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2121 109),Z6518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3038 127),Z7735,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z509,Z4369,Z509,Z509⟩,⟨(R u124 Z1443 124),Z5271,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),Z6840,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z4745,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5838,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7271 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,⟨(R u84 Z1039 84),Z4915,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1863,Z6258,Z1863,Z1863⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7454 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4164,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1317,Z5108,Z1317,Z1317⟩,⟨Z2177,(R Z6597 u64 64),Z2177,Z2177⟩,⟨(R u124 Z3092 124),Z7797,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z541,Z4400,Z541,Z541⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5438,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6882 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4773,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),Z6030,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,(R Z7319 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z277 102),Z4052,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1111 24),Z4960,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6322 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2946,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4211,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨Z2210,Z6694,Z2210,Z2210⟩,(R u127 Z3246 127)⟩,⟨⟨Z560,Z4452,Z560,Z560⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),Z4816,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R Z6098 u64 64),Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z4078,Z308,Z308⟩,⟨(R u24 Z1155 24),Z4997,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2048,Z6386,Z2048,Z2048⟩,⟨Z3019,(R Z7538 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z491,Z4318,Z491,Z491⟩,⟨Z1408,Z5229,Z1408,Z1408⟩,⟨(R Z2241 u111 111),(R (R Z6782 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3325⟩,⟨⟨(R Z588 u16 16),Z4529,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1552 u126 126),Z5546,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2478,(R (R Z7072 u16 16) u80 80),Z2478,Z2478⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z606,Z4535,Z606,Z606⟩,⟨(R u29 Z1564 29),Z5588,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7080 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z4827,Z934,Z934⟩,⟨Z1829,Z6126,Z1829,Z1829⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z325 u39 39),Z4084,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1193,Z5014,Z1193,Z1193⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6414,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7556 u64 64),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z498,Z4326,Z498,Z498⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2249,(R (R Z6787 u16 16) u80 80),Z2249,Z2249⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z5667,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3991,Z176,Z176⟩,⟨(R u84 Z1019 84),Z4863,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1850,Z6198,Z1850,Z1850⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7441 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4136,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5089,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2150,Z6546,Z2150,Z2150⟩,⟨(R u124 Z3081 124),Z7748,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z518,Z4375,Z518,Z518⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5418,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 Z2280 124),Z6849,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z4755,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z4926,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1869,Z6282,Z1869,Z1869⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7461 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z392,Z4172,Z392,Z392⟩,⟨Z1328,Z5122,Z1328,Z1328⟩,⟨Z2184,Z6618,Z2184,Z2184⟩,⟨(R u124 Z3097 124),(R Z7816 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z546,Z4427,Z546,Z546⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z6916 u64 64),Z2329,Z2329⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4799,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),Z6050,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),(R Z7352 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z4063,Z285,Z285⟩,⟨(R Z1142 u88 88),Z4969,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2009 103),(R (R Z6341 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2965 62),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z466,Z4226,Z466,Z466⟩,⟨Z1370,Z5210,Z1370,Z1370⟩,⟨Z2219,(R Z6730 u64 64),Z2219,Z2219⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R Z7008 u64 64),Z2435,Z2435⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),Z4564,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z5601,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z7096,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z148,Z3902,Z148,Z148⟩,⟨(R Z957 u20 20),Z4833,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,Z6142,Z1833,Z1833⟩,⟨(R u124 Z2668 124),(R (R Z7415 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,⟨(R Z1198 u88 88),Z5037,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z2069 102),Z6434,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7617 u64 64),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z502,Z4342,Z502,Z502⟩,⟨Z1425,Z5252,Z1425,Z1425⟩,⟨Z2257,(R Z6805 u64 64),Z2257,Z2257⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),Z4736,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5711,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3998,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1029 84),Z4904,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1854,Z6218,Z1854,Z1854⟩,⟨Z2787,(R (R Z7445 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),Z4146,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1287 93),Z5095,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z6566 u64 64),Z2157,Z2157⟩,⟨(R u124 Z3085 124),Z7769,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z525,Z4380,Z525,Z525⟩,⟨(R u124 Z1452 124),Z5424,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2285 124),Z6857,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4761,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u102 Z1751 102),Z5994,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2552 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z4026,Z261,Z261⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1962 102),(R (R Z6306 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7466 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4202,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1353,Z5138,Z1353,Z1353⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,(R u124 Z3102 124)⟩,⟨⟨Z551,Z4442,Z551,Z551⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3853,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z906 u20 20),Z4803,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z7370,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4070,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z6350,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨Z2982,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z476,Z4232,Z476,Z476⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨Z2229,(R (R Z6749 u16 16) u80 80),Z2229,Z2229⟩,Z3317⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5527,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7035 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4572,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2504 49),(R Z7136 u64 64),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3975,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z968 84),Z4843,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,Z6158,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4104,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1204 24),Z5060,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2110 109),Z6498,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),Z7698,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z506,Z4350,Z506,Z506⟩,⟨Z1440,Z5262,Z1440,Z1440⟩,⟨Z2270,Z6832,Z2270,Z2270⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z4740,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z4003,Z185,Z185⟩,⟨(R (R u84 Z1036 84) u88 88),Z4910,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1859,Z6238,Z1859,Z1859⟩,⟨(R u103 Z2829 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4152,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨Z2164,Z6586,Z2164,Z2164⟩,⟨(R u124 Z3089 124),(R Z7781 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z533,Z4384,Z533,Z533⟩,⟨(R u84 Z1456 84),Z5433,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2297 45),(R Z6873 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z830,Z4770,Z830,Z830⟩,⟨(R u102 Z1757 102),Z6014,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2556 113),Z7309,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4032,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1095,Z4955,Z1095,Z1095⟩,⟨(R u102 Z1967 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2933 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z429,Z4207,Z429,Z429⟩,⟨Z1357,Z5150,Z1357,Z1357⟩,⟨Z2198,Z6662,Z2198,Z2198⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z557,Z4448,Z557,Z557⟩,⟨(R u93 Z1494 93),Z5489,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z4813,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4075,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1151 24),Z4991,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z6374,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨Z2992,Z7525,Z2992,Z2992⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨(R Z2237 u111 111),Z6771,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3321⟩,⟨⟨Z580,Z4525,Z580,Z580⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,Z7057,Z2472,Z2472⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4654,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5656,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),Z7175,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3980,Z172,Z172⟩,⟨Z979,Z4853,Z979,Z979⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7437 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R u103 Z342 103),Z4130,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5066,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2122 109),(R Z6530 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3042 127),(R Z7740 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z510,Z4370,Z510,Z510⟩,⟨(R u84 Z1444 84),Z5272,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2275,Z6841,Z2275,Z2275⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z4746,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7277 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z4007,Z194,Z194⟩,⟨(R (R u84 Z1040 84) u88 88),Z4916,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1865,Z6262,Z1865,Z1865⟩,⟨(R u56 Z2841 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4167,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨Z2178,(R Z6598 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3093 124),(R Z7802 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨(R u29 Z1471 29),Z5443,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),Z4774,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z7344,Z2575,Z2575⟩⟩,⟨⟨Z281,Z4054,Z281,Z281⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6326 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u62 Z2952 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z455,Z4212,Z455,Z455⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨Z2211,(R Z6706 u64 64),Z2211,Z2211⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z561,Z4470,Z561,Z561⟩,⟨(R u29 Z1501 29),Z5511,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z925 84),Z4819,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1825,Z6106,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z314,Z4079,Z314,Z314⟩,⟨(R u24 Z1158 24),Z5002,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2049 56),Z6390,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7546,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z492,Z4319,Z492,Z492⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨Z2242,(R (R Z6783 u16 16) u80 80),Z2242,Z2242⟩,Z3326⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R Z2482 u111 111),(R (R Z7073 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z607,Z4536,Z607,Z607⟩,⟨(R u29 Z1565 29),Z5592,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4828,Z936,Z936⟩,⟨Z1830,Z6130,Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z328,Z4094,Z328,Z328⟩,⟨(R Z1195 u88 88),Z5015,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2063 103),Z6418,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7596 u64 64),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨Z2251,(R (R Z6789 u16 16) u80 80),Z2251,Z2251⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z671,Z4676,Z671,Z671⟩,⟨(R Z1655 u80 80),Z5688,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3992,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1023 84),Z4883,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z6202,Z1851,Z1851⟩,⟨(R u102 Z2770 102),(R (R Z7442 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z347,Z4138,Z347,Z347⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6554,Z2151,Z2151⟩,⟨(R u124 Z3082 124),(R Z7753 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z519,Z4376,Z519,Z519⟩,⟨(R u124 Z1449 124),Z5419,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2282 124),Z6850,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z750,Z4756,Z750,Z750⟩,⟨(R Z1737 u38 38),Z5978,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2549 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4022,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1065,Z4927,Z1065,Z1065⟩,⟨Z1870,(R Z6290 u64 64),Z1870,Z1870⟩,⟨(R u56 Z2852 56),(R (R Z7462 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4195,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨Z2185,Z6622,Z2185,Z2185⟩,⟨(R u124 Z3098 124),(R Z7829 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z547,Z4428,Z547,Z547⟩,⟨(R u93 Z1485 93),Z5454,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4800,Z883,Z883⟩,⟨(R u103 Z1798 103),Z6058,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R Z7361 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4064,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1143 u88 88),Z4972,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2010 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2970 u60 60),(R (R Z7484 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z471,Z4227,Z471,Z471⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2223,(R (R Z6733 u16 16) u80 80),Z2223,Z2223⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z567,Z4486,Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5522,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2440,(R Z7015 u64 64),Z2440,Z2440⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z614 u80 80),Z4567,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z5602,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z7105,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z159,Z3923,Z159,Z159⟩,⟨(R Z959 u20 20),Z4838,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7416 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z332,Z4100,Z332,Z332⟩,⟨(R Z1199 u88 88),Z5042,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z2071 102),Z6438,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 (R u124 Z3031 124) 127),(R Z7626 u64 64),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨Z503,Z4343,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z5253,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2260,(R Z6817 u64 64),Z2260,Z2260⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z695 u16 16),Z4737,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨(R u113 Z2519 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3999,Z182,Z182⟩,⟨(R u84 Z1030 84),Z4906,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1856,Z6222,Z1856,Z1856⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7446 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z357,Z4147,Z357,Z357⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,Z6570,Z2158,Z2158⟩,⟨(R u124 Z3086 124),Z7770,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z529,Z4381,Z529,Z529⟩,⟨(R u84 Z1453 84),Z5425,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2287 124),(R Z6862 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4762,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1754,Z5998,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z4027,Z268,Z268⟩,⟨(R u93 Z1082 93),Z4952,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1963 102),(R (R Z6309 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4203,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,Z5141,Z1354,Z1354⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,(R u124 Z3104 124)⟩,⟨⟨Z554,Z4443,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5466,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z907 u20 20),Z4806,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z7376 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,⟨(R Z1147 u88 88),Z4981,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z6358,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u124 Z2986 124),Z7495,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z477,Z4234,Z477,Z477⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2230,(R Z6763 u64 64),Z2230,Z2230⟩,Z3318⟩,⟨⟨Z574,Z4494,Z574,Z574⟩,⟨(R u93 Z1527 93),Z5532,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7038 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4650,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5633,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),(R Z7157 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3976,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z969 84),Z4844,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1838,(R Z6166 u64 64),Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4122,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5061,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2115 109),Z6502,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),Z7705,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z507,Z4351,Z507,Z507⟩,⟨(R u84 Z1441 84),Z5263,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2271 124),(R Z6838 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4741,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5769,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z7240,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4911,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1860,Z6242,Z1860,Z1860⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4162,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2171,Z6590,Z2171,Z2171⟩,⟨(R u124 Z3090 124),(R Z7786 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z536,Z4395,Z536,Z536⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5436,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2298 45),(R Z6877 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4771,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z6018,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z7314,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z4050,Z275,Z275⟩,⟨(R u24 Z1107 24),Z4956,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1968 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2939 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5151,Z1358,Z1358⟩,⟨Z2199,Z6666,Z2199,Z2199⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z558,Z4450,Z558,Z558⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z4814,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z4076,Z294,Z294⟩,⟨(R u24 Z1153 24),Z4992,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2030,Z6378,Z2030,Z2030⟩,⟨(R Z2997 u126 126),(R Z7530 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,Z4316,Z488,Z488⟩,⟨Z1406,Z5225,Z1406,Z1406⟩,⟨(R Z2238 u111 111),Z6772,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3323⟩,⟨⟨Z581,Z4526,Z581,Z581⟩,⟨(R u93 Z1532 93),Z5544,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z7066,Z2473,Z2473⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4655,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3983,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z988,Z4854,Z988,Z988⟩,⟨Z1847,Z6182,Z1847,Z1847⟩,⟨Z2734,(R (R Z7438 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4131,Z343,Z343⟩,⟨(R u24 Z1215 24),Z5067,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3044 127),Z7741,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z511,Z4371,Z511,Z511⟩,⟨Z1445,Z5292,Z1445,Z1445⟩,⟨(R u124 Z2276 124),Z6842,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),Z4751,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7291 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4922,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1866,Z6266,Z1866,Z1866⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7458 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z380,Z4168,Z380,Z380⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨Z2180,Z6602,Z2180,Z2180⟩,⟨(R u124 Z3094 124),Z7803,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z543,Z4403,Z543,Z543⟩,⟨(R u29 Z1473 29),Z5444,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6894,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4777,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z6038,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z7345,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4055,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1128,Z4966,Z1128,Z1128⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z6330 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u62 Z2953 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨Z1365,Z5178,Z1365,Z1365⟩,⟨Z2212,(R (R Z6716 u16 16) u80 80),Z2212,Z2212⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z562,Z4471,Z562,Z562⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6951,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,Z4820,Z926,Z926⟩,⟨Z1826,(R (R Z6110 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z4080,Z321,Z321⟩,⟨Z1160,Z5005,Z1160,Z1160⟩,⟨(R u56 Z2050 56),Z6394,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7551 u64 64),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z495,Z4320,Z495,Z495⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨Z2243,(R (R Z6784 u16 16) u80 80),Z2243,Z2243⟩,Z3328⟩,⟨⟨Z594,Z4531,Z594,Z594⟩,⟨(R u29 Z1554 29),Z5567,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7074 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29579 ok29579)
