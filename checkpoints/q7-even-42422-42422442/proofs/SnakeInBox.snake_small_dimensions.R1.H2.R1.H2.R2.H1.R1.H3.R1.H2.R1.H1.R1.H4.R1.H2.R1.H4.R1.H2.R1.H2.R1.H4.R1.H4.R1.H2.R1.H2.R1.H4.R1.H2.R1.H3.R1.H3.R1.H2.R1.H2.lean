import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s36338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 1108019656671526934) (lf 57349)) (node (lf 12282405043) (lf 1117004865827602499) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 7527172394363048755240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 85221546557452) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476787339) (lf 136350381768824) (lf 17180590160) (lf 11476787339)) (node (lf 2056371) (lf 1144006673993547816) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 9371864818334892130348) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988130267224) (lf 1044925281758674980) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302559) (lf 864785697394393132) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1117009265485086804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 7527136372163099492404) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 140754334302278) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241161) (lf 954863182198366262) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996939) (lf 8265006123018195828766) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 9298122889031309770816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 140748494503944) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1062939679261392932) (lf 1597575)) (node (lf 65424633258007) (lf 1144030862041055299) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9372062974519473537064) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 1098963530625744908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 774698310208405636) (lf 819741998096760862) (lf 1108015258624950360) (lf 774698310208405636)) (node (lf 16980123837) (lf 900815592649981998) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 7084360467899201519662) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 91267720216614) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1144008871808172067) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 7527028273677414498334) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8265105214304626065460) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 138004279394392) (lf 3260681) (lf 3260681))) (node (node (lf 11611234443) (lf 918839888039215168) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9371864810638310735902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 9150548940839411433544) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227975) (lf 5906235400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 107213659177000) (lf 1153052357631524902) (lf 4630683653)) (node (lf 12953510057) (lf 1135043453861691459) (lf 12953510057) (lf 12953510057)) (node (lf 66526426882121) (lf 8264952087519248678956) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975031351) (lf 1107970730014720014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745239183) (lf 1008913529518686238) (lf 11745239183) (lf 11745239183)) (node (lf 12953575607) (lf 1135006071808557108) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 9298023799943902789678) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 138001863278660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 963865983540813870) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 9371720695450234617886) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7896107283534492270646) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 1130537662458789992) (lf 3375389) (lf 3375389))) (node (node (lf 1062944631225090188) (lf 1116998271643877440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040681615) (lf 6420241649148895789096) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 9371954913417183887446) (lf 16040911023) (lf 16040911023)) (node (lf 3539285) (lf 738667310071709708) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 109960827043907) (lf 1044943972181082182) (lf 4765048839)) (node (lf 1007677) (lf 1008893187614048286) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 7896071249239915102252) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 91269867290646) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5704425477) (lf 918826693899681832) (lf 5704425477) (lf 5704425477)) (node (lf 565315) (lf 1116998270368809024) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9150539919346505515054) (lf 1892581) (lf 1892581)) (node (lf 141304359002305) (lf 140754334285892) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 100617059377319) (lf 963869287243235380) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 7896017198347805163550) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 9150485886046581620800) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 140754334629998) (lf 3309861) (lf 3309861))) (node (node (lf 131403384938639) (lf 1117002669690388552) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 7527082322370501181480) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 16844980232) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 1153052356020912142) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3211639) (lf 9076545771971115532324) (lf 548871)) (node (lf 16308953267) (lf 963886879429279828) (lf 16308953267) (lf 16308953267)) (node (lf 120960574963908) (lf 9371846801737359360040) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905641320629) (lf 747682759690207244) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167489035) (lf 138551552508028) (lf 1071986461069115472) (lf 5167489035)) (node (lf 9224227824150015983770) (lf 864785696119324716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 9298113870836938735660) (lf 761941) (lf 761941)) (node (lf 17249018103) (lf 1071946881670430756) (lf 17249018103) (lf 17249018103))) (node (node (lf 999903581552459918) (lf 918828887084392492) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713432342661) (lf 1117010364996714582) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9150449850652492824628) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 138004279394384) (lf 3293443) (lf 3293443))) (node (node (lf 7046766601) (lf 1008906383028650038) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 7527172388865490616350) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 9371954901322555981888) (lf 7315693645) (lf 7315693645)) (node (lf 3375425) (lf 140748628738056) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3539325) (lf 9076861023945032040484) (lf 1335443)) (node (lf 11437512784544503578646) (lf 1117010368419266646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 7379481350381815316524) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 738675560569667598) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 9003074085033454960744) (lf 918828891648401540)) (node (lf 1135012671898681516) (lf 1008901983707070510) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523603999) (lf 7084369475098456277038) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347548) (lf 1062940781927301158) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 864786790262095907) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 9371702681051725103134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 9372062981116543303732) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 130852286480472) (lf 3195149) (lf 3195149))) (node (node (lf 1417261) (lf 954868685058244672) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9298113863140357341214) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 9298276015816687157320) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3424585) (lf 134148203872264) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 107213927612460) (lf 1153030369411907652) (lf 13221798021)) (node (lf 16711606441) (lf 1144052854756982908) (lf 16711606441) (lf 16711606441)) (node (lf 66526963769417) (lf 7084369473998944649260) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672243) (lf 137999849668628) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745222791) (lf 1134993975838007326) (lf 11745222791) (lf 11745222791)) (node (lf 12819292335) (lf 918834389206007862) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 7896107279136445759534) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544365527102) (lf 1044942876092203076) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855906) (lf 1116988373152940067) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 7379481342685233922078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8265060179407863906358) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 140754334580840) (lf 3490077) (lf 3490077))) (node (node (lf 1433647) (lf 1135012667535679552) (lf 1433647) (lf 1433647)) (node (lf 130856783528134) (lf 7527046293573482151976) (lf 130856783528134) (lf 130856783528134)) (node (lf 7449976913) (lf 85221546491912) (lf 7449976913) (lf 7449976913)) (node (lf 3539287) (lf 76971720179724) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188972292462395396) (lf 112159850332227) (lf 1044943972181147718) (lf 1188972292462395396)) (node (lf 11585104751533025017898) (lf 774711504548495400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 9371810775139363586092) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 129752774836246) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47830836371475) (lf 1008898686447255592) (lf 47830836371475) (lf 47830836371475)) (node (lf 1614019) (lf 954873081829687368) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9298122879135705120814) (lf 1876131) (lf 1876131)) (node (lf 141304224751841) (lf 108859906261062) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 127005875364007) (lf 1116991674574110772) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9371756724247253647390) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425576) (lf 7896125303430559924288) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227943) (lf 140753998143606) (lf 3227943) (lf 3227943))) (node (node (lf 1071961176664260750) (lf 1135017070347386952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 9297969753449839362088) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 127553751547912) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309923) (lf 134148203937812) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 90165859713060) (lf 1106053)) (node (lf 64324987412501) (lf 1008922871206674499) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184283844) (lf 9298077839840896450600) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104933028053) (lf 85221547048972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887797121270128132100) (lf 756694358199435294) (lf 140753461166160) (lf 9887797121270128132100)) (node (lf 8389140541) (lf 963864887921655852) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 9298122878036193493036) (lf 15101305045) (lf 15101305045)) (node (lf 16712114409) (lf 140754334023716) (lf 16712114409) (lf 16712114409))) (node (node (lf 15100797073) (lf 963864889196724268) (lf 15100797073) (lf 15100797073)) (node (lf 125908377247941) (lf 1144037460319125600) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8265042163909842763828) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 138004682096720) (lf 3449251) (lf 3449251))) (node (node (lf 15637749925) (lf 1116999922186387510) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162635) (lf 9150485867354883948574) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 7822338331533634011208) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 1044942872669356040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3441023) (lf 91265371340838) (lf 872488965)) (node (lf 16577388711) (lf 1144031961552699459) (lf 16577388711) (lf 16577388711)) (node (lf 135254830145746) (lf 8264925065921484406828) (lf 135254830145746) (lf 135254830145746)) (node (lf 69827109511255) (lf 891797947900542990) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961448981879698046982) (lf 918841536971112478) (lf 9076870070726705397868) (lf 9961448981879698046982)) (node (lf 4362592287) (lf 819754097892048948) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 8264961095818015064110) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 1098969578946330662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528357404677) (lf 900815587818102830) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503794375) (lf 7084324430306089467934) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 7822284278442500816950) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 138005084799064) (lf 3244303) (lf 3244303))) (node (node (lf 7315234853) (lf 963875884313002048) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464516) (lf 9298122870339612098590) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735143) (lf 9371954907919625748556) (lf 8523735143) (lf 8523735143)) (node (lf 3375437) (lf 129749620555784) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543577607) (lf 98965710602275) (lf 1071964470836330564) (lf 1543577607)) (node (lf 1482921) (lf 783713206245113886) (lf 1482921) (lf 1482921)) (node (lf 761939) (lf 7896026213243641315372) (lf 761939) (lf 761939)) (node (lf 140204444672183) (lf 16844980244) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9731948684) (lf 783718697226534947) (lf 9731948684) (lf 9731948684)) (node (lf 17114325167) (lf 1116992772810670134) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 9371846805035894243374) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 1071964473856475204) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8264925058224903012382) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 9150593966940080570422) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1130537662727225452) (lf 3440927) (lf 3440927))) (node (node (lf 7449468967) (lf 1144019866924638272) (lf 7449468967) (lf 7449468967)) (node (lf 130856783495310) (lf 6715398561528040243240) (lf 130856783495310) (lf 130856783495310)) (node (lf 909393) (lf 90170355646472) (lf 909393) (lf 909393)) (node (lf 3490139) (lf 1062926485121859596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989886728839174) (lf 116557896908867) (lf 9076861042636729712710) (lf 1188989886728839174)) (node (lf 1548443) (lf 864783497096069160) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 8265042159511796252716) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 882795697320525860) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447049751) (lf 1144006672785104936) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 1135017066924834888) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 9298276001523035996206) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410592) (lf 1062958374113345606) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8486322021408760414342) (lf 1144013272338382900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127556839325892) (lf 8264961087021922041886) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020815994978472) (lf 9371864829330008408128) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162411) (lf 5368872968) (lf 3162411) (lf 3162411))) (node (node (lf 385069) (lf 954875284275494988) (lf 385069) (lf 385069)) (node (lf 1744981) (lf 7379562412976084877352) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 130852286480392) (lf 68727329415221) (lf 68727329415221)) (node (lf 3211625) (lf 90165322481686) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1098968476817162276) (lf 1597573)) (node (lf 12148170917) (lf 1135023665269669972) (lf 12148170917) (lf 12148170917)) (node (lf 48934106488855) (lf 8265105207707556298792) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 1062934733606715404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95117487743109) (lf 878297595452440606) (lf 1062977062656868440) (lf 95117487743109)) (node (lf 499757) (lf 1144008873016803372) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 9371954890327439704108) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 1130512369261789222) (lf 1024123) (lf 1024123))) (node (node (lf 123158188507280) (lf 1116987276527599660) (lf 123158188507280) (lf 123158188507280)) (node (lf 7822338331541218279556) (lf 6346436652957855711262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9150503893848021368884) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 17180876880) (lf 3383707) (lf 3383707))) (node (node (lf 3154468875) (lf 900825483422728227) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 7896125284738862252062) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 9298077857433082495048) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293509) (lf 108857557303304) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 89620802043934) (lf 140748629147686) (lf 1409392645)) (node (lf 12953510069) (lf 1135030262339436640) (lf 12953510069) (lf 12953510069)) (node (lf 53332287348821) (lf 7379508371979579588652) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440148023) (lf 1130531059349127182) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9731956875) (lf 963857187447791646) (lf 9731956875) (lf 9731956875)) (node (lf 8523341879) (lf 954862086713409588) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 7822284274044454305838) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345131228) (lf 140754334040102) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 918829986596020270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 7895981169550786134046) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 9298023804341949300790) (lf 7986798631) (lf 7986798631)) (node (lf 3162391) (lf 1130533264412213352) (lf 3162391) (lf 3162391))) (node (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9371954882630858309662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 9298167936022699835476) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539277) (lf 140753058463752) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617368583) (lf 100065222352950) (lf 140750642413636) (lf 2617368583)) (node (lf 2040001) (lf 900806796556959774) (lf 2040001) (lf 2040001)) (node (lf 1007711) (lf 9371765739143089799212) (lf 1007711) (lf 1007711)) (node (lf 140204310421687) (lf 138004547862548) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 115460667555987) (lf 819747502097350696) (lf 115460667555987) (lf 115460667555987)) (node (lf 1581247) (lf 918839886764146752) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 9150503890549486485550) (lf 843843) (lf 843843)) (node (lf 9445881521099197104318) (lf 1107993270875504708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 56628540203047) (lf 900818892459933748) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7084360459103108497438) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 7527172407557188288576) (lf 7047028777) (lf 7047028777)) (node (lf 3178789) (lf 1099009161364930670) (lf 3178789) (lf 3178789))) (node (node (lf 91277957943849737030778894) (lf 954873085252239432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223437) (lf 8264925063722461151272) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 138001863180296) (lf 860241) (lf 860241)) (node (lf 3408225) (lf 1153012773601722382) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 123156242235488) (lf 129749620555856) (lf 5033271307)) (node (lf 1564827) (lf 963862688898400296) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7822338316140471222316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 90168208523300) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269899) (lf 810742494416699427) (lf 1269899) (lf 1269899)) (node (lf 55530505150469) (lf 1117004867438575692) (lf 55530505150469) (lf 55530505150469)) (node (lf 1990851) (lf 9150404814656219037748) (lf 1990851) (lf 1990851)) (node (lf 1157564758855778496) (lf 1098987171132375110) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 22542605918217) (lf 864791188510081078) (lf 22542605918217) (lf 22542605918217)) (node (lf 15570903238) (lf 7379562407478526738462) (lf 15570903238) (lf 15570903238)) (node (lf 16040960235) (lf 9298113881832055013440) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 90165859352584) (lf 3424565) (lf 3424565))) (node (node (lf 368681) (lf 1008918477656555596) (lf 368681) (lf 368681)) (node (lf 64327403610133) (lf 8265006128515753967656) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 17181138952) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391851) (lf 5906235414) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 747687703466000420) (lf 155653)) (node (lf 12148170899) (lf 1135019267223158860) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 7822320299542938452008) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 137998104690700) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7453250302387237781643) (lf 136349106503747) (lf 1062977062656868432) (lf 7453250302387237781643)) (node (lf 1400987) (lf 783720902826508332) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 7896161321232462676012) (lf 794717) (lf 794717)) (node (lf 141303956300021) (lf 1130531060825522212) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1288081174635470870) (lf 900814488306475052) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115943859833552900) (lf 1135023663994601556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7822284277342989189172) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 10402594896) (lf 3219847) (lf 3219847))) (node (node (lf 2751766537) (lf 963870381587324982) (lf 2751766537) (lf 2751766537)) (node (lf 12175328511995280900106) (lf 9150449838557864919070) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 9371909865326282195008) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 91264834125832) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1098968476817227812) (lf 1204363)) (node (lf 65424633159703) (lf 1008923975214694486) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 6641611587432091074604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618382004) (lf 1130537656284774412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 918813498284261508) (lf 878301993499017246) (lf 1108019656671527000) (lf 918813498284261508)) (node (lf 12685058221) (lf 918829991159496750) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 7527082325669036064814) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 137999850078246) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1144008871808360492) (lf 417827) (lf 417827)) (node (lf 56630687899719) (lf 7822176178857304195102) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 9150593965840568942644) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 129752774836312) (lf 3293449) (lf 3293449))) (node (node (lf 15772000427) (lf 918839882200670272) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7896161313535881281566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 9298122893429356281928) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3260743) (lf 127550328799240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 94567664025635) (lf 891820483728162884) (lf 4630814725)) (node (lf 1581239) (lf 1135043458626453624) (lf 1581239) (lf 1581239)) (node (lf 53332287332425) (lf 9150395803058917769260) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213253971786519593046) (lf 140747891392526) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10671480971) (lf 1116982328389730334) (lf 10671480971) (lf 10671480971)) (node (lf 12953575599) (lf 1144013271063314484) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 9371810776238875213870) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 107762542116932) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 963877534318641198) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 6641611579735509680158) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8265042165009354391606) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 1108013062084804712) (lf 3391773) (lf 3391773))) (node (node (lf 1062952877763674252) (lf 1116998268757762112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 6715389554328785485864) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 9298276029010826690656) (lf 17114718383) (lf 17114718383)) (node (lf 3359063) (lf 738667310608580620) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 109964250185800) (lf 1062958370958999622) (lf 11208351879)) (node (lf 516147) (lf 1116979578671136798) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 8265006130714777223212) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 108862053597206) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5704687637) (lf 918841537642201128) (lf 5704687637) (lf 5704687637)) (node (lf 581699) (lf 1135012668878323776) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9371900848231422787630) (lf 1925349) (lf 1925349)) (node (lf 141304358969569) (lf 108862053679174) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127005338443943) (lf 963869282075697204) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 8264952079822667284510) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474212521) (lf 9298059838636526469184) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326245) (lf 140753863925876) (lf 3326245) (lf 3326245))) (node (node (lf 855780147877691534) (lf 1117002666804314179) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 7822230227550390878248) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 10402594824) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 90165322481684) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 1153012775078117412) (lf 155659)) (node (lf 16308920467) (lf 963886874261880899) (lf 16308920467) (lf 16308920467)) (node (lf 134155184283858) (lf 7822338313941447966760) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664576213) (lf 882790748511567884) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3020005381) (lf 139647641436195) (lf 1099008059235991632) (lf 3020005381)) (node (lf 4362575925) (lf 900814493138354220) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9371900847131911159852) (lf 8389369933) (lf 8389369933)) (node (lf 16712130793) (lf 1098968479434702884) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302673) (lf 918841537910636588) (lf 1302673) (lf 1302673)) (node (lf 125908377215173) (lf 1135024763506229334) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 9298023803242437673012) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 129752774836304) (lf 3326211) (lf 3326211))) (node (node (lf 11342766245) (lf 1116992771199516707) (lf 11342766245) (lf 11342766245)) (node (lf 1925323) (lf 7822320294045380313118) (lf 1925323) (lf 1925323)) (node (lf 8389501005) (lf 9298276011418640646208) (lf 8389501005) (lf 8389501005)) (node (lf 3408193) (lf 891820483057057800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1153056755543883812) (lf 1597587)) (node (lf 11437512780695877238806) (lf 1135024764781297750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 7527055302971760164908) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 747682759824424974) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 900806791725080606) (lf 9076861061328427384936) (lf 1171471)) (node (lf 1564735) (lf 1116988374764159022) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 7379517380278345973806) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 1130533259983028262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 6420241643651337650206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9372080995515052818484) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 130850138996824) (lf 3244301) (lf 3244301))) (node (node (lf 3020251173) (lf 954868679756505152) (lf 3020251173) (lf 3020251173)) (node (lf 130306960629957) (lf 9371900839435329765406) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 9372062992111659581512) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 135247849717768) (lf 3457353) (lf 3457353)))) (node (node (node (lf 107763146522757) (lf 95667175669795) (lf 107758045757508) (lf 107763146522757)) (node (lf 2039991) (lf 1144052852273938499) (lf 2039991) (lf 2039991)) (node (lf 12691900403601495457864) (lf 7379517379178834346028) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775538391) (lf 107762541953044) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745353871) (lf 1144001175226966046) (lf 11745353871) (lf 11745353871)) (node (lf 12819292319) (lf 954863186225037366) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 8265042160611307880494) (lf 17248821471) (lf 17248821471)) (node (lf 115457101795695841518534718) (lf 1130531062973005892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 1116988376039227438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 7527055295275178770462) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 9150503894947532996662) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1071986464089030764) (lf 3522845) (lf 3522845))) (node (node (lf 3154468903) (lf 1135014321366990912) (lf 3154468903) (lf 3154468903)) (node (lf 122059348295822) (lf 7895981175048344272936) (lf 122059348295822) (lf 122059348295822)) (node (lf 909421) (lf 85221680726024) (lf 909421) (lf 909421)) (node (lf 3342681) (lf 1044912086343876620) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188989884648439812) (lf 112163273441356) (lf 1062958370959065158) (lf 1188989884648439812)) (node (lf 1564861) (lf 783718703803252776) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7527172396562072010796) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 130852286480406) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47832446984211) (lf 1134999476013858856) (lf 47832446984211) (lf 47832446984211)) (node (lf 1630403) (lf 963880281084444744) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9150593962542034059310) (lf 1925351) (lf 1925351)) (node (lf 141304224751809) (lf 138001997561926) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6715398561535624495238) (lf 1116991671687995444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135754527527676485877828) (lf 7084369466302363254814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 8265060184905422045248) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260711) (lf 140754334695542) (lf 3260711) (lf 3260711))) (node (node (lf 1071961176664227982) (lf 1144024267454660680) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 7084369471799921393704) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 138004279394312) (lf 2007157) (lf 2007157)) (node (lf 3342691) (lf 1108015258624950292) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1044925280483409956) (lf 1138821)) (node (lf 64324987297813) (lf 1117009266760155220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9371864816135868874792) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 85221547114508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95117487743115) (lf 878294296917508126) (lf 1108019656671526992) (lf 95117487743115)) (node (lf 4094074925) (lf 1008900884195442732) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9371909854331165917228) (lf 15101305037) (lf 15101305037)) (node (lf 17249018089) (lf 882796796832153638) (lf 17249018089) (lf 17249018089))) (node (node (lf 1581201) (lf 963864884029186092) (lf 1581201) (lf 1581201)) (node (lf 117111747289221) (lf 1135043455203901560) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 9150485879449511854132) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3482023) (lf 134150821412944) (lf 3482023) (lf 3482023))) (node (node (lf 127554691580068) (lf 1135007172595253302) (lf 127554691580068) (lf 127554691580068)) (node (lf 42336231399437) (lf 9298059819944828796958) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 7896125307828606435400) (lf 139104127639757) (lf 139104127639757)) (node (lf 3547567) (lf 1062957271447273480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1044926379995037734) (lf 1409359877)) (node (lf 135801968418983) (lf 1144031966183538774) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342726) (lf 9150368781461153497132) (lf 135254360342726) (lf 135254360342726)) (node (lf 69827109511223) (lf 85221681266702) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1215997189164187654) (lf 954852741804097566) (lf 9076897092324469669996) (lf 1215997189164187654)) (node (lf 8523358271) (lf 864790094165835828) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9150404811357684154414) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719085) (lf 1107976778201088038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 7379472335485979164702) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 7896071254737473241142) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 17180876888) (lf 3178773) (lf 3178773))) (node (node (lf 7315234829) (lf 963875879145463872) (lf 7315234829) (lf 7315234829)) (node (lf 990904631520952460) (lf 9371909846634584522782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735087) (lf 9372062994310682837068) (lf 8523735087) (lf 8523735087)) (node (lf 3391821) (lf 17180590088) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 98966986424372) (lf 140750642348100) (lf 2617319431)) (node (lf 2039989) (lf 810734804009386014) (lf 2039989) (lf 2039989)) (node (lf 761931) (lf 8264961094718503436332) (lf 761931) (lf 761931)) (node (lf 136905775440087) (lf 127553751547924) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1204243) (lf 783718705078321192) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 1135007171320184886) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 7822338317239982850094) (lf 942181) (lf 942181)) (node (lf 9445881521099734106334) (lf 1130534361507938372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 864790088797028387) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 9150368773764572102686) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032805) (lf 9298167919530025418806) (lf 8121032805) (lf 8121032805)) (node (lf 3473695) (lf 1108015261108060268) (lf 3473695) (lf 3473695))) (node (node (lf 7449468943) (lf 918844280247222307) (lf 7449468943) (lf 7449468943)) (node (lf 1071978770662473870) (lf 7084333443002902364200) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315726417) (lf 91269867290632) (lf 7315726417) (lf 7315726417)) (node (lf 3539291) (lf 9076861010750892507148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989886728839172) (lf 117657408552995) (lf 9076897071433748742214) (lf 1188989886728839172)) (node (lf 2056381) (lf 900812294115098664) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9150485875051465343020) (lf 1728667) (lf 1728667)) (node (lf 66528440393817) (lf 891802896575283236) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 1144024266179592264) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 9372062977818008420398) (lf 1990891) (lf 1990891)) (node (lf 1157564759124410560) (lf 1130533262130511942) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486322024707295297670) (lf 1144013269854871604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503876) (lf 9150404802561591132190) (lf 13490503876) (lf 13490503876)) (node (lf 1925227) (lf 7896161332227578953792) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 90162369576968) (lf 3195179) (lf 3195179))) (node (node (lf 385065) (lf 963882481382768716) (lf 385065) (lf 385065)) (node (lf 64327403610195) (lf 7527136365566029725736) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 138004682096648) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309929) (lf 1044925280483049494) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1107975676206120996) (lf 1138823)) (node (lf 16443154597) (lf 1135023662652096579) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 9150548923247225389096) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1130533258238197772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787525) (lf 810737553727979550) (lf 1071984262045827160) (lf 112709673787525)) (node (lf 8389107757) (lf 810743600102408238) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 9298276000423524368428) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 91269867634726) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 1135001672419213347) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 6420223629252828135454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8265096207105371308084) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 17181925456) (lf 3178761) (lf 3178761))) (node (node (lf 7181033515) (lf 900825483422752832) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 8265060166213724373022) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 9371864833728054919240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 1044943972181000200) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 86871082819614) (lf 1153049059096592422) (lf 2483134469)) (node (lf 12282405033) (lf 1135030259721961539) (lf 12282405033) (lf 12282405033)) (node (lf 66526426882133) (lf 7527082324569524437036) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975260759) (lf 1062934733740933134) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96216999387271) (lf 963877533244899358) (lf 96216999387271) (lf 96216999387271)) (node (lf 4228243487) (lf 963869285968166964) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 7896071250339426730030) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131196) (lf 891820488761327684) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 918841538044854318) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036103) (lf 8264916051025648255006) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 9371810780636921724982) (lf 6912794663) (lf 6912794663)) (node (lf 3211543) (lf 1071984265065775208) (lf 3211543) (lf 3211543))) (node (node (lf 130304812884109) (lf 1008911876090257472) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097415308) (lf 9298275992726942973982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 9371954912317672259668) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 1108015258624950280) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 105562780467235) (lf 1153049061109858372) (lf 4764852231)) (node (lf 2039977) (lf 918821195066474526) (lf 2039977) (lf 2039977)) (node (lf 12765696389844770111562) (lf 7379562415175108132908) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310323415) (lf 130852286480404) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3556941843) (lf 864783498371137576) (lf 3556941843) (lf 3556941843)) (node (lf 17248559295) (lf 954868683783176256) (lf 17248559295) (lf 17248559295)) (node (lf 843811) (lf 9298077843139431333934) (lf 843811) (lf 843811)) (node (lf 9408965512754617893054) (lf 1130538759554515012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88858040197222780681601030) (lf 900827139937992756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 7822320312737077985344) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 1108016360619688046) (lf 3195173) (lf 3195173))) (node (node (lf 96218744414351) (lf 963880282359513160) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 9150368779262130241576) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 108862053597192) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3440993) (lf 882783597659455502) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885804043) (lf 123154966773827) (lf 130849266401360) (lf 2885804043)) (node (lf 2056383) (lf 1008898685172187176) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 7896125292435443646508) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583272) (lf 137999715794980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825323532) (lf 810742501865848876) (lf 156136825323532) (lf 156136825323532)) (node (lf 55531042021381) (lf 1135019265948090444) (lf 55531042021381) (lf 55531042021381)) (node (lf 1990819) (lf 9297978767246163886132) (lf 1990819) (lf 1990819)) (node (lf 1157563659344150720) (lf 1107994370387132486) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 57727112241189) (lf 900819985864507427) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570903236) (lf 7527136360068471586846) (lf 15570903236) (lf 15570903236)) (node (lf 15906726091) (lf 9371900858127027437632) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1044925280483049480) (lf 3359031) (lf 3359031))) (node (node (lf 532525) (lf 1008918473160097859) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 9150449844055423057960) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 17180876808) (lf 68727329300533) (lf 68727329300533)) (node (lf 3162479) (lf 135247849717782) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3342709) (lf 747687704002871332) (lf 548869)) (node (lf 16308936883) (lf 1135019264605519939) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 7896107275837910876200) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 738675560435449868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 138549405024380) (lf 1071984262045827152) (lf 1155085)) (node (lf 2056363) (lf 810742500590780460) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 8265096202707324796972) (lf 6241820749) (lf 6241820749)) (node (lf 16712130805) (lf 1062939682415673380) (lf 16712130805) (lf 16712130805))) (node (node (lf 1288081174635470862) (lf 900827139401121836) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111747322053) (lf 1144030863249358932) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 7896071253637961613364) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 16845045840) (lf 3227907) (lf 3227907))) (node (node (lf 7046766629) (lf 963877534855512118) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 9298023791147809767454) (lf 1679563) (lf 1679563)) (node (lf 8389501035) (lf 9150593972437638709312) (lf 8389501035) (lf 8389501035)) (node (lf 3522875) (lf 91265370996744) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3473789) (lf 9003056033251550101540) (lf 1335435)) (node (lf 11437260579116744491030) (lf 1008923970718318659) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103366625961301253300994070) (lf 6715398563727063498796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150688575524852891828) (lf 1107970729880502284) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 918828891648401546) (lf 864780749256523806) (lf 140753863868504) (lf 918828891648401546)) (node (lf 16980091061) (lf 954858788178526254) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 8264952088618760306734) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 1044926383417786406) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 810743593928343587) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 8264898036627138740254) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 9298167918430513791028) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 129750627352664) (lf 3326217) (lf 3326217))) (node (node (lf 11745452171) (lf 918841539252813888) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 8265096195010743402526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 9150593976835685220424) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3293511) (lf 129749620490248) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 94568939913260) (lf 891820484265033796) (lf 11074117765)) (node (lf 16711688375) (lf 1144050653250650179) (lf 16711688375) (lf 16711688375)) (node (lf 66526963769429) (lf 9297969755648862617644) (lf 66526963769429) (lf 66526963769429)) (node (lf 113039213253971786519593014) (lf 90170355646484) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 11745222795) (lf 1116979577060089886) (lf 11745222795) (lf 11745222795)) (node (lf 12953575583) (lf 864791193677463606) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 7527172397661583638574) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529086) (lf 107760394633284) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 1008901980485435427) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 6715398556030482104350) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 9150485880549023481910) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 1130538761970434152) (lf 3440925) (lf 3440925))) (node (node (lf 8707709974640019669132) (lf 1135012667535654947) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 7084324435803647606824) (lf 16040648847) (lf 16040648847)) (node (lf 1144045712696983726) (lf 9372063005305799114848) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3424599) (lf 9002749775282748817420) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 112159850332195) (lf 1107994367903793222) (lf 13355835527)) (node (lf 1007679) (lf 1134993977180651550) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 9150449846254446313516) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 10402529302) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182981059645083369476) (lf 954870334661230632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 1144019868133081152) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8265105211006091182126) (lf 1990885) (lf 1990885)) (node (lf 141304358969537) (lf 138001997496390) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 100616656707719) (lf 1008905279020367907) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852041) (lf 9150395795362336374814) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835670185) (lf 9371846814931498893376) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 140754334679156) (lf 3162407) (lf 3162407))) (node (node (lf 1071961176664260774) (lf 1117002671837872200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 8264952085320225423400) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 8255111176) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 140750642249748) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548883) (lf 3277175) (lf 882795692287361060) (lf 548883)) (node (lf 8929043885775664726162) (lf 963886881576763476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154714497220) (lf 8265060171711282511912) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664576181) (lf 891797947766325260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167489029) (lf 139647641436227) (lf 1108015258624950352) (lf 5167489029)) (node (lf 4362575917) (lf 918828891647868972) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 8265105209906579554348) (lf 761933) (lf 761933)) (node (lf 141303956283625) (lf 1107975678689460260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581215) (lf 954857684640038947) (lf 1581215) (lf 1581215)) (node (lf 117111478853765) (lf 1144031962760986710) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9371810779537410097204) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 138004547862608) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 1116992774085738550) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663115) (lf 7896107270340352737310) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 9372062987713613070400) (lf 8389500973) (lf 8389500973)) (node (lf 3440961) (lf 107757508788232) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 882796791798988838) (lf 7158066364012550996100)) (node (lf 11437512784544503480342) (lf 1135024762163740739) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951430) (lf 7822203208151649861676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511283) (lf 882790748645785614) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 25840603750411) (lf 900827138461597726) (lf 1153055660595642472) (lf 25840603750411)) (node (lf 4362592311) (lf 1135002773273673774) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 7527091332868290822190) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 1071947981182058534) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 900815587817930787) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 6641602572536254922782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 7379562420672666271798) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 138004682096728) (lf 3162383) (lf 3162383))) (node (node (lf 59926403964941) (lf 954870336271843392) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 8265105202209998159902) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735147) (lf 8265105227498765598796) (lf 8523735147) (lf 8523735147)) (node (lf 3162443) (lf 17180524552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 95668451541038) (lf 1044942872669454404) (lf 1105927)) (node (lf 12953493673) (lf 756691608480841758) (lf 12953493673) (lf 12953493673)) (node (lf 12691900407449987498056) (lf 7527091331768779194412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204444672231) (lf 108862053597204) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6420178585566483398790) (lf 1144021518340046878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325175) (lf 963870385479794742) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 9150485876150976970798) (lf 17248821469) (lf 17248821469)) (node (lf 141304358953199) (lf 1062957274601717828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526037914533249156) (lf 1135002774548742190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 7822203200455068467230) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 8265105215404137693238) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1130534364192292972) (lf 3359007) (lf 3359007))) (node (node (lf 3154468879) (lf 1144019866924613667) (lf 3154468879) (lf 3154468879)) (node (lf 130855441318030) (lf 8264916056523206393896) (lf 130855441318030) (lf 130855441318030)) (node (lf 7449944145) (lf 10402037768) (lf 7449944145) (lf 7449944145)) (node (lf 3359067) (lf 1062926485121794060) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152082650513412) (lf 116557896908835) (lf 1098987168514900038) (lf 9740205152082650513412)) (node (lf 1548467) (lf 810740301567524904) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7822320301741961707564) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 17181925398) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327047) (lf 1135014319756378152) (lf 30238650327047) (lf 30238650327047)) (node (lf 1663171) (lf 1008916277358231624) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9298167915131978907694) (lf 1990887) (lf 1990887)) (node (lf 141304224555201) (lf 1044943975603830854) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486322024707362447522) (lf 1135006073083625524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99135754527527676485861384) (lf 7379517371482252951582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 9150503900445091135552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309863) (lf 76971182751752) (lf 3309863) (lf 3309863))) (node (node (lf 8781505959233624260750) (lf 1144024264971190339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 8264961092519480180776) (lf 16309182611) (lf 16309182611)) (node (lf 66528306159701) (lf 129752774836232) (lf 66528306159701) (lf 66528306159701)) (node (lf 3539301) (lf 140753863868436) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1062939679261327396) (lf 1204357)) (node (lf 11363716799950764785700) (lf 1117009263874179139) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106587159) (lf 9150539916047970631720) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205973) (lf 1044920335097200652) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 140753863868496) (lf 112709673787531)) (node (lf 499765) (lf 1116987275252531244) (lf 499765) (lf 499765)) (node (lf 16980386013) (lf 9150593961442522431532) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284712) (lf 1130511269750145062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1843345) (lf 963877534184423468) (lf 1843345) (lf 1843345)) (node (lf 125907840311429) (lf 1144050654458658936) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 9298059832039456702516) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 138005084799056) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 1135007169977540662) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 9371846796239801221150) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 8265060189303468556360) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178821) (lf 140750642249736) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 140748629082150) (lf 2483101701)) (node (lf 135802505322663) (lf 1117015863829921888) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145734) (lf 9297942734051098345516) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440279127) (lf 85221681332238) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1215997190170861574) (lf 954849988058832926) (lf 1153056760375722092) (lf 1215997190170861574)) (node (lf 4228309039) (lf 900818891184865332) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 7379562416274619760686) (lf 14967038111) (lf 14967038111)) (node (lf 141304224653501) (lf 1130538757541249062) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 918829986595848227) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 7527046288075924013086) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 8265006136212335362102) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 17181925464) (lf 3195157) (lf 3195157))) (node (node (lf 59926403915789) (lf 963877535526600768) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 9150593953745941037086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584176538450182190) (lf 9150548947436481200212) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3457357) (lf 1062977062656868360) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 98965710725172) (lf 1044942872669519940) (lf 4764803079)) (node (lf 1581225) (lf 819742003264143390) (lf 1581225) (lf 1581225)) (node (lf 778323) (lf 9150404810258172526636) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 138004279394324) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1543675923) (lf 810740302842593320) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1144014370574942262) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 7896125293534955274286) (lf 827459) (lf 827459)) (node (lf 9445881521099734106302) (lf 1098986071620747332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 25841275035655) (lf 864790095440904244) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259986953) (lf 9297942726354516951070) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 9371954895824997842998) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 140753327317100) (lf 3490079) (lf 3490079))) (node (node (lf 25841409253391) (lf 918844288233209928) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 7379481348182792060968) (lf 53331750395977) (lf 53331750395977)) (node (lf 893033) (lf 137999849668616) (lf 893033) (lf 893033)) (node (lf 3318163) (lf 1153055654421626892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 117658684096598) (lf 1153055658313941062) (lf 1006739467)) (node (lf 1564851) (lf 918826692624613416) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9298059827641410191404) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 1130512369127571492) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302683) (lf 783720897659125804) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 954875280852942924) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 7084369478396991160372) (lf 1925315) (lf 1925315)) (node (lf 9482770506747171569856) (lf 1071965573368102982) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1384489) (lf 864791188308672547) (lf 1384489) (lf 1384489)) (node (lf 127556839325892) (lf 9297978755151535980574) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449960523) (lf 8265096213702441074752) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 5368889352) (lf 3457327) (lf 3457327))) (node (node (lf 532527) (lf 963882476215304259) (lf 532527) (lf 532527)) (node (lf 64327403610181) (lf 7822284270745919422504) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 134150821412872) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342697) (lf 108857020432406) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 140748494864420) (lf 1204359)) (node (lf 1098981675319574692) (lf 1135023667417153620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 47834326425623) (lf 9371954888128416448552) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 1071941932861472780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112711552868493) (lf 810734798842003486) (lf 140753058463832) (lf 112711552868493)) (node (lf 1024061) (lf 819750799357165614) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 9372062976718496792620) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 137999850012710) (lf 1007723) (lf 1007723))) (node (node (lf 303139) (lf 1135001675037114412) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 6641584558137745408030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9150539922645040398388) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 127553751547992) (lf 3211529) (lf 3211529))) (node (node (lf 90068884478223274941366282) (lf 900827140743299136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 9150503881753393463326) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 7896161336625625464904) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162439) (lf 1062958370958917640) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 107212988088350) (lf 9076861025044543668262) (lf 4630618117)) (node (lf 1499317) (lf 1144037459110920259) (lf 1499317) (lf 1499317)) (node (lf 53332287348809) (lf 7822230229749414133804) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 1071941932995690510) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9731956871) (lf 1008895937332641822) (lf 9731956871) (lf 9731956871)) (node (lf 8523341871) (lf 1008905282241953844) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 8265006131814288850990) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 1130512371275055172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 954858789453594670) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 9150359766565317345310) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 7527172402059630149686) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 1130534363923857512) (lf 3277079) (lf 3277079))) (node (node (lf 846771849111306380) (lf 1008913531800387648) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681671) (lf 9372062969021915398174) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 9150593984532266614870) (lf 17114718439) (lf 17114718439)) (node (lf 3391829) (lf 140753863868424) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 105564056191040) (lf 9076861041537218084932) (lf 2617434119)) (node (lf 1116998272919437480) (lf 954849992085504030) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1827037) (lf 7527136367765052981292) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 17181925396) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5704425491) (lf 864783491928686632) (lf 5704425491) (lf 5704425491)) (node (lf 1581245) (lf 963875883037933632) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 7896161322331974303790) (lf 942147) (lf 942147)) (node (lf 141304359002361) (lf 140750642962500) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88859811084653856798556166) (lf 918833290969448500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 7527082316872943042590) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 7896107289032050409536) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 1130538762373087342) (lf 3227941) (lf 3227941))) (node (node (lf 131403384971431) (lf 963880284506996808) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 9297942731852075089960) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986913395) (lf 138001997414408) (lf 7986913395) (lf 7986913395)) (node (lf 3473761) (lf 78071231807502) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033287691) (lf 123158389719136) (lf 134148203937872) (lf 5033287691)) (node (lf 1466539) (lf 1116985076229275688) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 8265060173910305767468) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583256) (lf 90170356072484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 156136825651220) (lf 819749693805658147) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926090784102505085681668) (lf 1144026465202847820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 9371765743541136310324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 140750777180230) (lf 3162371) (lf 3162371))) (node (node (lf 2751782921) (lf 918834384642531382) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 7822284265248361283614) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8265105220901695832128) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 1062939679260966920) (lf 3424567) (lf 3424567))) (node (node (lf 532521) (lf 1008918479804039244) (lf 532521) (lf 532521)) (node (lf 102762974726248130400632900) (lf 9298023796645367906344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 17181925384) (lf 68727329169461) (lf 68727329169461)) (node (lf 3285391) (lf 134148203937814) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 8560036937906308562980) (lf 90119)) (node (lf 12282388627) (lf 1144026463994478659) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 9150485872852442087464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 1130493675819008012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3020005387) (lf 138548129792067) (lf 140753058463824) (lf 3020005387)) (node (lf 2056347) (lf 819749699845537836) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 9150539918246993887276) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300009) (lf 1130533259848810532) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12819095695) (lf 918828892922937388) (lf 12819095695) (lf 12819095695)) (node (lf 125907840344261) (lf 1008923973939626070) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 8265006135112823734324) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 127553751547984) (lf 3260675) (lf 3260675))) (node (node (lf 57727112224777) (lf 1008906378532012067) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9371810767442782191646) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 9298167925027583557696) (lf 7315742797) (lf 7315742797)) (node (lf 3350935) (lf 1044926379994693640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1153049058962374692) (lf 1597579)) (node (lf 11437512784544503578662) (lf 1117010363385823299) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 7084333445201925619756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 140747891376140) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 8781713156148537688168) (lf 918828891447050372)) (node (lf 16980091053) (lf 963865987433283630) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 9297969756748374245422) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 1130531060959739942) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 9297915704756752678942) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 9371954894725486215220) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 138004547862616) (lf 3178765) (lf 3178765))) (node (node (lf 15772016811) (lf 954868679756480547) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 9150539910550412492830) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 9298167929425630068808) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342663) (lf 130849266335752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 94567664214060) (lf 8560181070686570725444) (lf 13221601413)) (node (lf 1499305) (lf 1144050657881211000) (lf 1499305) (lf 1499305)) (node (lf 66526426865737) (lf 9371756731943835041836) (lf 66526426865737) (lf 66526426865737)) (node (lf 113038991888536552793096246) (lf 91269867290644) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671480967) (lf 1134996726899245086) (lf 10671480967) (lf 10671480967)) (node (lf 17114341567) (lf 900819990696493110) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 7822320302841473335342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 138001863344196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692565637) (lf 1008901980485607470) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 7084333437505344225310) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9298059833138968330294) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 140753058881640) (lf 3473693) (lf 3473693))) (node (node (lf 1062952877763625100) (lf 1135012670153392192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 7379472340983537303592) (lf 16040845455) (lf 16040845455)) (node (lf 7449976937) (lf 9372081019704308629600) (lf 7449976937) (lf 7449976937)) (node (lf 3490135) (lf 882782498684698636) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 112161125957708) (lf 140750776565830) (lf 13356032135)) (node (lf 417835) (lf 1144001176435408926) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 9298023798844391161900) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 127553751547926) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30238650327059) (lf 963877533915988008) (lf 30238650327059) (lf 30238650327059)) (node (lf 680003) (lf 918844284810657864) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 9150548926545760272430) (lf 1876163) (lf 1876163)) (node (lf 141304358772929) (lf 108862053744710) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9297969747952281223198) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 7822338327135587500096) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 140753998405750) (lf 3211559) (lf 3211559))) (node (node (lf 1071952929991475342) (lf 1135017065582231619) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 9150395800859894513704) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 16845045768) (lf 16309182643) (lf 16309182643)) (node (lf 3195235) (lf 135247849717780) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 891802891542118436) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1008922875703066708) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 9150503887250951602216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 1130512367516958732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5167751181) (lf 139651064135806) (lf 140753326932048) (lf 5167751181)) (node (lf 532541) (lf 954857688666898476) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 9150548925446248644652) (lf 1024093) (lf 1024093)) (node (lf 17249018101) (lf 140748495478820) (lf 17249018101) (lf 17249018101))) (node (node (lf 1843359) (lf 954857689941966892) (lf 1843359) (lf 1843359)) (node (lf 125907571875973) (lf 1117015862554853472) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 7527172400960118521908) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 130852286480464) (lf 3416479) (lf 3416479))) (node (node (lf 15637749927) (lf 1116992771199623222) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 8265042151815214858270) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 9372081002112122585152) (lf 7315497005) (lf 7315497005)) (node (lf 3506497) (lf 107758045659144) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8560172046994641551398) (lf 1089541)) (node (lf 12282388647) (lf 1135024766928781398) (lf 12282388647) (lf 12282388647)) (node (lf 122060220809414) (lf 7895990184446622285868) (lf 122060220809414) (lf 122060220809414)) (node (lf 66528440377431) (lf 1130511268139532302) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 25840603750407) (lf 918821190502998046) (lf 1153056760107286632) (lf 25840603750407)) (node (lf 4362592303) (lf 1144009972528431150) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 7896026214343152943150) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 1130534359494672422) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 900815593925050414) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 6715389548831227346974) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 7527136373262611120182) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 134148673929304) (lf 3211535) (lf 3211535))) (node (node (lf 3020201997) (lf 963875879145439267) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 9150548917749667250206) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 9298167931624653324364) (lf 7449960495) (lf 7449960495)) (node (lf 3195211) (lf 127550328864776) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 107214061830190) (lf 1062957271447371844) (lf 1006706695)) (node (lf 1581237) (lf 774706006990356510) (lf 1581237) (lf 1581237)) (node (lf 778333) (lf 7822239236948668891180) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 10402529300) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9731956877) (lf 774711505823563816) (lf 9731956877) (lf 9731956877)) (node (lf 12819226783) (lf 1008906381753581622) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 9298059828740921819182) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358953183) (lf 1130533261996294212) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526040113556504708) (lf 1135002771931029550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7895990176750040891422) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 9298122883533751631926) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 1099008061853302892) (lf 3408159) (lf 3408159))) (node (node (lf 3154436111) (lf 1144019869408149568) (lf 3154436111) (lf 3154436111)) (node (lf 130856783528078) (lf 9297933724652820332584) (lf 130856783528078) (lf 130856783528078)) (node (lf 909417) (lf 10402054152) (lf 909417) (lf 909417)) (node (lf 3391835) (lf 140746884251660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 116559172468820) (lf 140750776631366) (lf 9740205152082650513412)) (node (lf 1548459) (lf 819747500822282280) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 7896107278036934131756) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 747687708499165220) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 1144006675268616232) (lf 47830836371463) (lf 47830836371463)) (node (lf 1728707) (lf 1117002668415320136) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9371954891426951331886) (lf 1892547) (lf 1892547)) (node (lf 141303956119745) (lf 1130531063107223622) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8486285992611741450374) (lf 1135006070465912884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 7822239229252087496734) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 9298077853035035983936) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326247) (lf 1062926485121237000) (lf 3326247) (lf 3326247))) (node (node (lf 4362461229) (lf 1144024269602144328) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 9371765736944066543656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159669) (lf 138004547862536) (lf 66528306159669) (lf 66528306159669)) (node (lf 3178857) (lf 747687700647411734) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1071946878650286116) (lf 1335429)) (node (lf 11363716799950764785684) (lf 1117009268907638868) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254343) (lf 9298113868637915480104) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641074869) (lf 1130531059214909452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552835723) (lf 783713201077731358) (lf 140753998102608) (lf 112711552835723)) (node (lf 8389107765) (lf 1135001673762045996) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9298167914032467279916) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 891803996086911014) (lf 2056315) (lf 2056315))) (node (node (lf 1843393) (lf 1008900880973979692) (lf 1843393) (lf 1843393)) (node (lf 8412670172896167502018) (lf 1144052853481914492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8265060178308352278580) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 138005219033168) (lf 3547567) (lf 3547567))) (node (node (lf 3020251147) (lf 1144021519950659638) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162629) (lf 7822338308443889827870) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 9150503904843137646664) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195205) (lf 108857020432392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 98966985793588) (lf 1044926379995103270) (lf 4630585349)) (node (lf 1107989974220161190) (lf 1117015860944044099) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 7084360466799689891884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440279095) (lf 1044920335231418382) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 96216999387275) (lf 963859941058854942) (lf 1153056760509939822) (lf 96216999387275)) (node (lf 4228309023) (lf 918833289694380084) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 7527136368864564609070) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 140748629696550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414891845003001860) (lf 918829992434565166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 7822194193255813709854) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 9150449851752004452406) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 1062977065811017832) (lf 3277077) (lf 3277077))) (node (node (lf 130303739125901) (lf 1008911876090232867) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 9298167906335885885470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718443) (lf 9150593983432754987092) (lf 17114718443) (lf 17114718443)) (node (lf 3490125) (lf 1071984262045827080) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543626759) (lf 100066498052150) (lf 1062957271447437380) (lf 1543626759)) (node (lf 16711688361) (lf 864777999537930270) (lf 16711688361) (lf 16711688361)) (node (lf 778315) (lf 9297978762848117375020) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 129752774836244) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161436819) (lf 878300894658461736) (lf 14161436819) (lf 14161436819)) (node (lf 175926223028284) (lf 900825488254632000) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 8265060175009817395246) (lf 827427) (lf 827427)) (node (lf 9445881521099733975230) (lf 1130537660042870852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30239724199943) (lf 864790088998453300) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852101) (lf 9371729702649489375262) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032745) (lf 9372080996614564446262) (lf 8121032745) (lf 8121032745)) (node (lf 3522847) (lf 140754334613612) (lf 3522847) (lf 3522847))) (node (node (lf 61026049810471) (lf 954873077803057219) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 7895990182247599030312) (lf 5436448841) (lf 5436448841)) (node (lf 893009) (lf 107762541953032) (lf 893009) (lf 893009)) (node (lf 3375457) (lf 738668409583337486) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 117657408553027) (lf 127550328864848) (lf 2885787659)) (node (lf 1564843) (lf 954855489643642920) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9371846803936382615596) (lf 1663131) (lf 1663131)) (node (lf 66528306077785) (lf 90170356006948) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 46734412128261) (lf 963882480107700300) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 8264961099116549947444) (lf 1925283) (lf 1925283)) (node (lf 1157564759124213952) (lf 1130534361642156102) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 2751782949) (lf 864791194952532022) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325892) (lf 9371765731446508404766) (lf 127556839325892) (lf 127556839325892)) (node (lf 109412288176133265261412394) (lf 9150539929242110165056) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391797) (lf 90165322481672) (lf 3391797) (lf 3391797))) (node (node (lf 4362444841) (lf 1008918473160097827) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 7896071247040891846696) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306044981) (lf 135250333057032) (lf 66528306044981) (lf 66528306044981)) (node (lf 3359083) (lf 1098987168514752534) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1044925280483475492) (lf 1335431)) (node (lf 1499191) (lf 1144030864524427348) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 9298275998224501112872) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618513108) (lf 1130534357749841932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 1099008059235991640) (lf 112711552835717)) (node (lf 12953559213) (lf 864786795630952494) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 9372080991117006307372) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 91269867700262) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1135014320024813612) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 7084306415907579953182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9298113875234985246772) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 127551604064344) (lf 3227913) (lf 3227913))) (node (node (lf 11745468587) (lf 918839882200645667) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9298077834343338311710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 9298113886230101524552) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211591) (lf 140750776483848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 92369916657704) (lf 1153051258119880742) (lf 2483200005)) (node (lf 16711606453) (lf 1135043456478969976) (lf 16711606453) (lf 16711606453)) (node (lf 66526963769431) (lf 7896017206044386557996) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975162455) (lf 1130534357884059662) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 96217938927759) (lf 1008893184392585246) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341855) (lf 1116991673299042356) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 9150449847353957941294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 107762542051396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692598437) (lf 954858784151855150) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 9297933719155262193694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 7822320307239519846454) (lf 16577798375) (lf 16577798375)) (node (lf 3326231) (lf 1099005862830047336) (lf 3326231) (lf 3326231))) (node (node (lf 1062952877763674276) (lf 1116998268757737507) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13624729743) (lf 9372080983420424912926) (lf 13624729743) (lf 13624729743)) (node (lf 140203773452463) (lf 9298167937122211463254) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424597) (lf 140753998102536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 105562780491840) (lf 108857557385286) (lf 4764917767)) (node (lf 516157) (lf 963857191340261406) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 7822284272944942678060) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 90170355646486) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3556941829) (lf 918826688060915747) (lf 3556941829) (lf 3556941829)) (node (lf 2105537) (lf 1008911879311720512) (lf 2105537) (lf 2105537)) (node (lf 106994141370981130044981282) (lf 8265096203806836424750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002337) (lf 140750642700356) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88859811120682653817520134) (lf 954862087988478004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 7822230222052832739358) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 8265042170506912530496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 140753461534830) (lf 3260709) (lf 3260709))) (node (node (lf 131404458746023) (lf 1008916280780783688) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 7084360464600666636328) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 10402529288) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 9076861011850404134926) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597722763) (lf 136349106503715) (lf 135247849783376) (lf 9597722763)) (node (lf 1466523) (lf 1134999474738790440) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 9150503889449974857772) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484952) (lf 1044925283906158628) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 156136825651212) (lf 864785690750451747) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681079912863791333380) (lf 963886878154211412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7379562419573154644020) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 140750776918086) (lf 3187075) (lf 3187075))) (node (node (lf 7046766631) (lf 954863187500105782) (lf 7046766631) (lf 7046766631)) (node (lf 7181279307) (lf 7896071241543333707806) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 9150548936441364922432) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 1107975676205760520) (lf 3359035) (lf 3359035))) (node (node (lf 3691421747) (lf 1117004868713644108) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 9371810772940340330536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389332) (lf 698136016963354636) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3457393) (lf 135247849783318) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p36338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc0cf90eb0b51486e0d485a4a433063c2b452138bbe1acc30f4327a0260c9c80892132006014c03892110e3a206c3cb8629a4321504314521986de4864806521582ba48540e890168c534864314900ca4330b8401b921786020fdc7f15215878a073c7eb5213a0221504093818f1fe205c4028821f046201c480d871b0836206439c80f301aa3f8a908c6932039483e3a1874ea41b12a48b05193a3261e5a905c03723d9482608f85390446057a903c11f0a76057a902c1cf02b9480e02a807124031c943c387a72349306e1258c1a864f0c9c7f851ff85c614dc20b832a864f403c02a901100e21c943c387a705c6106419351fd8e3601ba8fdc689203947e63ea876ca3ef13cc2e245018a0215728fac55d23061fba8f9c1d102b947c635991ef8b4613cc30f51ed85c214341fa8300a3d71c948f4c7870f4e468a21ac2e3064d10ce21984670869479e1f18430a3c3177c29184fca1a30fdc18044d389a60da4808480785d24342269c8070e7214b48f0864709a615743f987d50e46479602880f3000601ba8f1c03700dd478620d9010a3ab088c8ea4fc1806a00c47e051df8a6e108419551c9a39201543f991dd80de476e3ea8722a3b3145c348856ca3af187c10285a8a3ab047c8e947698ed21cc64058730a3a714c402e815ea3a3177c34286688ed71dac8e7c7fd0e794736258832f085944960339124a39712d4218513185a244c2314c5190acd188e1c283ca8b5318a427286228b4f16a427185a6a39314bc2ae51c78a4e053a8e2c07f0141470e2ef85230c41470627d802ca37f138427185c4a37b147c88541b590321e748d14135823a00ec0da8134a37701fc066466b8d421a7c37a46678cce13b433551b98a9a05ca8dbc2c3226d1e1641a82690f261e128dac22910621df6409877ca36715143668664a36303e405151af87ca17a28d6c79f1007206c40151ab8252068401651a98d9a17128c8c0552321469e00f84fca34b14ec8d1c2e30651468617180610655467e138828303794676093854909f9466e3c8871aa33312b41e55197a32e2b042f98ab8a32f17d42fc8b02a32b01b43adc75b2327206c38e519185c60ca48c7c06d231b1e7440c871aa317067c0f1518987fa461e41187bf90261efa8c2c4fd0d46178c23c481f8a7a15a2387c81f0e1e20463ec84c28e231c4440842ff85c20bfa8c1c8190f3946062328477076545fe08e81348d571a6435546a98d321aa22f0c6a30bc145f6170850506b20bfa2f0c5e108f145ee282835d0ab902060cf8081019945e630e86bca2ef12d408440a989760b4c36c40a5814a004c0545175892e0c141d951738d4212cc32f86d6a2db186430584fc8b230a6c2c886ae8d7f1f7c3f0878e88a71a8416384af0dce1b5c2a282a1092a1afc2bc8702874b12bc8b643a18742114c1d2517188fa110c25f516f8d3e126430886c0a2db1a84373916b858e1b62213c4270f8a1d428b4c4c307f203f28b3c49b0d7d45961c586a5096e16dc36c82770b011c0e34f86bd0d7e177c28e84fc8e03003c3818700a2c71a8432486d708ce17a28b0c4c50d92457e41587d6a2bb0b4436d515b8a320c5a8acc51b031a15aa8abc50702691016201840508f1455625e811883b702040ed80cca2a7191c269855ca2a30824144514f892e0eda36dc6a10db545361748125009200b28a5c3e308f138fe24b84788e6b206c39a47fb8fde20643fd4e3d9c7e38f423c511d8a4e012418d47998faa1e623b1c81b0eb51c363868762810703e4041474da23a1d328a4c5470a9e07928a3c493228b0e141d9513ba2761d328a1c5ab03d11c663a6871922831f5c262513f8d4205cc2a4854d0db544f606581e8a27720b43eb5139819644de0cf81e8a26b125c2045133a23e1312898c6a1096e170c36c512f824e153c0b9472b90161caa39bc7fd0e6d44b624983b2a257125415291298d3e1afa893c81b0f2d44962a78170a2471f5c3e1c82d0f8544863a187d8a23f432c3ec511d905a20723e3c7e10f8d1f1638887c4a2371e643ea8760a233126c1dc5117853e43ca3bcc77910261d1288ac19f21d51b5635086d4a2271e5c40d87f0a22307d4550510f85660af465a510d8bea0a5c356510b8af2168a884c7791026208a883c19f03c9441629f8566a207067c2ce813f037d440628b862109da159a2b8c4e10cc915be2b784e10ae143fe38a8826a1fb02142c190f2a1f7151433247ff86261042389c7130ffd438614c90e0a1f320ac40e50ef852a43ba87bc27d03d943d6094812b051143ce0cf81c2a1e31a7c153859f0d81434e34c90d2a1df1a6424785f50d5943b686b82d68ee31e2c3a1c8210e851bfe37f8771033943ae09d82a3037943a63c5877790421dda873c2ed05de11e2872c43b07c2100210cc21921b9438e2f5840aa1c3123c2c686aea1bf080486ec19f05460a2286dc48f01f943660fd8a8aa1af432c3c550d5855e0ab465550d3891e1ab2868c52306391e4640c87648e2f1c5c3c847e58dfe1f9426f477590021dd2867c2d105861bca866c3e30815432e410881ea1931e24863c82d0e99431641987558fc21d52415c82d1055430e04281c2a1830a8c0df4749905620b43c447158e2a1d2285fca95011e2be285ec483051e03f2264c4a30562040a263c4c9089e131a85dc581050611e285cc38b0791) (ReplayFast.packedGroup 6 0x1ca23b9c8190ee51bf640c86fc8aef1fdc2bb47cd8ff215da289c7ed0a25137e3f584de8f5f1fa426f445b8fa6116a3d6c7cd08b51e0e3e8845a8f031f3c22d43838f5e0e0a3b9c7ad070509a63c182688e0f1e04134419d8ee60672007c707001d1c16382800e8dfb1bf400747098e12003a385c70b001d4566359851d23dd454e27985a2864f016c193512f80c2481a26bc35309ad449609291c6a23b1a8c8d741358a1604d2878c0612349437e07a9176a1a71a7c8b350d18d4245aa867c2e922b542e62a1915883b7018c0ed40d981ee03622f4c6a30bd11b4e35086d28daf1a8436b46d98d421b620b7c12702dd05b6093816c829f04940a7414d824a05320a4c1250291052e092814a82d7049c0b5431985d20c6218fc2e9063d160635285808d7b1a7c35e46bb8d3e1aea35cc69f0d710cfe175833e841b04ac10643ef85de0fba084c0f502111b0634f86c0a03b0a74869431b85d20c6a18bc2e9062d1e7625b879ca0370b348b940a98d4202a280cc067225d405e174911ca02b126c87843258a5e0b8c8fa8324a0230f8c2164d4586ba35120e3c6f90c221bda0e0c1c104de071a807c461079d1dae02e811f246a1dac8e9472186ba1c82801c5790b413fc628f922e9fc70b2486f476f8f0e1dba7ebc6cd0ccd3dde1c483b69cf70e141db41738a8a05ca225c5450d9a112a73cc579217139de29791e89a8b01048bd91130e41306e2378436901b049c118854d02d91fd625c87cb870a0f223dec127219d1cfe1fe87d90e5b20843de472185c21414868450182020462226c2e32421112e8fb866286030b84180415f823e057a194c52f23d505ce3668662816b147490940738a5e468a001cf77202205cc03980030312104c194900f016a400c8dc83691fc502d60018369024e449410f87211fe21e1c392873f23c901ce7bb901102e6000c2a881931fe2000c1b481890002104c194900f00ce000c1b481891cf639dc39287870f961fd4390912f016a406c29686750aba140422584ff0a0640541f88072816b104c194900f00ce000c0c483690e4a1e1c390912f03921c6c40c872d0f96014473c880d089611342e7847d202e07847eb901d065e170c34480b51b56351415b920c901b000c3378677203240742ef91b310191c8640787f50006087c118901b0a5a19d48a9432980060da4171852f00aa1c8419541739eee404419481731fe246e400183690312306c8018fe3a43a475c0014c1b8006049c8928231203619d420d8c1a82e70ca40018f77202215440c981731fe1134e019806e82e7019c2a7812700060da40c48e7b1cee48b4392871b0f0e20643e587f51fc6406c29686750836134c2ae85010896087c27f8503202a0fc40b98073a032407434780729fc747ec7f15249818a00b28ebc5cf22c2475a916c00324430624000521188320caa8f9c11f23e546e60288ff0a2c314c490243298652403a867c54d24410ca67bb805500060d5429782e30e420ca2809c57b08f140362bc86b30b413f8e0938003046246e433385c3101b173c80b479d8b864572390c00306aa0624867879c8c8f464c0374003a02648447bb90130c8e1c84001442b885648b23b2c76510321ff638d806887870f0c23c4797892e102a005c00b01651dfe1a085668e4712848b04721a0220d7c8064647a01e000c80883531eed0f461c28478879b0f3423483d08c5320643964071905a1dfc1344003a02601c40268fe300ce400c7f88f770c5219bc34586912022406c80c82230a72106c2ee8647101a203c3fe87870e421cfc001462980ca3f5c7bb806720060134808817d00021c74391881b0faa1e5c3b6920509a218a2806d00d244715049115247823e073c000919b02b53f8e7f18070a40b047c0be9204a48b12b4267524382fa01ba7f1c04d201e3fc47bb901108323f8c019924300d506de28a81b6a4871c943c387a7086901c60388f768823049c892440d881a117c20852418caa10ca91fc53f23a10c76174831ca47b14fc2b4523b88de11a4216473980820fdc06a830101e61e5440c8738a45f0ba4023922ea4730e141e752378a3215a291ac0d501e548ce171822323be481c8fcd1f90f4948c61758515008e0dbc917c3af06350ea61d683a908f1488e28c9222a45b10a423c522b896211e28f8d18f23490c9e29991a280e3404c193921100e248ac8f851e9a3d21dba915c07102ea13fc914c5430ad101c69088070a43b1d94867c8190e36000239ec64909f9135e02a91fe80e3135c268873d00e2487439e8541219d489e25b86da80e3400c0298070846b08cc11a8288a44b13448c8521d89fe4054284900d0e7a1504911473da01e0154808800109aa134439287870f4e0cac20c8ff0864f404c39e8326a42b0dbc2b547e790361f9c26f4171824e05c239ed2110e7a05d490b900d202248547f852198e3a01aa90bc54106de14642b6521580a20b8401b806b0e3a206c3cb9216a403464c035473da01e05d439e91f182fa400a3d1c055240201aa39ec05505c6049c2a181711fe2087c118901b23be10843ce87a310321ff438d873d000701ac00180f280e301c439187d50eda48528ebd017078a3f5a867c515243106de2bc85a480e748748f886b3037606dc8eb90cf05110006038800100e5488e1b78566a44308c40b8521f85c200dc180521da3e2)) (q (ReplayFast.packedGroup 6 0x442435652d18efa1d4290ac54902d919ee31986c7242a19ea967c5450e054b3641586c8a5970f9c06c52c98e961f02963c717102d4b1631886c6a5870f8c21752c1867213f295fc06300594af619d8432a577209c3db84bea57302740e152b7887e131a95ac2bf0d8e4ace8628104a213442410b52b1905e432c3c952af87c6101a956c583073d4a7624385f30d594a6e22b83a2a51717cc80e527da1f21ab290ac711106147f63c18832a3e31904363518d857242c631986c68f8f1f1c41947878f0e209a855c8230e221a02850c1bd03461682846c16103c541c628d8148a0bb014c1a9853b00de4634195503d8a2249ea7f5c51924293eee027806880173eec94d8feb2162002c1e290711f7642341a790ab20ba01b27f5d0b100160f148388fbb211a0d3c8508feb0e36460c878903ca3d714ec0ae503d831e40f28f4d19524f542d6268815ca15742c400590ab1f75428600590b11f764284855c0552169428600590b1216a3eec94d8fbb21560d5429791eb20ba01bc7dd5029806a46549524feb801642c41e291e91f763fac81480352162002c226903d00a641748fe90a120e11a3629e868d0ad1428685091e9801642c47dd83c520e20d5485590b10a7a4a2a7f5c00b21623eec7f58341078a41c41aa90ab0a7a146c2b54feba162002c7f590b5878a41c2390c03309a6464c3904feb9f763fac01990b10016113481e805320ba47c2859c3fb23d14286858800b089a49f282ec00b216205d4226905d20791136031844ca0bb05f47dd4fdf8e361e443f6477f80660d7c936400b9fd6002c3bf90aa9fa7149c94e477fa16a40f47dd818100663f7c027876522d5002e85a903d1f76002c814817900663f7c0278069216a40f47dd800b205205e4858853d00663f7c027871d0e36449c3c891e124d6134429d90b320e2145c34890a10efe3eec01990b124da41741b7926680173f7c85a903d039e3eec0be81910a3600cc02780690e3a1c6c3c8862923c21364850800b0e6a3eec01990b5207a047c7ef804f0e0201d47e98045029a083c10d80e507f242ca935c1830a1e084c034875b026d42d693590ab255a417428c90b1031e42d440f52ada4d642ac7dd8fdf009e42c401b92ad21664abc814818300d21c7489390a106be47b2957c18f0a92146c40f824b04a605c4008814ca55b49ac85590b12557145c0c78691103d4aa60b78fe302e14a9e0238318a54b141c93d52a38a4e012418f52a18f160b5a945cfbb06820d24945856aa53f00c4027806ca53b012418e475f8ebe04da8f9c38f05fd0f0e28c9286877f0efc1e145358a6a47ca94dc0331fd54a6628b868d0acd4a5e1c792958a220bfa949c349234545de2889176a52314cc0189190a51f0e1c2c0475f8ebe0392946c54106de4762945c51920b94a26036919b02b942c685885d121194a1e1b7831aa16b1a4c85a52858a9e05ba941d18d00d54a0637e927f8e4e024293ed1fb207949ee01d81af22fd49e6292814ca4ef11742185275854643ca939c51b029549c61f1922aa4df1e6c3868136a4db0fdc180526b8bb24232934c41906960caa933c53d0acd4996288917f22360c02931c5270299498613b81c28e0b1cac382525f8a4e052a92ec4b108591d7e39b875e877714c40c0815c876b0ed423083baa4b714ec03081d121c148b6020922ca4b3153c060816ea1772c245878439160111360f090ba80bf017c22652578c0a13f292ac7d70985494e26187810fb10826104911ca4a3069c27e524f88ce11bc1e7524d88da11dc1e5524b89d61682923c4b9021148d6298817f0ed148ce29e922f8a2a15a2916c3f705f9484e3469158a4230e141d8520d859a0a22903c5e302e5481624884089faf1a247eb51fba30643c28fac493076147be2bc87e8a2c300f48b051e98a1a0c028f2c72f016547860e7815ca3bf09ac11b51c7a38e02ca8ebc51906351da60e787688adb14fc345856ca3a7049c01651c989a20bfa8e3c7310e0946e6204846f076546be03a8700a34b147c73d517d897604228bcc389010539d67398e7508f145de1cc82fea2e714542b5516b80b2073c298815ca2d3151c19f5167a3f244ba8b0c39922f9016e02d913ea1c34384878515b8a3e0c6a8abc46708de0f2a89fd0f10a76073c870510da1961f3a3b4c0b30ed20572870c7a70ede057285dc54902dd204e22e8812905b12b431148218e6e003a40dc54f067d20662a0833e902711841e5480b890645a2400c17d248d1ffe1aa91c88ff3049c89f47f78d4a42ea3f6c04f22c11fae02992048fd30ba48f047e180c248ca3efc2e323bd1f5608e91568b231a642c847d38d3e45e2229c45307491f4624b87fe8d631a643584139823a04e2099c11d026504de08e813685fb0b8417e430385c20c0a0adc11f02b50cae171832a82bb047c0ae46c58d361b12365c69b0d951b1e34d86c68f9f1a6487047938d324432356c6990d590cb6171832c8d5f1a6435746c98d361b2205ac68301691d5e3c987568e971e4c3a547838fc21e0a3dbc7e10fbd1e1e3f087b68e171e1c38547258f0e1c92384c7d50e111e963ea87a48f6b20043da47ab90021eaa3d4c8130f511f3641087cc8f0320843c0470790421c1a3d9c8210f6515de41685768f5b20b43d6477b905a1dea3ddc80b0f750e0e40d8382833b206c0ce47299036) (q (ReplayFast.packedGroup 6 0x143c1078f371e9e0dbc77886911e46135c31285df1ea541c61a080009d6331e45e480e304a230ea479c8f31c793a2e03a80909c7b175c6ef48f391e64d8a49dd2a50ec2476c1e28fbb1c6523de1b383c51dd923ce47985d70baa3c1a479c8f3007600bc47b850b030649ec3b091db1c7a060c285927b0ec2476c3ae872b036600bc0348007009e02441cd893a9c7b01540344dff9bfe3b8c1b28ee69bff0d3c1a98f02927738cc1e28ee291ef23dc0c8893a91ef23dc49d81b304e20a0c0e1847701ee119423980f9229a146c1dc934d0d82103c6ff817d1d26391c758839d07f631e26ffcbc90b162f3a49dc5d7000523de0c788f30a7a06cc1388283038605c447b851b20e2247e11f856891ef14f40b882710506070c23684730f7a397c74692ab1cfa10c4745841b0ce6092c64748f38b96175c787468d89464cda01dc2710506070c07b80f9007623cc092914d26be00b447b891f03661a3248fc46508ee0ee414182791c323d2c48f81e51d520744047893a923f06342e78f3691ef09c414181c311e603e407b846508ee45341dc890711ee38649aa8ecc91ef09c414181c308ca11dc07c80f711e645341dc8125005a04b401d827926a2079471e8dfe91e700ec1388283038603dc13c80f926ba06d448388f303ca049c01682e926ae386448f8e8491e706d407b80f911e637fc71e8f4b1d0a07447548127005a13bc0b7817511ed38f6479890708ee03dc23680f907363c3c1e481d105d6474c74d4dff9c321a362e58e1c836b06d49a78e18836b06bc0d98e84826b04d40e981cf1d5904d623b846d08ca11cc71581d11c7900ee1388283038611dc07b827908ca03e4346803b026a078c0da935b024a453401683b905d64d947048dff1c16383402c913f069237229b2c1b326ce23ca9adc27904e20a0c0e1868d026a078c01d847701ee119407c936503664d6c479802d05d20ee49b3c907073a3a4c0e78e2ca6cb38246ff8e05039e06c4479535b807606cc1388283038600ec09a82790d1a078c0da88cf09d211dc2368465076e0f2c483935b26ad06d634681b5036607cc479535f81ee03e49af41b582ea4d9209ac03b04e20a0c0e1868d08ee11941db813502ea06d49b2ce0902ee05fc70292731c2906d607b80f90366241c9ab839b229a3a6c0bb8002826b0f1407b80f926c606cc483935707360ba48a68e9b1dc600b4001853b00c213a409a831b0eb20d040da53638bae38429b0d19b00d94d7e0a5812509ce00b2485c2b105ad241e07b80f9120e242c0165357a6ae0e6c1cb8e0aa6af38441ce8ebea6a74d4c0bb81831ba54d4e737817d1ba100ee138828303861a3407b80f91c323aa49a9802d024a13a474281af02ee233c9ab8ecd26b63bc429d8e19024a3a1401d84e926ba0c6c1a091911bd94d7623b8465076d4d6e23b846526b20edc18d535986de064a9abc2710506070c0928e851c3206bc23b846505e20ee49aa8906a6a709c414181c30d1a386423b846505d20ee476693531d0a06bc485935587323c2a9a9cea905d63bc429d82e91d9a00f4273814b02ea37b41a491908d1b03dc07c8127005a0ba417584e70d1a38647668ef1007a247c742814b02ea06346f68f3706c247762979190923f23dc0c18dec91ef0ba47668511007a0bac7788ded06924d4a346c46508ee0ba41dc93510362242c9aa88f708ca11dc17483b90362242c9aa8e0b00860bac706850b09ce1524138858b1c4e247c360868d253205d41a0917f1b921d8402a91dca6ab06c428584e705d60ba42a4827108ca00ec1ce8ebb0baa3b242c58edd123e1b04346929902ea0d046eb935380aa47a29a8c4e705d24d440d9890b073a39c40a5818d0baa3b229a8ce050296063447bc5d51c2923ce07b80f911ee23cc016534f836238123e9c499054a1f4a9a6c21b02914d2e04780fea693110c2228aeea68f147c28e8406a68b120487686ae8f1b1df43c653438d4a15fe2bf8478a683128434d84830f014cfe1f18408a67b183430d84fca6771284858915f098542c615c90b0a6734484261446988de11a42185337820a4cd689d84c2a66720ac86382bf261e04142d580ab07a5306e2588c1b07a54cc61f1932f89624cb6197842ea65712842518b86858b0b1416986f8a65302f419d83cca6431a6499053278b86079a0f5c64f09661b5a0f3c1eb04ee079a992c4b108614c8e327879ca6434b7c357531f895e1b8c16886d8a63b15340b6531b89021e4a98cc3eb01b14c5e19d8622a62b0a84894416b80c605aa989c41107994c462d9930f857e12a4364530d871a020a985c521029547de27691f6a613122c35747858d3618cc0ff87850d8d4c1e2f183eea28702ac8a153058ca21b5a981c5b30d894c060b081e4a5ff07fc10a52fd88fa111425f52fb8292149429086c0a1631284858459189161642884c5fd22114be637492f78c261af297ac5ab0d914bce1c680b901054bc638487aea58b129496252ef85661b1a976c2970bfa1ab240ac4bf0f6e2052967c495054e12bc36f82cd22521b5c36c8595259d4b9604c92e4a5d3067c06085c325d14bae0cf92e985a207a2973c5b30d914b96049802ca5c7184496c52e18a3e0c7296fc783104d4b76254918ca5b7102c23783b6a5b30a9c37492d7892a1af23c3c787073d4b562ab867ea5a705441135109852e) (ReplayFast.packedGroup 6 0xc407b80f907323b248a68e7f108f060c08ed22523d101460038e211e0e01442e88f3a80a3001c7108de91e0e385407c80f705d60144093802d005e00ec23b8465023a0ecc764835b07321c1473f8847089a03441bd8ae6908f15e4290813d0b491c161ad8fc11eb5047601d8579000e388470a80f901ee0bac0288127005a0a0c138851f229a06f473f811d035e16947298de91c2a00bc1c78313078a034471b8a8f108e013c03a8e8b01ba1c127acc6050bd13ace093818f0f35388601d851500a2153c0c78411049615a2534ca691d860d6c7814a6986be0d9475f432d89524ad205ac46d08e6063c2b6843080a301446ef8eb3065a0d0405a854105d63d6493d9180865b38840288ddf1b9202d401d851505d611dc07b846508e603e48bb857914d204948a6802d0766375c2d283991b9a04f46f18409065929a601d80b522ee15e428a8477050609c423281bd14d20ecc2d2517780a2377c759c5d11be138860288dd31bbe372405a854100760bac23b828301ee09e4232847301f205d49a98125229a0ecc6eb8dcd0812378c1cc83f70f3607946f881d119a51e6e28a827f08e615e491984fd0d221a2c2f4405181ee03e4710817d26a6382474d914d006248847498e471d3e0e64916879b0e4a3984028806a9c4302d42a0803b0a2a0bac23b828301ee09c423280f91d6638240299177247e0ecc8e98e0b00da1c7438d91270f2214d470e85790b4a16840de8e13024a47b401684fd1c4204f43029232a47f45dc7598e0900a603dc07c914d24f63d7c70e919b80da466c29a51779d66382470880f701f20d6c705914d24f63d7c3b28e1c9d673acc8bb8e9b06ca3a7a8bbceb305d602d42a0917724f648fc78783651e5149ee138828301f203dc8a681bd016a150413c83c524463fac06881e304ae40f291fc0310ec945de1a0803108ee11941d98f5922ee1d94910ce9b06b63a4a3b2c0530eca14d28bbcf0f06b63b427acc03b0a2a0a0c07b827101f215e42d2856b037a04f4092802c9d6702d42a0803b0a2a0bac23b828301ee09c4232827f08e603e475983b31eb215e42d285a1037a049401684fd027a48cc806c6050bd21a1c35e4f5980623d64029806d0e3a1c6c89387910a6a3c3c7688e5b073248b47944fc1a23645da759c0b50a8200ec14180f704e203e48a6836f037a29a475980531eb13ace28a8eb31eb33a6c2e88eac9d6700c4036871b0f2203e407b914d0a6a3a248f4850f201a3d62534c36f0a820f149118feb01a2095c7e040b5800e0a0c07b827101f238546f48f071d4a05f42e88f3b1d663b248a681bd1cfe064c0d780b514d13ace2e88f3b00a605f4018839906b601b438e871b224e1e4417f84d10fd63aca8e9c031006e382a81ed03d03ea07c4544503d950607ec54f45338a664642806c6910acd3f0686c8ad69ecf1a4c34886bc9ebf00d40188e049eb7060c81e4eb3878a38da721c055231e135a49dc6930ad11d763ae834906be3b9a3aecebb06a63b0a003c0070eba377c1b18de28ebb03e407b80071c8245343ae818906ce0d547088fc1000624ec7714e419c820d841b38ebe9c83377c1ac8dd68ebb001c3ae83691c8101a638e80689c83173c7944007800e1764781491f80a2398a3f6c47708da0f223aec5cf1be102d61e280d0800f02d48e080070bb23afa003c03b050603dc13880f9229a06f4003872b8bb23842003c51f000e03e407b914d0bb2000a003c031031206bc95290290b9e1d743b0800700aa1cac8ed8091071e17642d291d30af23bd205ac03b05e2247c33b8675016a06243f640b588ca11cc6fa8df91bee102405a47ed8076247c3f69220978f2f1c2a485451d652f1e7ad854d1d591fb601b86750cee141438e91270602173c21d87ed0a5e14c401b850506020fc45e382eb05fe0e3c8068f6722c238823f6c5cf006e141438e912706020fc4720871b230645ec2ec87ed178d39067ad8f5f016a3d623f6c5470af20bac2e7871b0f221c748938505201a1fb4029815d03920f142e28e430d9a39028bdc0550655247e8e08189247e1c748ed91270fe6247c8bd523fa44247028e9ce111e1e4a7c1e28e32a38317646ef491f8a6214bc296852b0a0a15442ec891f1bbe403601b920b05fe0c041c783f11e263d9e28e91c11eb640347b351c18a3a177c05a8f5f1d6e3d3e2bc919c978f3bec77e80b51df1247e175891f13ca376c77d8efd24161a0c77c491f85d20bac1bb48f38a5a19d42ae47a5828606f2390c0f701f213e48e0432d87ee302a187c34f232106d63b687a5065900ee479803b1bd9052623683ca807723cc1388283038600ec0da8ecd1c3200bc0a48f37061e1c8477883c50b9e3d2a390c36103124772187c8f304e20a0c0e1803b036a3b3470c81491e6e0d840c48e571c76013c3908f2282933b345e38e8502920c3c7a741498a3605d40be81491d52150c48f81709e9f3d3c38e91271cae3b34791935524592f1e0c1903d0ec2476c000830f86b63c2a0dace19005e01240da8e851bda060c1878bc71e9f3c8c00083651e152f1e70c81830e3a1c6c3b18791230645fc95284d10a1e3cdc7a78f23178e3bc4946818f1d52014c8f085351c760f147a54bc780aa0d4c26b8bc706563d4c1238413247d0c3e6f680491d0a060c017830f061a41c438e871b0ec6460c8bf8133254a)))) (q (q (ReplayFast.packedGroup 6 0xc4029806d0e36460c3c8871d023e11dc2328085076e03d40328ef11cd20b8c29d912f0656064407880eb1642022438050299bda00c4029806d0e3a449c3828f5f1c7611dc2328085076e03dc07c855122c23b348a6901700ca0de2382cded1d0a1c1479b8367030e41747548053205141767af8e3b010a018c01d47059ebe38ec04287051ecf3aa403180068e0b3a143828ecd1f8237b40bc8f669f8337b40428fc09ecf37b40298519006211dc2328085076e01b438d918320ba3d9c18d505d86de43c477847059bda00c43824f5f9bda02ac23b808508da3d7c003900d80ce0f2a7afcea902fa02147af8fc188ee11941db834f06ce0d6c7788f371d9a14649438f67802200ea7afc075009e3aa47348031253e3be638d81cf016118a61b28f228163047c314879102ba056c05884d901ce1bf275bc4a9020923de1a788f69cd73c3c29a8e9a9c533bd47358ead1c523ca2758c48f053a1aba73ac17d1d6d397e86482d69c7b019c9424dc981ea046249fc17d03123a923b4c47708da0f3a02fc05f1c7a37b202fca83000e1da46e580651bb6018c6e9853b1b9e013414182790a2a37246f881e503a224fc6fc853f0d0e15a42b381750682378c29a91f900bd372654180071b9205d45e04dc98af22a0c29e8515000e1da46e58dcf00c6374c0328ddb003e0084141827108ca2f040c881bd0b461d6c1a087e11bee1c0c36680c90b892f0600f80210a7a1e6a541d1c11bd124fe6e78dd31bb611b413c827f08e637dc11b84370842088c65747699b92001c02680751cea376c0338dd30ed248d46f44769800e39d46ed806704f202ac14181e31ba6073c3b4811f1b9e372403a804d002209c45e08e5f0a2a2a0c0de814d041e1194239821b1bc637342058df507f2035401c893f104320840724a83a4e62a0a5e0c769000e39d46ed80671ba6073c13c80ab0506078c6e4801104e2070c6f6927303662a0e9a98bc08ed3001c73a8ddb00ce374c0e7827901560a0c0f18dc904e21da40e18ded0366034454147699cea376c00383331d621da428a8e751bb6150400380671ba6073c6e7827901560a0c0f182710ace06443458249037a37dc1118c249d631da46e481af032237423b4c175000e39d46ed80671ba6372403a804d1bd214c43b44e5f8352397a73ac3210156493272fc1af26163742726c64f085938a620c905c9c0300cc7004e218d1648f2705c2eb079538162e78e1c93a706bc00149079c6e073c75242fd9cde073c7144149836e0f3a099c4770642052208ec25324650146141827901f203d406683c503c900f619087ec800f00f46ef80511dc601544838e11000e0bf423b846d07920f2c09987a31d3611347028175023a000a099c051007a37fc6ef403d8076001c02882fd08ee0a0c07b827108da03e401e838f0266241c1e483cb036e06f48a6875d1c0a274c1cc8ebb1c131e8c74949d39c1a1e8c704490781ee03e47af914d23a504ce01e838f000e014417e803b08ee0a0c07b827108da03e46e483991bae45340de89d2807b00ec003805105fa145423b80f708da119407c81331b92376c4838dd1229a0ecc6eb803d06861fb42bc85a1079637e43598df50a1a0bfc3ca918321e2374c702c18d0899241e0998dcd00a211dc23683c904e20a0c09681bd1b9206bc01d800700a20bf428a847701ee03e42bc853d036e168c8c082e90eb645d41848de3005a243c1fc8df90d6637d23adc27108ca3d9c2b3413380a237fc003805105fa03dc07c81331c1a1d6c0be81831c1242e4702475b80aa03dc07c875b1c0a45348e98e0b108f01b438e9127244a0bfa3adc055007614541418271025a00d40de806d0e3a1c6c8939183252a382c2e88e1d0af206dc2d18fc121e23822099c00700a20bf401d8477050609c423280311c4204b40c18705037a04cc1d98ebb036e4a447684133908e38840c18271050604b40de80510266241c635830d1d62397c726413385d209c4141812d037a00ec003805105fa145407b80f9026600b409384f70b46397c0c180311d2e3bf402986b323d2143c77c413384e20a0c09681bd030600c40288309062631b472f8e4d01c600043ad81329cbf060c018805502393886018800700a20bf423b846d08ca11cc7108e7500aa4a0c72f4e21800e014417e847701ee119407c914d076640340c880f901ee453448f80f901ee45340be8e211d2d4036018800700a20bf401d8055201a1e9c392806d02ea05f423b846d07920f2c919844d0d263ada806c00700a20bf402a80f901ee4534018900d22ee43c48d191c91d2545de07c80f721734534710500d80aa4802710c3732171211e01d800700a20bf40d788470e36460c7108e5f88ee11b423284731cea0154806818f0f7a397c3ef8e8ca01b43c47374fc185d214f407b827108ca09fc23980f9024e46740168309201a159a710c1a908ee03dc236846501f245341d989d3836e0f2248fc3731801211e028884700aa247a423c03100d50bf623b80f708ca03e470a8de91e0e3bb4018834f05c601547108847035e39fc8a683b306ea3b244e980871ca64864893870101ba0bf2423ce151bd23c1c7768e2100aa0d3c018847701ee119407c88471cfe04948a683b306ea3b2463589d5005a050c7298d0f01c601ac7add19305f9211e02a834f0062211a710c055069e) (ReplayFast.packedGroup 6 0x1c748938763252a45fc1c781a9036e0c9c0524629816a00440038045008e00bc0a58e931c8e39bc28880010e3a449c9368e9e864f033c1e740b5816a0d7c74f80b10682150401d818f22e502d60088007008e3a4c00880b10682206401d8515016902c601d80b1064e0d047f88e41064e02c401d83411fe23b241af8f1c864f052c31487a11d4a1cc477683270a761ca2193c6290f423a9402980b1064e3b2401b814b00761cac0368e7f0e3a14840dc814f224e086c72990b31e7d1cc631487a11d4a014c05883271d9200dc0a5803b01f21cc400880650e5638dc0368e7f0e3a1c6c0dc91270f22029c8f0838f23911cc61758629016203dc07c87311cfe1f7e092804500591cc605887a10c523a940a58053064e3b2401b806d0e3a449c28887311ca51e8631480b1064e3b240a587a105d614dc0228e531cfe14440008f1d0e3a449c3bf47a1864e3b2401b814b007603e477680550f4239fc0dc8045014e0e3c42347a1864e3b24729851100aa00dc0a5806d0e3a449c398d26d1e391cae1938ec90a2200dc0a580f900da200438e81a9224e47cc0534327829600ec07b80f905d2011c1d78ff1014e06a40dc8e7f006a1cac75281270a6e00b4776804d00c601b471b8e670e3a1c6c3b1918322fe0c9c3ef850f1e763d0c5e387a08e5700d4029806d0e3a1c6c3b1879122fe14d42688f3b0fd638dc1e283788c5302c401d80f90bb218a40178037006a1cac39880a68c53176470080b11c2a388431482eb0a6e011c75f4e159c2a17647008e210c533a6c029814b078a18a47194e218bb2388270ac5d91c9e052c70082eb0a6e02c402285d90076000438e91270ec638548598e210af2000c78987d50a3a486a710c5cf1e1d38060588e01005e00dc01a80330bb200ec07c872b014e06e47224e018bb238047714e15871e241c3954e05809e38140678e309c0b03e407a805500a6013c74b8e3103c20332700c14b23b923de0d480a68e6306e4001472b875e3afa394c02f232118a67ef806c8163001c39480630e5618a40a580070e52018c39580b10e6223dc70080311c093806003804d029601b438d879107760744003814b00c638a247bc007009a38547528f3b0062466a395c0070e52018c05888f70e563bb470a8ea51bdb00c43d1472b81621ca447b814b243a052c058872911ee37b4297919100621caa6f6c14b01621ca447b8ded0076001c0318e971cc6475477d85450ffa3bf26f6c00700c601340e48ded1dda3a5c90e83ba9bdb001c0268ded1c2a3a94018853b251137b6003804d0bb2384474d803126c20eea47bc8f71e0e0d547714bc1927e1ff4381493f88da09e413f84730bd21acc36b49078a0a0bfa3fec57923511e868f78f3e8e631cc477683671dc51cc61aa83531e391ca6058924c8c533a942e78eac8163001c0338065009a18a40588e3706ce38ca058c14b01620d9c7328e111d3600c43fe40b19c2a399c7528907006201d4058462980ca019c026814b0e5238547338e371d4a241c31447298296013403380650bb2136e7198e651c223a6c26d803100ea3be226dc06d253e38020b6d1330d5d052e01d817502da136c49f872917aa001c033817502da136c3948bd5000e24fc031814a8e5306240c18e7e8297136c23b846d02960f4a26dc16d02ea017c6f48bd5030a37420a5c57902da05d413f8473127e06240c18eed1c6e399c73f82e300aa14845ea80071c2a0084008803100ea46740a6814b043606a472985e901aa20340e480b30e5e1cc439487010f421c7c74584db252601ac1c78ec90682405a0b6c16d02ea1454710416d82da09e4236853d0db62f046f681750a2a2f540038011029a086c239854124e611942058e3b0ade0b7c379901525460dca71dcded02ea2f5402f816d0a8639d25e0cded02ea2f5402f85430d2639d20b6cded02ea2f5400380110a2a053402f893b178215a411f8e75050609e403181e902d92f560228bd49bdb05d49a985431bda24ec6fc4deda6a605d40c185431d1e24ee28a893a97af37b45eb8de89c33197c11b4ded9bda3a940bc8e7e9bdb06040c38e6e97af374c0bd8dd097ab14840dc814a89eb03dc07c84f509ee00b23afc50f04261d7a3fec075039e02c605887fc8c5300c494f807501621c6a01dc03b1e150cae141827101f2028c0528045037d00ee6f6862900760cac778453781ee03e4093806700590cae5ea85d91e6e3d54349922280770cac7428035030600ec71d804f00da1c6c8c1913f23220c9c21a8ea90a6e3d2c2098f531eaa08c47eb4bd586563a147668511008600ec71d8ded06b6013c5ea806d0e3a449c72b877f1e452f5619581831d092c860df8336900314440218705a32a45fa01dc32b007638641418271037e033c19bc47708ca03e405280a1008e0ec2195c03b1c3203dc07c8125008a0cac7548705066e45340168ecd05d63bc46f680370f450cde6f6832b1d520cdc778870502fa480a19bce6900ca38ec6f6804d0e0a0cac754828304f203d459081e3039e05f458d8bd5066e2f5c0788800964306442ec8f368e0b18a46f6432b88ee11b4195806320190cae01d8e19008a049423b80f708da03e401682eb079600ec70c80f9008a119423b80f7229a0ec4075c0cf236100ee0428f5f1c763f047b38ded02fa1c146f68f5f1c7602148148f370076)) (q (ReplayFast.packedGroup 6 0x8b4131822a82e7014c1dd4137892e0e14938413381ee03e43ef40eb8a5a19c42ae40b1842604da02fc30506f5014649985c313dd013630886bc807b378c20b8df6805f00ec23b828301ee11b413c80f9007a017c6f1802f1b96377c02680511bb60bac9188dd706ae02c46e981e3039e04cc0b9892f01d600b20b9c03d00a2376c026805f007648c413c802f050602c40f18dcb1ba6073c0998dd705d6378c07b846508e603e46e6840907ee24f4199802c826711dc23684d1079d02c601e804d00a2376c1758537064e3732028c02f0265013601e8a82805f00f401780651bb6378c6e780631ba614ec026814b0076377c1a5925b24d21f846f887a71bee1dbc2a291eb03921ff46fc402f807a378c02f814b01ea05cc8dd81c91bbe00bc6e980511bb60d2c09a402f82e62f1c01e8df11bc6017c0a5803b08ee11b423284731bbe0f241758537005e011c0228dd71b9a10246e8835707ee144493280b1035237d42e78de9242637e20b9c03d019e017a0aec15d1dce3b8c1ab8eba82bb0574761834b1d7d05761a283431e0502d628880b4829302742d0413580c218a205ac0430e6102c6859821324dd016e021851122fd00f601e8dff016a02c401d8477050611b413c82eb0a6e016c003806503c603ae0dc83ce814f0194028405b807a0d0401d8ff114d100f623b846d014e0f24053803d007602c402d80eb031a39cc2a18127016a14540a58579026a3aec17483af09fa1fb42d04135826a013470240eb80b600ec0588435014e00f474b805300b602d401d814b1ce604d475d83af01d6493209ac03500da1c7489380f9100214cc94a40a780b602d4175853709b6134c17580b50a6e029c029804f1c55029e13c82eb016a14dc14181e301f203dc26d802d024a13d4390805b016200ec918814b0292029c7168e931ce2073c01a892f11a601b419785650e363b743c8817323c214e476c40a7824a02c401d923105d602d429b814b006e01b438e871b224e1e4409a80a7071e4a5417f82fd2169029e0a580b505d614dc058803b2462049409a803700da1c6c3c882790506078c2a0851501f2029c2d081a90eb6200419782fd11a605740ad85650a72087c3348e8c826b03e473781350a66200226dc05b016200ec91882eb016a14dc0a5828304f2013403281e30372052421ac19117a906e600f854105d614542bc85c509fa0ccc3bf8566829305242e88ebf1cd600dc9b0414981f23a247688035100201b40d4871d014e449c94b41359cde3a4c01a86472529016e01e80b5007602c40a5847708da001c09a805b086a01940dc919f029110d60a580b5007a001c09a805b009a007c010803b01621454706803100da1c6c3c8924d00c63a5c29a8ef50af214f42d0872909f906e600380b10a820194003801f004200ec0c8879b0ed104d602680211dc614dc03284da80b74604003801f004202d401d80b10a2a0a0c13c81b900b6150429b806503c6034455081350af2171427e877f2445016e003803d016200ec3d0805a83734604003804d007a02c40a5803b06de3834018806d0e361e4402d853d249a018c74b8e631dfa1cac9048efa80b7174477a403d8162052c01d832100aa00f4018805b000e384470980010e36460c8ff8e250a7e174470e872b1c4d016e01d80b5007a00d401b832108ee11b402d8e71075e1d748d8405b807602c405a803d006e052c07c81b9031a029c05083af1d26016c0678e2c807b10d401e418d831a2f5221ac435064200ec0588515029611b42bc8bc10b42168c1c783af035206e404e88470c462f1c02a88011c112f1e07c80f503c2018c066484780aa211c7384bc1816a10d401d8bc1064211dc236875c978303e4051859f014123de01091a68fdb14f42bc84f909f61c84394c7290fd715e41388465127e1b343814435800e0c84926806300aa052c036871b230601543d184351cc2106474f47a1803e008428a85790a7a13f42b387290eff11b413c827f08e6192436b92990bd11ca623b846d0e5217123aec0cf07951cc617f911b22fd1cae23b846d0ffa1ca606483ca8a670e3c47b44d18a820044003828304f21cac1e281e2816b02d43f6803b016213442a180191d65134626880b50022001c0228047005e00ec058814b050609e47498e6f1d2e01541a485330a7a1cac0f180c100da200438e81a9224e4a5c05245338022001c0238e931d2e0d2401785331d5913460088007008e02d43ae803b016214540a584d106e615e429e875b0e5118a629d90e089a300bc029806d0e361e448c1853521e23bd205ac011000e02c426880b489a7033c02844d180a615040228047005e005c00c803b0a2a052c534862909a2391403688010e3a1c6c0d491270f224a5429a838f036e396a268c04714d2014c022802f029600ec269871d0e36449c3c8853509a21dfc17f8e7d1e520e3c40081a9036d1346022814b00761344288815d1d120724395c0170032145413884650af213f42e28bc10e53168404f85a28c5329a4029814b0076392c73884d30eca49ac38d8ed11daa1e442bc84fd0bbe3b6429c87eb078a38b205ac0b10c5202d4193c47308ca004400380470812150400c814b00760a0c13c818f1d66104471e81e924b229dc071823d14d902d605a8011000e011472280471c96144401780b1029600ec23b846d0002) (q (ReplayFast.packedGroup 6 0xa5424480e301f9442624780e3221148763c5921b855a0b5a87ec29d091e1d0c86590fca4270b0c9094e9b857e3a6a909c19f2425384615b8e10a43320743c952139c96170c88350fd89a643f4357520b891e4ac496e52098e8603f23bcc04924c508a607884a704524b4408142178ef2085a901c61509f93f06247829d1f82134a900c1c3037e011493c4d4da40235346aa5201a402371431c8dc0a40318cc3208dbc82b305643c44e3b8b7238ea8fcc4a9057e040a8f9c2a50c3a12643604eb7857e3ada8f8c497077211bc20751ef866a0de28f6c32f1ddb12c477651eb8b5602ac0f351e9a626079a8f0c4f309d619a28eec3e323a70c1489a51c98a3a168a8e2c54d0cd1470641a86c8a34f069498651a58252049c0f251a3871649c28cfd30f057e12a4959519b8b76170427e4221857212a43d38221020546560f481e30a9205c28a5c497229515c62ef85710c3d1f1e3e38422a3270fac23c51918c6634d28bec3cf079a0e2c96049f993f227f4016517b903a1aba8bbc2cd260945ae3158436a2c3122c2c586b084d31d54134415990561e9a0abc15902ae4bc289fc047238944ce86b901ca24b125c1d8511b8a9619927e0c74b1f8143d622e8408a1e311c423184089ebf14f47af50e18ee20b5a86dc63907c2109e2538426a11b16dc84650b98972439a766c2b51d9942d618f92a3008e06f2859c4b70db21b5c2db8658a11b16f499e505d8546186c2cd86ba9d1b3a342e250298b564c3a80cc6310659403614e90da9fd70cc41e6460987d2192c3048e689d4b0afc2548ea5261d35366a886311a99392e2e1879d0a9a392a7efc47308da10ba77ec2bf1df93f5e1e284329f133e240bf8fb89d270a747494f37810a3cda21ac29d091e10d27e0c8290d613e0606192468d9f19a436792c29ecf117423083d29ebf14fc36d4f55865e3d4e25883c89dc709f40de4e5b9dc63e220b7c4b11cb5018e2a6806302dd3d2e29f8664864f12dc26883270db13d0e25382bf0f4203c47524f3f857a4b1279dc1a31cc53cde38a84d29e4715148fb86648d9718ac3654efd833e078c88380ab0b563bf475b4f1382d20792787c3410ab93c2e06591b69dfb43149874e0985a2382277dc3f90d593be62528dd69deb18ac11b416ba42a05aa778c48b07361aba776d157085d3b9e98e9019086505ae80c816b07993b8e7c0817b1f713b7624b92da9db3125c86647f989760b4c3fc4ed585221ab2768c65f0db505460a881e69d9b18cc9814ec982760702761c6dd226138262df85b91c113afe19883729cb7396c2174581871616dc2c04ebb865e0dca759d0e70e053ab630e8e00906b389441a4ea9865e0f32752d0c5020539860958e609d3f0acc8764e9ba61e450c75b4e9782120462749d0cb0e86123c26986af010a3a3e2c192749ccb170c7324e8d8d4a068c1444e6b8ca239aa745c4b70db1030e06380c29d1302148a74267891e1aba0ebc26703ae089a714ce290eb53a1615d81049cff03249244e7d81ee080c86e4e75891e0a7407e90ff203939ce182933e9c87125c7214e71a1920412061c0c300591fe63fc8063045539be16692269cd712dc36b4e5784fa09bc1418e569cd308142f44e678b1a31f2732c2d12271398e1c585809cc3080c0164e098546437487a820509f9197624b83051c12101a32cc65d0cb1396e23783c89c97079472581e8866f119423b8337076d395e87a92510511394e15882ad16e1393e03187bc9c97018c0b84e47832a07126ffcdff043939162f184fc8433067c151802f043206f2721c3050761390625d82d30db538ee2df84fc9c63185c70046598cb213f2716c3e5080d38ae0d1928e9c5319443ce4e27855a43b2712c71705ad388680e8e1d8bd6103270ac4a70209384e2dc928e9c2303c4706c4a70205382623783b09c0b162c9844e01860a10326ffc27d038937e625883ce9bef067c0df4723865e10ca33dc2b90cf50d1e34d872280df0d1c037476582fa1d926fac291268937c61a98e429baf0af49734769870a1da2075c50301d502c628780b09ba70fac9924dd1808249b234ec05923c115de34e85768f9b1a743e646ff82421bfa0cec12103390e0e17283828ee70b943b947ff85321ffa3d3c4a90f4d1e8615c87a09b9f12b491c472b895a1caa269c29d09a5134625b84d09b9b124c73d4dcb80864a523fec5450ff92f1e24392ec978315047f54a8386be482a534c17f22d5042625c8108927b012492f481b80ce206a497c0492249211e41584a90f4e18ac218482188fe0f6426247ff891a4d2a3f6c48d05ae1dc49a547e1a02e3fc40de47df83a64c3a3d3c2bf0d8d1e8625291f08f3712bc16686d682130b3c06581088eff152c214833e8edf12842614769a34a0eca3aed3230eb71bec898473d893e1cc624184c28e57124c2674427884e040a394c0750072208238cc4a30d36131439187d70b56431c8db80ab020919c61c2849b0b3e0eda326c4c30c8f457c36346298592423229bc4bb05a61b5a299c617081513d60f281e900fe4afa26dc2912539134e24780fe89a316f432686d2886b03fc3a588290d5d098e13183ce8777167c86943278b6e13f217ec7190209098e8dd8065079108b6326873c84570b4c8be41b9874e0eac23c406f806e1414297806f0ffe1c7438d912723060c0421d917a831b) (ReplayFast.packedGroup 6 0x5076806920f0205506e2ab8680a8330a44a0bc76f1c4b38943f154158c264f52a09c7130fb949b636e926ca8234dcc3c7531d8dd64c72a07c2d10da9503635f9272a81716f425b83c8a813157c1b8528f8b264a3aa03c2bf2589501614582d6a807127c21f84c2a7930a5407e5353857a4eaa89cc2cf227101be02a806ea5330a3c9e451a7854e4d4a709c1a71c2502c601f80b0818b03148d3420b84164a62a00c283005e160c13881c2a34b00d40014719857e1c6227ad1a509e94c861489320a66712a4999478585721e1239cc2e10e711fae27687ea82db12040b653f1851e4fc29ffc18502ee40ca94ac0f725294f4625093d109852ffe5ff8beb1e862c7a9fecf8f06b23eba9fdc29901fd382e1768e0aa7930a649e453f9a7f2277421c89d8a7f310f42218a0ca7ef4f641e453f598d24cec62453f38ffe31229f8d0e101fd4f1628c93c4a7df1284251849f17654fb623583caa7d712842518a66a7d343fc2c8464d89460afc32653e788d611d41e753e5896210ba9bac46726e94f8e00d801101414e4e9c984c4a7c335e421c8d80a7bf31247a18c60a7bb011c18d538da71a0c6281bd0371f5e05fc7c253db89c20cfa9ecc46f08c2102a9ebc29901f94f5615286c08c8f191c26253d389421dbc15993d1a59a1f5a9e7c4a125dd4f0609293c0a79b0acc1a353cb88d611d41e453c9853a319a9e3c36120951fb614c87eca78b011c18e53c3851e03fa9dfd3bf20aa0d2483453c1825206fa9dfc35506c241129dec47f08fa334a9ddc047076d4ee62c1802e84070fac10153b788fe11f457a4fcd836206bc7e6503782fa062481b53b58a320c729d9c6330c8235fa9d8c6391ffd4e36024938c97474ec421f844517454ec65d38439175d4ebe7b68fa5073a3e329d6c2a5267a1b029d5c4a10c99401624d83b09ef340147c281771ef140160c1817d20094ea6147890aa74f09d410e53a5949e1ffc52d53a39aba11246bf53a1813600b2101c20301b14e7e240847f15f5004e009801101994e766b687ff18c94e6e69c8e111b014e663a187fea72f417c83b83551f414e5628f8316a72744ec081533589464cd40814e71856239c29c8c6590db548360478a5a84031a84100920ca03f127c261417ba03e4e440bd81871f094e467bc81812009407e80f8faf02f240da9c7c5230c3d4e3615180471bfd09be13e826f04394e2e15181450a2e06fc13e821ca6ef4ddc6bf84451ae54e2619f84ed07dd0efe21483be9dab120476a53879c222b129c2d34916021124574538383a241ea9c0c4db052243b29bfc4a302094df625182b105f94de69bc8d77088635829bdce5f02094de622484451ab54dde21f84391aed4cde25182b1266d4dd623783d2a6e71edc2635371851a0a4454b536f893e108a74dc82b218e067c1648e9aa6db117c2f4536ba4424da69078e10a407181c9015367870a02748a75365879e11e41f2919aa4c71264931526d89a212dc936859322c94d8615982b1177149b6869926d04d61b5a960d3612262095408992c0a6c3044c9b052f5a5ea47a29b1c49922da1af29b0c255021a298455e82951622090c56792c1058609640ca8b0ea5832aa40f98a7a84cf0a743a190cb09a6099c04292c0842f17e410b535f9bae43e4702535d82c24d6e06081e2a6af43e43575215901a485436953558a2a442a6dcc5250c41346e68d8db91a49346e2fa8d1a83b7076c11a50e784820934106414f925e053c29083b08047008c00e80cc9c8b439c7228478a6a7166c30786baa6a31794106534f83fe08a615b8228a69b126420351b581e246d29a5c29503294d1619c84329a3717cc68d533f8ed2168a992c1ff042d4c76150804ca62712c4423530d85221aba8c2c54b23094c2e315867c8d630a5c3585275a21615e493a4e679cce36bc2c78c969ccf162c73343bb854e0eea3c6c1ff055a486c3c68226a56704f49595309854e181435e50c9a192486a982c2a705114c0e18a83b4a5e3148c31252ed837a15e4975c5210b41085e14a82169c8f04b47234217842e4882973c2cd096e4afc2db86daa5b716542cd8658a5a7193c8f352d1a39e03ca6dcc5f91b714b062c181c0a57f12dc27e86590b7a1b6a95ac65f23cd4ace04f81bca56343f43c552ab8bce0fac1065201854e167c9009014a47b0b0c14f923ca54b05841648efca01f1174807529f82c20b2488351c18566470294cc3ed0bd14a5e93c86c8a52b1a8c1058288a527431c4158e9a80bf159402f5291851649ca944c32f06f14a1e34f849907c60efc21752858c22405292cd25920394a0e14b8e04a4f7488487f8bc6a4f30a7441a404d8932013210bc0e3042d49d627085c4a4e70acc16b526f8f1220ac96241958c6606520f6d0c710563adc98780ab03d949b611692578936495a935c4a71b8107b62d581ec832b0ae40ff84a90f4e0cb43c28831015606543be92d303c549a62f586c0a4af166430786b89da30b3476850d38936434c35e85930b32495a26fc5ef0bee137a932c54109f9498e30886b8a4bf170c0f252598bd64332735c2cd1cd5494631592d2a4931b9489851b5857219048da87a08e17036c06f870aa48f081c144511d8c0e447291fc0ab0b864baa91ec19f21fa20bc3a78e9aa46b146c0e052318b921aba916d1d308de45d2913c4b123cd489625c91e6a443))))) (q (q (q (ReplayFast.packedGroup 6 0x57e1948766823b1a9434f832902be010477285050f450106020811d07623c240c48de087630c849e5851b00021a9435181250761047600086a50d460494298811d0a360ec629e84fd00320534129881e823b0ca43b3811d06e3175c79c411d8a620c8408e8041000211341b881891ba90dc60bf8040823b11d49f64041823a01041b8411d80820ca4352869f0a3604742d08ece86e33b042ec8eca86b311341e542ff8a7a4f2a08ec0410bae3b02020c32905c601bc00086a50d461a7c35081250762010408e850906b2146c1b883971802304447188df18260bfc27e87950a52157c29e853f181e17242c28f5d0c5a1f921b8c3590a3604741d8832900de0004092837121e21a8c34f86910c3d0dc635286a308c61a7c238840f1e2a1f341fd87f30b16305a1acc11d07620ca400084630d3e11c41ac8525081e0dc42e98f1507f61db21b8cf091e820e5c1fd8c0a86b3047428483b100820ca4171806f00021a94351869f0d4204941ac8f09072e304447188df18260bfc2c284fd0f2a172429487911e7a1f948ce85451d4e3d1431e912e86b3175408ec3290d4a1a7c08e815fa5d63c3208ec3b106520c8403780010d4a1a8c09290f1023a14940af837107ee300c472835886e31a9434f85a11e4d04761d890f1064201bc000811d0aa20dc460183f707f63cc208ec3b121e20ca4190806f0002047448383fb18060dc43b38532823b00041cc8c0b07f6038c7a885311e8204745f04997a33a4f2a48fc5d91e71241e0008f5117aa388a3f9cc1111c6302c27e85f30abe303a3e6cc0307ea3c123d1c5d51e111db660b858b18151d9e352869f25d514ce28d806f00021a9435181251ea214cc27e85430a7a3aac92d8f4c8a6723941fa8f268a630c849e543b186520c8403780011ca2247c0008397073239645ea8e0286b3502427e415f8a4a057a1aac6a30d421534118866482bf1a8c34f90f10c3d01be0af834100de3f4ca294329800211d423183b317aa0ec2037c06f068200042b7815f00020ca43bc94528653118c238853280df01bc0af945d1bd501be0af806f06aa0ca2037c06f1bb9057e298815f0a0a0d6476585ed8a0a515a1acc15f06ce0da47608359289914c60af8dd9289a151c6f985051bd617346f043598a8e51420afc15f0a0a0d62296c3571e411416092851b24c90d66a2f8dea82bf0d840af432986d23baa0a0c5d51e1900060c5800080df0d446f340338d461a842a68662800305d40a080011baa00cc74a83291d3201bc75143299d460bac3528475050e11ac231812506523ad48c2852128950ca629686751a8a3922019c001028251340198e990a8e0ca2019c0011baa0d640198e4886b300040ba81411baa3a8ca268df11d6a1514194c5cf1d5d0c0635186a1223500060008141039717646f0415f86b23782000c1410002057c1aa80531ced057e00087910fde1db48ed8767224e05040ba81cb02be51320e5c1cb288e014c18089971dae19dc7634301a8820da41b085cf1e59072e351869f043614943138db907e21a3c770850506c2487a0afc5d91dca151c788400180a605040ba800106d20d841aa85351e5900060a081750d461a7c000815f043636e43478ee1006e0c020afc17500a60504000815f0fe6476c4cb805302ea050400087ef0a6a29a47698e2f078a47ec75e415fa88e05d402985350a62057c10f85d50aba17643378f1501d617b401b82e102e607d40e5817500a614d4298815f023e490c38e91db224e241c194921e8bdb1a8c3508edb21f63b4a194c69f0d4217e42f985ed0f5e0dfc3e6882f1d9a363c1268d2a86031414351869f043614943138db907e219bc180911328810006029814102ea14d4a24814102ea014c3d1832900011e8ea2685470bb23b920a0d45b032237ac7538f090282174479e83c51dde1e8c0198e54828306447538f0904b61a9414284750d4611ac13d84630d3e04940f18e3927ce0f2c70581cf0a8e513427e8ecb0a4214940a08f3924223d041cb8cd919b617d4651545b832237aca2d8ecb28bf0d6c784545b832237aca2d945d9dde0d4c790545b8322515aa2cc251125d515ea2685471e7a174478454558c623daa8b3d1672341499635286a305d649928f1c2eb23093cb67758ec71e5a151ca26499786c2478a4c8c997130a18c44c85453a8a6379c77583491d8d514ea298dd906a63af2a29c34506be3772a28c5cf1e593c462e78f10a89f3a740308ee4a89b1a94351812505d2149c27e544b8baa3aaaa24c5d91e21511e28285031dad50861509420a2ff06c48bf4fc383623f0a3dcc7b90e961ffaa22c3d90b1605b2a21c58f0b1a2bea286c3f50a1a180aa20c5310ab950661598481283150fe2d98346a87b0a6c2c6816c9c131a84704539185924e4297cc2a5092a4be2a1dc78b0f1e50e63a190cb0f6e50de405901c9c7f0e1471f543588ba4b0a824d43520ce41241ab906ea86b50d482c8343210150d6190834b28691d961c383b6806300c43b2524380a6490a8d0c53b234150d6829834520cd016e0d8805a8273010c09c543388864202a18c4390e7920d641a92eea85f128c262915f0f4d50b62378461080d50ae25592c2a853119c26746478942191aa13c3db15cd509604e81c0a847163c5e744c1a2421302a10c6ed0d79507e24890cca0274d1c2d086a52025) (ReplayFast.packedGroup 6 0x50fa523c9f12161212637090d09083396c0bc8187207513e60898255109207e442044e789ce13e41748c008abf157c2228439145128cea1f888e93fb4a4c8a049ada112173c841470f8e1e1aba4adc28512b526464d68991148e19045144591a1f216424ecc2b3259927560c18177030a3e1a4e5c273050a00040de49bd887212fa4dad357261d2696067800680b747ec3ac805a843302ac0a6c08501a100ae0cf82d10d42139c015801909f20a7c4d281c3037a0a242c190e7043205324d6c9910c6618e4519495b800206fa499c2bf27a1241615292f691c707d442748cd853206cc07f48638942128c46644b980020a1413981be80a30fdc02884b9021a26f42f6893280a30bac17483730b56238c29289df07ee22b425188630fae20ac4ad930f05760142431c52513be120c262811310c5238e29283f70bda22b44ce82b112b61f5c4ef88ad094626740fd8821120a275408c8c1311c5256e41590c70a4a277c1fb82eb05da0ba42518105261e02ac1e584b706e627ba476c1fd112512e617582ed0972032c1e548e787b20d1a472c3d910d5235e1488e0491530a2c8648e10913322640fa88a889831304910461f84b223b428483f70c3e27644d6837703fa239230fc8ed0a12120c70183f70c3e0ba446b93f9133a27f482c87d90e86488485e89cb12b5235e30f837711ae26d40fe88e691af26f421c837711da14242418e030c3e0ba44fe90590fb21d0c0fe9221217a235c4e5c3fb0c264292476c15d07ee27a41bb88ed03fa272c0ae81131111380e0ae83f70dca1b744e589e906ee07f44764df38dba39aa499c1f51265218e1ed88629be30f64a134ded8f6a1f726f3d3990fb1377616981ea9bb312242fc90e49bab488496484009b73435c4854cdb8566336a6a2c5eb2615336e145926f24e508a60ff86390451304e17682e90b3e027488c4c0f88423ff2605c4b5085d300620682ef0c41277e1fb85ed13bd0bbe17482ef17c312642044a698ee203f2521c7ff2242131a517c2bd27a1287615993aa942f18ac2194a0d8fb2432c5e349fd87ee17b44ee93f9203d086e10d8a1d088a094c521462d8c5618b210dc2e90436290c30bc6170819086e17582e9087e086c51749f1a2be12fa4dec3f70bda2672292c5ed0a49269601080192362001a4cbc495095e1b7c26749079d6e4314364452587ee1492471c15d13d1237e87c84da918307fc88448b1895610ba43ec2eb05de4f923f9c15d11111fa6161918a8fcb0b0c883450b8a1645fa3d1c1af1fa113be9b9882687ef0ba417583f70fca0d0427384ef0f451f969df835306d20d7c82347cd896611e2284c6110a111e8e2b386932091142617482ef26990fde28483f68c5b0bac177925c8c3f12dc31643f785d60ba41fb8f8f1f320d0c7d043f785d60ba430f82eb05d2412c1a4905e8653128c15b939282bb0fdc19482eb05da0ba41779049099a132ca29815d08f1142617582e90f450ca61fb82eb05d20ca428487a38f463e2c1a58f8c8f470d5c1a28f968a133e84175850906863e62284c2e91f1d0ca61fb82eb05d21e8c28487d90652131c30fc35b069e4112194c35f0651142614e82e90e86432c30f84d31d6202142c183b510d6042c08988b1134a128c485943b0a111e8e14e82e910fa042c08988c1137a242c3c587432196134c75885830c3e02141da89fc8c3f0fdc17485330c3e0ca482545318a6240323b6c2510c411d9e9f487fe8e0b048409187068d23123c3c38eb08c5b0bac1778e4c8c3f1d0c86584d3073a3ac2284c50913e10dde17582e90aca0dda301c2df0df50fde1fb85ed85d20bac1b9455f941a10fc50b4533853a1d0c8658ef109a514268658e2087ef218c29289df091e0fdc28484c50946042c4564509853a0ba43ec90cb203a17ac20689d9253a14244f243f787ee0a7417487432196134c75880851de2160c1da89d487ef14944ef82eb05de1f641fb89d928624f944ee43f78a4a277c1fb83d913a914c687f8eb08a4b04544314509a4f6094c4ad45058b0611d6042843487ef0bb417482ef092e101c89283b30bd6160c0428fc086530bac174836506a6410a17fc4e109d6169202ac055006a1c1210dc3e321ea4b0a08ec29b0b1a1204357406f892a5082020c54b0fd100061fb811d1e0a00040208779041e5134037821b1e2a39441fc82ff1e12140c78885470a921514772944f06523c5a17fc2ff00810fde08e8f0500825134000877904363c5433b86731e2e14fc78443b18ca610b21bac4191cd90d6614e90ed1d610ca62ee91ff235a180a0e5c5d11e79047608e8041289a17642f68eef0a7a174477b411d86421a9402082e90d46149c4cb8041289a04740e585d11bd614f46f9411d8bae01bc00085d90ba20d647a68eaf023a2f546f6832886b30104a26806f000214f479c8ea717aa37b470b4329a4b6387a17fd44d0a0a0bfa0afc42f0ccd04760be8eae808301042eb811c8083057c020850507623ce2020c3f7023a0ca4020806f00023af42848eef06ea0d647798bd51c1e0e640c48c0086b3010475e85091dde04741fb8375065201bc000847508d60e5c60081811d320d642e38ef68a13010475e811d065201bc35286a3024a146c0af8ef3072e172477b853d09fa0dcc4ea43f780820fdc282811d0652175c3b38ef287ef37ac1d8c5d90239)) (q (ReplayFast.packedGroup 6 0x123c9f8850906b114362698eb10a1302142c18dcc8a0f0afc863882b1d6e1b2405585ab1b9d13f625b838b0b6e0f3a100c6690402198a27ac5230d81006600c939089cf00649d644d780323982235c01926c5118e00c926c88a700649b243fb8032480a1fbc01925b50e6600c92be872f006497343778032434a1bac01923350dc600c8e3a86c300648464355803245f2193c019064d0c9600c8f808603006485942ef803239fa061c01901850a0600c8e0884f7006472b427380321962116c01909e9088e00c822c842700647a741e180321faa0e5c0192679061e00c92e4830b00649674173803246aa0afc01922d9050600c84528273006438140eb803213f2016c019005902d6259864f0da502c624084a10e1d017638b921a80b711ac35084710602057a02ac6830b52470c204404f891e4fc201ac05b006a013c02a83711e11015602785d902810006000805500ba3a1a02ac1b1035e386a027c0370d4a1a7c28f85a2806f00041428273037a3fc44ad403580b6000401a8e831e123b2c2888037035237ac1ad8183100201540278eef1c720f140e5403780b600d47658f090a5a016c01a803700023a0c0c18dea806f016c01a8ecb1e1202c40e58f2100021a94231869f0d4211c488592750b4e47249a3838f1e820fd46f58c03032600dc0f0804f1c7100d605880350002176400181851e223b0400080030d4a1a7c3508de106c202d40d485a724ea47241c781c91e2a372c3ca91270f221fc40b980eb1e2e1a2409c40b586c2000400180430d4a1a7c05a87d5071e1d842d087990a3a3c545418f048163016c05885d50bae3c2209ccf1706aa3a72058c91f1e1901760d98e0680b700d4349869f0d420b7c379403580ba3c040588f49006a3cd472e80011d22016c7708511068a37443ca91831bfa0004748817909ae3ae47b5868b06a9016e00c805d1e0202c47a4803502ea14642b68f6b00023a4435286a308d611c479a842d082e016c4ed84fd0a8605dc75c4035806a016e02e8f011e6a0d4c6fe403581623d2402e8f010d4200d4209821300b63ae40c7803318125154603405b8032017478080b11e9200d410986a50d461a8409c8f610a7a016c27e818713d5084e3458f6b082e3cd20c3c4130d461a84331945513c1016e0008e910a321454770805b1ead04e602e925b1e0100d602e818701623d2402e8f0100023a44602818f1d7237f403091a1006a463a058c05d1e02000474885071e6a0d440588f6b082e19d41928001030a3a42058c0011d2204e402e8f011e6a0d4435080b106aa3ae41098667043e0dd48b3421380ba061e2358471085d02c61a8852f00023a44283866f0d0a15747b287f10ec602c472e405d80023a44111805d1e9204e60c38dfc80bb088c72e817500ba3dac0008e9104e6118c34f828108e215048ec8f65043a084c13d8ee1081e0fec68f895f24ca14547ab8f350bba143c339850d100a1c342c6813884f7006472e80011d223d94109828104e6087435286a308c611c428c84fd1e6a102c1fc895e84473cd402e8f6b08d609ec140847105de3b8473684310836206c75c8237044635041af8dfc85df0174177854f0a823dac7a48eb91cda106c111876b1cb90bbe02e8f6b00023a44235847105de3d24283837711e61fbc3c88e6d0862475440d8eb886ef0bbc7a483691bf90bbe02e86a50d4611ac238851911ee10c419f405d8d461a842a58e6d05de3d24345835506ee198c75c841300ba0e5c1cc8247242d0e6610f8f3500023a4477085110e7239721cbcf351bfa0d9478d43778d461a847a542ef8bb23c6a175c06d037d0ba619c8c1a8437169c28f83b282bb006404a93a0826700642908f4e80db00640998006806f00dc7ad806c80a301440ae8fc9072e3f1a0aec39b073a412a028d0791fa20e6482b401980a21f8c38b801880a321f43fa821b11760574292873d13bd006610d87f50ede07ec44a801900a20a3c90d889903fa228c94f889284371dbc29289df02ba120c175933682bb14944ef82e90c3e21f42af815d0a4a277c174861f09ce0bbc10d42e985d218b41fb837710d50fde2f687f507ed0ba62f687f505d20fde1fb88ac85d321ac1748377865a0bae055805105d60f32174c5ed0a12277429289df05d228a4224876f10d61fd4431837709861f5c4158991043e07ec6eb88891229142643586310bda0ba41fb89e486ef149424189de85d30bac174837306ee1f5c1fb852513be1fd4431848302ba130c4f4850910fa4fe21bbc2eb0ede14944ef886b218e0ddc15987f510c60414055805107990dde1fb876f0fea22b41bb88ec9113250c74d898490d717b41fb89ee909f1c5c41ec28f24351fd6085876f0212238a3f9c63125dd1dbe2f6801907ee267227cc6f90fa50f4e241876f0d7e0082176d1210edd00ae1ed89f11bad009e25786d280430a3c93940198226014400c8021111e009c3f940218a4a277c010886b08fe00643fa84f900a2128426287d71056375c785884e804f12ec4244021803203d40ae88890d3e126c85c401989f20bb4174801902ba22242cf9004803314944ef886b08fe239441e84f90042006401380a307a603340158719111d0f4e29289df10d611fc47284f900a20bac17691b707a6213c25b82bb14651fd629289df00a20bac3fa88e4982712846eb4c01857a) (q (ReplayFast.packedGroup 6 0x23340d68a1912da48843a1878b0fb250c451588b705ad06b60d6895f051e092c4a882ad123a438485e491d91d2226c1258951055a0a3c0d582d707f250ec1e9849f12e2258448cc2d3121f193c86f88ef9fae3902474c28f0562128ca1d82d6835b49ec34c8483051e0494125897f055a486c0ff835927e21e2403881ad122a243a466c2451472259c45ed27b141d22ee0429146916f0ac415982ad118e29244618992913317aca0f48918956479a43cca3f12d249ec509487585622242437c48f051e049416b81ab06b24fc43c581b304ce2262122c87910de0b5443a848f051e04a409288b703564fc41ac82d7010a160c2c5878b038a1d0c86582a30a1a091245bc2b1021e2474440c1fd048e224243cc253117521d608a869690df045444248538f12431c415884490730a4471386ac902f12043b6c2911b721e4a367d11f28050f0e15682af123a02fc49340a191d20004050825b1232091c4e0828d131a0ab40858838835744cc16b40a1814213a427d866f0eda091c36781ab078623a405084f123a2094440b47f581e21fd240bc28f123a049c09281150326154442988bd113e22dc21f8639102d214e4338a2310a62622433c28f1221214e31c80f104523ffc21f89668d9f19bc36780a0908b3adc8f5930e8d9f13a409384fb024a091c1288625032612641f18409244613c427d92c311de10ca0d5c3c30cde23a4050800109d2049c27d81251202229414c824704a204544bb89550c4a064c4dc82290932128c4d883e308121b3c0d584b324464b0a0d5c9770cde13c427d8125139e19943198785035640aa367c66f09e213a42b384f1024e13ec09293590df21b3c21943c3821623a2050c0a10786042c08788788787094444083c30142091c08588450906214c42b82ad03fe20f43f682170f1e219c43787b70f2e500c1f1887491870b2c093812b1c312206050825b02162202050c3c304b6091c12889df123a02844408839918604544888a34814324740508839123a277c00081191286226c4b3895109460b5c3f8878f01e21edc466898512bd250e48e8943113e262424182d70f161e3c3a187b72442500c466897e928707fc4a188bd042e120c45982d70932102c3c783e30f6e500c45b494383fe08a44a149db893243324c2c4450a85250e10b88cd141e2446251848305ae4fc43c48085218e2792466c49908160f8c51189110946120c16b87ed0f1e27cc3db8e01098611244ed4839822a214c42b883903fe08a410b8875283e21ba050c8cd022a028248ec2b1055a227a466c9df05ae1e2c86588cd11f643bc48e48cd85ae1e3c3db878b0e86233451c896d0906500c3f692211456280c76c8a18919b0b5c3c58743091e23341ac40a1802e0494012884510ae02844428943055a26141ac49e98956133a4f2c10513c302ac06843c384b600044e0885d021622940938017024a091c1288977032625540ff8229042e26c44d483e3081a1e5c20583c3286902fe0938129059e02fa4efc28b051a23ea4eec035026d23be259866491d3000434b48d991b20b5a40bc67f102e1c5c90d890b113d2366963867e909b0564010469790ba07ec42242d9853616341ed816c80030b6400042dd822621320e8c1d303a23f6215cc8c30bea226a12bc449267509164ee895c80030b74122811309d21a7c27b8017004a02842d18000848b093c27484fb05ba1a7c122862109ee22642d18f510bae3c52122c2dd04ae0b7c1228177119d091616e82df049e22ec12b8245057205de09381251d7205dc74842b98d2e1a7c350812511aa23ac47788e911b20a5c24081ff05723a440d581b100e245ea4eec5f513fd2676261912109a526160d981b11f890b7616e812902560a2408989849323264451f896d0bf228624c8c99112be17cc4b440bf817e078a4c8c5f50bfa284a4c2c017003e0094050800692b704a4095829f27824ee41444943910222142fa8852923f167c15393c091ef255494189a0917722ec08a8853110a23dc08b824b10ba215c0ff910910de247c3c490c71c2221d4342c4ab0d09247e14b890a8d0b12441f190cd0d0a10c248ac267243923de087883891db1d0c865850c91cb124426748bb9176239408a825b049623b2479c2a7037923b642b883f11da07dc96c884491db17ac308932510dd239608a811710b9238e30890cc9177045442948ad89664b4a451c6f92251226648c88fb0bea247244ac6870ad1224e32f879c911f196c38648898c3a433243ed443151a162c54b4213853a128ca2241e983d2084c0f1486b88221f92431c0f114dd006e00d801101452006258832f0c451fd621d90da8fe3397c08141a7834e4a3a3f7c5c3236d1fae09c86d68fab127c2a147958cb6195c075476f895a10c422f84ce8ed7193c30285ed0e1904ce0cf913703c643cc09981bc8ec70a3c53480208e73432c92c472985e60e7a387cded073d1c3625986d28e071844a0f4675a196438c35646598dbe0a9435e462d895e125436b81390db1187e24480e31ba917b62de85b701d517768ab91cc8a6b05f429a456d854e4c248d391290b2a03aa09cc545225215e409c455f8ca21e6a2aec53d22e5153e2bc854701d5150e23e84c28a5b20bc41987430eaa14b2297c81d104e431c38a852d820a1496806872909a5144625485068a1f1d0440e850c8a13) (ReplayFast.packedGroup 6 0x4ae000812a826b000409a4177800205da0c9c0010325153e000854e8bdb00042f6476b80021e5209cc001027115b6000856c8ebf00043b54029800200a20aec00102b9010600080408033000400c44e780024992235c00109cd118e000846a88a7000423143fb8002114a1fbc00107f50f1e00091e2872f00041fb41e1800207821bbc001072d0dd6000837686e300041ba436180020dc2193c00106c10b6e00082da864b0004193430180020c920e8c00103a10bbe00082ee818700040614273800209ca111c0010601072e0008222830f00040e541858002061a0afc00103090506000815e81d700040a040a1800203aa016c0010059005e00085790a8a0f1c7224001800207e400b403f87f200fc3af40018002234c05040018002236c46981fb119d000600088d38352005a466c47f0651231e13c846d0db1230e2c58358917b035401c88809083210472d900b0302409a45bd27d280d229685887491079227e1678106827f04fc6fb43b187c612c419c83b09137126c360488581aa015c37e488180ae01d48e34879840e4c623afc0d50ebd21d61f28e3e90bb145c28a86b890af03dc0c3940090930acc2509296907f175c35741338592067c0f181670d3e0a9c099818701ee491a099c2a70d3e0b240cf940122a204ca3fac4b30c9e1b7416886d68fe712cc95a47eb8caa489a3c6c74f218e432c3eb930d0bae1312316c5ab02911886145878c8abf0adc3fa453589421fca27dc0e31bb113de164935c89e312444f444e989224912029c0530a690f0e24c88e28733124495741bb84ee06ea1aac6e30abd055e2cb8e2a823f047c0ab43018d3e3aca16ec4b1250d0b6e2588354850b0b44725427ba72a4e32122c51527150786166839883af0ad40eb41d1859a0c020ddc28504f506b627d81e0832704dc92680f901ee0cec0ae802d062646020bbc4b322ba069c3ca4149870a37e209ac4b30f2a1b5a095c4b302530a8416381278dc21fac42441258dba013208dd2b722be501a066c2c70dca07aa05fd33113b9028e71284c280531b7c316401f854e167c95c4017916e13dc2788127025204ac092801f002e0a7c9e081bd0b0600bc0518029020e171416d82dd017e033c06640bf83a23f840e79040814704a409586a1058e0a22014c029110a0a7c0a440298252049414f81bd010a4f042c18434802f007c45b8129024a00a49e081c121820a9c00b80bf10b9005e08d8085048a028c1578135013a005a09ac04f1109028e092894d117a123c26989270e96092c4148793129500a600f88b702520494014813504d60aac0de80850146247c0fa886f126d04d62c1802f025204ac05181078d3e4c12051c1f5024a25340fe88bd11a6091c4934029803e22dc01481bb1256160c0178127025204ac09280a30d3e247c144885d13420aac0f9810b022a236c4528193137221e42a883d90946074c2ed94131041028e2c18475138d00a600f88b709ee13a40948125037a0a9c15189c712aa49ec4d485a1125613c4274812709f604940f988db04b6064c2b386211c01007e45b81270252049400f80a310ba00a404e81bd04d64d6a014c0bf09ee13a40948125134200a4094848d017e160c0178127025602140dd8435138e1a7c14482ab05a2273c067811503ce26e42d588e6817f049409493c1038243041538085013a271c269874b105223da051c1c9116e049c3f281070fd20f1416f80350682049c0bb8eb9026a3c0200fc01f116d00961688288803f028c05f81fd107e00941238875003d00961e1828f004a247c0d68911118d009627b84e9025204940128085038200a60de82a70b4100961e18115002d007e094812511d60a9c48f81bd1136238200bc017003e00a401293f110de120c4fc483f851e049409480a3017e049c3538267029209143a7878b04d6078c05588bd107e0f0c44f483f817e242c44040a383fa0b5409280a3051e221448a883f048e215a45ec28f122922de0008901014207f4467485390a6242a3efc7df1d6d052627b84e9025204940de81492781227e44f937f131122ce0ff91b4913702144374879914a26e44d084a3020a44ec410486f891a4fc2083c2c312b5033600f8025020e033241bc48901c61d8a34bc7d91041189e1f1932c8bbb0cbc2ee40a3802e00943138697123e028a313c129024a189c47986968c4f04a409282a1037a0002297c28f091a03f215cc439266906b61228a38823725540d6824512ce25b408d824b12a20ab4241828f0356486c1ac93f10bd61e2c3c78583010a1edc15c895d092e47c4182873912b22584165c43d0e790ae614781250ece245447d411b92da046c4a882ad10dd046e1228967024e04ac08d82cb048e08dc46a862b0572189c461878912e220ac9e742b992d2049c0928961087e3de208dc24512ce06b41f8896d12d2046c15c82b110dd046e2418837051e046c73a8ed5103a209c41490c70f6e1c5ca01921b12c22544313889b0562128c08284c900ae03542974627918600844b841ad848a0a3c0d689910c4e259c4b6896912be120c76a8445104e20a4a0c87b70e2e25c4a0189852436258425189511186226a313c1ad048a189c45e8a388c4f264427484fb0c4e21e445b8483051e286487788170356209c45982b3055a1edc50f897f2806230c50448b781c611147f441ad851e)))) (q (q (ReplayFast.packedGroup 6 0x28dc3d889fb10f612242478a11147618444c6491787c64c4a43dc49d147e26ec43d8917147a0b94173869b0f5a346a3d8c49d147e26ec43d82e505ce245c51e869b091a1eb4159878310661b243d8895c90f7127448b887b147922fe24e8917147a251c43dc4a910f622fa4a3c49d147e26ec48b8a3d0566251c01087891056262497792c5091218ac51292271421251e24e8a3f1376245c51e89471a371e240104947893a22fc51f89bb122e28f4159869b05ce0b9441587ad25de4b14244862b144a48945084917893a245c4a389ba98370b9c30f498da02a2632604c2a10dc21af2603c28f01e2129c3f84c05891a023c601c2b127e1231e1f48e6890f7042c43d42238d421b64463826b044611e42bd9128842f07fc10b4a83854e196c3b581870b3605146ff4a69871616543fb4a4986260c02339c6730d591a4624b8690947f12744a34a39865e0e147a949f3896e27ca4c4c2e705ca1a6c4c448ef91de08aa51ac8b5088622aa234c4691bf12186197886094671b3409c4a0f941e22d2515c9c3088a26aa514c33b27c9288e50d8443088a10e44f38a41145a287e32787228e1f0b84172847f07b21c3c4104a19860a50b41d94a13945a10fc5204a0f888a23124a1c2e705ca47f415f8942941321dc21c8870940722e421c88b493ff26cc21c89aa87ff0b84173847d07fd251e089887a922f12740fd891703ea251c43d497783ea07ec4bb49f98c3a102a4f9c6fb0dad27c651680cd1391253e0fa894e928f4ba44a3478787b21e1a4f7c79d112f07d444b49eb85ce0b94251925293d307ec49149df8dd61b744e847a9898e1ea43ed49dd8182064a4e7c5ab018205224e3c2912435270616990de93731b74799498d83f6245a4b3c49f08fa252e17382e50986252c3eb82610f591b3e24086cf0f25252e17382e5014609949294129893204a2093c4b7024d245625b81288fab0b9c171936f22461f52484c2d7138506360a9818c91331b7c89847c98aaa19e224ec117093a259a283cf5f0acd127624e850712951f1e86588992039141e28389148d230e1493883e301f203dc348833b25851a46016831308111426288850e8a0f040448485090a0e124c15887c9022a21c44438997111a14443e3878910ee4a4444488548a0f0a3c15887c90cde0fc42238489022a26344cb888d0f8e141c43b45098562123c28486909363187480a47c9822a1f224d4c137032602f44d249a1808e201a4a1c9431327106c3d34991806a11e249cc6e907751f260878883127220ec15884930e5612bc374888d110e12a424787c8927324e448488ae8f8f11043e3493183de24c24c6c88310e2247c443498989521eb24bfc319062e00449ed49718a461ae23c3c2e105ca1e1a4a5c11510c124e648a8101071e242248ac10f022a20ea484c909127224544cb8115111a1a6c254894a92a309e413880289297123417382e50f061eb441987b112ba4c3c4a54939822a21a2493c2d10051242624e8927091e1a46158849d0d22162c4848951140d24260fa81fb093a1a442c5890912724ba4434469183f60b9c1729321095207d44b8869110d2281c4bbc93925d22422348c2e105ca0f5c3484971926221844f692e91205249e17082e5115622bc1eb8926893b045424e47878522122c3c3496d865e240230fc5f90c3d1f1e17382e3094a18c43e392c48f0f162c3c38e0492d3231445a84db24f620a444e88eb8e2e20f411e88a088eb0c1447585eb0cba50b42c1847522e9127624e810f107525862f586af0b061972376c5f32311127624e89970dda252a4afc3051c8605042cc8e2d0a9d1bb624e89610dda257c4b3c11510bd257e24e89610dd2257c254869b022a21a4441891d10ee336ca038855105e3ab4479848910e1258624e84952489257e24e8495248a247424e86e909521a6c17382e5091a1e0441781151106501c43b495d85c20b942e585d1073d256e3ff8912929b3aec28c837892870b9c172845b0eae040a48ec4a9057e47b40558105065a1d54315883320520cbc91d8f54893b245424e8943123a256a24ec4a9093a252e08a888c893b129c08a8943056212744a5924508be21dc32791cc9297252c2748870893b1b8c08a8943056212744a6894ba702220a24ec4a7093a252a4adc2910d320b9c17289598f5a1e2448549558cbe10ca4a5c6271295254625487c8929b0454438494b822a21da0d5c2910355250e08a811710bd24de2c58eb092570cbc83749278b161a4248fc2e105ce17cc243918909b51f2634c82e705ca1e0c99088330b961b22257c4af0dc6133a212c2e705c603c421287c90eae3842213c639056e03c4213491d891e245608a8886920f0a444854901896a4b0a47dc5eb0d0123de2a083cc8fbf431c41587de91e70b9417387808a0f12ac25484950d3e0e14283874101fe02146e687690b06164c017847907d2028419c9157079202ac2d5890682db0a740b648eb892e40744138f372371101e24b8611285a101c89283e511cf164c05048e39b42110c6da48e180ca206246dc4950d81235668d8d231b6e17f46e148d385660a4416b48cf8942128c5d54127858e0a8424d8126830705f40c1900890af09d487b47cb8b964f320adc4ad0f9501660e7805902b504ce28e857b0141000600081328f2b000442b41278002049a094c0010251) (q (ReplayFast.packedGroup 6 0x181c1bb41f785ca0b9c3d884830946116c38b93a9000a0b9417387b10906128c3c18827009a17ac80e8a2d07c623cc3ec800913e2290422489e723a604e2026c005009a0a3c14a829d1392093c4b7404d881a0b9417387b10906128c3c18827000a01342c18eb103ee2814182879713ce0f8c21e8a2c83ef1ec424184a311e61a5a026c7b10906128c17282e708b61d2c07f808527b223cc3ec8783104e00148a7804d1d6204e64108a04809b1ec424184a305ca0b9c22d874b01fe23cc3ec84c5073600344d1811310d1003617282e70f62120c2518958801300143d884a31286120c17382e514961a6414e845b0f0623cc3a588270fb203fc80e86af098a021477885eb1016160c5038edd144100163d88483001227ac13084a30986250c00287e30e2e099479982d703ee2742002c005001a1ec4241800913d60f0c1f1849905c20b8c2598f331dd23b1420591e724461acc3668f1f1e4a171c7954009801a00141f1849900120134259836f268e04d435e860b02721c344478222827304e42a7842c826b12cc13582710db24d0c09a436f89660f8c24c869f0d7244a430c826b04e204d42bf86d8809b00140048499001a1ec42518943009a291422489ed1ce6281c1b79315225227441538c0512450dbe3d885830e1d01364a18005263a01344e882a713d10026002800d128600241b783c314890dbe004800d000a1ec44a18449266227b2004c36f0562003400280091cbe13722ffc78905ad13763d884a3001a12cc1588005020a02ac8f386cd0cae0f8c24c840b0c320b6a26cc2b11c490dbe4a189df06de270c3708a4486df003400284990f6211241b7812b1336003400284b30c4d0dbe4a189fb13a1002624c8943051e0a5400486e1111225ca004c4991112255a002c7b10906001426c836f04c20a3c00444d9800a1ec424182650562002600489ea86df1ec424e8101000a0dbc401800992861ec44ef8a2b0dc200221b7c7b10906128c00281f706de1b7426c8745000a1ec4251848306de1b744f582e105c60ffc4a5895704a23ba476288dd2446155c78f44d98f62120c39a436f8f62120c4a1894b13a107de4a186e113f500163d88483000a3ccc4f54005801a1ec4251848305ce0b94002845b0e2e4ea40fb811312862574066888c833b06748f241f78f62120c47987d9098a250c4e888bf1455001678c82e31dfe00343d8800503ee2854221832f13c507de1718eff0f621124222832f13ad00264a187b113122912002c2e31dfe250c3d881f70cde104c4a184dd0012001426c864f1ed2190c40787251bf60d9403541f79442110c19789ec801b1ec400681f706de1ec430082650bfe040424e880385aa244408c46018bfe1ec4251848305ce0b9422d871712161ec400681f706dd17fe00687b103ee0a3c1b7c9ff022628220fbc36f03ee17fc4a18a4509320a3c14a89c312d6187460445ff83ee0dbc3d88a270946120c17382e50bfe021407f87410e86431c3d6878b1c220994300898e8bff07dc1b787b1001a289c21e89e30946200c3f185fe900707dc1b787b1001a289c21e89e30946120c17382e50eae1c5c708898f0bfe1f5c3d682650c01191625b81288c03090c48445ff8f6248b44108a0083ef1ec4251894309060b9c172931d03ee116c38b842527522742212c61109321b74092926304d61034205851f08ce1b5c36c8579039507de006836f0f62109421e8611263a1ec4251894309aa27444f685ff140e405402f81f68bff250c3d8870f0b1e160c49182a722dd07de47881f71245135630883f10d4e1374004800509aa1b747b185ff100a1c940358dfa884b18444a182e114621b7409292631dbe09b4135851f22c60c92006c36f0f62250c24189eb12f200341f887b1090627ac25184c30fae1f0c1b786a71286137417384d909aa0b8c212936f0c8a202440185ff0c0229144dd87359296270a300c6111e5d00363d8848313d6098425184c30fb21d0c07e872d0fae1f0c1b786a71286137417384d905c626e4212936f0c8a202439a8803001a48845108a151be62602006c7b109061374170800d000a0b9c26a80e50c020ff24dcc94312f328c44dc8a268e8b252c4d5436f8f621d141b789b3051e0ac4488887686df1d143d884a3090610fc212940313d61f8c13282610e2e0dbc16b897886df1d143d8843f090627ac132826128061f8c38b8a3705c60b9c3eb87c326de1f743d582d7047a18ac3d882e105c6091c46e8a3b06de266c2ad83db06d50dbe17082e31d423ba47628de502f206041b787791d0128ee1718ee90f3a38f251bc94305ae27423a2c7b11286120c3a2843f13d626ec4fdc113111926ee3708f3292871ec424182e705ca1a6c250934124a620bc4dd89fb146e250c51d8a272162090c4c14a3b85ce0b943d89341105e28dc234c7a70c561d3c9878eb7015616ac2344a3793760434512c11310752846085887093f709644ddc9fb13761ec4250848305ce0b949a0869b24a61d3c41788a7261e250c75b87a70b5626cc055862b08d127ee085885f13771ec4250848305ce0b949a087d9098a20bc159898d8ba21b224c4c445144125763d88871088a220a4adc95b13e9251e3af936d0bd922fe3d883d908a6268a3a2c11310ed0ffe3d8922101c61d143df83fe90f7194c32580a08f63127451f89bb117e) (ReplayFast.packedGroup 6 0x98608b8b06833b3adc0ce93c2849b379c410422b95d611d457f419d800a22f485e4187849a2b72026c2bf10dd00360fd8a9103fa29e40e492a5159a00341288aba801b12a434d82b1051607fc8e0890b0fe216b43c480ed218e01c475b807b0339002600285f500ae43bc73a882701aa037c38a80f309a646bc39d400580121ec4006843f07fe00243d8800d08920014026810b10c22402026c7b1001200342228a11000900361cd800c80130e6c004800d800a042c44140098f62098424f804d030e26cc115839b093a1bec00680091335061e3d88261093e0ffc3d8849d0afe08ac1cd804d000a0b4c4f98187123e197c13284c70fc61c5c41e878709a909963d882650f0e061a132c49d0afe08ac1cd804d000a0b4c4f9865f0f6218ac0c3891f051e13541568df50ba623620c3c22b030d0986115804d0f62120c17382e524a61a64132826101462722115c6430afe08ac16e897710d10b7632182e3000a042480a82dc85c302149f842dd83ea07ec47a422b85ba08ac00287b109060b84172838f07b2131c3ec87430f660e7c2c18a110c860b8c3d8848309321b0415384dd12b50b7611580050afe0b4c07a810b21be0b7443844d58afe1a8400280f512fa04dc4c0422b801a190c17187b11836259c11584d507b2131c30087e2845700142bf86a101ea126c0848385202a1c3c35c842b0456390235cd015000a042435c8a391262240a387c94103de244a35cc57f0d42126c00284bb01ea0e1423c83e90bda166435c86cd0865190e002804d0216217a171c7b109060b9c32184c305ca494c13087e30e2e099416b857f000a17ac3d8848305ce0b8432184c30fb21cb41fe87d70f86013417189ab0c32182c00685ed13363904387862b26de26ca321c5eb0afe01343d8848305c20b9c24f8643136600344cd870f1356306c1fe89570e5a0c9c3ec8a39098e0f644d1470f92da0012321c7b1093e190c002810b10e200142bf82d301ea0ffc16e90de8c871ec42f5848305c20b9c60d83fd0f82180638b883d000a042c42c823d10a915fe4a1857e8737250c1cd857f800a042c446439b800a24642bf804d0f62092c300862b0e1e0e6c4d5864313651c3e3d889810c86260a1cdc28f0736486a321c4390fa9180600287b109060b9c17285371c821b743218699053a18043d687d7103a20fc2624601809a1ec424f89b30b861802321c04d1392170c4a7457f8afe10940c3457f8f62120c17382e50d320a74456857f09aa0ffc24f87ad0c4f1d043eb881d09a63bc4262457f800a01343d8857f093e26cc084860183ea25022bfc29d0d321ec424182e705ca1eb43a0881d09a6407435780850bd6160c76e44d5800a042c434439b8f1e1edc3c587430f1200143d8848305ce0b8c172839b09aa15fc36e80a90c02127c3d68eff04570f141154601800a1b746ee8a0b2442094c4b1457f800a0b4c3d88a1b2862243c51644d58f12001416987b109060b9c17286990f5a127c48783ff800a042c43b439b8f16432c3c4800509760b4c35080f5009a1ec424182e705ca22b421281870d3240743d685eb093e10344d9878713ea38fc189822387ce0c020c3c0050216221a002c00512861ec424182e705ca232c11181871172280c24f843f087a23141cd87890f5a1a6426a88c88737001402688a7051e0e6c90d88a0873700143d88223030e22e421f88c5009a229c4a188cb0ca227ba0c3c223000a0134453894311961ec40c3839b07fe283a1cdc0050c01061e00287b10f16250c46584b30446061c4628a0f0892189c4554187800a013445387b10e8642f4111894311960b8c327839b1192109436e8a35116a1c34268832f01c60fe42db889d030e41d21cdc005009a229c3d88743217a432c111901d0f0e0fe445788b5092e1ce2111c005009a229c147894311961ec4241857f1172088c46486430f161e3c3a190cb0f6e4f0c35784c7010a160c77888af070a39ec8a7845f12d2193c8e6839a8c8700142bf88b904460134453894311961274321883d11421b66166865f13e5190e002857f1172180602688a71286232c99188968aff001402688a70f62120c26ec49f1295088e4a1800511961a843d884b3044613743488627115e0f5445544dd8446250c00288cb009a229c3d884c70fc61c5c1ffc83d0fe62282111c005009a229c3d888b507fe227411184c711d61f8a111c0051286232c11186dd118a003445588b507fe227415287b107b222bc41d832f14720e14400849b281628cc2db8327019e1da446380a0844700143d88223098e00241cdc3db1155088e002804d114e250c465901b114207de1568139851e3892026c10d000a2892006c7b105c20b8c2aa83db0f520daa004c2e3125500163d88483001227ac34c8005110e088c3d884830012128c4a540098f62128c24182e705ca01340048699053a116c3c188f30e96209c3ec901d101600344d5811310e100260268009000a288c3d8404d801200143d8804d0d3204e451683e3096607dc5208449265a279a111c113139107de0028a2d115a002209cc04d04c21a6400287b10946120c21e89e703ee1d3c86387430fae03fc042922d027107de0268699000a1ec42098a131c22092c4ca404d801200143d884a309060b9c172845b0f061d5c413804d0bd640740fb84131c22284c4ca86510c2a))) (q (ReplayFast.packedGroup 6 0x253408488bd1be2120c49188eb2446440420645c789ca13cc8fb85670b42424484385c7211d253605483c5138119ae25e86f90df619ac1e08118929712641c588f38282102a434c2a709320f8c25886570cb61b343878a6910d10f06153849907c612c407a89c108f20e2c1e08e410cae196c387886982821b0209bc65f097a21a409b896d023104de25e8119006a0f8c07a8ddd026e37c445e91cb021223cc24189239be2248a479c68b11d7421c1b48fac90d312f432f9155115a1bdc15388688cbf12f4475865f1296046447988d8929712f4475865f0df20cbc21986cd02dd250e1ed84c68cbf23ac32f8931a70a22f41dd85a9214a24ae8cb8b01157e244e93d8b1292072ae44538a5c8cbf12f408c88eb097a1be49c2803511de1b3432f86571256131c6f8816f1206244a495c7d90fc61d0c38b892b126225069108ab29263488441e8ab092572b6c41e8aca923f2b0c93d8b1691d723ac25e8119123e120c6ee810912620eec6f8892b124524c649883db1262042448f8ddd090624aea19892a923f12f448f811892632ba455a927b15e1247e32984bd0962246448f86f692572c146008aa492472a846008af2923f0a9c344868f110e10c436083e90e1d244e1c284b10df60b1424d88f50601240e04f833911020c54481491188be220404f8e7a921f3f4c0e04909818621c2481c90321bd0c56440809f078a0ed40ab83150141240e135926091eb03dc8c943c9870a0f243b485ec91e70cbc21986612482406c084816f237e0de4123856891b34cbc1f4832f0866236487d816e91b34cbc1f4846f11b123ae391832f11d523c6197816e91d71a2c1bc487190e2025c01648dd83ea2942012c6a1033e009246cc32f1eaa25342f648cb85762a7a464c58b261923161ec8ad8917f12f437d88bd9be2420217ec4a305f922e638781c0916b051486048af997e111465c48ab969a2d5426d8b52907317ac41c44d989b22082453c28b1215228614580a2913b247444148978566505a446cb15088a2c12443c45f24ed221675b8ae4910729742228a62910316742cb80a090e321c401646138c264052200c5f3080121ee1f490fa90ef110c2634869a44a21a48b74873a686055a438c17322f121a62cd859510f5194e329934490c34dd49f2485fa18e20ac3d3862b08661044422485983ea2d4a42ac28b243520ee3f187172809203e1038106901735bc6b38bc71a01202699d8d38900b067c0de480396fa11145c147e787aa45c23eac3d915f11f2e222868c8f8344fc90847b1803a0cfa3d7c38b02811eb68d381ca8f5337b41d04787888a320a3abc15701411d160e5940e844712dc16980f50d3e19c471f809f04451ce607991cf001d1cd636e82608e4b17b4131470f8b361654050415982b220f2385c7e300bb0a2c02e45e59b064ecc6994235846a17948e24709852a03fa380c4e522a51bf6372840c8dcf047c11346e58d4212ec71f83e705a6292235cc4dd0a191ac62f68e408d5b0a6c07546498d464542321c13b21810996132831c800b00144424601800a2202296c0050a591496002852489bf001426f457f800a1c2a08fc005023d003e002800e8adb001437e450d800a1eba280c0050fcd1376002870889ab0014380449d8aaa19fa22ccdcd25c2451a1ffc4870bfa1ac21d2d24f07ce0bba1cdc2f107f90c9614b944485cf079c628816117950b964b086ac85c743f43ec4029854e00a2115c4b70455085622c80711c8e085216ec6dd234e08aa132c01507dd08ae36b8649064908863c5883c838f0eec0e3901481d74a7488f8984801b003452f80eb15ba042413241cd8f9605b2075c00d021a297a006c22115ba03ac0e682a7001a08ac493826583ea2a9a130c4d10ad908ae2808221839a0034370826504aa07cc53c41cd839a128c5838b0b01d600341158add044207d43c58aa703fa170c53c929f107a2b32115c1cd09460982110c29d0441073658581cd160e03ac006811715ba0ac40fa8aa704560a7472f42218e86432c702850d15ed07360758b0b039a2a9c006848104422b74158878d045748fc0824221853a073455382e3090203ac006829f0dca43f458487d9288a13144c2822b15ed07360e6829d05760b8c24080eb0352003443986e51612511457b8221070a160c17290c7020a040c05780ad04821f6416e84c484831d0c865824085c70034171826485cb0a743a087d7103a134c80e80851016453c57f4221800a0aec21a8eb1103a209c8638715020a040c8068057015a0882171c1f503e62b7412a8a7884cb44c455340eb81d6099456e40eb85c62a4400680eb160e128c126812715ed0b8e54882e303f62b72171ca91161600341718a9116161d9c57b800d09462c1c24983a50b6e163421a8085267e3732171c1f1154e0b8c58386e722610b8e3e788270f6e1d9c57b848f287a130c1ed8aeb226211d43728aff088a2c2216ec98504570f6c1154241800a0a74247900d01fe3814110c0d500724a020c3c2bf0d36431c415822100e100360068aa7030e07360fa8adc830f061c55d800d154e2c3415f81f3262229e441788330eaa3adc0e68b0d0d360a5438381ff04822b320c3c00d154e07cc0fa818714f100360068b0c832b46343a4921a801b06540068adc84cb07ec5484195849e2aec14a82c304b22c240ca82431599) (q (ReplayFast.packedGroup 6 0x2820b9c1850e1e070c0e081a302e6051c05049b98aaa074c2ed49ab905612c499987a708de45aa4c0c4a3049925be1ed8b8892330e1448c496b856e301a498c4971431016e8fb805a8bab175c2ea47ad8dba1eb2372c0f50dc90b7625b82dc90eb1a8c43a48f3856225aa44ec041001918a60cf86288fe30ac43f8488f853a50ea17bc6dd05ed17761ed8d9a8a8b0f6c6cb45219d5214842a285dc90d70abc15982b116ad1d7e15782b3155d1cde3a490b08d970104546469189060a3c0514469905e11a221bc2bf065e12c4863882b020a02ac75491570b561b2c21b460f8ffe31a217bc60f0ebd0bd617b82f50d711566046854981aa180229bc737001d02a636e80a8897307cc58f44b58b1637d2216c1530ab240ba1b6c55505e60db21e6c32f07990cae2508a4685832bf42d98aa280b746fc2a740418082016c447824f04aa090c12c82c10a9212e2160c2c3033e0a7c0bf84b50586067c51493e510d64652109c3e3093223ca0bfc02f06565002094c5410859018e531933b14a9016e03189ab0962016c71e92c280b7223c03180411356274409484b10486479c998805b0d2205fa094c12900c6120c4d59331137104a64478041019a018c259812913562604350810d0d22084c998817f8ade37c4843817f2069084e5268a75042629fa119c29d2889018e4d5888f0a6e270c020829f1dce0b047738e3d0466018c2194537911e25bc4e889ab0082043424189c90082043412785371262227444649d184b201024b7c88f1356010406682c712de093c49849c994d629f45408a77149a16cc2228932938712cc80d9214901b38f4406843293834ffc00148bf88fe22fa4ddc5b3145d26e65398a6b150226ce1ed8c00935b1a948d1440fa01e103a4d5c2550081268e9db931d273d266e1ed82fc932b29949888b168a430cbc92685208fc3405c3f081be90271dac2184521865e12c4754881322ae148243dc3d915f91fa60c4817d2075152643582430866393c3f2913110f512e6161819f053e46dc3f485490972093c1219195082210cc00e93511fbe0a224b6c96d0865263e19a85688b8b15e429e85c49313147410e487b886621ec9f2464985821922488c19f22064acc0b1891105dd260e25986cd086d0cae2c1832a8a9b1a7c4c14233896210cc2178861046615342398e8c9307126493849819c7a255477347cd8d421f324bec3e317c125e628a9234866b0cd429f843281b309f406c817292ef12cc768497386f20dcc28c881e92df0cbc25883791d763d7c91b496d87d219924b4c1a101052536258869090270cbc40943cd89620f341e5923b071615148d4494788660fa48d944b98d46220425c49199102390a488d295014123663a68eb0918b1384925486b878a21aa45ac74f218e1d0c86587d7286d223e16f8040911326b42eac5cb0baa4212439d0a1038114de7d9817d207114869a185c489df4af48dd44c1838614840de44b588e24aac144435d95c22b1456d8217156509862418443098105e61b4835d1f1902a60f58275016a193c05441378b7a223a054d1a7128e0982020c04110e612d2020c613111205e40208137097a2a7c56d8ae101520eec571829d01d612842518ae512d2295a054c041090605e409b84bd15b20f6460084ef15ca2b8c82e8119015214dc32b85ec9113184c44443c1853a0f02444c179008222241dd8a9f15b62b8c14e88b515ca12841e08c12916b04dc304817903d622d405a48898082120c4448a9f15ca2b6445fc3d91801222625e891882f305e4309c4bd1d2d0f06417943910650c0624c8888858b34c469782f31a5905e609b84bd02320b1437c8969097a0b140208ad907b205e2162c041153e120c09b84bd12322b9437b8c010c2623120bcc96f097a04dc37c83c1023208f43fc82c500824de410183010286000c1288fa111de40c40bc86cd27062f4a45ac27709a217b444088b48b8f0ab41578a9c8ae32c542248af2808312f408c8109096a171c45f862b097a04dc0208483047a25b437c83bb0ae223649c28f231471236650e90a5160a2c542f98b16917f12f408c81370406472c21983e906760ce448889088b8f12f408c8137096a24644b444b5897a046408488bf026e12f408c82530b8e12f409b83c1823212d41f1842f04a61a844a683c10df509ee18b852304f522fe4b6813711b222fa4b7c1190df223bc36688f0917f25b425e8119270a37c484088bf0df223bc36686570cb641ec38785cb20f125b6129813692c307d4557491992320462480c6cd12c121ce25e80418232125c1f180f5096a21cc1f191cb226a1e5c02089008b8f1be43e9823d07c6171c9978df08b8f12f437c83e323962404997854b0b8e19924b5c2b3055a2dda22ac455130925a64e080c712d2027c101890892d3270410180c30ce20b4c37d89f30152196c32b85ed11024c0a4b3c5410865236611e88d892c7126c235496182ae1daa35fc6bf104125761b0817689df4a2c22284ee92b712cc36e917692b32df49108b5892af35ec9108d0c929f356c9108cfe913f067c44f494ba4f636a2491c26d1dc5247e9108b0091d71f8c38b89068cd72acc56d927b15c5197e48f8b04826f12f432f83e3026e19ac475832f18160462475c3e3096212f401a8dc925860ce44758499129611e2475c4bd096200d434881192586) (ReplayFast.packedGroup 6 0x8940cd811e89a34ba465e82bb1b0e0a742c5901b1afa381421a881d010a431c4f08e148747361c0858b810df6092c69a825d84ba0e2e1298d0684bb0a74702881d218e38446be927b115a35d20f5c10b015206340f58dc726c2230a0f5c38b03d6042c80d8e5325d209721c5c6fb25d2042c1258e5304bb07d44618cec83d74ba408581f5091a33b4672894516a2162c4648435094e0ac440e808d218e38545138102831b06340dbcd870ece318a0c6ce6709a217a43ae9131091a1bdc2688e2905ee07ec64b8b3b191a4c343a68e108153063425885af03d6362469a825d015236140db81370fda35d410b85771a0d06de12e80a91b0a34d40db8d75042e341c128825d25d20b765838cbc84bb12346318b090ffe07c42c78747197a1ed42e189e71abe0f5c1d183a106fa0bcc017854d1ae907ae0c685af03d609746aa838b0b6e349c12882dc8b6f16dc0fe825b183916de15384b11b8a085c6dd849922521654231833925850e2e37c838b04a6349a1c5c8550f161d0c91083c31b7509761c5825c8aef417419386d30cae1dac387916484bb042c72992e9015204dc3f6877110de02142bb825d20ba193c193c5b7064e17b43b588c68c9f04dc258864f0da51dc6085820f0ee11fb6153836f0b2a118a1c5d2e9071615dc3d6c1fd161506860d092f28c9f195c541870f1e7515de97481f504a232921c5c38b25d221543c58743244206dc0fa8cde87174ba40fa8cb0836f12c424c83e310d225f420590110a461acc30583390bda06dc05041eb831a16bc2bb85e90216394c0f581fb1882094455d42f783f6314a0f5c6dd09621fb46298c95042e321424c83e312fa102c29186b30c1617b40db80a10ed60ce480841b787161fda05ac1eb0c9e02d417b826b0d2a06dc35d45af8b5e36244498b0c8b5f16bc80d8aea8b5f16bc12589df02161be43f9823d0ee307d45a88cdf194a1cd691086b78ee24ea22d7c5af12b617a60fd8c988b5f1be444984d1959a29e20c6c10b031a16bc5488b811afa362469a9131197a07c463181c31b0a157c1148d750fa6341a16ec1fd1839070e8d382a709a20b7439a82750bd245940e186ba8bd3117c2ca870f0d6e1eb42f44a9195ee37048988a9095ef042c57b9131021607d4658896b16a12bde2c38bb88b5f06342d78e6b1b122bae0fd8c9913be07d467745af831a16bc6c28d7d1b1244c40e88cbd09c2138c0f88c63054e41742318d0715fe35d22d7c18d0aee277c2d78a9183ea33922d7c57713be2cac4ef81f519de0a9c89881d109c2138c82e8463194a2bfc66f457783f632648988a78831b042c0c686dd1b122ee46e085770b0f25ac6aa45778dba36240fd8c9903fa07d460e84f719dd063608586f915222bdc9748577170236146be8d35197a03c431c8e1104521d44683877d04a206345fc457795222bdc37c92e90216394c437810b15d50dfe1bf85af0b0e066c2bb4af782162bdc5c08c631afa34d49b487fe95ef042c57b8e5310dd2bde57b8b09811e318a57bc08f167632344b58c5295232a4457b8b08965707d46754b098df24ba45848b0d997a091c5834b09a5d2042c1478a450e861e2c5844b0b83ea2f62584c90b05ae0abc5a84b0783e62fe257bc6f915222bdc1238bf90df24ba40f98cbc95ff0f8421d861e95ef042c9748aeb811a0a3c0fa894516a2339425382b112161fc43c480e9218e180470a4aa78242048c0384a918df22a9c0858a91142a2ba46318b3b056221ba574c1fb15bb07e45fc4a9195222b360f881fb19792a9e37c8aa7142a023c6318abb83fa2f32553c08f1523318c53cc1f5186122de2fa8297116d10061f0840094d30f8496f929c91bf0acc46f92c494bf0f5c2edc5550bb519462d989b486ef19441bb4a4b91c20f3a321d2b1120d141628286428ceb0a7433a4a419e7e2902524c69b07c247f496245918b224b723c2c2950f09291e13986da948b12349e14a41a3f23adc3d380d5015e18cc39c4a3f87d205ca0acc63302b11ebe34f87af080928f61b88fea838b4a8c0e24a3b854e166c28b86c0946f413483b835f1f4504fe153859b027d203e0cf82c9101d28d6708800c946715248064989854604ec8758ec910e609f44c44a3181aa1492517c5f503551b8e371864f0edd28b68fc85491d6d28ae708874d126d289e0748600944b0ab434846198c1618640f04a2389421d043a1874b10561f64414930f24621312510c7ff18b52876907939c943707ec595439787b20e5c1264a19a88a319a50ac0c102c24c9a1cbc58f253508262cd86b30b2a0e5c10481e0942750047f144f7833e13da508c7ff1511283e9d986311a6d282e3d08b451e7e2dca504c7a116e5281e318935291a712f43ae467385220acca0c88d30bfe1e2c41590cb0ce64f3a39bc737243528161ed8d58920b432c08e46eb8dd62412004d0ef103a431c8fc80091d6d280e24c934706dd0fde148944487630ec41fb4a01a2ba49440f342e9833e20ac3d3862b261e16ac8638eb7015626ac17484110e1e398c09f80a093ff0fa47ac49fb8e1227d69e489f381be036c30049f1818247b24f7c56d0e3527b605b80bb005927ae250882093d309ac87e49e781823aa24f1c5ab1e25277e06080008c4f0a7423f86268e330f6438c416d8b1605b24ebd2932431274619789aa939316ac75441c38c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec0868ab2841b179c1064695887e1a520a9c10b021a17ec3838745001a1dc421f8785047a054a3c2c73d0019054e3b88745001a2b1431c87f9087e09440a98a708ee3094c570474d8fb250c20a9c1530fb61c4433f81891f091d16020810d20791ce643a89188e0f042c3834729a74610fc21e8d608bcb283c2f2407380e619fa383c5fb04a60434383470d8c722b52383c48315ca2b8415e864f0dab227481e464f887e193a369c439087a356a362c6310c822b422fdc10b0bf51ac621f8a068d2b10e468e46838622449233dc3d9282220f230cc443128517ee0fa8a9b03ea186455584830bf62274a0187e30e2e20f40fe8a9d047629aa338c49b0b3e156232bc1fb1531193e31893aa8c43321c2218c728c371a0c358461984a607d454d460583ea2ab22fdc2d5207917c6103815c8bd34d9c43a88808b7f0e1424b914f237a45121c3c30522ea0e1c1da91c9126116e62c18e88881f05e420742a984da477a144c2a9051105e62dc8179146d16e61ab836306ca3e421a8cfa3272e0d447cb440fa7fa3e8216ed24f081d079e34f80011fc602ec3ca41c58f5a0b720b1c16301820dc40f3418ba72a071203dc07b0b5e044c0c545b7800a49fa2d7c09d0ce10e6e24484a508760f849628a49105e0df4396839b20090ba61f0843b0845081e10392ca836f23d40ae407b821606dc03d811318c501ee03d81b70226094456e407b80f6044c0db825b15b901ee0db807b02262e0203dc113036e1a7c03d8d071b0a16bc1748d348b5f091c0db8adc85d3085c1148d75129a35f20dbc10b03f60ba4629858f036e31f41478b3b03aa32642548f43191a273c8e042e9848e0ba22c7c1fb14f116061f483708aef0c4c1d94559854a505445143a3870a0e8a2a6c4410939049636e9257024a1844931826d04d6458c2c981cb01421b5429e86948a3b0354070860089d702ac31644d1895249aa1d1c8f509620524311805b06760e8a0bbc1770b2616644ae876b0c1a231a0bbc49b27aa384c4b1861b0b7e05da245c0dd0e7111ae15284b309361a7c1c283f911ea02e405e815d005a39ec1d987690b260124193876b0e1a1b6c35993a687f312cc24d869f070a48e431188f509fa0cec0ae83b70ed217b43b583e9127e1f320eac4b7018207521bac9712421069e16886dd24ae0fe41ba826d08d60d840d380a088d71b74302916287f313ac2df874484e7164c2cc82728747057473d42058d7a44a428e81d083bb0a240ee823683d316644b141d58b8648e20dbc2d5071e01ea0a8c3d70e51048e13a827d040a07a2054c10b16c501ee054818b036e35ac6d7812302a236c403d8d17054607d43218cd680f707546a484a9035201ec6b541d59ad607d40ea8cd680f707fc15882910d3227dc42a87f10f121e2c07690c700e2090403d810483ab13dc0fe8c0c831702a40c581b782162e6a0c5c0a91ad606dc6d8828f03ea335c0fd8c7d13be35247a18dad03ea062c66b41b7815205460a88d6b25d207d466b41518152048e6b581fb18f902a60ea80a902162e02054c0a9024607546c3829d1c0a2074415858b091612a44da935f0b5632f406081b7226e079c1648d350f424b746be8d8504b605420dbc1d5024606da1c5c0bd0059075605482b30246042c0ea88c3176d075605481d503920a020eac0a90246123425482b303ea33b44a2858b119210d440e8827011a431c38a91f9146604120a8c41110c1048e054810b02462e040a881d517f20e8c1fc89df1a6a3d0c6be885f0e820e2c91083c31ae90fe60fc8c628747042c5c081d517f212a436186f91b0a155c1d182a7033e277c69a86330cf61e9c2f588310d7a1aec38884990b3619fc6ba90b507f20fd47f243a395d2318a0eac48d03aa096c27b8d351b0a18cc19687a7015620bc12887431a0e0bde0a6870883ab12346318b0927f61d04415825b1b0a091c8c887a682a3048c05482dd04b6042c5c084a9057e32f498888330eaa0414418877d1b0a091c69a8cbd02a2094468341518c661e140ff81d5044d048e05481510f5a042c09181fd16490a0614782b30d3600843c587050501048e0e482e905661a6c4ef812305010ba60fd8aba84bb263c2b74195948a156429741518152065412e82a704b60542140c4a9051e1234159802127e21fc43b18789011a035486382218c0204120c5c4b1054e0acc42982d70f12211c1f482e882a313dc0cf82b3021612340c58bb516e218cc41e93f10f12021441590eb0d8a2d8c2d58621018205420c5c48d0315048e14781210246261c383822083170a3c15993f110a602140c5880484bb042c12e8247091a07ec17b828104a23102140cf43191a21543c48763122e038c642425d83f62cea0cac0a904b6042c0ca822d83ea2d420cac4a903ea33ac1478247032a32c20a2c2a7033e06fc87982d10d4239f40a2822d0b7e16e4140846508d5070e36e81c283d7126436086190347068c2c041d785e640ba034c4d500d106361f18a028153042c054818d03d636241d1810b1702134469a8d8704ba361c14e8e05104a1c4c2c58435010a20741d1810b17024ba465e84d11a6a15346be8137096e1a646c281d71a0e26244e18bf90aae054c81d922f207d075e3bd82bb03fe085c0388d752662479c6af862b03ae297a2a6ca2b1b0d089614e869903fe036c2f885fb0e0e) (ReplayFast.packedGroup 6 0x2f405c815d0aee00b21e8c6a1096e0f424b8c6e10fa5258e1ed8d6292bb3be46bd495ba6721ffa4a4c6530ad521f686584688d2f1a5c1c7887d0e86432c3ff8eb1152d25162248c6c927f12d40814935944603f2499c24f00d124965df89b31725095e5dd8bbf16ea095c5c949198906220c4dd49078d4226a2193c29d064d22d614e88b4920b021491648d1951e111454a407f80fe00b2463cd8b0892358a451cb3d088a2cda429c82114b51b566b882331b1d01a61298068862b02740d0838502924ca47a9802d06720c520b6c58d05361942034c76300d207d40b6427b89060aec25193350d1a130c02b80ad0fb2432c13d416d84a207cc5fb40698ec6214c36a806903ea05b2235c035129910b605591ec864f128c99a868d0986228c3ec416d89460c9c2168745088a112423593311156358c0b68d588e8b35b41198d8a88d7359c1198d78885b080c143c0bf050e26a2101d37904060fe6197880106e602f405c8744864f12f437d87630576128c24193350d1a130c02b80ab015a1f6419391ed115642021d1c56f20b50c9e400832707b64202193d0cb1ac6266413dc7cf048101a603481d783ea1d8a0e7c4b10d3e126c1fc83a280d31d8c42982bb0daa11ac180848300d24de4197837906e614640eb84451ada0f6417e8c010156073c6c641d786020aec6b383d905fa30040558d7b039f0c9c75440698ec60c0424182bb09461a3426180ab0fb21d0c8f680691aee4e746b68d61047a094413d82f31a6e3b9c2b7842d17f501a6180848305761a34055933523da22ac25184c30fba1eac3ec8743015a015c0f981f1039e01a41288bf480d30c0411e88c701f601a4128827b1dce15bc5f8855503ad01a62ac93f311fe0db4073806881f7023407080fa918f09445f948ab87b228122acca211ab111ae25e849b115611ac27c855926f228e419785c506f122ae241849b0d3e0aec34680ab096211ac1d1488f83ea2dfa430c0bf050e2532429c76303ea054c3b184b984a212e23fcc4b1262d1f360fa81f116611d8e39887631942044c3e647638e621f34147848310a6054c5a182b10ff2128c492850d194616bc653878d099204143b184b50e861d2c3ec8829098a20e62eb8eb08a1b0a3c15884a310710e861d085890a19214e3988853194e0a3c241815316860ac425189250f1a132408288610f16223c451c7430969218639881531686214c4838ca690a71cc43fc889d051e054c5a182b1094616bc65188399c4a2082408c4a30a3a2612402c44910211fe63e687310ff2044c65047f98e6207ec61147cd8e622a6a3d6c3d915451dc60e685d10bae26d2076c2b70946120426193350d1a1f640768743048201d42694763a862147624182b109461f5c3ec90c70e8614723a2c309005914762648105217a14749e1473ba81a2082398c25303291b661ed92ba832b093c0ca4525898624143ec4195832a32fc1288770896b015c51880fc832b054c0ca84b50946120436c843f0892111439882b105221e340818105288a02ac39d823d0a4a1d1423a8cc88a4b015c1488cad126a486c073878b0e8614923a2c3e323ba1e5c41c8caa8e7733748f68cc68e6322bc65a829d08ea511465b46d98946120426187d90fc6432c38b89070d4e12f437d893725163ac480e8cb71972160c2f582510cba2f4c2b78557213912d65a38b530db21cc42248b49047a11d45a28b4b055a12d2398c731047a2d12398c4810ce62d5c35082ad1bea1a442c5849f169625345a746d98d4e2d4c2408b470ce62d5c14884bd169a22ac0758829093e1c5c5a786d9107a2d120cac24f032913ae25190c7099204149f8876301ce1d12245c29927f6021c07e8039091506560a9819509d61cc439d8cf1087e33a239dc4a30f5a10fc21e8439199a3384756823d19b21cec65947ad8f5a339c224844519923374756823d19aa32bc0fb88208f5b32fc21f8cba8e63054c0ca84eb0946201439847858562128c348477183fa2f6a398ccbb0e7a1f5c8638e110e611cee23f870787b21c1a275cb4703fa094458d419582a61dc40ca8cc103fa09445ee419586021eb40ca88af09d64ef439d8ce119b233cc22183d9199a4df49e680ab13911cee2228ce30502334a275c301115e12f43388785088a07ec616419589d6128c18093bd09861f643a187d7218e1cec4a48cbf19b24cdc0ca84c88e771eb427584a306024ef426187e30e2e1f643a187d7218e104c3e69337099207f402b90bd278620f406a803900ea03cc128873b11a213523e6ccc326761cc611e8ca88bf7093461344eb897a1eb433884eb09461cc43f18717047a17ea275c48319860afc27547ad86021f343d687f90fee32fa3e6c4a30f9a32fc402c2b10d211f36180823d0f9a128c9de84c30fc61c5c40281fd107a09445e84805860208f43e684a3277a130c3ed87110fba1eac65c8ca9196e0adc1ec868d015647b465a855505e60dac1908a170cfd1fe62228cb90fef0ac443347cd88d61eb22fdc83d0bf51eb6020903c8f0b07ec6194771968e2d4c5aa8301169a11143b88b4b07b2131c3f1871703fa2c6c41e824716891dc65a384bd0ee219c450d477188d629423a2c0390c0117ee2fd8ca88e0f03c419444eb926613ac34646eb87b62d222fdc1fb1849054e08581530bf6043454f45e789361baa0a9c10b02a6)) (q (ReplayFast.packedGroup 6 0x500c6c546098fb21824865811d0d7f36040788d388cf73194624842718c118f6863878909061e3441e8c568c434cc44b1461998b6477462e460989461f5c3ec90c72196132408182b71a721f3c62445e7a8062a52213c43f084d16065ba8bbf0f422ec2292cd3b05730adc7a180f1057235ea1fbcc9107ee31ea289cc4918ba1c1c6304383a66a03c454341f79012362a0c3c11d1b1d05de0fb8109030e144c5a084830a4a094c59e88a314922cc40bb8b3928061f8c38b883d070505de084823d02ee2cbc33d8b348a27094c084818703ee120c59e88a326760e0e11e8b2e83ef094c0fb42038946131441083db0d9627c463541f78406128c0c3852509d607dc11e81771492289c4fb851318fe0e0c4104513888a20f435f8c7883ef061c10181f709d728ac3c3894483ef08f40c382030c42128c0e48a2709d607dc468851302b220842718c7e8a27322c4908811193913ae0c38a910405122e62c864f18a911466328c6918c20afc327420384a6128c24184c30fc61c5c9d482028707061c0e481f711fa313c4088c5485f74f7c6344203830e120c10182fb047a093c9fa42fb849e3192101c1871492317c632820318c2157c11e8c488407061c241823d18920adc25184c30fae431c08287db0e221e7431580ab093a47b462d418784a6061a0f4c13116f6044c52d418783f604240f481871006044c4414187847a07a40848483030e080c11080632676044c5b542219706044c531420382122e1c0cbc11314cd061e0848a4902622dec0ea8a5682630f6452140e790561e9c34d8057030e039c31e819701661cbc1c184d50a02116c17d813107e6144a090c483056213ac090818683d307ec110852504061144251824d0916044c6bd8d6703d208fc0608d311e8635cc30483710291122e56d85e715e9114622884a3049a1794089937926ee138c6b344518906128c0e484c30fae1f64863874327f64f5c04585e5022635ec4d38a2c8407094c2928451088a128c126848b0226080c6b6448b888a12f457c90bb269207a41978a390b024f92228c4830946130c3ec874327ae03749fd808b0fae431c11081c908a2122c0898d8d137e28c2245cb1510fe28c2228c2210bca044c2458619047a114230cc4a30906130c3eb90c7056e384430c448b82260724209884309160afc11e8d3a8917128c24184c30fb21d0c14c868d266a015c2458a351399210e24184a309861f643a193d701ba4fec04587d710560adc858868d266a2734300422183f614941298221094617940898d7710864ddc12681771acd210e24184a309861f643a187ff1ace05dc11e8d73084e34c2110c5251d8614942f281130906128c11084c3130a4ddc12681771ad908863eb90c70a4a17940898221108635fc11e8e111a6d210e3ec87430ffe044c47482b7108523a63ec87430ffe044c30c855f1087075411e8d2e8c331f5c86384a30206041424187d90e864f5c06e93fb011607244d786008443120c3ec874327ae03749fd808b0ffe1f5c86385e50226128c0e4823d02ee34bc4cf82b70442040a292c1090906149430c8b370212293c0898b31167e210c5a084a1056607341e0898c908704245278113167e12f4421849f0eba2ce2421c109053a293ca2281d51669186648d861909461494241829d108623a43b88c8a9087149424186191236210c1298a9193ee044c4684843853a128c0e484c30fae1f64863874301fa03fc01c8843022631a447f8c5f01ba28c248dc91b04a62a4255dc29d0e86432c77d80fc95230b543ad451d85620a7434c84a309864cdc99a87d90e861c1428e84b49237149448d8a5f0226094c4fb4a5f951e23445448439019a003248dc619053a128c2928843022628640ea8c5c9087210c54480ed04722a1a30cc525152e32240898c6712362a5c0e4851d018250c430c8c9123da31d2292c2990a4a297c0848a910ece2aec08981fb01632dec2c680b103aa2e1a55dc7670532296c52e811d0b1a209c05887b714ce1cf430c85c3001a28e452c4a918a4a042455d4a358d361c124e2ca3515a514962928a5f090627140fd824f15c527160898a910946130c3ec874327ae037408993fb01161f5c86381c9159a07ec6c789c514612b3625184c30fb21d0c3ff81fb022607546b7452594be120c25185249577299408981fb1709080e1019376952307ec6bc4a83896211a41e5832f1ac9297e1298a5e94f335a421c8d6694bf17945248a5f03f64dda52fca49018207ec8f693789493044c2f24a458946130c3ec8699053a03ac382832694671d6c5a04a31a3f2180475b49459456323a310c621088a2512515c439087e321a513cc4f088a3152510c6010d19234e4a6800c8c9b234c99545e5849e184a228cd311a7611f42f2864c884f0adc078842708a24cd250bc0f10fe128466b887a11a5d183e3078d708e7f11f4a1883e10e7d283e0068a07897a10fc85d4a0594222b62501cbc5107a2f0a4fbcc5f088a31924f3c1fb03f229c249ac3db15e10e2624f93ef03aa00320d2c481053a24d205bc3db098902564c48c488107069405b8389012a020a271c0c1100107a627084e303d1273e1c28e42939348243ec49c3869e41a23f4c7e91f11263e7fc842120bd262614c848301f925b64b6842e8f4b067c15187a48eb712f43ad498781e24ec22bbc497070a) (q (ReplayFast.packedGroup 6 0x20841ec87d70fb24df40fa90c70e86197426444d9894648843a1878b0fb207f442a88211792091c62642ed851e128c04181fb09b230ea0a4c2490f0a0bb40fd87350292322c0ea81f518590526147848302921d040a680fe82930ac425190c7105613249e786c9083616ac0a48c828cbb03f44f980fe85db1e1404181fb187a10e42218c3f100230e2124c249096a020c17684bb0cf6197425a922124f61d0c3c5885503f6228c59f8df3165d19ee33d88cf166e09345cb467ba4421d0c3ec81fb166a27ac5a042ed8cf6092617684b50e66197425a92210e861e2c42a81fb03fa228c597824916311cce0418b5f0872110c5b0880116b50bb625a861b05da1c763e68a1a85db12d424181d503f62cdc5a082ed24411c1e36d8c5f0dfb488461b46db8ffe26246b380e31a011b2e598813116f519ee25a861b0cf6131c0fd83d916691ade5ac8b7d24f6108c5c28453170508de166823687130e245a7467b8fb21d0c910865d83f62cda326c9bb146118f615884a31141186e04184ba8c2b05349e144bb83f62cb2169c0850e1108ae07a84bb10ea0b4c31e86150c3608aa31ec0f50df9187e42a8ad48c3b336c57c4619993e11d463b460995c6087456945ff95fa093454c45e5839a155e2e888488a9b18e42a644eb887e10f457744d79ff641fc20c9064896b042c086822088ab1e2c42a44078c2219741828ebf0b32101a211d2210e861f6422284550c3d0e0e0868ae48443042481e421d8f421d2442a4201823a36020f7c3d9173d058e2b384ed02c5065e2bb817781ee0f9c1e840b183ea2df204acd8f1e8634e2043c2b91a61020e1298095010e083c041893302a61cc40588177043a044c0f78b8282ef02c4107808302a60254043848312661cc4a0187d9219607bc0bb811d170905de089820f0106054c04a808712660874058c20f0106054c0438731049e0e0a04ac48301621874043820f010624cc24f815302ee025421f843d081a2e44182824d1739025610780870106054c39880950f9905de10780b1047a021c04189330826054c1108200812b083c0418153010e02c411e8933093e130c3eb882b141625c40cb40878906083c0418933012a10fc12781770e6202c42098087084607bc25a4423887e108a25ac7290ece11d46b6442383de362a043c20f010624cc04a843d087e093c0bb8731057602c41f8849f193631942118c73253217ac0438e01119231fa04ac4830129108e64d829d010e40720bbc20f01061cc40588933049e120c04a817703de10fc11e84130e5234dc7568a1d1c21025610780b1049e08f4041873105760fc4499849f08261a342619335015a1f5c3ec80f1218e1d0c0bb81ef012a4fec045861882ef05dc127820f010624cc398842303de12d42138ae0896b08f45624423841e020c499829b084e2a5214dc23d150d02c6107808302a60a6c39880b10f990e0e0fa8b3085370a6c107808303e21cc2058c11301610db6307849b22890a6e0588177847a05da039c7c3093e0f84211848307b203ec26a871d0f3e07cc7dd836d00e505de107808312661cc4209811303ea19ea058c20f010624cc24f8153016205dc14d829914c629740758a6482ef02c4107808312661cc411e82bb090605dc5688ad303d310fc52240b1847a083c04189330826054c39880b11746246439e87d90e86299c0f48a57024e4e9214dc20f0106054c52740b189060aec058817715a2193c14d8ad5093607bc48a8ac48537120ca0187d927322b220bbc483082612f4078842721764cd2058c2bb082613ac1c1408384a6020c0fd80b0810705dc058848305aa020c0848b3f167a19cc5194177821205dc11e808301620c040fd8221967a2ce4597843f093e28920f4ca630906500c3f1884f14a902c6041817702121794089822116620a640f48b850ece2dec14d8b7f087e02c214dc497170a120c1f1864d23ba19d44028b7884df112426141e98226120c110823d06022dac5bf8639087e500c0f487db1d5a1c442a68b78843b298c241940314ca44343ec4201847a2cf45988b2f087e25c499d8b408107094c04140bb942235a2043c81d104e431c38a8706810708f404381fb010e083c0bb8083051e094425183f10906155c31e84c90d6e0ac425184b50bfd020e14d825102ee179408984bd0d3e1264152861d0fa647cc37c82d1081a102c49e851f08ce11cc1f2826f043a0d8436d91e1046a169442b80830fa202ec26b4087847a0a6c0bb85e50226128c33d8483010e182426186cb0e521d9c23a8d6d280635a2043c4bd0bca044c0bb87d30df247cc30e82a509320a6c33d82510946021c2618729081a102c756893d08e60f9417f826f04021e72043c7d90e861f5c86384a307e2083c14c80ff01fa022c0438619056e07e45f54619820a040c02b80d501ca1ccc2b6897501e226ba14dc251041e05dc2f28113060208f414d81fb051e128c241863d0992155c25182b107e21864310c7890f161d0c25a461983fa280a2abc1fd179d0a6e0bb85e502260c0412884a307e218642ab829b023a20744138715041e044c24184a3218e1884383c4b50205188615f82b70eb634ea25ad0c70d32041455384b48aaf120c1f18d8b0c422ff41268557098a35bc3ed91dd0f2e1c4446388fa8c33128c6328c4918ce23fc14e80ed1432112430c46cb9b02) (ReplayFast.packedGroup 6 0x1f643a18483053226249fd808b01a905360438057011e120c25184c30fb21d0c3eb81c901060b9c0a68c3685cf125c3ec87430fae431c24181c901060a644c493fb007202149169145125e080c8fc80d581aa0392101cd6507b6274a100c6110f2d06b6233847307f5053614a87092792037c06d8c6901cb431c34d82bf154e28c2047c057010e12d4598848301ca026c5bd87b9011d026e04d8b47029a2e1c4838b7f087e10f45c18b79024a11d45c2414d8906304c600882f07b61d0c5bc890527f5026e0ea849726560e140a683db16f20c1423a922d139e3afc1b98b850136164c8e9895f0749053624184c5287a1f645c287430d3e4fec4ee808516fe48b421e8b7881cb12d402b84831662021c365849701ca2d1c4dd8b87096e241c91c8b7f0b561cf43ec87dd0e86432c38993fb023a02145c2922d1cf604945bc858317060f6c2ed40e583aa12d459884832656130c3ec8743029a4fea02ec305139e0dcc02d924f23a5015e02b820101ca021c0fd805d091607d4615405d892e080c0d682e707ee0c1423a8ebf06e6477402e8c9087ef241c63742e78906128c22483db03ea131447582e6835b080c24b843d070a12dc27e8623247216f40d683cd860a0f32173cc35024a30ca101c20305ce14840fa8c2e85cf080c01a81f5032630ba101c43d035a0c141b9922d066605740e7c3e723a506b60fa8c28824317b40d6887480bb0e1425b84fd09b1015e10084a301ca021c1f884bd039e120c0fd805700ba0484714875d0f3a0fdc315934f18ae0c94626412183f6017424184a309760fdc10187d711d6245c64f405d83f6120c15884a30992048489886dd00ba0b9c635883b1041017622483db191e131444987e300ba3152090c4c903f60484173d331091631ea090c1c90a6e048417383db07b231aa173c4830562128c262834703fa1f5c2d5891705cd14de63b8c9308920f0c64e44c983f610fc25d91310dba122c63f44bb851e128c2458c810fe2106c426448b8906128c29b40578946020c61d83d910424df43eb87d9218e1d0c02b84c8839f072410084a301ca021c24181fb039e0754143848b1926324423a81cd07b631ba245c1fb010610fc21e848b0c32048425d830508ea48b41b9814918ad12ee09085f118e5122e62284751871073e0e481fb09060ac4041869f03aa27740e78c93187e0484628824b191e11249f8890518dd073e0ea848303920ac4041843f087a12ec2d881210c2a122c6398305039e48b230ac4070be3092c62545b1993a101c63b44bb9872101c6214201896a1c740728087096a020c10084bb090607ec2d882b3055a2d0459787f3167210fc1258b3c8b6312d459a85b1167e0c9451784a1093e2cf45a09323167116c625a8b350b622ce49988b3308920f0c59e45b1893e14de41087d90e861852100c0e5010e07ec24184b503aa2d0425082010bca2cfa100c69f0402277459c4201887e10f459e84071665039e5ad843d16c1039607380870906039404184b5097607ec59a83d9098e1f8c38b8855165e07f41238b1881cf021c10080e689b3257c91c43cd939e0dec4af935481cf039c25a871c81cf021c0738201890603920e7c37302930ccc2f840e587e2128c26187d90e860ac499a933703f618f402bc057010623e485e93c30072035407280750a6d039e24180e7096a07ec2e881d527a62d02073c4c70fc61c5c25a81d50c360a2c93981fb168102d667f8d05086e3432043c149096a021c0e78249094602d462f824d1acd02d625a8149010e073c12484a30906020c100844501ce1d0c3a587d9105213140418821115629e44058d6d079a02d42904249966207c45a34201839e052424184b509b1073e0438149090612d4124820116fa317c65c84a3039e35cc9bb865d0e821d2c415882912ba1f3c2d8465d81060bdc68141cf9002073c6ad82d91af116c62298d78840309242218439088a16c42518483010619743a087430e9620ac3ec8829098a080440081cf18b619ee3e789628403318465d8d7f0402304c2298d828cbb253c91088011a0916c65bc880116fd09262418083049216c462f862d83e232e22d8c4a309861f643a18083244230dc1cbc1f10ec5021e0a484b5010e16c41cb8b7d18be26046b343978906020c22280e70e821d1c3a187b50fb2023c25184c5094620844558a791ada10dc9918d70811f2cc45bd808f072d16c60438149090612d404186cb0946130c3ec87430b621b6c62f45b18292120c25a808709b31b2c25184c30fb21d0c04180e78db61bf2043c149090612d426c80e716fa07546bd82bf0b62356c4008d7326ee092c04345cda18e20ac4c991f88b6310f41ed8d730c5a0d1a073c4d9071e07240a48483096a020c2218439088a197425181d5070a19ec4008d0518c2360c4d78d7f052648843a087430e96431c41587d91d6e47e498784c50b6216b42e685c901ce092c699467b929e35743a18a828cbb2de42718b7e89b307240a48483096a020c12484a309861f5c3ec90c70e86197468189a718be1c249e4808b01b6136232ec1490906020c25a82490946130c3ec87430fae431c0e49221186e254c4c493fb01ba038426cca3103aa255a176c9ef00d509265be89590d6e1d0c99587d90a850486147885502421e220a4c2490292120c17681fb051e128c26c8c79121a)))) (q (q (ReplayFast.packedGroup 6 0x11465de8a09175d10de251847f12b5109619983ca8813127c2518b7e880f0f643d4882087ef092c69d43cd8a4a360a1dcc2bf0d1a106c196439f81062a121cec3d510ed0e1e1ea847f05e61f9c22b839e8147127c0514323855e2d5217dc61d156d028e21f80a284d3238c22284491b3909266ad8d6319fe21f45e342038946150c9c284371119073e5069430832f3424682842719e904c66bc84231b1503ce6c78d7b24f6343206acd7b0846363204dcd031a1a342415f87ca80af015c25a8131013603cc04180c10492128c0558197057604143a787430e0e432c241868d05fa035445583d9266231746b4811d087e35bc2128d6c832f17ec65b409b832e04c402b84b504d2026c25181cf15122b8c16c80b6839f026c25a80570262065c1348497090602ac06081cf0aee00d41038177129a0bec1b6899b0405026e25a80570262065c1348b31170a047452b8827039e026c3db894316f109a6041820104d230dc633927b18bd09a60558269018219aa134c4a304d218b4910927b0e8233048638e8484d3128c6818d0b0ec622d4742420196b22df493d8b84832f120c0988057096a09a41918b311512126c0cb820086471a7c134894d09360e14241813100ae02ac0418299070e114c19181770aee2acc0068ae1045210fca018ac50d1a1f6415d8743153e03fc3ce82ef010a09cc18983b88647015c09884b506450e1e02b869f04d225342418131096a0c8c100800d15ca3d0c15f8ac50c9e092c57042018d3e253405580c1039e0db42bb868d07ce0804394432394ae030412442698262015c05584b5010609a45988c3718be4884211874118ca431c2298eb718d109a60988057015612d4041832304d2295c56d894108461d0457090c708a62212134c083096a015c098848301560c8c0608387096e114c35b84a3072e0f6c13487410e86431c3ec810509860aec457426989361a7c241826f2442253c15d8d7704d21a3421f8d72872f128c24182fd098a0aec3ec874304dd0e1e995824906da04143a7874303e209ba1b6c2bf0576330a191cab301820e5a137c763244232e20e7c1cf0aed09a61c288f507f104c625a84bd0232015c05581310182128c1588105218e1e24a0281d683a748845d4413180ae12d4060871c824b2da4609876281e72a2452b84a3049a2b6205bc47515ad015e25a84bd00ae046204ac4231225023e0ff82691c21021e15f8d6d0c9e35a499889171ab21f5c137406ba6fa074c9e6405d902e333a02bc05d012a023c2518057010e020c06a8483016e23fc62e8c37184e0f644108325052a0aec17e87d70fb2319c05780ad218e1d0c08180ff01fa023406d857f000a109438d939d00d6112421f855926623182035c8ff057631741ec82fd015a02bc00791cf094620843ec8743010630dc1928c67084a4e743eb90c7020612643ed87110fba1c4c3d5837f08ce087c079812100d63e82090c9b90aaa0e741b584210646137c33c40d5816e317461388bf18d102de251824d03e232da02ec121011e015c043805d02620e1425b890709fa0f2c91c8c610b7a10f406a8c5a80bb048404a808f0946015c0438483053201741c284b7120e13f41e592390b7a035439481250b7e021407f87430e961f64414867b0989017602e8035129a02da101ccb51aca05b46b140b78906080c6ae8d83136602da101c43d03e232d2090c38f012a023c02b81210946120c26187d90e86020c47f8c37184e1c249e482bb00721a3499a8187815a16da090c08f0946120c26187d90e86021c24b93fb010a061c73d8769096e13f491c81210b45061e04781ad010e128c24184c30fb21d0c9fd8085245a432c02b8083030e0db44978202835b128c24184c31376022a0a4d24f00b6455a06ac385092e0f3204ac0d50906023c2518057010e020c04a8149035a317461b8821064a1f5c3ec8c670ef61d0c24c83f7273a10fc2248c610ab20f8c25987f312fa102c9f9830b0c160adc0ff8361140106b60a484a3049a06b46b49323266235b42248d58835b128c126843f1ada064e3ce86892261052624184a30292317463483d9104250bc3eb90c7122e47e420d8c608293120c0e484a3049a35c404584c511564cc46b4843f1e8635b41258d2e812b03540478057010e02540ea8131890604c4633828708ea318421e8c5a82631a7c4a68c6108a210f42038c5a812b03540478057010e07540e4808303260a1c0d6843d012a04c4182837302920e1a098c299090600d40988d651ac6069408e8a2309a600e406d80e5103906b66c08475016d025604a84750299064e25e869f03261be44a6869f092e1ca4182837b081221741c281ac83271a7c0e48407129a02dc125814c816f120c2518d831aba022c05b414d887a35947a18d2c826333fc21e81931a0903560a680d50906023c25184c30fb61c443ec874300ae021c041813118ba30dc1928c6709320fdc9ce84670f3a285431592d51789119e25184c30fb61c44233851287ef1fd412585128263120c25184c30fb61c443ec90cb0fae431c098811d1ade12641fb8d6d091634bc3ce8a150c564b545f9448b9c2235a4233c3e30966102c6a2843087ef1fd41258d6905cf3844697414d83aa0356241808f0946130c3ec87430fae431c0e480570106053430791f91d6e022c47f89fb186d022e3eb90c723f2) (ReplayFast.packedGroup 6 0x17ac4ab8d7b01aa01a4179849c896b12d40eb40e580ae12f437c83bb0906137c085854301ca30043b140e58942120c26287d90e861f5c14a85350e124f2401c80db01c9150e1ea85448a6b21645c144df8942120c224810b09861f5c3ec8743024a0db499a868d09be26ec3b144df9056431c34d8483052a1c249e48aa700ea00e406d84de824b128426187e30e2e1f5c4158543096a14d449981248a8726ec5a345379a8e19cc696452596f222945b6451d99fe19cc68a451396f219cc5c9406b8942120c03584c511d633c226fca410c0113665dd8e9316c913460e48483278620f428e80851aae284c69544bb977e3a4c5b4425784ae2e147498b5884af19cc5b3823d04ad07de085844921de07dc6c788a7177d07de02b810b09064a440fb8e9b170912d6435940483ef4a440fb44b3855e10dea0290d72635082e2f0820a8717024c1c5429387d64cba104c25110bd05ce1498172840b027406841eb852212042518770828b0a9c24c820504120a9c0f541238d420b4421b8e7d028a27b42c1859b024600bc86e449d88721cfa242c48f15750546242815083174a9c0c54401890e100204ac3d90bb900ce019809488d70a2c97f40fb890a03ea0bbc49702ed0db6158836c886f02643d243c9882624ca0cac20f03290e7e05e87f886ef128c26842d981ee203a150c0f5113d0a4e32589fe84d31d8c652408b8352022a106c20f1265035e06b820c8343083c39840938126068211ac2b50dcd073624d895e825f120c0e6411d896e0f2204ac27d0469015e25a808b09be015c52784a30d2e022c08e84df1519015e0458057012a047425a931d0932245426f8a4f153209a415f84831be21f54998812e84d3022c26f8057012a126448a84b5149e128c54c931d090613143eb8917001a120c25184c50fae20ac150411d849a047426f809501162a5c23a8a8a849b137c04a869f129a003425a8057012a125c48a931d023a137c241808b0106179c3eb87d910561d0c149824d280e311c1348c76849b025402b931d04990a8654c940715290a4e5968b3304d32414384411d823a0d0401a84df11a6025208ec2cb0116144c08e87d92196137c2418a95152e1e4c1cf411d812a015c24b891505961f6c38887d7105610f428984df096a022c08e824d280e2a62126c4df01162a5208ecb41167a18c424e4009a4160022072cc0101c9022e04a811d0116137c04184b504d20a4c28982a1049a10fc21b85250d9e2bea150cb130ece2be2045c4df00ae025414982690a26047424c89150906128c2ff82bf2662003432787d501150a4e26f84830a26025408e8293266248b40068475010a4fec3a187d928062c4a149c095092e137c13484830a2604742518057122a4cc4916808527f61d043a187d90986003421f85cd1629022e24184a3098a1f643a187ff011636ca126d331001904be327800c823b09a404a80570106137c097811d156a2bbc241803509460934573829315e60a8457886cf11a50a8624b8914852700d415f864f11a5047604a84df04d2015c097931d15e21d9c57384970906128c235858d023a003421a881d104e021486387b7070a453c3b48e1109861c0456385cd06ee2bca097c29300ae095426f8513025e07e453f412f80ae095409741ad8d661032097c0950932015c150826909be020c97d82d9122a15bc13484df00ae12cc224812f035a2a02259c1f914f90b6655f84490c8a150a14ccfcd00050a4e13484a305b104be097855b05be409a134c05704aa137c25a81f9149906964928b5481c711241ed849f102a153204ac09501c6137c547412b8946120c26187d7218e1932075d0f91825037625183c1116a0a7423e81a51bae288c75b91f901ba038430084d281c7038c04a805705aa03ac089812b14be080e14a84fa8257015c089809501c603ac54c812b052a09a2095ca8b052a110c27d40eb80ae020c0898a8481c712d404a84df149d025602b84df012a07e412a8a76812b03ac04180e30256128c26f809515821ab455f40e381c604ac07584df00ae020c101829305320334006843909f50a66041805709be038c075812b04060a4c32f826989f6488421c874113a20032101cac1023a207441387b72862003406689d1158504ae04184b509be03ac5328127a4f6294a075c4df0a2603ac09380570526128c25e842309f6488412690bb0e821d0c57c87d9093604ac101412780ae12d40418abf088a150c093852481d7144c26f84b5010614da071c51300ae12d404180e30886111421c8b911a26136425d826881c7038c28984df096a020c14c84b3094613ec55f80eb158112ce04a8a5281c7137c2598083096a11f452c8ab50532038a27dc47d01c7038c24544b380ae144c23e84df096a020c27d8559058e1b8409584b309361b5c6f880a50c563f3c85f920d094612fc3ed87110a4a17e43e4455988fa4fac29b84c30fb21d0c9108543835a2b0a29bca530846298a27dc00d09f61b8409388bc89f713eca1887d70fb220ac3a19221157e501c56144fb893e294c53184fb07b61cb43ec92fc8a4b294c21b8ab6836714940d98fc28a4b1e8c810451384b2015a26fc11300ad13664a58d1289932e245ca88bf1691022e600808a8977128c910824d0e86365c24d812b08d236aa245c4a31392130a233cd2b267633ea229d29324a9)) (q (ReplayFast.packedGroup 6 0x15c21181eb03ee356c25b81451a5a109c0908d5c83ef03b415d8423052a015c251800f0056120c45380a30f1e4dec3db80ab03ee16bc27e8eed0672084c4108d9083ef20842d78d9283d70a542518483125a32d415888a70f161fc49f8937b0e8627d20cac195102e1b3c6ae41959ac6028c6d1405d80ba32d2076c113001e065400780ed02161d8c0fa8b7881db003c0768423001e00ac02b81eb03ee042c5bc41f780ae0a9c21182950906435416b93f101461e243c5878f010a1ddc3d987b702162e2c5b68b8d09320f8c0ff897d081616bc17885eb17120f644108457255a08520f5c10b028a2e2a0cac10b172103b60858b79169212cc5c94075856e0ac469b400f8056015c97481130906003c03a80ed041e01a40ca843d05764cd407881f5047a34da076c0750946003c015848300ae022c0768cbf137e342415d83db05fa098426284b7015e02b46bb87d70fb2431c08182411b16051469b8e111afe04868f3865b10d21fb2076c1d700ea128c007802b090603b421e844303ea338467383db0fe613143858cb281db1e1403ac00f00ea042c5c14075801e042c42c400f89061124007820f00d2065403a80e3084e0aec52281f5047a34e2071c10b03ea12e203ac2cb0fba1c4c3d584490906015c03a842705761a340fa83db0aaa08f44ba85af1a5e26e42c191f31a620b140fb836a80eb0b2c3ed8711021607d411e854d16d5003e22484bd0216003c37d80750f0a038c3b1895304f6342a071c4830892128c26187d9219643bc4b1908080eb11244a187d9219601d45ac90ef170901d603581d6801f1124015848300ae0a9c07680e30946130c3ee87db0f561c4c3888785001e1d8c0cb82bb07b61554340868d0b5e17ac0558d011372160c36086bb08be126468182f306d60c844c18f66801f112407680e30f0a120c25184c30fb61c443ee87130f561f643a187d700ae0a9c2118709279200e406d83db0aaa16bc0f582bb0d1a4cd403a80af001e1a0433f85eb0bde17dc31b81211ace269c1bf86b88243126436085831371003e03a80db007225d4697857f001e0dfc09041eb925232a415b8a210651038e076810b0892120c0f587d90fb61f8c3a187110e2e06944ac8b6b0aaa038c3408b7f0bd6276a0f5c4491285069641e81f5168903b602b82a7089200ac24181a50946130c3ec87dd0e5a1eac38980ed03d61d8c4a982bb07b6155434685af028a340468189b905e6160c1b5832103ee34144bb901b13060f7c22f926907f907de24182bb0d1a02b405793350946130c3ed87110fba1eac3ec87430fae03a4210807283d7120c22484a309861f6c38887dd0e261eac3ec87430fae087c02b84230e124f2401c80db0b5e051465c8d67134e0f6c15d808906fe0e5c99a80af0afe003c090c12125a103b62418449094603b426141a580ae00ac08581a516b2108c0a28b7c834b075c0158057084605140cec1f5169901ae3f187170fb2432c8778323280900ae089810b005601ac6b287f7172901ae25e86f90056015c08584a100d635845c8828f03d636a41dd873b1b2d01ae015805700d6042c0cf81c9006a120c0ce82bf0c9e06940fb801f0a6e056499d8d5d13ba4de20fbc48303ee056431988ab285d07de2418d2d12f634f440883d9057e193c2508647098a18cc3eb8d3f122e35020d2c057021606740cf803509060b2427b8e9b1dfa058c3c4816902ce0f643ca92a9034a480428e82bf280a275c4b141a59ab24a44687419d890614944ef851280d7044c015806b1aca07d4668406b805601ac66681f51ac101ae015910f097a1be4241805700d6193c106819d077606944cc8cff0012358a0d2c4830ce607d4667419d8906067460081f51155067665a8281198901ae25e86f90056120c02b810b09920eec289402b822601ac0858483005636345de83db09461314076c7e30e2e4ea2015c4bd0df201ac02b802b011611241ed8555033a131c3ec87db0fc61d0c3888717034a07dc41e8681139a17ac10480ed1b1d08260cf82a7003e1f846b886bd0932255c6bd825105e60e8a0fbcd3b056207f4a028bef04a233f20d2c4490056015c03583db033a131c3f187170fb2432c3a187d70aaa12f437c803509ee277c2b781f71e8e13447f18d0c833b015c0858b87098e1f8c38b81fd107a2ca427b8b7680d7044c03541638942120c4fe41258942120c229406b8942015c01581c9090601ac1ed84c50fae1f643f190c70e861c5c072942f1d3604949d4882b00ae431c4228e9b276626ac48b84111aee094409fd2211a1104968fc84831a6e262c0ce40e58942120c08584c50fc61c5c0108b8280d7128402b802b0216120c22483db0aaa0cac25f87d70fb21f8c41590cb0e2e01ac0fb80e5057e3a6ca038a4508ce08246a740e58906095c02b406b897a1be402b909d0ade04fc0b1402b822600ac26f802b01ca1124085806b1986363c4e6827b170d01ae0eb886b090610dc34884a3034900ae07284830056042c03589b3197d01ae29a83db00d500ae25084830892130c3eb802b02161d8c3ef81248057112424184a109861f8c38b87d921964a44877802b19810396072849d09bf36340fa8cf2893b015c25e86f90776039404a82a70906112426387d90fba1f8c3a187130e2e042c25a8cc31ae22e1c1b682fd1372160c89486bb0932) (q (ReplayFast.packedGroup 6 0x3a9441790fd23da1afa004c00101aa048403584a300ae017400784830182034404e809b01ba0afc00441218fee01aa072c483057e193c85884a31a7234bc699885f0c4d03766c78d3b21de0adc05840d5800201ac02b805d033e0b2411e87f7027e03cc06a8d03088a049206ac48313ae04c2000c05700ba4ba402b805d033e007c153800f097a035406e86f90002026c82e90b504a20304071d1e9103e0dea04dc06b00ba003c06087f723da065a000c0dd01aa01ac02b805d0906079c00080ab0fee026a06ec0d500ae0a9c035805d001e12f424c84f90df244a42ca846301ba1fdc998819681ab015c02e819f003e01ac21187f701c6359c06a82bf0349038e007805700ba0a9c25e84990df244a435e859b0b2a182c23180c1147903760cf82c909ee05a48a4897303c901ae089805700ba4ba402b805d021601ac5c1828f177a0acc06e80e309b24a82071c06b021603745dd8b83177a1284147800f24f62e9c23a94451739037602b805d021601ac5de819f003e2e7403583d901c901ae02b805d25d2015c02e810b00d6038c5c280dd16b20a8c5c3823d16d642c487e882e81c7015c02e810b01ba01ac5ac84bd0246079c9958b8716d642c441987b709f226145be406b80ae0174974806b01ba015c02e810b09060484151823d01c620f45bb867316e9038e3c4878b105643f425d90b116e9037608580dd01c6083c10080dd0216038c5c2800f0d9e4cc45bf40e380ae017497480dd0216038c2118b7c81c7015c02e810b01ba2e1c995819f003e2dec15384bd09321be4894859b0b2a118c41087d7105642c45b582c909ee05a458f81e5103e1fa206ec05d00ae4ba4035842300ae0174085819f0906037407182c9027f081c06080d103c6059c0c240e3852a23cc5178bbf0e6e2dd206ecbab0ce62ea2035c05700ba4ba402b805d0216120c034c0c113be034447982e080bb044c071806b09460174007805702d626fc06e8d8b053a511413d8d6d013a48b46bb927b087201a468440dd82d6017406e8d8d00d6038c15d800f0946120c02b85af1ada20841ec87d70fb20bf48638743015647b46bf8e111a6e051411e813f1aed037602e816b137e038c035800f00ae22fc6b6809d0b5e48b46c580dd1aed05ae0fa80e2823f0a546bb84fb24424ddc4e8874081c7003c035805d00ae1d8c08f8cd901f6038a08fc09d0b5e48b4678927b19c103ee15881a481c7044c65f406b82260174085853480bb044c24180e3023e0834a0187d90e8601ac3b182bb087e4cd4074868d015a02bc0558a45084e0f2402b805d01a2021404e93c301f608f435f40fb89060834a0187d90e8602149e187db0e221f743d587b30fae10fc3b1805702d608f469789751a620f641bf807301f618bc31a84dd05ea0e820b5c14523e609440b58beb17aa3de208fc0e300d61d8c15d800f0906047c0fa8d052662340c222842d0d19047e15d8483082610fca01868d0fb202ac3a180d1010a4f0c0cb81f3048e2f7a071c11300d61d8c08581d701c62d62035c11300d6003c02e811f0576003c21184a30906015c3fb80b121de07ac0d281f7013a48b42d78d7883ef359c9988d68834b128c24183d91042069417e41eb890610fca01868d034b1f64055874305ed047e3fb81130846015c65c93311976109c3678ca9028a3302058c81d104e431c38a810504321c22035c113001e042c211806b005602c4007810b084601ac0159331111d01ae211805d02160a542418057087e01aca0185af0fae1f643ed87e30ef61d0c38887170e124f2406f80db034a06545be8b7b028a02241bf8b6b03fe18e415a867f0cfa089c2a985ef023d06965a38b4d028a06920cac2af014503b65a787f3169901ae241810b28061b3c0358b8480bb044c02e408787b22d2a02ec00f090612f437c805d010e1d8c076820d03ea343468289bb2662111468140ed8ec60db408083410906015c21f864f28061a3499a87d90fc602bc05680e90e861c5c25a8195139a34341dd87d31ae235ec1ec80fb05da3eb2043c05d06da003c0768867010e03549988d82810f01741b680ed10ce108c007805703d64c4445f882f010e432c04e922d0b5e43bc09840878946120c0438d6683d732ec9988cb881db01741b684bd0df2120c02b843f03ee193c3678d8f077642041ec8d7081d7042c0fa8b5880bb03ac3b1810b090607d402e40eb81da07ac10a80ea81db07ac07680eb82162d1c5c38b8501d643ba076c00f03d628bc211810b01da4cc45d441f7852a120c05141eb83ee08540f582bd04110856085886a83ef108c02b84bd0df20eec00781f7021600ac10981f5117e2dea109cbb326622eaa104c10b168d07de14a84830c9e028c0f5c10b170d0656241843f0c9e29146c740098906015c327800926623aec23481312546099a004cd81135e0022090cb670ce62da2076c48301da2e1c5a386b116fd03b614a848310d628bc0518bb080bb1d8c5c38b59057a193c106402b969a4cc45a7400f80ae00ac974800f00ba33340fa81131ac10176076800f0242044c02e876303ae26646b18cff04f610fc034405d894600d424182950846017415d819503d6358c6ad9445129a35620f5c423094600d445388170f1e367c3db8821129a3662090c11301da003c09081d719fe01a4213823d1a590486076800f0056) (ReplayFast.packedGroup 6 0x2a9c13d40d584a603ca04dc02b00ae000402e80090946070c0358d7110421f643a1825312ad01ae015800f00ba0024251848300d6026c26180d50e820f646b394312442083468040d5905627442e6930f0b6632ea04dc7d70fb220ac3a1930f0b6609ba035c4a3090613143eb90c713a201aa015c001001e017400484a30906015c1f893310056092c05d84c500ea0a7404d874f219620fa04dc4a3288a026a05dc7d70fb2431c865939b126e026e17381f68057070c015409583ee3d0c697407587b235ba007c05d0012128c2418075012a003c209820d115613143ec87432196253c40589371af20984685400f80ba22ac00484a300ba01d404a809b218e120c26287d90e8609bc15d810301ba003c35f4095817601d402e8009094600042418057038635ec6b2809504c234341e4823d079902ee03a805d0012038c05d8413041a0354234824921960f5440540d58946120c26287d90e86300413740bb81c61b0c03a805d0012128c00080d50136431c41591f904961afc05d83d50a6635743a68d5a8137120c3eb809b14f2130a071c009057e017425180010906015c15388ab098a191c06a87d70c5612c44d588471ba6194c19d8a3e81ab017400484a3090613143eb90c700d501d602e8009094600042418075115613143ec90cb01aa038c0728937115a35c2072c8ad1b1d038e004805d000222ac2518483098a1f5c8638075001e360406e8e111a71003e2518483115613143ec90cb126e32dc4cf800f04f50376125800081ab128c24184c50fae431c48b806b80d647e204dc4830fae026c26240bf857e1f5c3ec90c710560414081930f01561afc2d5900f249e19d204dc62707aa358a03ac4a30906015c0e183c306da22ac26287d7218e040c0358d831c220fda035c4a3090613143ec87430fae20ac988942f0ec624a465d841b27921c2407480df025501a614983f880bb1fdc004404d896e027424b936702ee1da42cb8577039648e42de85ed0bd209fc88e402b854e45bc3088499081a102c18683e70716052200fc305126245d41da8ebf0c0e04ca004c05700120304102805702160024974801f26562e1c060848316f6034404288210fae1f64415874309a61c2407f8b8516b2097c4ef825125e900860cf805c803f015c00480c1040a007c00480c100ae4ba40858021005647b49f7402b89060304068808527861d2c41487430fb20a3c02b819f02161314261802b03de1a6480e930d00d649ec1f985832862021c22d90c107224a8c75d8b988057120c02b92e900d1008600f805700124ba408584830042115c25088cf17422e541ce87d90e861ecc9e1922102a202147478b688043015c004810b01ba007c9748483098a1f643f187170056013401084ba809b1f643a1807503a500ae24180570216037426292e913be0a3c3f1871711e60b5a00fc05700120304102805700124ba4085800107e2007c24f84a127de084c3f583c304a62ddc5df8b69009a115200fc05700120304974810b0906034404293c30e861f64262801f03de00ac21a408790422d72015c3d90b9221245d0401f8906015c974810b00d1002602b810b000200242d7801f0056094c100402b80ae042c00485af003e2e1414e809d2802120c9169367017e2de42c18b7f08121abc21e86d8803f015c004801f0b5e042c01580d4803f015c004809d280216bc085922d26ce02fc2c1801f093e07d41c4401f8906035498688270f6e13140fa86ea8013042c000848300122d1c5bd801f170a0f642c58937103a2094413882b0f6a1edc6098b87010e2df41c38b79143e2dfc20489bc810f00240858b4716f6007c5c28937103a20ac6098b87053a0004a2288ad0811007e02b810b0002070c45f8b868013042c004801f0057067493d81d6803f002408583f1003e021c24f81f50055021e0858009051e07d4a228b4a803f120c02680dd0f161f64262849f0942007c043885503ad021e1f881f501da2d12004c10b01aa015c085800103860024250801f83ea2d5a004c0570216026c00081c30012120c04340098fb200243a1849f119e0834910801e81bb0f644b74009801207d45a5400987b2002204dc10b013603560fa8b548137015c0858001038621ac24183c327de04e4043c4c503ea021a03ac7e30e2e015c085927b10aa2dbc27b81fd164501aea228b96809b015c865804d04cd017615386110fc21032026d01d202e387200fc0eb0ec5003e6ac843d1ad10026435828f0906389426240018906015c02e806b0946000400492e9018203440898085013a003c11e825123d216ac3a293c30e8220ac987801e801f015c02e80c101a20274089800100d6003c03a804d1ada0694684404d80d60004089800f00ea219a007c057001e017406080d10132044c9748093000201ac0cf82c903c6059c016820702420374684401f83fa3082004c11300ae0174974800900ae01740cf801f054e0004035800f097a1be406080d1010a026c026905d04a242d4071404d81aa03946848d19009a34a2072c4830e121d0c3c5885501bb047c6c640d59a6e352c07d8cf881370a9c24c91290d7a166c2ca860b147a0502004c05713be0172000c11300ae0174974800100d6128c02b805d02420304068809d0daa015c02e800904a2035400780c123d216ac068809d05460004090806b01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12f4560878d1c2238a455841318012015c04481310b3e0a9c0d380ed0002067c44e8abf0906500c3ec874321864f0a098c0ed000203ac006849f156e20843f1871703fa20f4091ca6d048e2ac2076c009000200645594089801200040a980ec803f10fc570400181f6022409180571cca0064000889d093e007c1928131045607d455141318032000402b889d039e07d455241238032000402b801f03863994302408981f600640008057113a007c0e1808904560092044c0190002015c44e801f0386127c04441218872080a08fc32514b503561258ac881132b8c1928ad8804b2b8c0e78ada803f002402b80ed01aa009411180d500ae006400f8ae1090603ac006802501361f8c38b8855003e022206ac057003e2274580891f01471d0c3a64089828a2b4200fc00900ae009400f80eb001a022414580fb0906028c0a28e650b8d022600f80fb004a0224111805681130064075800d087e007c07d80250906026c02b87d70fb21f6c3a18711028a2b1431c867d0bee006456c84830e1202249e480db01be03ac00680d51cca2a7a06ac77b087e00641bf80d503fe18e411a85ef0cf9007e00480e3087e1cf43f18717023e015ca0282af01f6399400f411f81c60064241820f28061f643a180e481f7002407640f3848e29c2076c01922a903ae020805681cb250456d40d5828a2b1205dc49f090202ea012c02500321d6a012c0d50032000401280570082003436780dd83ea2aaa05dc0bb0985035601280190002015c020800d00e71b3c570402580ae00640008b1300e639942418019000201040068025051606545564073803200045898025003200042418041001a0a2c05182b1012900ce20e8780804b00640008ae28033002402b80731cca01cc02b8041053e49243ce85c300321f940bf80330049026e24f94030faa131200cc19f053e0b1c35084b70fde1e742e180c90fca055c48882850032076c2ce82ea80e7002407280dd02a60b1c04d86e10ec6035402b8255113a245425b847b09321b5c315824f00e607cc58e40738d2a1cf43ed87110fba1eac3ec87430fae0aec346933515722adc55f8851015e02b4074807281cb039404d40dd81360374072c1c300ad0376086800901ba038e44e805681bb127c06a809b122a126400f80dd10a61f643a1922114b90376035820304aa07cc53b40d581361b841dd824c8137043404d40bf856a089204dc057013602fc0048041001a1d8c367800904b22aaa05fc09b0012015c020800d017e03541278a5281ab002412c8094817f002402b8041001a0aec05f80b504b20a74004800d093e511443f8af904f613ac23a8a0e817f09640e786cf053a127ca22800910fe2be4580827b017711d427540b5890207a204dc00914ca015c12c800900820034589842704862b4a04aca650d9e298a03ac10d14a501ae2098a0680bb05ec20d8f731fe606047f7402b8e1a2c52010cb1504522b5200fcaab15fe2a92007c5990b261daa004c1130003015c00780c1040a015c00780c125d2007c02e80090946120c25e80010dee1b5401080d123da02140158075012a2672015c00900ba003c02b801f000212f497486f709461b5401080c101a202141a0819f02c60b2404d402180ae067c4558163004209ac6bc8d6f1ac6062c22182f320b1000602b8001001e0304974801f00ba0024251848313be00ac1a080d1010a47b404d809500d6130a04dc009001e015c974801f00ba128c0008483098a01ae129806a812b0f6453c406b8946120c3eb87d90e861c2467a82b9016900ae0158253000100ae00484a30906017402b8001001e22ac26287d90e861f5c4ef82a725d2007c0cf81c9129e255c15f864702c618ac13a802b04c233d415c8d050ca6374c4d5833b02e500ae3ec87430fae431c24189a71ace340c38493c901b602345184021833e128c24184c502c627a43ec401f80ae003c02e80090946120c97480c101a2021404e801f0d4e0a742698a230da9007e02b800f0182034404e800125d2017400484a3003e1b546b78253057e0694685401f80ae003c06080d1013a0004974805d0012277c129801f1ae2343469d82b70349007e02b800f13be030400f80d1013a0fc402e800909460254410800900ba007c1f88057001e277c06080d1013a025400082a722de160c3088085033e128c3eb90c710564a4c42281df080e0bc416e401f80ae003c060820500ae000400792e9033e017400484a3090622ac01084c50daa1f5c3ec81631d36431c48b826b21fa4e6a007c05d0012128c24180570116003c1c7801f005601ac262809b057602744f2874f219620e204dc76324f632e2015c00900ba00ac00f8057001e16bc034809d090633049f082bb13c21a32015c0570002003c00f838f00ba00242518483011600ac03584c509861b4c10683db1ab649ec67f406b853a1a6425187d70fb2431c3a1826f201a134c15d8039154e040c0c38104805716bc2518d791ac6258c13082531a15007e02b800f013a01740048001250a007c01a894d009a00ac6b28d8f1b06330c4e6843d04f500ae2518483049602fc26284c3029a0f6c6ae400f80ba002425180010906003c015809b00d6035450f80bb0986208453c40bb8002003c015800900ba026c03580d50496287c3eb87d90176431c3a1939b04de1a6414e84850576) (ReplayFast.packedGroup 6 0x120c04d8063016501ae010806b0145007e004801f04b2039401080a3087e007c01280570082000405984830106167c88b810d010a1c243a0882b0b9a1142041c01f0042028c21f8057004a02cc0cf82c3021a020a072c243003d020e3ea816314c5007e00480e50106008400f8057014610fc21c821d0236120c5659285043a12840128ac910420f643eb93cd0b9a16ac89c8a5482370874568401f803e020c072802500ae028c07684990c22046c15080d70815046e5628f4314ad039600480e482031d0416940e584960084051843f00ae020c00f806b011612641598025033e0a9c24182c9000212f437c87d50d7a44a41a3860b13c61c3a00fc021003e028a041c00901060094084800114cd020e01080010202015c0518439160a022c04140b380022c52010c0090042046c012800100ae028c020819f0e7a1f5c41580b302420b0c057929301c90486051873d0fae20ac09080b381461cf43eb882b218e015c0208001016602bc6ab8e1101c902ce051873d0fc61c5c05940af804a227414f82e30e7901ce0008b1680c7018c159883a80c701cc5714021804202bc0318021015e028c250848309861f5c41581218f420f4c56240af804a0084057805701460a9c0cf84830e7a1f643a18709010a04ac1258057004a028c39e87d7033e0a9c1648499000212f437c86bd2252182c387816903da048466d810914c50486012810914ad008605781210002028c39e87e30e2e02cc98e8021021a299a059c0010c3e02ca090c025090602bc02b80a3054e067c39e87d90e861c2404281210257445ca0084c10b2a192405081690b821f92090c0570116028c02b80250212020a072c10d0b0102be24180af01ca0a2c44b40e5890602bc25084c30fb21d0c08d80e500c709640128057033e120c25084c30fae0b0c949810d00c5046e12180ef8c260092057c0af0145038e1c2922a816b00949e6914326f902b67a18ac48107127c012800115ca299c43d8afd051611fc50b937d15aa07f405586291501009605680b5094200940418009153e2ab42ab812e810702d425080250002028c0048083153e015c3af808b154604e441040a38012038a041c0250106054c00480a3154902d6000802500122aba012c0ad0049022e00084bd038d0096041808b02a602d407781f50d4e00242418057113a00940048057113a26ec21e80b681df02d404582bd0012015c44e84830c9e020c0a981f50012015c5718ae1250a03b60048057113a028c56d40b5801203b2059c00100122b92045c1f5011502be0008b050147028c91040ad821a020a045c00100120e0c041c0090105022644e849f14c629740e783c114a61e8411f8a54810702240008a6727d6294445f8dd714b620cc3db808b14a6020c106943114ba26c453280bb0596185c1828a588117038c00093eb011229445338dd710661edc41790cb117e296ca188a5d01162994240829718020f6c1728a588117022400093eb14a2299c6eb88330f6e50c452e88bf14b60af40008a6700ae4a14241864f14c5022604581a10576083404484830c9e093c12981f515c1022604483f103420aec106820f0946000444580ad162e12040578327016a10f458a8e3115e502be000823315f902b60418001047a26c456a8afd10f603c44664089810606a410681a1094602247a188bf1bae16cc41788331d4a1d543db80ef1d6e50c40568af510da2b2c0578241160502260d082bb041a00044458b0508fa10e499a80f115aa0224057827b162d02be0418001097a08e433840898002083423e81a1057610e499a80f115aa07d411c8088811702cc04580e30906000455782bf10961d8c3278aab00ae02bc5568297039e288c55284d3201a021406f80db245a04ac21e8aa0815f1d8c94281211549022e05984a30576022c08d8dd70b6620cc7528755020a02bc07188330f6e214425180e928622ae402b84830a5a193c5609285157d046e071808b0166046c0998481052e1a6c15d84a31bae16cc0b6882f1d4a1c1409841338002265441788330e861edca188b030906300438489051269046e24184a31bae20cc2d98ea5105e1d0c34d89bb082a1e0c1be80570936167c16983b6811702cc0008ac301162c5c07180011116073c582827b087a03ae23a8af28117038c24180570b3e022c000888b05760e3c14a8121160a4a144e78b150ae2500c346933509161f6405680df000a1d0c393809101fd02ce25180b301d61d8c1928aa281d7128c05980fb090203ac00680010116046c16088651bae3a944178131877203bc0568240823702cc25188bf01f7000457e8325158503b60fa8088816703ac00684a3000203b4557884b15461eb434d82bf104211fc17e8647068e1f5c31d863f0b5a431c2e691f901de03a420f9253070202cc39784d50a02162417c808d080d03b607680eb001a03ec08d81f50112268c98e8131117e26ec21c8af482634c740008ac302422c1208dc001162a22fc57c40ed81d6003400080ed155e1eb408d40fb80022c5c45f8afa81db120c15d80ed01d6003421380010c9e090c56a40ed8cde03ac006800106da0224076847f0c9e2582076c2fb15f902260008ae515b222fc54f4019a70e295a000c0010112020c73280fa8003002402b8089003200047328a528033227424f80010262120c07680890032)) (q (ReplayFast.packedGroup 6 0x38c3258886806f024404e80690226034402b80368123027406880c10226094400040799fa6509201bc09d021601e424b922d0aee451401b820702ee26a40ca809b020101e605e89a500f602a414e848f0182047c0858179013a02e405580d300f202440e081010b061942069c10b02f2030408f82bb00f602a404e8385076a0ecc2c1859d0b2e117c22e88d901563adc70a810110260602048c10b02f2075408f82bb013a01ec0548385096e1a8403c81c10a3e06e41d582670e9e38540c088f507d217b418a4079830e01ec054829d091e047c15d869903520e3c0b68fd3229a01a40698181009a129c1f08e1502761d3c3a9812b0e861e043ba80fd01fe01e407080910e4e1dcc2b68575033605540ec4135859a0d84980402787c6125434f84ab12a20dbc0c684790af604d43b58463004e151c80840018002071203dc00100f5071e00088d4834f000496041a580022b3a0d0c0011861067600083dc832f00046a14195800234d20c5c0011749061e0008d74830b00046464181800235f20bfc001171d05e60008b8082e70004530416d800226da0b5c0011ad505a60008d5e82cf00046c241638002341a0a9c001152505460008c52829b000464b414980022cea0a2c00118f905060008c62827f000464a413980023062099c001179904c60008b24825f00045f6412b80022fe2092c00114f504860008b0e823f000465e411b8002369a080c0011b1103ee0008b1081df000464c40ed80023652075c0011b49039e0008aec81cb000468840bb8002332a05bc00118e1022604490cc816b1f1c41787a70c562242027c2b3009d02ce0cf92ed21e502c60548ae2815f145480140a9800204546c3409b80022e047a18d7c812b125437484ce80ef1a8c35280a0809b000402b810b197a01dc026800103e2318a026c001197a2e040268001057635f40008d0700f6361c6c284a7091e02c4877404d800232f46be8b811a0e092c69a800101e20aec253807b1b0e1a6414a936b1c22023ca0e8d750e9e1d440cc80df009a432c3be822522c235aa03bc00100ae042c5c08cbd1afa129c03d8d87091e341c14a8d890b66375c9af816d136a20bc6b58c630b06432c5e393671ae9015e0008095022a01ec08580571b7e2edc125896b1aa5015e000810b022a01dc02b8d2116c625ac67b405780ee0454085805701364ba40008e53000207ec0388b3a8137042c08a8077013600040d48e53015201c6247807081530004116407784960252038c2910d324ea49f881ab06b21e243c585850b161d0c80680df042201c403b80910e4e07d437f409b8002163a02bc001022a01ec04a80571b7e371c0858bb7049602a202bc001022a042c02b8d2703f6026c0fa8c4104d213dc0fe8be480af000408a809502164d84125927903f602cc060805706ee02bc98786c70b5602d489b826b0c8502d60008c530c82323202bc00100ae2eb2059c00126c202cc1bb80af03ea1b1c6728641196102ce0008bad17723be45a840af8002161c6e040a9800234944598d52813700046908b631e8633da04ac1fb0002026c05980010136025404581151b8a042c5da896b03ea35447148cea8137000404a808b0136045464b8dc703ea4ba4676409b8136025408a810b000243bc414871703ea4ea459d8bb925d22d4204dc0010136000404580b5000202bc000811501520ac42539381014502d608a8d24815f045469040a38562123c14793a90c421fc204ac0010116025405180af016704546de40af81160254051810b000204545da8c9512d607d46a88ceb1d361e249d440a38002336c05181151b7d028e1598a2e812b0254000809b822a348a04ac00101160acc08a8d2112ca349431884a5258a237c41788330e861d54054829d091e0acc49f832c8117000408a807a811326b41d84087881e05e40438a3706b64152043c367278d020e0418c170bea2f8a041c5f30bf22fa203ac001155207d456f4073895a11e2035c4a70d32121c534406380022af202bcbb9043a2dc2020c43b230e1002015c00103ea2aa2012c6c5005500860008d4c803f0004554400995be000601281090002002412791548003002403580630042007c01280570146010414f849f0002043405790fd247a039c3ec8475010d01ae0318001053a028c24f8021003e2acc097944507b62adc23a8ab480c7018c24180210002028c00f8ac1263a2afc32782bf00e9018e000802500ae067c2418021003e2acc560808b156e0f6428693cd14a616ac167913c8043007c03180211571018e00f80010906128426187d71056028c3d08ab100ae00940848a53004a0b240cf8124804310e40514001803e0004561401f8012018c00f802100d601cc051843d00ae19bc0128083021a025491e8a5908ea022204ac483087a10e45818af114ca1734080922c8107120c051849f0106179405b80ec8107028c125860880e7007c03580730146127c02b802501de48f4086811e80e7120c02b8073021a009457d871914c901ce051848315c62bec30480250592015c0cf83d9016a0424532406b80e601ac01080a3087a007c00080eb0cbd01ce00f807280d7007c051849f01f601ca031c063003e0084012805700d6028c21f8b13247a028c086809480d7028c21f80b280c70084051843f00d6007c05180b301062c4c03180ba8107) (q (ReplayFast.packedGroup 6 0x4540a2407d83d20622009c01305b501ae49e91f517aa44b2020ca5d022a062a002c4a7091e0ac414886992516010403583e10876207441380e103da431c55387151c1a0414269807d000a0e4c93f404180824a720c2c14102a206144b5814883c313f40f041ff82da069483b41f78a32499a0f8c997001107be2f585f90be62acc06980b083db1bb426d41e983d2303c85141eb83b2261a0f4c419082e40020f3ca7103e62a7a0f1c32f12a9039625280e4833b0d040ce40b786be02da0efc447016d07761ad80b683b70d9405b41d9888202da0ebc353016d07561a780b683a70d3405b41cf869602da0e6c349016d072e1a280b6838b0d0c05b41bf86d202da0dac367016d069e1b180b6834b155405b408f856e023a05dd2a70175009e36f802680af0b5402b41a1893227e2069c0d302c1066e97c8160832f151c0e6419185920772066c6e3019904661ab80b6819b042c0c880cd023106469918001019a033a0b8c24b04b605c20c6c11700110626839906d1fee10cc0c3c41b0019060629f889482ff0fb41b8417d87da0f143ab406180c206d2043c08706f602da0b9c0b70ade021a0b6c3d7016d05a693388f70acd058603d8008827305f424a8008826700040044025804a0032086c379026602da07fc497091e0a743a190cb0cea03fc758846f0b7102de08480b70219049621d848f053a17cc94e83e11046209c3df871507fa03fc17888ba821b04940b44109822e007a07dc385095a170c3ce815b079e03243bf40e787c6404a05bc0b7022a44440fd80e7016e03ec08a8af281f702dc44c80fb02721e2c0b0810d1516067c0fe8a7302122ad428290ea821302dc42a8108827304e40b0caf125d231d209cc139021b4ba408680b68273432c05b88d711da2b9a04cc09b1cf602646e740eb870a1a7c80a859f054e03ac73d40e783fa039a075d211013e101407640e781ce29cc05b813901d6039c52c80fb821e02da075c0e701d603ec88892a502c103ae0ac80ea82c30b2411d816102da1e2441581ed0f4e09f477a40e7822a02de073800103f602da0b6c90b25220a3461c415389520afc41586c7280e18ac448800c81d72bbc08a80ea827304540fe825b14e5049608b811515ad048622f942881af035c144410d822a4362084c11501f6042488881fd14e64a9494f85c315e5042608a8a5881f72b1c08a819680c72b1456d8ae311822aca015c9cf060a3afc2c1802f0e71007e0898009826e093c00481a7026d002609b800904860692004c00903e609540924009803e087c0858173001200ac3788255024a07e490981528057007c16181210dc203ec9a5824f00c50026086800902720424015410d821a04e209ed22121fe0ffa09cc259023104b6096846b21d2215209bc10b023104ce0998139026e04f47cc4083810605b460f417d892a01ea0b6c6a7010630542fe8be680e7124c1c2807282c7058ca118c1082c716342c58bc882ab0c5c9ca84f4828f1244938411f8b32239a085c10f00eb042c084810d00e900de14e811f006d050e0fa8280806f12a434d8036827b04e41a68fae827304cc09b836306963e6a09bc36706ca270a099c351272e0da41a9906082630b34523412f892a28ea08fc4a926bd046e3338021216d040e08a800081db4b8418c88071135039631882b31069036609b870e81a7125432c404b809607f40fc8140819f033c0a081f50341033e0f881fb023d02ee9ca890e806f162c01b40a9821e293a04ec385095a20b402d83ce8137124c3e08dcc81334f8c8b4882c8127124c908409197fa2f7c93d8bf480db001c036828304e200bc2c18b2080f303dc236847301f200b4032842e80d342ac354404d80f61bea025c12b03f604ca01bc29d126e14c421a881d0072431c55381030a920412000c0370216000402582590496013402b92e902f206540c0816311660402025c03702160004025807b25d21bc40d3805702f20604054816302ce040424788b68097044c02640498baa22242e885d9214d0116803817d1ef50006085803700f60944129823d049e1bec024804b0fd201140608000808b15bc12280448097093c11e825304a200dc085804900960914914404b80f61bec00092e90042199c85781891f7d012609c8131025e25ac09540458ad2207c7f540378226042c01b807b008a01e4024804b0962024c0688eed01320ce419d802d07d601a42188ff1010e14543458566809701ec01b804500f2044c25880c1019e070449188c526320e2c025851f272a21cc2d0900323ce09ac27980910df63a2c33282470001024612d800080f30cbc8f688f106f2033c05781c0808b011403c8293071647b203cc113021600dc03d90170092021c0c8851b00f1012608d817f01da05a42c582b106b10116085811300f606a40228143028e04f402480d11d76030403c8087023605fc05d80e502d20aec0384079929215ba034c3eb2632036413681be806f00dc048809d01a2044c060804d096201a403c8653013501e604e94010bd2220403c409b813a0344060807b0df60a1c2d481c700023f5484a8fbd1fda05d401c8079110214a419c830f20e901e604e8079076901a6048809d02260344060804d096200dca00807b09ca13b443a80690b521bec0e38567215a176484a40698122027408980d101820134351940107d2) (ReplayFast.packedGroup 6 0x54c25880510e56133c3b78495047a04dc0c791c31fa6091c11881ab1082020a028c055029a12c4266803500a222c408c80d3010e038c23c939500b70ef4024405182320fa40a680ed00aa045c0a9810d010e08f419c8fd3008e091c028897700b5014608683e9010e4bc40238fd308520ce402882a9101a224c02dc6f3117205ea028c0471fa610a4239803500a2248c0bd4051832238f411b805b00a103b607692bd067619540b7812181c20432076c23d029a06340908055022e054c0a786e9048e05cc07682a702f5053e125811900aa063422f846f07d600b40a681530336116404b814f036201540a9892a836316a404392e1041e071c0d88026838f409400181a72045066e02a8319010d0636514819b031a03e407b802c8337053425884310caa01540a9823d033612c426784950b5224ac0d5d0ad214a069c84a419b896210c432a80d4831f04dc043418d829a12c421888b11452133401a842b071a21e40164055829a13c411e92270cc21244a1583e30962507c90280550f5e091c94680d282f7279c0134153822a0536121812f848e0024000804a8233091c2b7410f83b6073c08c8f8a820b00fc0014071856229fc0388a6c81b327040bd89d503b6069c7bd40d58ade010c88240d381a6035478381bf1bbd03560ed81a71bd1034e10a8de2806f0afc01b40b5816a063456c40b581a6053452d80b5156e035457d819b15f2056411e8ac881ab053452d80d309520a3c74f8eb10b964702069c0d3016a2adc11d81fd14e9034e57e80b5156e053452d80091592035457c896b001a041457d86df01a644ac30680d901510416147814d14b6242c3c582b100124e043e38af481ab053452d80cd12d6003205ac14d14b6063456c82b1016a00245178afb01aa2bd441b8aff042e2bf400682131591035600480b5029a296c0c68ad9056228bc57d88a70f12054c57e86df09d102d60c68ad915f202d457d814d14b6002406a8afd06aa0334564800d26d62bd40fd92e3151903560a680b515f62b6457c800914b620dc57a8703001a22a406a40b595f202d457e818d15b2089456c814d14b60afc0d48070816b053452d800906aa0334564800d12d6045c56c40a38356028c2fe823f1585028e0048b0505220b5c3c587c7001a195c0d4810f14ce129c03880a2815307ec013c009152a06345448105051e009c54781c715321b7c54b929d24f620a45428717047a20f45434027952a04bc006818d151200241478027153202a41808a8525221e240a9818e815304bc006818d15120024147802715322a5c05a80a8804f002401387f3152e2a1c3e3921c820b0024097800d03962a3c0c68a89020a2a5c9b8810f149e02d43e38a990f16406c90d8a8683972a540c68a89020a2a5c097800d03962a6480d8a87039b0ab49c041cb85664e02082c18d025e003454a8105151e002454481c71532406c5438217150a0a94493903c838f00240878a4f106e056414d8a84820b2a2400487d3150a043c0138a4f1532041494841b78a0e010c2b7412f825e0634544412f825e2a140a68a4f12d60a6a0c7ca4f029b043c004412f952a00240878a4f056228bc66d8a97132e2a62070c56f0086499a03dc1fd03cd01662498f7680a70eb40db405191b61bca021c51b00d214640218003031e145428b85630ac2139427f817501c2072c0298fa51f42142c1fa87610f320c0c03d80510011014e07080dd016e40c483c850b0eb21e44029907b078a3f7402c869d043e14e483f91b30409038606e904f1f1a40b428587590ec21e448ed805320a20f147dd8fda81bb03848258f8d03ae410a053c0dd15c1014603d856300d2029c1c785190a2a04bc05293af016e0142053c5630a32029c2668204814f158c03d814d04aa063c2b081cd014e071a0e6c56300f6053412a84ad071e063c03485190a2e158426786f3264e40f44bc801b103209441cc892b03973ea405b907c838f00d425683c511c20efc3b786f322ba23bc81e84ef12f105362b1806901c303847cb81cb1f41038605b81cd20bd01ee12880690a32145c2b0811500f6038420681c681c301ec301909480df04640ee8fb080d3146428a806f00d20ed404285d7086901a62b1816d029a01a40b581fb01c101a608a8068829b044c034c06f0ac6146428a85170ac21544004814d022e05b457c8009043a088c57a8399001a076457c848f04a22adc2fa85d700d1088e57c81df0be642ac26d414d84460022037c56302da146428a8517029a089c004806f01262bea113c113029b089c081c00900f602c408181fb0299089e2b1816d0a32145408a821d04462bec24a8a3b044b07ec54642238a321454049421d81262b6210cc1b5041a433c84c42159e0606d478e42138dbe406a108cfb103aa41aa107d08b2152069c84f420d83ba076c82b4043800646940218f8c841342740da9080826f04dc8678204826f124409b4205840a416484081dd1f650816102905303b63e52102c119016e3eb2101c1a503b219fa100ce71275107de2ef92f083a31b7c249879b04e60dd40e841ed870a3d5439187fd0e5507a626b898f0836105c7fa417f85de01cc0bf815a833b3f247b681bf1f95013e594804f164d062e6e7872b0d2607da0c4d0710e3e1eec0ce40618a7601820a2c4ab2295038609980e1151904160a9878881c3)))) (q (q (ReplayFast.packedGroup 6 0x60440f856b00ee1ce40ad807302fe47dc01184ef07dd01e60a9812b070a03040ba80f901ee052c2c18e7b0126011c01680bd00f2043400685190302175c0f44067822a03040ba81b500ce001c04180ee800f03dc003815d00d9020e0888082820f01dc1838034810705d40da8e3d00ce1ef43ce8411045e0b240bd819f020e020a0bdc175036a0714208824b02f5071608a80c105be03ba0dac153089a056206ec37301b906ce0858103022207ec038401d8efe007498341b1958a03c452b41af94c602d40a18b1481ab1a1c06a41ab9fc605ea021c53d0086207c28c8eba817b02f40b9419d81820e141e38158833710d4569418b8216295a0a2d4591279006e088801b067e206427093dd010d050619d802c81af01045328a5701ae298a067c4a5233e299452b89d9028102de01a8072815b06544bf408988ee11949da93bb219d01be037808903aa075c83c406f80de022483181db042102260378f9d1f4a073c108406f81120bc403780cf016e3e92044c03b033605140ce808901820e1408d8093008e02b49da9271031502260cd8089033b3ce4767851909cd02260a28089041a413a044c145033600ec044819d028e433c84181db043102260a2819b0112067602580ac811311840a2819b00760224056c0ad21050226088901723ae433c02380890382009c0d981db053105160cd803b1f263ed428c8145202e0c5c18d8f7d0226004402388191ede022408881c1035e009a0a2c5191bde00ec1c2811b008e0c740a2818b91c2062a0cdc19b1f62069c7d2419b836a06fc83c4195823601cc023831d09ca13843d883ee831f150409583850d2624ec90b818483070a3c8e041338266060c7cf81cf1f59060e0ed81d720cd04ce8408fb303aa41ba087c0f707ce0ea2071c11301824a9a067d05700de41e2057c1f514d5020604080cf021a02bc07080dd272a010c46286b327ed02be040810d0a2a033c0818e790b41020604086b3015e033c07180d3010e4e5420190128117060c4ea8f7e810302bc0678087202e4e548ad8ff102664f64008833f22d2022c46282ff079e1ad408580810379015e02b907e815f033c2a085150086040c2d080af0af6003c52540dd81ba043c06e818f1f1e07147cc418f81ba07540ee904482ab251c9f24059927a4a8c04b805882531504021411f823e138428c83730085047e219853f04a215a202dc3e3265e0f8c0c78133022e003c01a811f27ca034c02d840481cf045c073411f822e010c06a812881af073452a40cb94c6299409e81cd14aa08f452940638b3e02a201cc0391459003e08b8063018203bc00780cb0d260642065c1090222003c01a811700c60304077810b010e034c1d383af037205141f480cb01ae047c44080130de5035e19c810c8197021c28f810d00c6045c007803501a606e41f4854f075e014412d84110061003e944819b022e018c06080ef0212160c349851504ba01dc1238251005e0cbc9f2843312da003c36889010ed615f406b4063821604240888117019602540a7824b04a6096c2d381a900c601c60fe80711499032e088810b0196065408b813901de1ad4359813302aa147c0ce85a50af223c20cec51f063e004408b813901de1ad409b90b5033e0204290419b866a47ba0cac0cb022e04e407786b50d6604cc75d8155827205540438191808603544b340cb822e2314065804301a6021c9ca80e78226039a065d289015e23c2000c0cb0001004e009800080b30164000409381260002035c06b0001062e0c58000831f48140004145828a00020bfc17f000106360e8800081f703ec0004125824a000204cc099000106168fa800082f34b5c0004173a33200020a3c147000101ce03980008137026c000416f91ca00020b6c9390001027604e8000812b0254000416ba63e0002014c0290001059e284800082c323b4000415f924e00020adc4af000105660ad800082a720b4000415189e200020a7c685000105361aa80008293491400041418a1e000209fc511000104de4cb80008267507c000412f9b9e0002095c72b0001046e6e680008233057c00041178956000208ac4ad0001044e24880008223045400041058dbe0002081c6e900010406377800081df133c00040e3899a0002067c4cb0001030624980008117022c4624031806217442ec909b03b63eda018c19d018240cc84280311f4503062e7907b037e3e9a056c1db213101d600084ad06e20f1c105406987da17b202bcffb1fce04148494053815a2b92026c2d124bd007e0b680b48013451c000c0090226007c0978133000200240269131019d007e125801f04b601d4004825904a6015c095813303f2061200fc0cd003d010e2b780430acd0086462922e803f007c000c00902c2000406086f50042014c03481fb00ea052409f815102b203ba034c10300ea06540b3810102f205ac2c881408097206400891d68043030400481610dea000402580210cce425c07185d900d242ba060c0090002096c0254053801200040678009073e0e1425880c109c600d406880530409038e010866702c217442eb811b2216002a065c111065e200406380cb03da038c0498dcd0136011c48440ed8bc20ccc39040139b9a0f441c2914708b21c0410d80fb237a004c13240e387d622c2041c24304961bca02ac1e300a3092c02a814d022e) (q (ReplayFast.packedGroup 6 0x30406785ab0b9648e40ac802f00aa00243b48e7b139606e4008801505de0cc40be405582220214125819a804b04540888095202a167c049811b0a46011c4d0805501560bbc19682d90049015608a8385018248e41e580ed06e1014608a8111000207ec0068f43070a001c02e8095004e40542cf80930236148c13191f70c4a094411e8a6e8003042c088810900aa2b94000800d00a22b8452b9407203220c405587c5022a0444033810900a2015409586f315ca00040068ae10c6212941c2923907960c841748adb139e164c0cb406782220424028805515ca00040068ae10c62019c52b940710621c441014067822a0444095810900a2015437980c101ea03ac1104051825604440848103016201540338ae480030444084805515ca0144000891d14ad0006000805180a201a202ac06900aa044408a80690212053457082cd0d42003403c8adb00d606940db81d91e3a21d4039810d00f60194043831103c101ee8b4877f1cdd01ae088810900f201ac56d4079822201a4084814d15c206340588125001901ae0348109031a11d40584069821204440c58111158a0adc0348ae5018204dc0ad80b115c201ac006855f01e2383456d80ff0e9d01ae088806915ca04dc05880c102b62b84007805b15b64a2c413871509a6021408d4069822203040848069006a01ac006810b129a003c52b8adb1cf6024c09f8167091202144d0874101624fec80a8a8880d7044408486c300a6062a034c1110212062c08886c3123a014c00640678222042c0b38a5680bb044402e85b314a2059c5564061822205340518b1680bb04443af84a50d9220bc0b0860480734c4401c401588e60052008c3090021013607b8066803b10a400e404381820f4201fc0f700d100f606f80be8047044401182bf05622b92011c11114ae0acc533401782222c14561865f15fe05b458a4003821a0444001803f02b20e1408a83cb0256037400683090086005c07b803d05de112a00bc111000600fc0ac804312e614f406e810706120c1c0068385022a0f2c060807302fe005c085802307de17848fb8137022201f4128892a808704440ac853d01ba04ac0838309060e0034060815b0d0e1594021811b010600f601e8dda808705641c281150796160c2e2802f02fd00fe0ac810d00360382001c003007e4cbc021802f1bb6160c0e98093011237a2021d32f016d00fe0ac8385022a0f2c01f80c9025610cc08680dd0d9a1a1c08486f300c2405408f81f6807f0fac1f48159070a04541e580c1021a037429e851900ee028473c83b680073dd4001803f1f5604440c38fa0807f04ac3448111025637846ef80730006005c2a5801d260e178c1c280070cd2198c9038fa7025e00fc0858022807f04dc36181c9007e488c0c28515245e06ec09a403f9f42021c7d18307271e14ac0508fa90ae6140c33b85b50ff63c3a00bc159025604343439206800737846ef8073070a001c0608115082623d400184291ea60f2c7cb810d01ba04ac28c868702aa010c00b821f0236017403b81651f05000e1c28f750e4610cc19c812b1f42000c0078184800701340038fd31342000c7d4803f1ee101366f08ddf00e60fa41c2800701820edc1d98769009a3f4c7b88003007e3ea400d915880af064c81e401b80d6006c086404b82222942018c11100f602bc0f3401b8096206c035808701a6096c125801b00ae013c1e2803080af0444035804b04b6092c1298115010e1de4006881b12fe007c089816f1382056c344868f150229bc3208056809f045406083851cf61da40ad8991013a00d41fd80148037044408a8095001a04240698087010a038c00d815b0216001c1c28991006a2ffc00a810f009e01e42538065079e16ac0c18a8080f304548b4807724710056008847125c20652008c01500220c4c9c4404b84b6012a03bc04700fd012e08b807700961a24080810304a6479c00381b3012101de088806b010e012c0818081003e405c19c833b00de05c44e0816300d6021c0a780ba80d71a4c02540698d460fb40394067818201a41e8404b82660814025806700d6421c0ed8fb880d706fc0d38fac80cf04cc102804b04123eca025c04b022e054407780c1219d012e095804a80c3044481e405d80c244ba02cc175035601ea026c0c1014222043b2400782ea04ac03b80791782001c0088065066604bc02680590222017202cc07700f2001c032812f02ea2f040088333009a016419e81070676019c188852717ae065202ec37105be01ea02cc51f0a9d013608a84e5063a01160698874800f0444095807702ea01e45e080bd065e00341838331020e001c039804507da028403382df070a275403d81bb009a0dc40f28157059201ac336805d0115011603b807902ea2f0405e806706120c1401680b9075e016402240b980f204ac05e8309005a0b7c06280b900f705d403d40b98172034205ec03502ea01dc03c8067018204240888bc101a601cc05e8e7b0ed2003c19f9169001a13b41328313074a03643bc8253206e076405340bd822a01e40ba8077178200d4033804701b205147e98097021e00b203cc08702ea063c03b4045938227542ec804480ef01e40ac8153025603040ba80831cf61da4004810d2466157429e815b061201dc0bf85c481070374086811102a644fc02380c10216056408a85190a7a) (ReplayFast.packedGroup 6 0x431c02d800d021600641668f5f0a36003c2b440118222000405a80030162162c0ef81d915b6003401780e700dd001e088800301622b8400080b5126e208c3888007156617d4a0d8a71001e003402d866a801f044400180b1000202d449b881d218e042c1238018800f044400180b1000202d449b88230e2209440888001016a000c058858b0d4229c40a5800700b22b12003c11100062b8496a941b0c7207bc006805b15b50016088800302122b9400381c30009001e08881090006064c54f80b1019a00340a6800704a62aca003c11100062b1415a829d0d32000405a810b14ae06c400c84a7011e50743a787510332432c3be803d22c10016088810900ad000e0888003000e001400781371629003e0888001000e000c361810b035d002609c8148800f001409c810302910016085811100020b5405a800714ca162c002802306b100160888001016a001c53288d710521c5c00180050012215452940098222000c0038001016a299446b88270e2a162c53193a5086a07d402582a3010a02cc0b5400782220ac400080b5091a0a3c00193a90f121e2c8638743219603f49e188d7000e2c4c58b8061019a2712002c11114aa0534531400382160444008800905aa001401180030cde000405a828f002607ec46180e5004e299400682a7001e43ca009c111002200040a180b48023044433782d5000a000405a81fb004e000c0118a6700220a9c004819f111607240fe90f3037a2a0409d8ac3114e1e2c43787430a5e036c00984a7001e0032009c111000202d4046828f0fe2180410040118222000405a88c3162d00260888005000202d40fa88dd02862aba003c82b218e1a6c5538038800b0444001866f03f6009c00282a7023200a4082815f04ee05e42f58007022207d40de8a9d025a2a6a003c1110cde07ec0138005005209dc153815f00060b548758030800b0444002800704a207f453f4007822200145608a65114e1e2c3a19221160607ec03881110cde091c569896b00b60032002c1110cde000405a81fb004e123400188d710521c5c0fe89c703ea0014003876d0245001e0888a4d048e2952002c23d022229bc88a8a9c800704440008085016a0014001886e800b04441588001010a21bc05a400382220004052808505aa02d41558003005200142c58434800b04440858a648007042c01140018222005400082d5071e001c095800900220014049811b060e0c2400b81a3012e006c00e802d0666054c0ac800305de1b340c484ef0025007601f804d01420cc40ac401b822a03d400d804d033a390200dc115070a24240618424802f044400a80010182056c054400582220004060801502b602a40858111002e000416a801500120044197800d0b0604dc060815b003604440028b0316262bfc5604005822224ac14786ab10521c5c48181110352032c09e8005157d006e00082d5002a0024008832f026e0a3c060815b000e08f4088800d05aa035c253825110c61fc200bc111002a056400082d50012004409586cd0006001c1c7800f0312004e0f4800c8023005c060815b002204840ac4011822204dc060815b0252021c0698ff125c2010c008801d07d20ce447788810025005e08886a10126046c9e2804701a6043402180ad01f60fac19d807710e240f2004c115018200540ad83850012273c049811b0d061b94015801a80130454060801502b6005c0128009015648e40b480450bd900961888515010d002608a8017018200540ad8009247205a42f688751c6a38dc0d38e328013045400b80150182056c0128009005709e40db80d280130454088801502ee002418982ef0dca005c060815b070a1a84021814710ea003408e806500f61dfc088800105aa07d405388dd03d62a72012c1150b0600bc0218875003617b472080c70efe056200dc11502220e14021887501f61c9200bc11502220054060815b000207ec0158026802b005c08880250256001c00a800105aa273c01a801b0de600ec07a833710c200340ec8b1514c629f44b581f515a24a94555403b822a04441c289cf0182014200bc12b002a013c08180170036013a012c12b002a000416a80250de60104027811502221a7c1c280c1007601460a380eb013100ee781803b0b92174c79480e11e39013e088800105aa04ac03186f2808304ac4e783050359009609580150206006c00bc05f0222001c00a847514fd00560858017002a009408a83850182003c049811b010a027c04b8041123a00d49da88f502820432020c0010566010424493f0804b04441c280010566003c08d809b010a37e42d58183089e4fc200bc10b0222000432b811114ce00045828489002e167c08d80851805005e08880150002197c1518007150204ec00781f51bee2aba00ac111002a003401280071502094400b40258222195c00040158216045408880010566003400a804103f6293c0128095202a167c53185eb07350096088800102560b5453286f3004a1e840b0882e804b044452a823f024d00560888001025607ec00a802702ce040c54b401580a2000416a812b004a1bcc00a80ab009e027c00d8115022248e42e085bb070a0f2c060833310e201b401f807511020c1c049404f822a48e42dd83850796030400487692802013c03a8309066621c200ac111022a00040958051004a0b54379800d1e86))) (q (ReplayFast.packedGroup 4 0x2c40818ae12032501c055882f106605cc3aa837d006647e2005c11100160014004800d094a001c001810910b61b0c00080b50216295c011848d00a600dc058810315c218c480c92c5105e20c441987430f8a1d5417491f915b603a40d08ab327921c2406f860103e603ca005c111000a002400684a5000e0424361869b0006000405a83df0216295c011848d00a600dc058810315c218c480c92c5015620bc41887430f021f1450291570662493c190920705d22b6c1f2823d0e1e2acc00583950e11002608881090006001c0028001016a042c52b80370162040c02d8adb15c224740ef819103fd001e08881090006001400080b50216295c01b8009016100160848111000a000c572811103e204440018ae10162000405a8937000e004440e90c70b16005c02d80130b4e10d4042800f0222000c006810b0032081c52b8087002a0c3427e80ab05de232c70a400f8222000400b805b001a004c0078020802f04440018ae1000e004456d843b001a0cbc9448955023e0d7200ac115040e0de4043833306160c34098802d077a0f144b440138222000c0588ae1000202d449b881d218e001c008805b001a042c00c82070b1610d404288270e2a28140e0801300920de419983bd078a021c4b4914c8027045408880030162000405a8937103a) (q (ReplayFast.packedGroup 1 0x340858a57006e02c40818ae10c62002c00f81d903fe035483f400b82220014004800d094a001c084869b0006000405a800b0642042c52b848d006e) (ReplayFast.packedGroup 0 0x4440028003000202d408480070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36338 : (runProg 6 (evenMask 217) (s36338,get4 s36338 0) p36338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h56 h64 h76 h80 h92 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7395 u75 75),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),Z4611,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5373,Z2159,Z2159⟩,⟨Z2968,(R Z6034 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z232 65),(R Z4038 u8 8),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u65 Z232 65)⟩,⟨(R u93 Z1495 93),(R Z4798 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5480,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6379,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨Z1736,(R Z4886 u8 8),Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z5599,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R Z6600 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z999,Z4487,Z999,Z999⟩,⟨(R u45 Z1880 45),Z5263,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z5741,Z2731,Z2731⟩,⟨Z3591,(R (R Z6805 u64 64) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7547 u108 108),(R u65 Z27 65)⟩,⟨Z1376,Z4671,Z1376,Z1376⟩,⟨Z2209,Z5416,Z2209,Z2209⟩,⟨Z2994,Z6090,Z2994,Z2994⟩⟩,⟨⟨(R Z294 u78 78),Z4207,(R Z7825 u108 108),(R Z294 u78 78)⟩,⟨(R u93 Z1530 93),(R Z4816 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z5510,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6423 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4365,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5199,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z5638,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,(R Z6632 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1076 93),Z4518,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z5284,Z1947,Z1947⟩,⟨(R Z2781 u120 120),Z5776,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3645,(R (R (R Z6856 u68 68) u104 104) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u8 8),(R Z7629 u64 64),(R u1 Z44 1)⟩,⟨(R u92 Z1444 92),Z4723,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2250,Z5438,Z2250,Z2250⟩,⟨Z3018,Z6162,Z3018,Z3018⟩⟩,⟨⟨(R u103 Z336 103),Z4236,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1580 93),(R Z4836 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z5540,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z6540 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z924,Z4399,Z924,Z924⟩,⟨Z1818,Z5221,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z5666,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,Z6664,Z3451,Z3451⟩⟩,⟨⟨(R Z1144 u88 88),Z4542,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2019 103),Z5313,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z5856,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3715,(R Z6951 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4011 u8 8),(R Z7770 u104 104),(R u1 Z104 1)⟩,⟨(R u29 Z1472 29),(R Z4779 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),Z5458,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R Z6242 u75 75),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z477 14),Z4278,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4856 u8 8),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5569,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3294,(R Z6568 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z967,Z4446,Z967,Z967⟩,⟨Z1834,Z5241,Z1834,Z1834⟩,⟨Z2669,Z5714,Z2669,Z2669⟩,⟨Z3495,(R Z6700 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1193,Z4578,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5343,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3763,(R Z7169 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3852,Z7499,(R u1 Z11 1)⟩,⟨(R u93 Z1293 93),Z4650,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5381,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2976,Z6050,Z2976,Z2976⟩⟩,⟨⟨(R u14 Z256 14),(R Z4044 u8 8),(R Z7808 u104 104),(R u14 Z256 14)⟩,⟨(R u93 Z1499 93),(R Z4802 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5492,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u92 Z3085 92),Z6386,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R Z776 u75 75),Z4335,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1751,(R Z4891 u8 8),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z5605,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R Z6608 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u24 Z1008 24),Z4494,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),Z5268,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2746 56),Z5746,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3614,(R (R Z6817 u64 64) u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7559,(R u65 Z31 65)⟩,⟨(R Z1383 u28 28),Z4684,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,Z5421,Z2229,Z2229⟩,⟨Z2998,Z6114,Z2998,Z2998⟩⟩,⟨⟨(R Z299 u78 78),Z4212,Z7834,(R Z299 u78 78)⟩,⟨(R Z1552 u78 78),(R Z4821 u8 8),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2398 45),Z5521,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3179 u64 64),Z6430,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4377,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z5207,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z5651,Z2575,Z2575⟩,⟨Z3373,(R Z6638 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z1095,Z4526,Z1095,Z1095⟩,⟨Z1957,Z5296,Z1957,Z1957⟩,⟨(R Z2786 u120 120),Z5786,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3654,(R (R Z6860 u68 68) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u8 8),(R Z7740 u64 64),(R u65 Z71 65)⟩,⟨(R u92 Z1448 92),Z4730,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2259,Z5443,Z2259,Z2259⟩,⟨Z3026,(R Z6184 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u103 Z345 103),Z4247,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1590 93),(R Z4840 u8 8),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5545,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z6546,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z931,Z4409,Z931,Z931⟩,⟨Z1822,Z5225,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z5675,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3456,(R Z6672 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z1148,Z4547,Z1148,Z1148⟩,⟨(R (R u103 Z2024 103) u104 104),Z5318,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u56 Z2843 56),(R Z5954 u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3724,(R (R Z7009 u104 104) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4015 u8 8),(R Z7776 u108 108),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4784 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),Z5463,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,(R Z6274 u75 75),Z3049,Z3049⟩⟩,⟨⟨Z525,Z4294,Z525,Z525⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4861 u8 8),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z5575,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3302,(R Z6575 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z980,Z4458,Z980,Z980⟩,⟨Z1838,Z5246,Z1838,Z1838⟩,⟨(R Z2676 u120 120),Z5719,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3501,(R Z6711 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1198 u88 88),Z4584,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5350,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R Z6006 u68 68),Z2942,Z2942⟩,⟨Z3773,(R (R Z7275 u74 74) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7539 u104 104) u108 108),(R u65 Z19 65)⟩,⟨Z1317,Z4655,Z1317,Z1317⟩,⟨(R (R Z2188 u74 74) u108 108),Z5388,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2984,(R Z6070 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R Z270 u8 8),Z4190,(R (R Z7814 u64 64) u104 104),(R Z270 u8 8)⟩,⟨(R u29 Z1504 29),(R Z4807 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z5497,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u92 Z3093 92),(R Z6400 u64 64),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u80 Z812 80),Z4346,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1755,(R Z4897 u8 8),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5612,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R Z6616 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u92 Z1030 92),Z4504,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1927,Z5274,Z1927,Z1927⟩,⟨Z2754,Z5754,Z2754,Z2754⟩,⟨Z3619,(R Z6842 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R (R Z7605 u104 104) u108 108),(R u1 Z36 1)⟩,⟨(R u92 Z1395 92),Z4691,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5426,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3005,Z6134,Z3005,Z3005⟩⟩,⟨⟨(R Z321 u8 8),Z4220,Z7844,(R Z321 u8 8)⟩,⟨(R u29 Z1556 29),(R Z4826 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5527,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3183,Z6438,Z3183,Z3183⟩⟩,⟨⟨Z902,Z4383,Z902,Z902⟩,⟨(R u103 Z1797 103),Z5211,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),Z5656,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z6644 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z1108 24),Z4530,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1971 u104 104),Z5301,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2792 56),Z5810,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3671,(R (R Z6864 u68 68) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3997 u8 8),(R Z7744 u104 104),(R u1 Z90 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z4770 u8 8),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2298 45),Z5448,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3032,(R (R Z6204 u74 74) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4257,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u93 Z1594 93),(R Z4846 u8 8),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z5550,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,Z6554,Z3244,Z3244⟩⟩,⟨⟨Z936,Z4422,Z936,Z936⟩,⟨Z1826,Z5230,Z1826,Z1826⟩,⟨Z2628,Z5699,Z2628,Z2628⟩,⟨Z3463,Z6680,Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1155 24),Z4551,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5328,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5974 u68 68),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3739,(R Z7017 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4023 u8 8),Z7789,(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1487 93),(R Z4788 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z6362,Z3054,Z3054⟩⟩,⟨⟨Z531,Z4311,Z531,Z531⟩,⟨Z1712,(R Z4866 u8 8),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z5584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u120 120),Z6582,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z986,Z4466,Z986,Z986⟩,⟨(R (R Z1865 u104 104) u108 108),Z5253,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2680 u120 120),Z5724,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3517,(R (R (R Z6756 u68 68) u74 74) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z4596,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2136,Z5363,Z2136,Z2136⟩,⟨Z2953,(R Z6014 u68 68),Z2953,Z2953⟩,⟨Z3794,(R (R Z7312 u75 75) u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7543 u104 104),(R u65 Z23 65)⟩,⟨(R u92 Z1335 92),Z4666,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2198,Z5403,Z2198,Z2198⟩,⟨Z2989,Z6082,Z2989,Z2989⟩⟩,⟨⟨Z285,Z4200,(R Z7818 u108 108),Z285⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4812 u8 8),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),Z5502,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6416,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4358,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1760,Z5193,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z5622,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,(R (R Z6627 u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1056 29),Z4513,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1937,Z5279,Z1937,Z1937⟩,⟨Z2777,Z5759,Z2777,Z2777⟩,⟨Z3639,(R (R Z6849 u68 68) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u8 8),(R (R Z7617 u64 64) u108 108),(R u1 Z40 1)⟩,⟨(R u92 Z1440 92),Z4702,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2243,Z5433,Z2243,Z2243⟩,⟨Z3009,Z6148,Z3009,Z3009⟩⟩,⟨⟨(R u103 Z330 103),Z4231,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1566 29),(R Z4831 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5535,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3205,(R Z6448 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z908,Z4387,Z908,Z908⟩,⟨(R u103 Z1808 103),Z5216,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),Z5661,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3422,Z6656,Z3422,Z3422⟩⟩,⟨⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1975,Z5306,Z1975,Z1975⟩,⟨Z2828,Z5845,Z2828,Z2828⟩,⟨Z3679,(R (R Z6873 u64 64) u68 68),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4003 u8 8),(R (R Z7753 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z4774 u8 8),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u45 Z2304 45),Z5453,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3038,(R Z6216 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4266,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z4850 u8 8),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2497 49),Z5556,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3261,Z6562,Z3261,Z3261⟩⟩,⟨⟨Z954,Z4430,Z954,Z954⟩,⟨Z1830,Z5236,Z1830,Z1830⟩,⟨(R u56 Z2647 56),Z5708,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3488,Z6690,Z3488,Z3488⟩⟩,⟨⟨Z1174,Z4564,Z1174,Z1174⟩,⟨(R u56 Z2044 56),Z5335,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z5992 u68 68),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3759,(R Z7106 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4030 u8 8),(R (R Z7798 u104 104) u108 108),(R u1 Z201 1)⟩,⟨(R u93 Z1491 93),(R Z4793 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5474,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R Z6371 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4317,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,(R Z4873 u8 8),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z5595,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u120 120),Z6590,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z992,Z4471,Z992,Z992⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5258,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2708 113),Z5736,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3566,(R (R Z6799 u68 68) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z4602,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2152,Z5368,Z2152,Z2152⟩,⟨Z2962,(R (R Z6026 u64 64) u68 68),Z2962,Z2962⟩,⟨Z3803,(R (R (R Z7370 u75 75) u104 104) u108 108),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R Z7493 u104 104),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),Z4614,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z5375,Z2170,Z2170⟩,⟨Z2970,(R Z6036 u74 74),Z2970,Z2970⟩⟩,⟨⟨Z244,(R Z4039 u8 8),(R Z7803 u104 104),Z244⟩,⟨(R u93 Z1496 93),(R Z4799 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5488,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3079,Z6380,Z3079,Z3079⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4331,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1737,(R Z4887 u8 8),Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z5601,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6602 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u24 Z1001 24),Z4491,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1894 u39 39),Z5265,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,Z5742,Z2734,Z2734⟩,⟨Z3595,(R (R Z6810 u68 68) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7549 u108 108),(R u65 Z28 65)⟩,⟨Z1380,Z4674,Z1380,Z1380⟩,⟨Z2210,Z5418,Z2210,Z2210⟩,⟨Z2995,Z6092,Z2995,Z2995⟩⟩,⟨⟨(R Z295 u78 78),Z4208,(R Z7830 u108 108),(R Z295 u78 78)⟩,⟨(R u93 Z1531 93),(R Z4817 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z5512,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6424 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4367,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,Z5201,Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z5644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R Z6634 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1077 93),Z4519,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5292,Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z5777,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3647,(R (R Z6857 u68 68) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3989 u8 8),(R Z7733 u104 104),(R u1 Z45 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z4724,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2253,Z5440,Z2253,Z2253⟩,⟨Z3020,(R Z6166 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u103 Z341 103),Z4242,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1581 93),(R Z4837 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5541,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z6542 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4400,Z926,Z926⟩,⟨Z1819,Z5222,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z5667,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,Z6666,Z3452,Z3452⟩⟩,⟨⟨(R Z1145 u88 88),Z4543,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),Z5315,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),Z5866,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3716,(R Z6952 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4012 u8 8),(R Z7771 u104 104),(R u65 Z126 65)⟩,⟨(R u29 Z1473 29),(R Z4781 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z5459,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R Z6258 u75 75),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z478 14),Z4280,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4857 u8 8),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z5571,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3296,(R Z6570 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z969,Z4447,Z969,Z969⟩,⟨Z1835,Z5242,Z1835,Z1835⟩,⟨Z2670,Z5715,Z2670,Z2670⟩,⟨Z3496,(R Z6707 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1195 u88 88),Z4579,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z5345,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z6002 u68 68) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3764,(R (R Z7207 u74 74) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7500 u64 64),(R u1 Z12 1)⟩,⟨(R u93 Z1299 93),Z4651,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5383,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2978,Z6062,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z264 14),(R Z4045 u8 8),(R Z7809 u104 104),(R u14 Z264 14)⟩,⟨(R u29 Z1501 29),(R Z4803 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5493,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3087 92),Z6390,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4336,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1752,(R Z4892 u8 8),Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z5606,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R Z6610 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u92 Z1017 92),Z4501,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5270,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2748 56),Z5750,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3615,(R Z6839 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7566 u64 64),(R u65 Z32 65)⟩,⟨(R Z1384 u28 28),Z4686,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2232,Z5422,Z2232,Z2232⟩,⟨Z2999,Z6118,Z2999,Z2999⟩⟩,⟨⟨Z300,Z4215,Z7835,Z300⟩,⟨Z1553,(R Z4823 u8 8),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5522,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3180 u64 64),Z6432,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5208,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5652,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z6639 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z1096 24),Z4527,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1967,Z5297,Z1967,Z1967⟩,⟨Z2787,Z5787,Z2787,Z2787⟩,⟨Z3656,(R (R Z6861 u68 68) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z3993 u8 8),(R (R Z7741 u104 104) u108 108),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z4731,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R Z2266 u12 12),Z5444,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3028,(R Z6194 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u103 Z346 103),Z4251,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1591 93),(R Z4842 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2471 80),Z5546,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3237,Z6548,Z3237,Z3237⟩⟩,⟨⟨Z932,Z4410,Z932,Z932⟩,⟨Z1823,Z5226,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z5677,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3458,Z6674,Z3458,Z3458⟩⟩,⟨⟨(R u24 Z1149 24),Z4548,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5321,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z5958 u68 68),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3732,(R Z7010 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4016 u8 8),(R Z7777 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1484 93),(R Z4785 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5464,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,(R Z6278 u75 75),Z3050,Z3050⟩⟩,⟨⟨Z528,Z4306,Z528,Z528⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4862 u8 8),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z5578,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3303,(R Z6576 u108 108),Z3303,Z3303⟩⟩,⟨⟨Z983,Z4459,Z983,Z983⟩,⟨Z1839,Z5247,Z1839,Z1839⟩,⟨(R Z2677 u120 120),Z5720,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3503,(R Z6712 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z1199 u88 88),Z4586,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5352,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z6008 u68 68),Z2946,Z2946⟩,⟨Z3774,(R Z7285 u74 74),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7540 u104 104),(R u65 Z20 65)⟩,⟨Z1327,Z4662,Z1327,Z1327⟩,⟨Z2189,Z5389,Z2189,Z2189⟩,⟨Z2985,(R Z6074 u108 108),Z2985,Z2985⟩⟩,⟨⟨Z276,Z4192,(R Z7815 u104 104),Z276⟩,⟨(R u29 Z1505 29),(R Z4808 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5498,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u92 Z3096 92),Z6410,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4347,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1756,(R Z4901 u8 8),Z1756,Z1756⟩,⟨Z2548,Z5614,Z2548,Z2548⟩,⟨Z3335,(R Z6618 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4506,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1931,Z5275,Z1931,Z1931⟩,⟨Z2768,Z5755,Z2768,Z2768⟩,⟨Z3620,(R Z6843 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7606 u104 104),(R u1 Z37 1)⟩,⟨Z1401,Z4692,Z1401,Z1401⟩,⟨(R (R Z2239 u75 75) u108 108),Z5428,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3006,(R Z6138 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4226,Z7846,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1557 29),(R Z4827 u8 8),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z5529,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3195,Z6442,Z3195,Z3195⟩⟩,⟨⟨Z904,Z4384,Z904,Z904⟩,⟨(R u103 Z1798 103),Z5212,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),Z5657,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3412,(R (R Z6651 u64 64) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u24 Z1111 24),Z4531,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1972 u104 104),Z5302,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2796 56),Z5815,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3672,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u8 8),(R (R Z7747 u64 64) u104 104),(R u1 Z91 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z4771 u8 8),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2299 45),Z5449,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3033,(R Z6210 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z406,Z4258,Z406,Z406⟩,⟨(R u93 Z1595 93),(R Z4847 u8 8),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z5552,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3258,Z6556,Z3258,Z3258⟩⟩,⟨⟨Z941,Z4425,Z941,Z941⟩,⟨Z1827,Z5232,Z1827,Z1827⟩,⟨(R u56 Z2639 56),Z5700,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3464,Z6682,Z3464,Z3464⟩⟩,⟨⟨(R u24 Z1158 24),Z4553,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2029 103),Z5329,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 Z2852 56),(R Z5978 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3741,Z7029,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4025 u8 8),Z7794,(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1488 93),(R Z4789 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3055,Z6366,Z3055,Z3055⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1723,(R Z4867 u8 8),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z5585,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u120 120),Z6584,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z988,Z4467,Z988,Z988⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5255,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2681,Z5732,Z2681,Z2681⟩,⟨Z3519,(R (R Z6765 u68 68) u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z4598,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2139,Z5364,Z2139,Z2139⟩,⟨Z2958,(R Z6016 u68 68),Z2958,Z2958⟩,⟨Z3799,(R Z7314 u75 75),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7544 u104 104),(R u65 Z24 65)⟩,⟨(R u92 Z1348 92),Z4667,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2199,Z5405,Z2199,Z2199⟩,⟨Z2990,Z6084,Z2990,Z2990⟩⟩,⟨⟨Z286,Z4202,(R Z7819 u108 108),Z286⟩,⟨(R u29 Z1509 29),(R Z4813 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z5506,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6418 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z830,Z4361,Z830,Z830⟩,⟨Z1761,Z5194,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z5633,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R (R Z6628 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1057 29),Z4515,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,Z5280,Z1940,Z1940⟩,⟨Z2778,Z5760,Z2778,Z2778⟩,⟨Z3641,(R Z6850 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u8 8),(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨(R u92 Z1441 92),Z4703,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2245,Z5434,Z2245,Z2245⟩,⟨Z3011,Z6150,Z3011,Z3011⟩⟩,⟨⟨Z332,Z4232,Z332,Z332⟩,⟨(R u29 Z1567 29),(R Z4832 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5536,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3206,Z6534,Z3206,Z3206⟩⟩,⟨⟨Z920,Z4388,Z920,Z920⟩,⟨(R u103 Z1809 103),Z5217,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),Z5662,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3424,Z6658,Z3424,Z3424⟩⟩,⟨⟨Z1141,Z4535,Z1141,Z1141⟩,⟨(R Z1976 u104 104),Z5310,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2829 103),Z5846,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3691,(R Z6876 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4005 u8 8),(R Z7758 u64 64),(R u1 Z101 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z4775 u8 8),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5454,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3042,(R Z6218 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z465 14),Z4270,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u80 Z1642 80),(R Z4852 u8 8),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2498 49),Z5557,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3263,Z6564,Z3263,Z3263⟩⟩,⟨⟨Z957,Z4432,Z957,Z957⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨Z2648,Z5710,Z2648,Z2648⟩,⟨Z3489,Z6694,Z3489,Z3489⟩⟩,⟨⟨Z1186,Z4566,Z1186,Z1186⟩,⟨(R u56 Z2047 56),Z5337,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5994 u68 68),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3760,(R Z7129 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4031 u8 8),(R (R Z7799 u104 104) u108 108),(R u1 Z206 1)⟩,⟨(R u93 Z1492 93),(R Z4794 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5475,Z2329,Z2329⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6372 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4318,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1732,(R Z4874 u8 8),Z1732,Z1732⟩,⟨(R u113 Z2519 113),Z5596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3316 u120 120),Z6594,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z993,Z4473,Z993,Z993⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5259,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2713 113),Z5737,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R Z6800 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z4603,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,Z5370,Z2156,Z2156⟩,⟨Z2964,(R (R Z6027 u64 64) u68 68),Z2964,Z2964⟩,⟨Z3818,(R (R Z7375 u75 75) u104 104),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3849,(R Z7494 u108 108),(R u1 Z7 1)⟩,⟨(R u93 Z1287 93),Z4615,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z5376,Z2179,Z2179⟩,⟨Z2973,Z6046,Z2973,Z2973⟩⟩,⟨⟨Z247,(R Z4042 u8 8),(R Z7804 u104 104),Z247⟩,⟨(R u93 Z1497 93),(R Z4800 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5489,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3082 92),Z6382,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4332,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1749,(R Z4888 u8 8),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z5602,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z6604 u104 104) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u24 Z1002 24),Z4492,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5266,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2736 56),Z5744,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3596,(R (R Z6811 u68 68) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7554,(R u65 Z29 65)⟩,⟨(R Z1381 u28 28),Z4675,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2211,Z5419,Z2211,Z2211⟩,⟨Z2996,Z6094,Z2996,Z2996⟩⟩,⟨⟨(R Z297 u78 78),Z4210,(R (R Z7831 u64 64) u108 108),(R Z297 u78 78)⟩,⟨(R u93 Z1533 93),(R Z4819 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z5516,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6426,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4369,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5203,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z5645,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,(R Z6635 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1082 93),Z4520,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z5293,Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z5780,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3649,(R (R Z6858 u68 68) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u8 8),(R Z7734 u108 108),(R u65 Z67 65)⟩,⟨(R u92 Z1446 92),Z4727,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2254,Z5441,Z2254,Z2254⟩,⟨Z3021,(R Z6178 u74 74),Z3021,Z3021⟩⟩,⟨⟨(R u103 Z342 103),Z4243,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1582 93),(R Z4838 u8 8),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5542,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6543 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,Z4401,Z927,Z927⟩,⟨Z1820,Z5223,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z5669,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,Z6668,Z3454,Z3454⟩⟩,⟨⟨Z1146,Z4545,Z1146,Z1146⟩,⟨(R u103 Z2022 103),Z5316,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2835 u120 120),Z5867,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3719,Z6956,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4013 u8 8),(R Z7774 u104 104),(R u65 Z127 65)⟩,⟨(R u29 Z1476 29),(R Z4782 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5461,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R (R Z6262 u75 75) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R Z483 u12 12),Z4288,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4858 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z5572,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3297,(R Z6572 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z970,Z4449,Z970,Z970⟩,⟨Z1836,Z5244,Z1836,Z1836⟩,⟨Z2674,Z5716,Z2674,Z2674⟩,⟨Z3498,(R Z6708 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z1196 u88 88),Z4580,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5347,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R Z6003 u68 68) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3765,(R (R Z7256 u64 64) u74 74),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3855,(R Z7523 u104 104),(R u1 Z16 1)⟩,⟨Z1304,Z4652,Z1304,Z1304⟩,⟨(R (R Z2186 u74 74) u108 108),Z5385,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2979,Z6066,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z265 14),(R Z4047 u8 8),(R Z7810 u104 104),(R u14 Z265 14)⟩,⟨(R u29 Z1502 29),(R Z4804 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5494,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3089,Z6394,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4341,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1753,(R Z4893 u8 8),Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z5607,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R Z6612 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1019,Z4502,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5271,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2749 56),Z5751,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3616,(R (R Z6840 u68 68) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7589 u104 104),(R u65 Z34 65)⟩,⟨(R Z1385 u28 28),Z4687,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2236 u108 108),Z5424,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3000,Z6130,Z3000,Z3000⟩⟩,⟨⟨Z314,Z4216,(R Z7841 u64 64),Z314⟩,⟨(R u29 Z1554 29),(R Z4824 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5523,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3181 u64 64),Z6434,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4381,Z883,Z883⟩,⟨(R Z1791 u39 39),Z5209,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z5653,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R Z6640 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z1105,Z4528,Z1105,Z1105⟩,⟨Z1968,Z5298,Z1968,Z1968⟩,⟨(R u56 Z2789 56),Z5802,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3661,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3994 u8 8),(R Z7742 u104 104),Z88⟩,⟨(R u92 Z1450 92),(R Z4768 u8 8),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2267 u12 12),Z5445,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3030,(R Z6198 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z347,Z4252,Z347,Z347⟩,⟨(R u93 Z1592 93),(R Z4843 u8 8),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2477 80),Z5548,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3242,Z6550,Z3242,Z3242⟩⟩,⟨⟨Z933,Z4414,Z933,Z933⟩,⟨Z1824,Z5228,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z5693,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z6676,Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1151 24),Z4549,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5322,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u56 Z2846 56),(R (R Z5962 u68 68) u74 74),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3733,(R Z7011 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4021 u8 8),(R Z7779 u108 108),(R Z164 u8 8)⟩,⟨(R u93 Z1485 93),(R Z4786 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5466,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R (R Z6292 u64 64) u75 75),Z3051,Z3051⟩⟩,⟨⟨Z529,Z4308,Z529,Z529⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4863 u8 8),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z5579,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3306,Z6578,Z3306,Z3306⟩⟩,⟨⟨Z984,Z4462,Z984,Z984⟩,⟨Z1844,Z5248,Z1844,Z1844⟩,⟨Z2678,Z5722,Z2678,Z2678⟩,⟨Z3505,(R (R Z6723 u68 68) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z1200,Z4587,Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5358,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2949,(R Z6010 u68 68),Z2949,Z2949⟩,⟨Z3783,(R (R Z7291 u64 64) u74 74),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7541 u104 104),(R u65 Z21 65)⟩,⟨(R Z1329 u28 28),Z4663,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2193,Z5400,Z2193,Z2193⟩,⟨Z2986,Z6078,Z2986,Z2986⟩⟩,⟨⟨Z277,Z4196,(R (R Z7816 u64 64) u104 104),Z277⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4810 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2358 109),Z5500,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u108 108),Z6412,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4348,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1757,(R Z4902 u8 8),Z1757,Z1757⟩,⟨(R u113 Z2549 113),Z5615,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R Z6620 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z1042,Z4507,Z1042,Z1042⟩,⟨Z1934,Z5276,Z1934,Z1934⟩,⟨Z2769,Z5756,Z2769,Z2769⟩,⟨Z3632,(R (R Z6847 u64 64) u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R (R Z7611 u64 64) u104 104),(R u1 Z38 1)⟩,⟨Z1404,Z4698,Z1404,Z1404⟩,⟨(R (R Z2240 u75 75) u108 108),Z5429,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3007,(R Z6142 u108 108),Z3007,Z3007⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4227,(R Z7848 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1564 29),(R Z4828 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5532,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3199,Z6444,Z3199,Z3199⟩⟩,⟨⟨Z906,Z4385,Z906,Z906⟩,⟨Z1799,Z5213,Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z5658,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3413,(R (R Z6652 u64 64) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z1114,Z4532,Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z5304,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2813 u39 39),Z5840,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3675,(R Z6869 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u8 8),(R Z7748 u108 108),(R u1 Z92 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z4772 u8 8),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2302 45),Z5451,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,(R Z6212 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z408 1),Z4262,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1606,(R Z4848 u8 8),Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z5553,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3259,Z6558,Z3259,Z3259⟩⟩,⟨⟨Z942,Z4426,Z942,Z942⟩,⟨Z1828,Z5233,Z1828,Z1828⟩,⟨(R u56 Z2645 56),Z5701,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3465,(R Z6686 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1160,Z4556,Z1160,Z1160⟩,⟨Z2041,Z5330,Z2041,Z2041⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5980 u68 68),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3756,(R Z7035 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4026 u8 8),(R Z7795 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),(R Z4790 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5471,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,Z6368,Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4315,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1729,(R Z4869 u8 8),Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z5587,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3313,Z6586,Z3313,Z3313⟩⟩,⟨⟨Z989,Z4469,Z989,Z989⟩,⟨(R (R Z1867 u68 68) u104 104),Z5256,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2693 49),Z5733,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3540,(R (R (R Z6771 u68 68) u75 75) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z4599,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2150,Z5366,Z2150,Z2150⟩,⟨Z2959,(R Z6018 u68 68),Z2959,Z2959⟩,⟨Z3800,(R (R Z7362 u75 75) u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7545 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R Z1358 u74 74),Z4668,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2204,Z5411,Z2204,Z2204⟩,⟨Z2991,Z6086,Z2991,Z2991⟩⟩,⟨⟨Z289,Z4203,(R (R Z7822 u64 64) u108 108),Z289⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4814 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z5507,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6420 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z5195,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z5635,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z6630 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1065,Z4516,Z1065,Z1065⟩,⟨Z1943,Z5282,Z1943,Z1943⟩,⟨Z2779,Z5768,Z2779,Z2779⟩,⟨Z3642,(R Z6851 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u8 8),Z7625,(R u1 Z42 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z4707,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2247,Z5436,Z2247,Z2247⟩,⟨Z3012,Z6154,Z3012,Z3012⟩⟩,⟨⟨(R u103 Z333 103),Z4234,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1568 29),(R Z4833 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z5537,Z2435,Z2435⟩,⟨Z3207,Z6536,Z3207,Z3207⟩⟩,⟨⟨Z921,Z4394,Z921,Z921⟩,⟨(R u103 Z1810 103),Z5219,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),Z5663,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3427,Z6660,Z3427,Z3427⟩⟩,⟨⟨(R Z1142 u88 88),Z4536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2015 103),Z5311,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),Z5854,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3708,(R (R Z6882 u64 64) u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4006 u8 8),Z7761,(R u1 Z102 1)⟩,⟨(R u92 Z1461 92),(R Z4777 u8 8),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 Z2313 109),Z5455,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R (R Z6232 u64 64) u74 74),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z466 14),Z4271,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z4853 u8 8),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2502 49),Z5566,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3291,(R Z6566 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z959,Z4434,Z959,Z959⟩,⟨Z1832,Z5238,Z1832,Z1832⟩,⟨Z2652,Z5711,Z2652,Z2652⟩,⟨Z3491,Z6696,Z3491,Z3491⟩⟩,⟨⟨Z1187,Z4568,Z1187,Z1187⟩,⟨(R (R Z2052 u8 8) u39 39),Z5338,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),(R Z5996 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3761,(R (R Z7145 u104 104) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4032 u8 8),(R (R Z7800 u104 104) u108 108),(R u1 Z207 1)⟩,⟨(R u93 Z1493 93),(R Z4796 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6374 u108 108),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4321,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1734,(R Z4875 u8 8),Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z5597,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R Z6598 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z995 24),Z4479,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1871,Z5261,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z5738,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,(R Z6801 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),Z4604,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2157,Z5371,Z2157,Z2157⟩,⟨Z2965,(R (R Z6028 u64 64) u68 68),Z2965,Z2965⟩,⟨Z3823,(R (R Z7380 u75 75) u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,Z7495,(R u1 Z8 1)⟩,⟨(R u93 Z1292 93),Z4619,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5379,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2975,Z6048,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z255 14),(R Z4043 u8 8),(R (R Z7807 u64 64) u104 104),(R u14 Z255 14)⟩,⟨(R u93 Z1498 93),(R Z4801 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5491,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3083,Z6384,Z3083,Z3083⟩⟩,⟨⟨(R u80 Z758 80),Z4334,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1750,(R Z4889 u8 8),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z5603,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3323,(R Z6606 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z1005,Z4493,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5267,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2737 56),Z5745,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3613,(R Z6812 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7556 u64 64),(R u65 Z30 65)⟩,⟨(R Z1382 u28 28),Z4683,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2212,Z5420,Z2212,Z2212⟩,⟨Z2997,(R Z6098 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z298 u78 78),Z4211,Z7833,(R Z298 u78 78)⟩,⟨(R u93 Z1535 93),(R Z4820 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5519,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,Z6428,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),Z5206,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z5646,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R Z6636 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1083 93),Z4525,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z5295,Z1956,Z1956⟩,⟨(R Z2784 u120 120),Z5781,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3651,(R (R Z6859 u68 68) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u8 8),Z7735,(R u65 Z68 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z4728,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2256,Z5442,Z2256,Z2256⟩,⟨Z3023,(R Z6182 u74 74),Z3023,Z3023⟩⟩,⟨⟨(R u103 Z344 103),Z4246,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1583 93),(R Z4839 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5544,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6544 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z928,Z4403,Z928,Z928⟩,⟨Z1821,Z5224,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z5670,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3455,(R Z6670 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R Z1147 u88 88),Z4546,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),Z5317,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2841 56),Z5868,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3722,(R Z6994 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4014 u8 8),(R (R Z7775 u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R u29 Z1477 29),(R Z4783 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5462,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,(R Z6270 u75 75),Z3048,Z3048⟩⟩,⟨⟨Z524,Z4292,Z524,Z524⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4859 u8 8),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5574,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3300,(R Z6574 u108 108),Z3300,Z3300⟩⟩,⟨⟨Z979,Z4450,Z979,Z979⟩,⟨Z1837,Z5245,Z1837,Z1837⟩,⟨(R Z2675 u120 120),Z5718,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3500,(R Z6710 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z1197 u88 88),Z4583,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5349,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),(R (R Z6004 u68 68) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3767,(R (R Z7270 u74 74) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R Z7531 u104 104),(R u1 Z18 1)⟩,⟨Z1307,Z4654,Z1307,Z1307⟩,⟨(R Z2187 u74 74),Z5387,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2983,Z6068,Z2983,Z2983⟩⟩,⟨⟨(R u14 Z267 14),(R Z4048 u8 8),(R (R Z7811 u64 64) u104 104),(R u14 Z267 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4806 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5496,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u92 Z3091 92),(R Z6398 u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4342,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1754,(R Z4895 u8 8),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z5608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R Z6614 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u92 Z1024 92),Z4503,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1924,Z5272,Z1924,Z1924⟩,⟨(R u56 Z2750 56),Z5752,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3618,(R (R Z6841 u68 68) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7591,Z35⟩,⟨(R u92 Z1388 92),Z4688,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5425,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3002,Z6132,Z3002,Z3002⟩⟩,⟨⟨Z317,Z4219,(R Z7842 u64 64),Z317⟩,⟨(R u29 Z1555 29),(R Z4825 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z5526,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),Z6436,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,Z4382,Z894,Z894⟩,⟨(R u103 Z1796 103),Z5210,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),Z5654,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z6643 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1107 24),Z4529,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5300,Z1969,Z1969⟩,⟨(R u56 Z2791 56),Z5809,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3663,(R (R Z6863 u68 68) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3996 u8 8),(R Z7743 u104 104),(R u1 Z89 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z4769 u8 8),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2297 45),Z5447,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,(R (R Z6202 u74 74) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z381 80),Z4254,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1593 93),(R Z4844 u8 8),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5549,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3243,Z6552,Z3243,Z3243⟩⟩,⟨⟨Z934,Z4415,Z934,Z934⟩,⟨Z1825,Z5229,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z5696,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,Z6678,Z3462,Z3462⟩⟩,⟨⟨(R u24 Z1154 24),Z4550,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5325,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z5966 u68 68) u75 75),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3735,(R (R Z7015 u64 64) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4022 u8 8),(R (R Z7781 u64 64) u108 108),(R Z165 u12 12)⟩,⟨(R u93 Z1486 93),(R Z4787 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5467,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,Z6350,Z3052,Z3052⟩⟩,⟨⟨Z530,Z4310,Z530,Z530⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4865 u8 8),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z5580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3309,Z6580,Z3309,Z3309⟩⟩,⟨⟨Z985,Z4463,Z985,Z985⟩,⟨Z1847,Z5251,Z1847,Z1847⟩,⟨(R Z2679 u120 120),Z5723,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3506,(R Z6726 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1203 24),Z4588,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,Z5362,Z2133,Z2133⟩,⟨Z2950,(R Z6012 u68 68),Z2950,Z2950⟩,⟨Z3793,(R Z7307 u75 75),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7542 u104 104),(R u65 Z22 65)⟩,⟨(R Z1330 u28 28),Z4664,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,Z5401,Z2197,Z2197⟩,⟨Z2988,Z6080,Z2988,Z2988⟩⟩,⟨⟨Z283,Z4199,(R (R Z7817 u64 64) u104 104),Z283⟩,⟨(R u29 Z1507 29),(R Z4811 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z5501,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,Z6414,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4351,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1759,(R Z4903 u8 8),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z5620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R Z6624 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u29 Z1050 29),Z4512,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1936,Z5278,Z1936,Z1936⟩,⟨Z2770,Z5758,Z2770,Z2770⟩,⟨Z3633,(R (R Z6848 u68 68) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R Z7612 u108 108),(R u1 Z39 1)⟩,⟨(R Z1412 u75 75),Z4699,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2241 u75 75),Z5432,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3008,Z6146,Z3008,Z3008⟩⟩,⟨⟨Z329,Z4230,(R Z7851 u64 64),Z329⟩,⟨(R u29 Z1565 29),(R Z4829 u8 8),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5533,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3201,(R Z6446 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z907,Z4386,Z907,Z907⟩,⟨Z1800,Z5215,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z5660,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3417,Z6654,Z3417,Z3417⟩⟩,⟨⟨Z1131,Z4533,Z1131,Z1131⟩,⟨(R Z1974 u104 104),Z5305,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2827 103),Z5844,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3677,(R Z6870 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4002 u8 8),(R Z7749 u108 108),(R u1 Z99 1)⟩,⟨(R u92 Z1457 92),(R Z4773 u8 8),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2303 45),Z5452,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,(R Z6214 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z452 65),Z4264,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4849 u8 8),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2494 49),Z5554,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3260,Z6560,Z3260,Z3260⟩⟩,⟨⟨Z953,Z4427,Z953,Z953⟩,⟨Z1829,Z5234,Z1829,Z1829⟩,⟨(R u56 Z2646 56),Z5707,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3467,(R Z6688 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1161,Z4563,Z1161,Z1161⟩,⟨(R u56 Z2042 56),Z5334,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z5990 u68 68),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3758,(R Z7087 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4027 u8 8),(R (R Z7797 u104 104) u108 108),(R u1 Z200 1)⟩,⟨(R u93 Z1490 93),(R Z4792 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5472,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3066,(R Z6370 u104 104),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,(R Z4870 u8 8),Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z5593,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u120 120),Z6588,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u24 Z990 24),Z4470,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5257,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2705,Z5735,Z2705,Z2705⟩,⟨Z3564,(R (R Z6798 u68 68) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u24 Z1212 24),Z4601,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,Z5367,Z2151,Z2151⟩,⟨Z2961,(R Z6022 u68 68),Z2961,Z2961⟩,⟨Z3801,(R Z7367 u75 75),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7546 u108 108),(R u65 Z26 65)⟩,⟨Z1360,Z4670,Z1360,Z1360⟩,⟨Z2205,Z5415,Z2205,Z2205⟩,⟨Z2993,Z6088,Z2993,Z2993⟩⟩,⟨⟨Z292,Z4206,(R Z7824 u108 108),Z292⟩,⟨(R u93 Z1528 93),(R Z4815 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z5508,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6422 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4364,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z5197,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z5636,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R Z6631 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1070 93),Z4517,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z5283,Z1945,Z1945⟩,⟨Z2780,Z5772,Z2780,Z2780⟩,⟨Z3644,(R (R Z6855 u64 64) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u8 8),(R Z7626 u64 64),(R u1 Z43 1)⟩,⟨(R u92 Z1443 92),Z4722,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2248,Z5437,Z2248,Z2248⟩,⟨Z3016,Z6156,Z3016,Z3016⟩⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨(R u29 Z1569 29),(R Z4835 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u64 64),Z5539,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3208,(R Z6538 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z922,Z4395,Z922,Z922⟩,⟨Z1815,Z5220,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z5665,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3430,Z6662,Z3430,Z3430⟩⟩,⟨⟨(R Z1143 u88 88),Z4541,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2016 103),Z5312,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2831,Z5855,Z2831,Z2831⟩,⟨Z3710,(R (R Z6883 u64 64) u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4007 u8 8),(R (R Z7769 u104 104) u108 108),(R u1 Z103 1)⟩,⟨(R u29 Z1468 29),(R Z4778 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5457,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z6238 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z476 14),Z4277,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z4854 u8 8),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2505 49),Z5567,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3293,(R Z6567 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z960,Z4442,Z960,Z960⟩,⟨Z1833,Z5240,Z1833,Z1833⟩,⟨Z2662,Z5712,Z2662,Z2662⟩,⟨Z3493,(R Z6698 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z1192,Z4572,Z1192,Z1192⟩,⟨Z2083,Z5341,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3762,Z7165,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4037 u8 8),(R (R Z7801 u104 104) u108 108),(R u65 Z221 65)⟩,⟨(R u93 Z1494 93),(R Z4797 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5478,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6378,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4325,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1735,(R Z4883 u8 8),Z1735,Z1735⟩,⟨Z2522,Z5598,Z2522,Z2522⟩,⟨Z3318,(R Z6599 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z996 24),Z4486,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1879 45),Z5262,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z5740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3589,(R Z6804 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u29 Z1255 29),Z4610,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5372,Z2158,Z2158⟩,⟨Z2967,Z6030,Z2967,Z2967⟩,⟨Z3829,(R (R Z7381 u75 75) u108 108),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36338 ok36338)
