import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852565098911132447113276) (lf 8560226107782356140102) (lf 57349)) (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 11511056563710483300376) (lf 11275075624) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9003002018649834291348) (lf 828752501791981604) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 13355901063) (lf 3391789) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 810731502253277208) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187618913452080) (lf 900815588220796974) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810587) (lf 7305793433487435923464) (lf 1810587) (lf 1810587))) (node (node (lf 783713206178758790) (lf 3408225) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926672416805) (lf 810733700068573212) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 100063880413238) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 828743699055116308) (lf 7852630117) (lf 7852630117))) (node (node (lf 30238650343447) (lf 783715955963707422) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 954849988058808350) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 698139315229851656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 129756331606096) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 117656066375747) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 810742499248603180) (lf 516123) (lf 516123)) (node (lf 135804250415255) (lf 114359611818032) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128487) (lf 918817892102406168) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 95665833902126) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 9395634188) (lf 8389369933) (lf 8389369933))) (node (node (lf 1225005487863463944) (lf 3309929) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 26941189349391) (lf 900805693824106524) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 14227767360) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 118758262374436) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 918841537910636588) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 85221546786828) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 135255903092846) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 6641539518842936737816) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 900814491796176940) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 1071986464089030764) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 101716168335525) (lf 83571205996568) (lf 101716168335525) (lf 101716168335525)) (node (lf 56630687948871) (lf 918833288352202804) (lf 56630687948871) (lf 56630687948871)) (node (lf 1826975) (lf 8560117989505461846028) (lf 1826975) (lf 1826975))) (node (node (lf 15944596496389) (lf 3277173) (lf 15944596496389) (lf 15944596496389)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 13422559304) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 14496235568) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 98960543318068) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 783718700582027304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 882790748645785614) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 882806686598234160) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 774702703086764056) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 11543740460) (lf 4362592303) (lf 4362592303)) (node (lf 119311374647448) (lf 135249057988616) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 7379454319987958022172) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 12214337590) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 135249460641806) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 774706003769131038) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 116556554731598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 114362363281476) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280507017) (lf 116553870237760) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 7822320299542938452008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 12348489755) (lf 119311307530437) (lf 119311307530437)) (node (lf 1103514964915290292) (lf 8560172056890246201400) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 286727) (lf 1958079) (lf 9002983999846767853648) (lf 286727)) (node (lf 10478164980977407000588) (lf 116553870327843) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 783720897457799212) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106488855) (lf 1062939682415673380) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1677795335) (lf 3457327) (lf 1677795335) (lf 1677795335)) (node (lf 6715398561535624495238) (lf 7527091320773662916632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 918829987938271278) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 7674737322161552801800) (lf 1728715) (lf 1728715))) (node (node (lf 95668115988614) (lf 3514795) (lf 95668115988614) (lf 95668115988614)) (node (lf 90673421238059478307651596) (lf 819740898383806492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135164195684672269221896) (lf 13422362688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 107762206408726) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832446984211) (lf 963857187447791646) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593337364) (lf 900806792127774750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 882790748243132424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 127557845188696) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1597587) (lf 3490055) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 10939760736) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564861) (lf 819749696624312364) (lf 1564861) (lf 1564861)) (node (lf 122609976533143) (lf 130852286480432) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339370061861) (lf 112160387203096) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 100067638165556) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 114358605185036) (lf 14832803997) (lf 14832803997))) (node (node (lf 1543675923) (lf 3244397) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810471) (lf 7822338307344378200092) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 786496) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 11140464678) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985488007) (lf 94568939520044) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 10603986974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465225) (lf 936833944040112140) (lf 5436465225) (lf 5436465225)) (node (lf 16040960209) (lf 7969741127546529169444) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 711652310450946072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 954857684640317484) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332377) (lf 81372987424776) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1946263563) (lf 3293511) (lf 1946263563) (lf 1946263563)) (node (lf 128105521160359) (lf 6641539521041959993372) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 954862083492184116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 9002677718788222386190) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 1071952929991475342) (lf 6420223629252828135454) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 112156629123148) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760168) (lf 16375513136) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 31337759285257) (lf 107214464090164) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957927) (lf 7379517376979811090472) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 1044920335231418382) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1062950674377408560) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 774702705234247704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 819750794927980590) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 8560027915313891016712) (lf 778333) (lf 778333))) (node (node (lf 918820095354028164) (lf 3424599) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 7896125297933001785398) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 7969822180245194080270) (lf 1925351) (lf 1925351))) (node (node (lf 117110136316053) (lf 10201096216) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 8322285646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 130855037943876) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007061) (lf 1335360) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 7896125290236420390952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237829) (lf 13288824902) (lf 121510599237829) (lf 121510599237829)) (node (lf 1684411689229664310) (lf 9002902921859335503928) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 103914386137229) (lf 8322138179) (lf 103914386137229) (lf 103914386137229)) (node (lf 833265998702641304) (lf 95669054717996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 4899151881) (lf 3391797) (lf 4899151881) (lf 4899151881)) (node (lf 8486322024707295297670) (lf 819738703387082776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 963865983540903982) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525))) (node (node (lf 5435940877) (lf 3228003) (lf 5435940877) (lf 5435940877)) (node (lf 130303739076749) (lf 900805692213428252) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 13690830912) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 134150485868566) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301523) (lf 774711505823563816) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573477) (lf 7822338308443889827870) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028331806735) (lf 1062934733338279944) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318350) (lf 135254426697816) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 1597564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 94563235004460) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 972885282054144068) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 57728185999397) (lf 10201186328) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840311429) (lf 12080119860) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338135) (lf 130851279847436) (lf 6510338135) (lf 6510338135))) (node (node (lf 14161191059) (lf 3211631) (lf 14161191059) (lf 14161191059)) (node (lf 91277957880799342247591950) (lf 954848888547295260) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668906121) (lf 954873077803106376) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 118758396592166) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 774711499179786280) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 1071941932861472780) (lf 6510223433) (lf 6510223433)) (node (lf 1941737) (lf 8560118002699601379364) (lf 1941737) (lf 1941737)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 7527028270378879615000) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 94566322126892) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438467608) (lf 9127198728) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 3020136461) (lf 3391821) (lf 3020136461) (lf 3020136461)) (node (lf 128104447385737) (lf 7526983236581629083676) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 117659824472116) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 107761669537806) (lf 843877) (lf 843877))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719405) (lf 92369580261406) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353596925313064) (lf 114361557975096) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10330428896601853558792) (lf 98964368547892) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 738675560972320788) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 1098986069003108400) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 783709902341521432) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 819750798014988334) (lf 12819226783) (lf 12819226783)) (node (lf 761883) (lf 828737101985349640) (lf 761883) (lf 761883))) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772016811) (lf 774704904257503260) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 954863182198456374) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891))) (node (node (lf 117110136283269) (lf 878297595318222876) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 14228095060) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 118760544075846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 972878684850667668) (lf 13423108168) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558569) (lf 954855485617061928) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 15838961772) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 9003056044246666379320) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 990895282651873420) (lf 14228676692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499739) (lf 810742496161595436) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 101158828245019) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 10201071640) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 116559910174766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321693) (lf 9003056017858387312648) (lf 6510321693) (lf 6510321693))) (node (node (lf 3288440841) (lf 3178857) (lf 3288440841) (lf 3288440841)) (node (lf 1062952877763674252) (lf 85768349941788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 6443089984) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 101166076067876) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 810742495423397932) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 963857187447881758) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028197523471) (lf 9395462156) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 135255500439656) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 702645111196188696) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 11543248940) (lf 1466523) (lf 1466523)) (node (lf 1777753) (lf 1062958374113345606) (lf 1777753) (lf 1777753))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128457) (lf 954846692208443416) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 7822338320538517733428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 936825693676109836) (lf 6376054815) (lf 6376054815))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 85770229104668) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 109959484915784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 12348489776) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 95668451000366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 774711503206318120) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 10403037198) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 972868784883105830) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 756688308603781144) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 963864884700430380) (lf 12684992669) (lf 12684992669)) (node (lf 119311441666201) (lf 114358336749576) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 95118293049483) (lf 3408207) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 86871887822876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486466154191170060422) (lf 918834384642506806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 127552879132686) (lf 843843) (lf 843843))) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 7527046288075924013086) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551661581) (lf 13690994764) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 130854232637496) (lf 15638241449) (lf 15638241449))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418967) (lf 92365419708456) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 1044920335634071572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 1098997064119550000) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 783709906368053272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 963865983540789294) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 104576584825608356753915930) (lf 7674674271766769500168) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 59926672416811) (lf 783712101364776988) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745221) (lf 116560447045686) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 118757188632596) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 819742000042917918) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 85221681618958) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 134153707094086) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269787) (lf 112163272900684) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 954855486422417448) (lf 35737953542169) (lf 35737953542169)) (node (lf 8117540287063797563540) (lf 16510050422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347548) (lf 8560226106682844512324) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 286725) (lf 2023663) (lf 8560262136579375169606) (lf 286725)) (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 92367299018792) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367))) (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 100616656707719) (lf 98966247473176) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 900815589428756526) (lf 565315) (lf 565315)) (node (lf 1827027) (lf 7674728314962298044424) (lf 1827027) (lf 1827027))) (node (node (lf 86871016292486) (lf 3440993) (lf 86871016292486) (lf 86871016292486)) (node (lf 59926672416781) (lf 810733701276532764) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 12214829110) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 891794094777827348) (lf 7315693637) (lf 7315693637))) (node (node (lf 47830836387863) (lf 86865915412510) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 86867861569566) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 10402988040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 130855843250256) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 1335392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 819749694476828716) (lf 1007679) (lf 1007679)) (node (lf 135804116164807) (lf 118757658394672) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 7822338305145354944536) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 11677958190) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 101164465455116) (lf 6241755165) (lf 6241755165))) (node (node (lf 1225023082331226124) (lf 3342697) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 26941189316623) (lf 109961632350236) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 116556554731584) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 127554355527716) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985488019) (lf 94568939372588) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 954849990743326750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 828747552983023628) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 135256305746036) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 711652308303462424) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 918828888426643500) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348761) (lf 76974940848136) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13624500363) (lf 3162439) (lf 13624500363) (lf 13624500363)) (node (lf 92919941079177) (lf 10201563160) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834057990151) (lf 954862082686828596) (lf 47834057990151) (lf 47834057990151)) (node (lf 53332690018385) (lf 9002839847275296391180) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 29139004497941) (lf 3309941) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458745999) (lf 10469769244) (lf 131404458745999) (lf 131404458745999)) (node (lf 7181295691) (lf 109959485063240) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 15570108464) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301641) (lf 900818886352986164) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 95668786282536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 891813885987192880) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 7527046284777389129752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 7896017207143898185774) (lf 4362592287) (lf 4362592287)) (node (lf 977398781112287384) (lf 6125057697579801018376) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485291) (lf 756690505747988508) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 100063880151094) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 8560036925811680657422) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 89620398997528) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 117654187327566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 118760409858116) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428007063) (lf 117653516083264) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 7896107275837910876200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771155) (lf 13153894427) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705476960436) (lf 9002893914660080746552) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 548871) (lf 16577847519) (lf 9003056057440805912656) (lf 548871)) (node (lf 10478164998020038606868) (lf 117653516173379) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 833265998702641304) (lf 7527055302971760164908) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65426915254295) (lf 91269867372582) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 2751537159) (lf 3506479) (lf 2751537159) (lf 2751537159)) (node (lf 8486322024707362447522) (lf 7822239225953552613400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 112161863598126) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 7969885227341442498568) (lf 1728667) (lf 1728667))) (node (node (lf 783713206178758790) (lf 3539297) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739125925) (lf 819740900531290140) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 109959484866624) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447049751) (lf 10603749406) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 900806793335734302) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 891797947497889800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 129756868477016) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 8322285635) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 1044936279022436408) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 918817895189413912) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 98961281515572) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832738461) (lf 118756651761676) (lf 14832738461) (lf 14832738461))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 61026049777679) (lf 918820092333621276) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 8322285632) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 101166210285606) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171532423) (lf 107213927219244) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 86869740879902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 972862741059141644) (lf 6510223439) (lf 6510223439)) (node (lf 1958121) (lf 8560036937906308562980) (lf 1958121) (lf 1958121)))) (node (node (node (lf 10000375941) (lf 3293463) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 86871619387416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 963864884029276204) (lf 4094074909) (lf 4094074909)) (node (lf 48933972287513) (lf 82472499068936) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 24740957888523) (lf 3342663) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447402121) (lf 6715326497336932417564) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 116560312827956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348688) (lf 91268994875406) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 46732801187861) (lf 3309943) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664260750) (lf 756691603112132638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 13690847308) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 16509747248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945329673) (lf 12080021539) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 819747496393097256) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1062934733740933134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415253) (lf 1071957873766367280) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 6789149491433807593480) (lf 761939) (lf 761939))) (node (node (lf 918828891447050372) (lf 3178841) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234443) (lf 774704902110019612) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 918834385984782390) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 9002947934765865107470) (lf 1990887) (lf 1990887))) (node (node (lf 99516339626117) (lf 13087473688) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 783713203023888414) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 1015886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 134153572876356) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007049) (lf 548928) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 918826689403387944) (lf 1515577) (lf 1515577)) (node (lf 134705007239381) (lf 13959913552) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 8560226100085774745656) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 116554675683395) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717040758936) (lf 783720901484331052) (lf 101717040758936) (lf 101717040758936)) (node (lf 103367511432038939215151174) (lf 1044926383417786406) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 4899282953) (lf 3424565) (lf 4899282953) (lf 4899282953)) (node (lf 1384489) (lf 918817891968090136) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 95663954706478) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 9002947931467330224136) (lf 6510321749) (lf 6510321749))) (node (node (lf 3288457225) (lf 3260771) (lf 3288457225) (lf 3288457225)) (node (lf 846771849111306380) (lf 85767141982236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013063) (lf 112158508154944) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 135249997512726) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834835) (lf 13087604776) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447589) (lf 918821191845249054) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028197556295) (lf 698136016963354636) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648378493627318318) (lf 129757942218856) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 6346382606463792283672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 954857684640202796) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 1044942876092203076) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 57727112224777) (lf 83571205849112) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 98964368523316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338127) (lf 134149814779916) (lf 6510338127) (lf 6510338127))) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943850287122169870) (lf 963856087936253980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 963880277192065096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 94566322036780) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796951) (lf 7379472340983537303592) (lf 31339772796951) (lf 31339772796951)) (node (lf 12396644407632502292552) (lf 1107970729880502284) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906709713) (lf 9002839860469435924516) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 7895963151853741735960) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107741) (lf 954857685445673004) (lf 8389107741) (lf 8389107741)) (node (lf 12691792317210304249880) (lf 101164197019656) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 5167620109) (lf 3457357) (lf 5167620109) (lf 5167620109)) (node (lf 128105521160329) (lf 711654508266242076) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 12080382004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 827459) (lf 108861181181966) (lf 827459) (lf 827459))) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 756691607138664478) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 954875279510765644) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 118759604551736) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573028832560988180) (lf 100066497658934) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669479) (lf 819747499480105000) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 747682760227078164) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 1044949469739221040) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 56628003266567) (lf 783709903281045528) (lf 56628003266567) (lf 56628003266567)) (node (lf 1564847) (lf 918829986595995694) (lf 1564847) (lf 1564847)) (node (lf 778323) (lf 1098953083654111240) (lf 778323) (lf 778323))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 94568469331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 963870381587415094) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 107762072190996) (lf 1990851) (lf 1990851))) (node (node (lf 6641530511650192507012) (lf 810733698323603484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 810734799580200990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 14362083414) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7969822186296669536392) (lf 13422362691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 92365419823144) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 15973179502) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7674737355146901635140) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 116556554731587) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007677) (lf 7822230229749414133804) (lf 1007677) (lf 1007677)) (node (lf 122610110881991) (lf 101165472088112) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110512261111943) (lf 3178809) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 83571205734424) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 963865984212058158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820749) (lf 78074720927756) (lf 6241820749) (lf 6241820749))) (node (node (lf 5435924489) (lf 3211625) (lf 5435924489) (lf 5435924489)) (node (lf 8707709974640019669132) (lf 10469507100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 639040) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 107763145932836) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 878300894926897196) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 86867861684254) (lf 134702591025301) (lf 134702591025301)) (node (lf 100948774286038799349235726) (lf 10403020812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958119) (lf 134156257230956) (lf 1958119) (lf 1958119)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 94566322012204) (lf 1400987) (lf 1400987)) (node (lf 53332287348821) (lf 1071965573368102982) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999369) (lf 117657945423896) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 7896125296833490157620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 7305739392490930634764) (lf 6375989279) (lf 6375989279))) (node (node (lf 15944596496403) (lf 3482023) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384971407) (lf 954848889352650780) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 7896161336625625464904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 13153894448) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 107214061436974) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 783718698434543656) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1044926379994775590) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 6420241640352802766872) (lf 125905424130181) (lf 125905424130181)) (node (lf 103915929829532) (lf 117659287601196) (lf 103915929829532) (lf 103915929829532)) (node (lf 119311307448473) (lf 118756383326216) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112710479093899) (lf 3457359) (lf 112710479093899) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 711654511353249820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 100060793143350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942147) (lf 129751902421006) (lf 942147) (lf 942147))) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703017) (lf 774706002561171486) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 13691224140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 134152767569976) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094462613) (lf 100063880175670) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 11274813480) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 738675561106538518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1099005860212703280) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 7527082313574408159256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 95663954591790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 7969822176946659196936) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 3539291) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926403964965) (lf 783712103512260636) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 963870382258569270) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957683957892) (lf 774708756708950046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864371) (lf 100066161770526) (lf 64325255864371) (lf 64325255864371)) (node (lf 121509793800333) (lf 10402881584) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 135253218738246) (lf 15906726093) (lf 15906726093))) (node (node (lf 237595) (lf 112161125564492) (lf 237595) (lf 237595)) (node (lf 31339638497305) (lf 116559507521576) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406036) (lf 16509788278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347516) (lf 8560262135479863541828) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 548869) (lf 2023615) (lf 9002983994349209714758) (lf 548869)) (node (lf 1269899) (lf 112158508154947) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 11275305000) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106587159) (lf 891802896575283236) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 7305658333200028598407) (lf 3506477) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 810731504132325400) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 7969876220142187741192) (lf 1827019) (lf 1827019))) (node (node (lf 95667109314694) (lf 3473761) (lf 95667109314694) (lf 95667109314694)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 109956397858880) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 10066722838) (lf 7315693605) (lf 7315693605))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 10603724830) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 85221278351368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 134154378182736) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 786499) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 7822239236948668891180) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 127553751547952) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 756688309476966532) (lf 3473723) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57728185999399) (lf 7896125281440327368728) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 819754093462863924) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 107761535320076) (lf 8389369885) (lf 8389369885))) (node (node (lf 1225023082331226120) (lf 3178861) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 61026184060967) (lf 900805695703154716) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 117654187327552) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 134151425392676) (lf 7986815079) (lf 7986815079))) (node (node (lf 118208171532435) (lf 107213927071788) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 963857188119035934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 882790748511567884) (lf 5436465229) (lf 5436465229)) (node (lf 16040960233) (lf 747687701318516772) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 112161729380396) (lf 4362575901) (lf 4362575901)) (node (lf 48934106505241) (lf 6789032397843495747592) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 6198817663272125448220) (lf 128104447402149) (lf 128104447402149)) (node (lf 56630687883271) (lf 963869282075787316) (lf 56630687883271) (lf 56630687883271)) (node (lf 12986944728738600517712) (lf 8707800028486463782924) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46731190542357) (lf 3162487) (lf 46731190542357) (lf 46731190542357)) (node (lf 855780147877691534) (lf 10469998620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302214667) (lf 13422788680) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 15838576688) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346057) (lf 954862082686738484) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104703966975552176150) (lf 810740298346299432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 936833944174329870) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 936849882931986480) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 774702704026288152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 119311374549144) (lf 6789140484234552836104) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 7181033515) (lf 92369446043676) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 900819987475267638) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 936826793187737614) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 107212585041944) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 774706005648179230) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082885) (lf 14362001486) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 127556503011396) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 13087014976) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 900812290893873192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 13154607172) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548883) (lf 135255903944894) (lf 9003056061838852423768) (lf 548883)) (node (lf 10478164998020038606860) (lf 639043) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 783720898397323308) (lf 101717040857256) (lf 101717040857256)) (node (lf 47834326425623) (lf 882796796832153638) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 4899020807) (lf 3162419) (lf 4899020807) (lf 4899020807)) (node (lf 8486285992611741450374) (lf 819738701508034584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 918829989817319470) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131))) (node (node (lf 1006739465) (lf 3162467) (lf 1006739465) (lf 1006739465)) (node (lf 103915460010125) (lf 100066027552796) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 112155421147200) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 114359276273686) (lf 16443580645) (lf 16443580645))) (node (node (lf 84022336846697872777953286) (lf 13087522846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 109961766567966) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806791) (lf 936833943771676680) (lf 61028331806791) (lf 61028331806791)) (node (lf 61030076637231) (lf 130856380121176) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 13087244384) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 819749698503360556) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 891820488761327684) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 900812294652502150) (lf 3408193) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 57727649128485) (lf 963853888912998424) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 963869282075672628) (lf 125908377247941) (lf 125908377247941)) (node (lf 121510263619740) (lf 127552744914956) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 112160655638556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013001) (lf 1015872) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 107763280150566) (lf 7449927751) (lf 7449927751))) (node (node (lf 118209782210711) (lf 11543085091) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 10604216350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 1044920335097200652) (lf 5436448841) (lf 5436448841)) (node (lf 16040927441) (lf 828752495148138532) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 711652312329994264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 94564443078700) (lf 8389107765) (lf 8389107765)) (node (lf 53332287234073) (lf 90169080578056) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 42333143932939) (lf 3457353) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168319113) (lf 711654507326717980) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 954862085371232308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457315920) (lf 9529851918) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 7379454321087469649950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1053954476615417994) (lf 112158508171340) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 107764488110136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846101) (lf 12080144436) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669491) (lf 7896026211044618059816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1071941932995690510) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 1098979471933243440) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 774702707113295896) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 819750796135940142) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 7969741112153366380552) (lf 761931) (lf 761931))) (node (node (lf 918828892453707914) (lf 3211609) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 112162400469046) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 117661971955796) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 135253084520516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 828746454143238280) (lf 1597504) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 112161460944936) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 14496235547) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 9002947957855609290808) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 116561319559252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101716906541208) (lf 810742495222071340) (lf 101716906541208) (lf 101716906541208)) (node (lf 103366625961301253300994070) (lf 1062940781927301158) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 83568118726680) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 11677581358) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 8560262102494514708488) (lf 6510321741) (lf 6510321741))) (node (node (lf 5435940873) (lf 3309923) (lf 5435940873) (lf 5435940873)) (node (lf 1062952877763674276) (lf 954848888547180572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035271) (lf 116553870327872) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 91270471270436) (lf 15906676933) (lf 15906676933))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 112160789856286) (lf 134702859493557) (lf 134702859493557)) (node (lf 43435743043599) (lf 698139315498287116) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503516619794991923246) (lf 130857453863016) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 4630585349) (lf 3457291) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 6641530511643681980440) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 963864884029161516) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 1062957274601717828) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 31339370061833) (lf 954846690329395224) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 900818887963639860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338079) (lf 135249326424076) (lf 6510338079) (lf 6510338079))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 85768350056476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7969930299079227113608) (lf 109957605867592) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 130853024677926) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 900827139535339566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 774711501327269928) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 698139315632504846) (lf 14027432137) (lf 14027432137)) (node (lf 1941713) (lf 8560262117887677497380) (lf 1941713) (lf 1941713)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 756688306724732952) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764553) (lf 107761266884616) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 5167751181) (lf 3490125) (lf 5167751181) (lf 5167751181)) (node (lf 828755251310133384) (lf 7822131141761518780444) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 963880284776317062) (lf 98964368785460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 876647) (lf 114358739402766) (lf 876647) (lf 876647))) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719401) (lf 6420241643651337650206) (lf 3288719401) (lf 3288719401)) (node (lf 44535388872717) (lf 963882476886474828) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 127555697705016) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988168) (lf 107214598307894) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669463) (lf 900812289283194920) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 85222083657748) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1062963868517138480) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 783709904489005080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564831) (lf 95662746632238) (lf 1564831) (lf 1564831)) (node (lf 778315) (lf 7231952413996934955016) (lf 778315) (lf 778315))) (node (node (lf 3154370575) (lf 3440987) (lf 3154370575) (lf 3154370575)) (node (lf 1417261) (lf 774704906136551452) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 100062001217590) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 108861583835156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822122132367603810436) (lf 918841536836894748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 14362312790) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 129755660517446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667656) (lf 13423370312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772715033) (lf 11274928168) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 16375513115) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 7969885260326791331908) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 810742497369554988) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 107762541953072) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 92919001325701) (lf 3211577) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061863) (lf 900803494800850968) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 117659421818926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941))) (node (node (lf 5436219405) (lf 3228009) (lf 5436219405) (lf 5436219405)) (node (lf 1062952877763625100) (lf 85770228989980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 8322138176) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 108862657576996) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 94562496806956) (lf 100615582834823) (lf 100615582834823)) (node (lf 103915996881045) (lf 10603839518) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929465358) (lf 738675560435449868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 135255768875116) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 702645113075236888) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 900814489917128748) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48934106603593) (lf 1071971070926241872) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 89462576903014139050622984) (lf 963853891463200792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 918833286473154612) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 7674674273965792755724) (lf 1827031) (lf 1827031))) (node (node (lf 29139004465171) (lf 3178869) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015105872015) (lf 116558702215196) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 116561655005256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 13288128560) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 747682759824424974) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 8560118003799113007142) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 6641602569237720039448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 11543511084) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 127552476479496) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 112711552835723) (lf 3539279) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962468488) (lf 6346436651858344083484) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 954863182198341686) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 130851414065166) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477613) (lf 7822194193255813709854) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 963886874261880910) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638012073) (lf 135252279214136) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307280507029) (lf 109955995164736) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 7527172394363048755240) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 11007123492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 7305793459875714990136) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 810731501045317656) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702576) (lf 11677466670) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538393350181) (lf 95667980976156) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 117659958689846) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 134150351650836) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957885309060) (lf 774706001822973982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987412501) (lf 918821190502973470) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886822541) (lf 129752774959212) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 118761215164496) (lf 15906726061) (lf 15906726061))) (node (node (lf 253979) (lf 112156629106755) (lf 253979) (lf 253979)) (node (lf 35737953443865) (lf 963862685677174824) (lf 35737953443865) (lf 35737953443865)) (node (lf 9002984002601856041108) (lf 747687708499165220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675216444) (lf 9002983993249698086980) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 155655) (lf 1958111) (lf 8560262142076933308496) (lf 155655)) (node (lf 1286173) (lf 112163273277516) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 6715398563727063498796) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426915254343) (lf 1044925283906158628) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 819738699360550936) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 918829986730311726) (lf 614467) (lf 614467)) (node (lf 1826971) (lf 8560172030501967134728) (lf 1826971) (lf 1826971))) (node (node (lf 95668115988618) (lf 3490145) (lf 95668115988618) (lf 95668115988618)) (node (lf 90671650296583557193433100) (lf 810733703155580956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485877828) (lf 109957605818432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 101165136543766) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836371475) (lf 89620801503262) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 86869740617758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 828747552714588168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 135253889826896) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1597579) (lf 3358983) (lf 1597579) (lf 1597579)) (node (lf 105014031999119) (lf 1597536) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558540946620442) (lf 7896026213243641315372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164759) (lf 129752774836272) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 900803497552822404) (lf 3506491) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112241161) (lf 918817893310365720) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 819754094670823476) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045))) (node (node (lf 1225023082331209736) (lf 3195245) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 61026184060943) (lf 918820091125661724) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 14362001472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 135250937036836) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145171) (lf 954857684640227372) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 891797947766325260) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958125) (lf 6789149506826970382372) (lf 1958125) (lf 1958125)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 711652309242986520) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 918828890305691692) (lf 8389140541) (lf 8389140541)) (node (lf 53332287332425) (lf 78074452492296) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 101716168335497) (lf 6346391615862070296604) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821735768226848834) (lf 12080234548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12986944728738600517712) (lf 6051198666989325418510) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664260774) (lf 6346436652957855711262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 99740291179273090748661770) (lf 963882476215320652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621353597059760200) (lf 15972810800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48932092846103) (lf 98962489499700) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407757334) (lf 98967321215016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 972862741193359374) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 1044936275599491120) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 7895981166252251250712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 819750793988456494) (lf 4228309023) (lf 4228309023)) (node (lf 119311240331416) (lf 7969732104954111623176) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 774704907278172292) (lf 3359063) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 756690507627036700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 109963377180726) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 1098956382188994574) (lf 1876131) (lf 1876131))) (node (node (lf 117108257235077) (lf 10200834072) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 783713200876404766) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 786510) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 524323) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 109962437656616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 13288128539) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684411689229664342) (lf 8560181064089500958776) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 1597518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040857240) (lf 783720899605282860) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232641372183) (lf 891803996086911014) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 2751668233) (lf 3195187) (lf 2751668233) (lf 2751668233)) (node (lf 8486322021408760414342) (lf 100065759117336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 954858784151945262) (lf 1663171) (lf 1663171)) (node (lf 999920077649821850) (lf 7969930263337716285448) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3288457229) (lf 3195235) (lf 3288457229) (lf 3288457229)) (node (lf 130304812884133) (lf 819740902410338332) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 112156629106752) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 86869740642334) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 918821190637289502) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523106831) (lf 1044920334828765192) (lf 44535523106831) (lf 44535523106831)) (node (lf 61029808201775) (lf 134154915053656) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 1015875) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 918828887084367916) (lf 1548443) (lf 1548443)) (node (lf 8191327264458147414166) (lf 936856485035114564) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 900812294652502148) (lf 3440961) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31338833158153) (lf 83569326800920) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 98962489475124) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 918820094212669468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 112163608428616) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 114360350015526) (lf 7449927719) (lf 7449927719))) (node (node (lf 6715326495144419672198) (lf 11543273516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 6420241649148895789096) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1062934733606715404) (lf 6510223437) (lf 6510223437)) (node (lf 1958097) (lf 1044925280483147812) (lf 1958097) (lf 1958097)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 7379454317788934766616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 11543363628) (lf 4094009373) (lf 4094009373)) (node (lf 12691760790363645214744) (lf 91268592222216) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1946263557) (lf 3162443) (lf 1946263557) (lf 1946263557)) (node (lf 128105521160357) (lf 7379409283991684235292) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 963869282746941492) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 101164599672846) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 756691605259616286) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 954875277631717452) (lf 1679437) (lf 1679437)) (node (lf 1621353597059530792) (lf 108863999754296) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 48932092846089) (lf 13087703092) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015777091751) (lf 819747497601056808) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 9932333076) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300565) (lf 1107986671322202160) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 79187223900077411688054791) (lf 3309861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 30239724199943) (lf 6715398552731947221016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564855) (lf 100067235512366) (lf 1564855) (lf 1564855)) (node (lf 1007709) (lf 8560036922513145774088) (lf 1007709) (lf 1007709))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 774704903049543708) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 918834387863830582) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 9932505108) (lf 1892515) (lf 1892515))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 810734798640676894) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 14227865684) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478765) (lf 114362497499206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 972861642219094152) (lf 8322048064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 918826691282436136) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307415701) (lf 15570526312) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 9002983986652628320312) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 990895282651873428) (lf 14227767363) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 1071947981182058534) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 92919001325703) (lf 3408183) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 83569326686232) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943860034904130) (lf 95665833754670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389402717) (lf 9002983960264349253640) (lf 8389402717) (lf 8389402717))) (node (node (lf 5436219407) (lf 3342691) (lf 5436219407) (lf 5436219407)) (node (lf 1062944631225090188) (lf 963856087936139292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 117653516173376) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 11006246948) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 878297596391964716) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 918821193724297246) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029271330887) (lf 698140415009931276) (lf 61029271330887) (lf 61029271330887)) (node (lf 1958123) (lf 134155988795496) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7526974227183351070744) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 94564442964012) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 936857584546742342) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57728186064937) (lf 116558433779736) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 109963242962996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054863) (lf 828739301008605196) (lf 6376054863) (lf 6376054863))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 10469621788) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 13422411848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 135251071254566) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 918841538044854318) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 94569274638376) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027423944) (lf 698140415144149006) (lf 14027423944) (lf 14027423944)) (node (lf 1908945) (lf 828753594659766310) (lf 1908945) (lf 1908945)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 92369177608216) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 954857687324721196) (lf 12685058205) (lf 12685058205)) (node (lf 119311441764505) (lf 108860778528776) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217805837) (lf 3359055) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 711654509474201628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 12080611380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942183) (lf 118756785979406) (lf 942183) (lf 942183))) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477615) (lf 774706001621647390) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162573) (lf 117661435084876) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 129754720993336) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560971784) (lf 12214362166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968418983) (lf 963862685005905960) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 882790749048438804) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1098992666072973360) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 954858784151830574) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 680011) (lf 7305739390291907379208) (lf 680011) (lf 680011))) (node (node (lf 5301854223) (lf 3473755) (lf 5301854223) (lf 5301854223)) (node (lf 26941055131685) (lf 6715398554930970476572) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 12214452278) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 114359142055956) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 810734802667208734) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 1015904) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 130855172161606) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 972878684850651272) (lf 109959484866627) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953542185) (lf 92367298871336) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 16509747227) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 8560181070686570725444) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 14362894422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 98967589650476) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 108862053597232) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110511187370117) (lf 3277113) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 11677728814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820701) (lf 91268860657676) (lf 6241820701) (lf 6241820701))) (node (node (lf 5436219401) (lf 3260777) (lf 5436219401) (lf 5436219401)) (node (lf 1433647) (lf 900805692616146972) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 116554675683392) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 114360215797796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879239) (lf 918828892922937388) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702859460773) (lf 86869740732446) (lf 134702859460773) (lf 134702859460773)) (node (lf 100949364644900102929432590) (lf 747682759690207244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958063) (lf 134156391448686) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 48934106603545) (lf 1062977065811017832) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 89464347826477860678582280) (lf 10201333784) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 112162266251316) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 7969822179145682452492) (lf 14967038111) (lf 14967038111))) (node (node (lf 46731190509587) (lf 3195253) (lf 46731190509587) (lf 46731190509587)) (node (lf 131404458746023) (lf 954848891231698972) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 13959299120) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 13087653934) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 783718699374067752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 85221681004558) (lf 14430150867) (lf 14430150867)) (node (lf 7852679219) (lf 8560262118987189125158) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 6715389545532692463640) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 94566322274348) (lf 4362592311) (lf 4362592311)) (node (lf 977398781112287384) (lf 134149546344456) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 95118293049477) (lf 3293521) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962452104) (lf 6420223628153316507676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453701) (lf 100062001102902) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 134149948997646) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3539325) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362477609) (lf 7895981169550786134046) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 14227767374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 108864805060676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094462601) (lf 112155286855744) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 900812289685913640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 1269808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706416484532) (lf 7674728341350577111096) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 7822230218754297856024) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047669808) (lf 95665833639982) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810635) (lf 9002839845076273135624) (lf 1810635) (lf 1810635))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055082509) (lf 6715425576528734748700) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 12214599734) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 135249863294996) (lf 7047258149) (lf 7047258149))) (node (node (lf 1237015) (lf 878296495940796446) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 86866653610014) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 698134917183275016) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 127557308317776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 112163273048140) (lf 1286299) (lf 1286299)) (node (lf 11511025036863824265240) (lf 117659019165736) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002017000365523092) (lf 90170355744804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 7969930297422576746566) (lf 14020088513050138345532) (lf 14020088513050138345532)))))))
set_option maxRecDepth 524288 in
private def p33077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16946ac424b846a00e4182824aa28b02e40825143817204028a0c0b901d5419610090650d1d44e60ad9138a27f08fc89ec741052144ee08282eb01720c6a44cc94d113144e6354847e843307fc10c5137817203a289ac20503fe03a23e3c5c10f8d24fe4a8893ea26702e4081513184820bac015512f803e1bd2896c73109931214264512b890a01b42654941926a2502894c3670879449e11f873d0de94496163873d00ea0a32434c8692247254441651218e96447e13b911d921a246246fc8fd11bd446e461894f1055446600e80230205445e2ec911592b2238e4a688e2a227122c2939111809212e2887c46108f1443622387fa8ff31a5c3fc449b8906126a263c485098d442e4339109929e230a883c23504951fee3fb87faa20b01cc05347f98fee1fe2881c4830dfa13d424d510186fe1bfc01e824ca1ff1bf427c874c91370ffc439894f113543f687e811d021e3b5287ece9b022e3aa287dc12d02e943e62a086950ab503c60cd86bf046503b6076801301e143de2d78122a08311b48205083a1061b2287ac6a70942160a879c1fd08ce060411150f183fa11a407d8224a1cf118487350c988a21dd43ff50a1888e1a5c35890958d96420e23e8563920e2424459422f840208ba2aec55d0cda158a0bec1fb0d921754105417782ee00540be40af847a011c38d8399059a099a056c0af002202b240ac0530969204e007881510251d963b2854c89b7020426d4f059206213e4a6884e89b71234315873f09b51356239880c82131c3c259408d847e0f44164828e81171c8c3a7400780c204640038f3c81131bfc1254007823201740038f048013123484a4007800e046402f805b00b23b347948f4706820022003c1190236001c79f4009a1321d0c2468109035a136a003c48d0232022c044808d00be018402c8f290e86433426a84db21863d0c7a086030a161c8c79d80092192001c78b85cd0ba23bbc7a4812d00a20e840bc9083034242822f8c5e50be21a3a877c0bf066e0402864c00b00024322876c36f087943ae3538586a1d30d9c1f050e7888e11f2872d0d11139438e4a78918a1c3406c59680d515e5421609681b4913f24d444f44d5891a1352841c743091a04640458089011a016c02c8ecd0682433486184db1e8e3d0c28986030c563d047a590830ab2001c0048f451dde3c5c38b90850b9a17447a483a10fc5437e245823d00aa00aa86ec5bf0d1d431e863864ea1b7143c86550d9a1aa1d3286bc2e90625210e4a8884292872464497c94f125d206e40d89429b9b373434750d5a1a2246a869c71d00aa12da0a7c8fd117d001e2e980070002053a868c95110d1433e3e087f489ab187c28984d4a19b1454865c7372185425630f851309b121c602883a102f1002639186fd0012000484a874d01aa248c125881d903a21c2062c2050189421600580010dfa1c8c84250c98dfa42163a6907f0939053e327908511da25440698843029d431e48f88ef926a23ba862c48d09a9430e24684d6a1831cec85fc743068d42ce24690b2a17b41f46df50bb84a600aa412c8650d96209448550a78d6a1aec626485ba14e216a85cc59b10422182841c725210542de148873d216b1d0440650b38e86135a858c741051d42be11f8290a15b04b40d750ab88b2085a854c6b30d32166c36588d791ae429e4b088fea14b05b40ad802a82cf055c0b3802aa1470ba41a550a19e7a426479442178d52085a84fc6a70bf1427624684daa13712343a184daa13308fc3a18290a12f16fc2ff50958e46420a849c96111ad22f60a888bd108b24d44224929928e24a2848c7c10fb5423e4a888baa11b1d0c147508b91fe239e4b088e691b7214c48048219042236a440c957110142264aa8900903f207c4745087917e23f443750858016000424c864f1176254447650258d564092841c00b00021bf424d90818e9a41fe45d8951123541f610082050205224e449894d12b141ee1748346a0f3215c4ae5077818e1dac838507581c20862839c241048610f2838c2e9063141163fb9044a08f117c823506fa09e11ea836c8211076048a835c8ad10a7255c429483da09e11e2411c823107941a62078f38a0cf094422a8312846303fc1185065826a08ba448c9571121418e24784910d1d41862b3868ea0bf1144352901ea0bb16ec30b505b8716415282cc1390f9217ea82bc36720ab0ba422a843ca0a707ec352820aa0a304e40e9504f92aa22b2826c4572097058423f50498432085422b8178a08f0d8c1e150458d4a1ff2821c16903ed41061008199045d40fe38c84b8a07b219c486c94f10e5041e083801b021122d641288b49023204448686dc911324ec444503b99ce0fb465b488792c2221a81cc12d005540de05c9035817e0c62819c201046140c612b82da92ab255c4aa502f80e2040a816c8ab2057258442d48639212218a814c0c70631409e22a8314a04b07fc07284590431408e35986b517394086230844503f60d3c23e80d11166083442bc82310ad407e0fd80d1041a4076091883990a6255c41c501b81a2034c62250198d661b2a10bc1ff02c6085a240c6f10dd20804117819b03321fd223fc1ff042d105e240841708fd405e0fd8699088a082a80ac1fd0d6a118c1115013814607da367c5490b011b3636786690d9940461f9845f08fd403e3b4843b0d1d) (ReplayFast.packedGroup 6 0x216645b8858907f22dc41f488d9212223240bc909102d235648489069153242446a42e791520b9a40cc8fd1031232647e88c8909723f442540b7927602da469c93b11a5233649d88cc90fb24ec43e483b927620ea43fc95710fd20a64ab882891a3255c468488f92c2223a037c96100dd22564b0889491e724d44a4436592a20d922a3c94f0a8d209e4a78826901f253c40746dd922e1b72478c9150db9233e48986dc914f244436e467991f619e2452c8f50cf1228e47b8678911f23c433c488d91f219e243fc8f30cf1151e4678546884f229c2134835914a109a414c8a3084d0d964478364904f22341b242e790fe0b9a05bc835016d01be413806e902f20a4037400f902e003a407c80f001d206640c800ea4071cc4036858f099146d60ff91b4a383019c8e0516d83d645b28cfc06d233d0f9e24683e6875b12341d64291847e0a428abc23d22ad092e382824aa25b01b489640f1840203c23b2c48f0ec943c635d90f0a2030ac4880481589162052084c48b021100260408008a1df01ec8774137840604da179c24105e50a3611f828c851708fc145454d891e1532109c1ff042508560ff8214843707fc10d4269847a09a2133c23d04cd099611e8264851308fc14444b5891612d225dc48b0975136624684d886e7090c1b945cb8922172a131c23d04c508b6100822c84670804119422b840208aa822c453208912de24584b68967122c25950b180fe42c28e8c73f23a1023603f808ca133020c84c50d38916434a900c573096d47fe21b843307c147c60c8802a863b13e48f842798e5208dc8f78278862f0c5c216831ca3fb144486151fb80ee42728c0c4f9230146a601f9180a2430a84890512580ee438e39d90c2a16701dc85948738e4e21cc8719158a0af1c548d4433f88d6415a147c2c700ea08fc892873d06720cfc14751f3825a47ca8fcc37502f147de48086c6a3eb01d416391a290f722a443d51b1856e1d2a461c2a5236121ce11b848510e6230c13c84cb075e180c0da51f387ba06d2147c28f07930f2421e511f854208dc0458325223d448611b8325224147c601f90ff20fe46028b7c2a522dd23a633c88e90c2d47be88e874ca3db004c08250b1847e0f7485851eb8dfa45628aec6ab22b9468e11f91a2a2cf1cfc8b351e9920223864ab88e0a303120c37e9180a3cf41ac23b5189890a46228aac74107a6433a84dc083213517ce2f99154893b120c24e51e58df61d328f1c23704f146c611b8729236144f603f823f07ba44f28f0c7132121477e01881cb0129462630484ca929b08dc8c448e991d2253447a51dd817a1a3a8edc07d2139476637e87230e95475e37d9158a3471d048d1514989421982419c83322921d2a8ead149106547160f291c4a3a721ec36e88a9122d474624680810c56136243bc06910ed473e35385faa39b1cdc26bc48d00ee135a8e5c647156d1e563b08794924f254449349478e0e175c3ea4933928e24ca8e4c3030e0615648d748498046042a1dec3bd0c2221248cf51c783ce471602280aaa3871e5443d88a91271467638785ef233922864b088a1084d466e11b829f233547063968599099146fe1da919ea37b079c8ddc045014d46e6461894f11d6193a8dbc48d0e6e147426b508d847e4232300c1d9015517f62fe867d0c0112e624584b8a36b1aa410a51b3885a0d128d3c739059614a48d3418f807e174c094849d031e22e4423c94f108d46c61da8278a353122c02791a8a35f1d843bc51ad8252063a8d5c31f0209464e8c988c8a35315f425b43db8af615ac34743d787ae0f6c21e490f92a2243c36e48bf847e0a3a40dc81b117d25164a78944a34f1c3c3af42118176084421e51a588e610f28d1c3d3051d46862418035093942160ed9084a33b122c8ce512390a6217245dd12311754676029919ca33f08dc3988278811b1ce4046519d8a4a12e28cdc32304ed466618f810aa32f11d4360822e9247248c43d516f876a0e0c44d916ea31f1ca41da916f223a463a8cad08f1189464e47e8878a3231a142c0518f8df21d328c6c74d2317442448c5189864a09da888c4830e0e174424e4635891a144488846338c661a0c31a5187810642ca8c2c657230716fc31851818ba61272889c7190bda444a81fc48b207d45fe1de916e924722a44918748a2fb4564030917b92420254418c8fd106145e60f0807301550f9e39f807709b10f961f2843107cd45de0219140a2eb1c343af5101846a44028b9c7db06d61f7a8b7c23722dd45c600a8011035d45be394806904f1134e24684d290ef08dc09481bf076a09e4424c18f10ee24d4424516d85a614c405643ad80fa135a1d4c3ad08560ea2846c083211945ae0cd86bf0c6145a60b186a90bf5459e30e84d2982b45946598451182945962238441088630820dbc1b71de2072c7a941b78392073c77c41b3836e00740d9515f87ee457a791d16522ce3c8c1578f54a2cf0acc15d8f18a2cb397472982b11c99458e39286fb0f7a1d1c48c894f128a1fa28b0c4630d6a420a8afca8307fa32c23f1c12d02e51f7e3f186e30fbd457601180db2091456e3fb86a101aa43243ba830912b6220e49d8882a2b31c9c3a651578e3a09a28aac5e70d1d454e05c80e6a2a31f043ee514f8f821c643ee429188da11c4148514d88d60f7a8a5c12d036145264548922a28f)) (q (ReplayFast.packedGroup 6 0x1a142c353078e2a12e2982c88d12b94c0e41e87fca6030a0c1ef52ffa09e1ffa97ec5fb0d12161a1c4c44d07121ff297dc719096d4be639e828aa5ef1e7c239834700f60d2a97ac1071dcd4bce2e1813691cb216447252f192aa1ff2977c71704cd4bb622986a50ed61ffa975c161074d4ba612883a4a5cf16fc31752e58f920e9a971c26d07814b862a0859ca5bf01ec01552dd92ba235436252d5859a4b5296dc14304150e264498388a5b310dc18a420f818e083a96bc16f08fd176647185d88bc7178c347484d84d60d1a0e8c84d03a14b5602380aaa5a71cfc26b52d191522572941c95b11a6157a426c8531099098e0288262a35309f41a2511b8102431287bc0d501ea0d4411290f710762182872c05f09de1cc404a911b099520d63859282902707648a545458e220eee023826487730aa494142fd85ee14740d080aa85ef14748d44189a52e0e0487240b7846a1214416882b21a224348849107233e132426582fd05ee0eec1dc8189106a204c2a280b6a07301e481c52cf8e6209da966c12f06e548e603d9238909301e442481b8a597001c04a52c98dfe1d2a963c07d21c522ee01891df11764602906c5d724194b1638e851f1225412603d9048a5871ca43a652c18e5243fa95fc04d04c94af628684b8a577140c368461b8e3a186a94ec051253947e638591f8a5730b1413352b78e3a015492d52b5851a0cfc45f52b380fe0f4445f482f80a21c6c1d082668ca3194441752b1809e12d2957c6ff25054ab638e805509751d9605e8764a55700d404a52a98c3e1434823461b80aa12e230cc61b0c321a3a422c84504994a9e2858912a53f1bf494f518d8e4616348c652a58e16126c883854f05ea4502951c70f0a42244a950c05524b940fe029903e9227013c489529f893a126c34d85bb1147157c46988a2a4bb0b1492e494d8e5e253294ec2cf0e224a6e1cb8266a52f0e0494b52998e16126a28ac7370a294a5e384824ca52b15243b4529386ce0f8a872d0e507fd21164228150a4bf174c92f52918e1e14943af528f8e221d7a28ac5150759146639b85190ebd4a363a1828c861b0e4c186528b80ea02aa944c4e90e954a1e0f09104a31b46342645081a102126a942c071017248f2941c03905fe441a940c03f06fe09328bcc531008e0b448bc527f80d20ed48f1527d8c3e46fa925d24b123549ee1b3846b07c549e633d8630a4ef1b7c132527588aa41c2939c195026d49c603981df015549be168804700ea4972936c71104c949ae3a191fca4d30104385926506fe499e460881d049949962e9849ca4c70ab427c925e861b0c3413152618c12139c265525f8e16441c843849ca4bb1ce4388925b917e0a34133833f04c9496638e8266a4af012429180a8a4ab1c7413251b9a31218248dc525380e6077c0525251808e098a927d101249b1bfc86c524ba1a20932924c0770a3a02a2923c077236d2116422886ca48b012429480a8979b0fac1f283b51799490e0b0924188ae1aac23f523f80821bfc3a5891b211e434424d91070a9e0bd48bb51f98082127412685cd23f14476394911c8b171ca415382768b0b161433f858aa423243491e919f00464842465c73100da0c942c688ca893300fc24c523d8e6201b448691ab04ed48ee3c287b8a4730d0439e90aea0930d04824517da2fa41d22e4c5c90f8a04da91bc72712362464847910922061694264518980d64622529c2b714a548d6364887f120148ce15b86d0a4630d9c1d1522f85e21bd2916d07f0da148ae48d8746a32b46548e052298bea12ea3b3c767017702ec17952278aa6440a24cc5d309314896237843ca447214c80b52218df61d1a90fc6f90e8d0f2e1e581b4918701a4461521d911e214290dc73b21393ebe0328faea23b447488f52198e4e132437e918ca42f11d490ac6c12065484e48c9158a4230ebc0da520f82ba04da83ac03b20e94836383849ca41706142655209864609da903c42907d1481639a875ea407462c368465191de1942900c3b5219147ce1b48136a3af0b2c03a80a89f4b3e947d88fa705423eb278ec6ab04291d4678e84df1e351d3e2fc86890b051b463a886d10e9d40fe2fa903ea37f01dc86251b19a7e062c67351a980ee407a8cdc54b0189463e40c8878a2fb41fc87c511da23a43e28add0f90dfa00fc48d908f0939448639384c8a23f0194191872904ed43e637e874aa19344b485bd193233d41d62aa91029197232c8964fafa4061cc419188cb919621ec13b4fa59f4a3ebc14e8faa9f4b0a9415b8fa4a0931cf4146400f908a003a823c74309b1407e39b84d8831f07040c7417d8d3205f24b0c4f122f9255e0ff904892a3113c80f494f8e5244824a4c6f9236124ee394911e877b01b41de4935854a463a48bc45122b5245611f90b69227122c900491180fe47ca484c4ed23ad241e02f919a91fb01b48df4089846a022247dc7f7219123e62d190f8841707ec105421f83fa087a112c1fd044923de355907490031fdc4004249846a0922127c235049d093611a824c841b07ec106420f83f6083a104c1fb0411125e24184968933120c24c449f8906127a47ac3ed208d088e0fe8222844307f4110427b846e09ea265c485099509de11b827684eb08dc13a423188e208c23fec7f70ff9133624284cc8fff1fdc3ff48b789f246a2432c8b710c9) (q (ReplayFast.packedGroup 6 0x4046e5497f932a0814100810b0406081446c823f0056122c4bf497b864e042c6c9496f92f64e746d746ef8a421b9c217843b06321a3410184350d0208142c4848b005608fc1a386ef11b226544bd896f1b5d25ee17f83031c11236646c83270646385a46cc68d0d0e1a043458dbd064a3732377c2050402042a290c6e7085e10ec18c868d040610d434082050402389c6d08e291bfe14841828589091600ac11f83471c162654195810b1b7d1b9e217843b06321a341018681040a080446c8e271b4225d46ff83050a42161c2c4848b005608fc377897b1c161b9c1498d910496387c433873100da243413b831f0216268c07d8dbe8dcf08fc705899105361eb471245219bfe0c141018205133e155c2ac8e211c3a122c015823f0dce382c25b85230a42361416c8299132125d66d08e27085e10ec18c868d040607fc3408205047a437c01585891c3a15644d080d112e925be6cf8d931b3a0c8c180899492db080c102896e91b3236434682030d0208144b683010606367411e90df005616242468da70f5e35f46d489f90b1e4e6a4b7c265047a1b94015496d885e10ec18c896f11b225b4340868d0b1241f44d24e39888a38d6231847a933f080c102899f134200aa6becd7d0aae154c6d24d7d9b52156471749a58876080c21a820504020d144ca897f0056268c4bd8d7d133d25fe10089a5134225fc6bec0fb1b8215646c9496d885e10ec18c896f0d1a080c0ff8681040a122c86f802b134625b46be8e350b0e267c2d280d31b5138d6290852305b2264471a82ad054237f271ace07052a384a6bec42f08760c641028203091600ac37388d912de1a3421a8681096e161c71c8e3f1afa367c83e93891c6a364a71fc2ad052a1eb47094e39840a080c86f8ddc9c6b0c8c4ca4d7d840a080c245802b0dce12dc2a7820112f6268c21a8705049621ac868892912361eb483e9389132a03ec3bc8dc9132f1b543a448d9885e10ec18c896f0d1a080c34082051b5e385446c802b047a1b9c3778e0905fe0a544c88d7d1c6a364471c8e3f096e161c4cb887521a24abc9d24e3f847a36bc217843b06321a343408e3f133e161c290852305b138fe0ff80d312d9364686185110a1e0b626bec42f08760c6411e8e091b5e0bfc0ff896d0d1a1a04249858901a6267a4cbc20504021cc4036899691b310bc21d831912de38546d7878b040a0804245848d1c6a38e401d873100da236470482ff0e160a548838d7d10cd2366372826511b238fc1688d909afb24344cbd209233123661498e15091a38e40368731091638d401d8d7d087607e40ff843509c61bf49d1814f1192127424d90750992132c34d85510b761adc43f88d90b3a03cc191834512e2035c4cb53a380da1cc4102820110f2447c8ccc2772332372a4b7c68d04061a04102823f0056122c3728589274636bc4b78e0904ca4ea61618d91823236424b7c1ff05fe25ba9d2c7ad1c7d4e8e340868d09161624246817506021c144d093a31b4a369c02093a51b5a1c9c27193a7855a436686c8088a74b1a04346848b0b120c044d093a31b4a154c3d68da8a747122c01c85590aae38bc9d187ad1c654e8e180848d091638b43828727055a02249d0d0d112361d220bac6e5091a122c0ff8175060625be4d080d312dd05d610181ff1b4a369c6ce870304ca0a4c16082c3058a368c6bf8dad006a13f403087270e96246c490908f1062127404a85cd037607240ba8d94a73f36c46d786f9085e10ec18c8da1040610d41028d9f068e0c944ca83011b3a08f486f802b1b4a12346d3806d09c6253a4cac203040a265c4ca802aa73b0c046ce539ba0fa364a9ccc0471afe081410081130206364a9cbc18304414ade3a18083256d4e5606b820ca72709f420382dca72305a420481f2a71f1dec3c086f4a71b1244246862ea717117c1df847b115f22644575389848208fc1a253878d52030434753858d324b6a9c1c5b5094a14f29c0c1a5035600aa9bfc6330c6e16fc333537d8b7e19542fc434d87420d329bdc2ef06954de6245848f0b014dde34a855ea6eb11b435f81ad045d4dce29e85350e6e42729b8c699269d4dbe236819904554db635f819b045d4dae06d802aa6d31eac1a353678d324d3c46d86c8a6cb16ac35993638d324d3c9b0c8db0d954d7e07b85ab044a216c366535d8d9a048c41fc83f12154d6e3a984cf0a654d66070821aa6af1a243428630a6ab08949a9c85b0d914d4632b9342a69f113c068820c9ff33fe474884e520014d3626f84f71ced4d2e13e8348a69316ec31f85dc869b1c6c1344349869a10cc1a4534782c646d2994c457265123ee34a92dd11f54d162dd888ea6571fcc995534382c617e29a0c69b11454cfe235827d23fe0d1a982d305261d4cf60cf81f4a1670f948598632909b0b84426533b8e820a2a99cc0c704254cde1718351122d4cd60a993338b8e04da998c36108794cbe03d8288a65b474482383e0a6334c644ac532b83420f8a994c16104254c9e38b8264a5cb04e497245cb8f86172a856c3d100fe42b2992c33310c6222a991c27d068d4c862168429085609f41a3880307c14c7e4438332a63b1a8447d531b8fa60e222afc5410abd4c6647185dca62f0a148a65315903223c2989c7ed0fe24c463c1877d0de94c3e22687d30ff94c36174847306954c2e12883a2a613) (ReplayFast.packedGroup 6 0x36de026804b0022252417a87bb21a202246ee47bb8f76080c100882d118a025408981bb1bd21c9c265860320fa06c46da81bd1b6d1eee102820100c2017c02d8e0f0f76370a6d1c1ff01d907e60fc8e1e9b43153c2bb857d1c42440c70e4d7b929237c417a8311011237fa4bfc1ff040a376a0fcc0611be207fc1028ddb129237c40ff820503f203a46d480e70a9e15f471082f5062238748818dff1182207640e808883f31c9c6bd80c7129207e40ff804f009a25fc70e8dff1b4203b417a808910ce21bc884814f0992132c24d85410d6e169494f4da1809e387439389491be215dc710923721f135e660b8df11af2387c71480611b4600b46d04da383fe08146d180e89b431c9c6bd80c7129237c40fc81ff009e01344bf8e1d1bfe4634710857701da0bd4044886710de44240a784c90996165c2c9929e9af337c434686870d021a2c089811f1b4235e46e68e3d1bb236a26bcc727129237c40ff8d791be644d4076802d009e013417a8e030dfe43626bcc72700c2031c4a481f9040200d48ec86fd12362464847910909361324265854f0b2e164c89a929f002244cc6bc4da1929237c40ff8e3b1c6e15dc6d48da101da00b40268e2d05ea38148ec90d5011138066f991349bfb0c4478f4df38aee15f47174ddb805a00d40198e1d1bfe15f418880ee9bb3004483e4dd38dfa126a483c731120d372e3d48df09b7f389427e8e1c9b670cac6df4db18a1636ae2b890d2929337c414987b11b6236cc4a38017129201ec6d54dc98f5238826d9cdb31c4a0acc6ff4db385720aac7034db19b4a360a6d5c7b11b560ae40898dc89b571ec41498e25056637fc4a38c169817302c15d82b91c35302e6058e24928f01346d5481b9036251a6d7c1a103e136b60ec80a49b571c5c18882649b5315dc89a4da78d0e20326d2cda50022010c00b4da583fe081460b91351b471e14073484583962582384c709070a21126d0c04f0ae644d26cfc43b085e07fc10280e901da013418a4d9d89ca13226cdc04b01cd365e02180a89b2b080c102823f010600aa6c9c6f9054e1d2a6c8c6a508a61ffa6c6d02d08f5362e041928c9293252470582b91c25252614f82a71c4905468ea8948801f003c0a845518aa2223a6c0c1c50c12439260bc0171bbe366c08781191b7201c46c1483580821c2c6c08834802f005c3da8c1692db1c54024852312d925be4b78de49b13138c8f54d81a10e126a6bfd24d134135f628892c6982f37ac6ef811d1b35302e15a8e2a8e6b1cd44064aeda07a25321a6c051069927e63018994936b137487189f90a0a13f427889b493f3362c2718d88936f26dc27e85031c5d26de6c684f51b11042e21d8435040a080408590bf0759002602d805d1b8e00246db49b59c6205d471649a587a20b7a4d1c06d129d268615692ae933f014c3f1499580c2132a4c8c48b091a14e24bfc6fd0dfe387402a8dfe92eb1c943a649718e2a147c4b6c571096d23664b8824a802f377c00b8df082eb144c8714017885e10ec18c8175002e25d46c188d900923794340868d00921624181896c92df37a42718dee91b300b434686811afe012402380450b1236944b78d9d1b2a25fc46c8dac92ff1c0c156808910de43440a7891b244e46046d48dab0a5a438c6d384e322b125ee26e86d092eb04646cd497190de20c4965496d8ab2311246ccc450f5a35f2423c20504021eee1a0810a8dcf24ac0a7849a802f10ec21a801720fa0d2a290c8c9126d10e61018201037607240de8e011bb60f440d742358d6a4d5200bc017021e0814100810b1b71005e46c842f08760c640ba86e71be625bc34086870d1a1a2c807802d1b3a35fc38282ab220e219c486896d002e367c02f894c802f1d846ce8705005a0aac883886b12521de4868891b10ce211c11a8017003225c46d68739059242bc21c8da51afa120c29088110f761d6437a45218e5a369c28a85208873368c6ce8235002e0064217843900a61c3c6ca83a30dea0dfc3dd899910221cac3f68db292e31c8c3a584dd09fa13c42828da51b4e36ac02992a9208e42646ca8d970c060ebc02e81bd235925b6217843b06320814100897b175d23666cd86810d1a05d40248589085e10ec18c86e71be625bc102820111b225b4125886b1252472408781011b8125b602482050402380c2ac8c0b064e04046dd48d980920a4c46c8e030ab2302c192896d1bf923661498049055a0a5446c85591c661bbc70648d986aa302a373c6e71be51bbe39c828c8dcf1a0434682050406437c2c48175008e10bc21d83190dce4e64102820106061bbc2ac8c0b12da042c46c496d8d0e10d485a828c8dcf014402382050406437c016825727321b9c377c1191b111b9e18181ff0ab21c0c8e48c0b15da305c4958325029e126c24f814b1ba6360416284fd1bb114860898d9282eb10bc21d83190d1a080c21a8681040a1b9c290823d048a437c4b689750056162424686ef12e20c0c0ba8db11b4a369c6cf939f068e0c946d682d10eba35fc27289b492e31a043468589087607fc21a8daf1c824ea41a38e15064a26dc06b89708ddf37c4217843b06321a0434682050406148486f8589047a00ac4ba82450dce10d40ba834712fd1486373842f08760c641018435040a1484377896f13220d1c11f89b1005526464b78205040226544bf8e41064e)))) (q (q (ReplayFast.packedGroup 6 0x43ca930c2eb1b4f08bc819807902090cce22a83eb193e359c1ab846101f211dc455902b110e43c41998ba905c2080423a92609b431154239879f05d241ec97b8315071636846d39054a57340b423b52af809e12ea954c02303692f061af835717814a7e3e186f4a53301c46d251fb8a7a47ec299528d80ea0a2282dc2e908aa002482d8312a51312842c05281817e0bca933c0f70d760892932c0c71b762d0a931c4a10cb617f2930c315071610f292fc6c108ea203292ac16f043549361ab90e6a46f1fb437a522981f216940924dfd8d5237f290cc27d01460b72906c0d50abf16942af48a98eea22a2904c2ed252947e622f906ea3d722d423d51a98f3e46a28d6c65b268546a63ae87b8a3331ae4112518d88c608928c0c45901ca0c623d0c7a1252945f6223931d122e257c20f88b508f945be236843ca2cf115c707515d83161ae4111515788aa09446e083aaa26b1a242c0512f84b20b7a88fc6a5269d44763c5832ea2070ff420b50f7886e0c6a86cc7cb121d22a606a8308910b22a444250d58666221c45550bf88ae11fa85ec0a31b5142d622a825f05d20c523ccc7990f3a1bd2856c46921ed0f1e27183c6908f1cc442347bb89d21eea6c9c7291b25421e0ff9386a0eb1acc9af48d98072236282ec04124c5411e274918ca07b1c9c944500f89ea45f2720c4f5223938fe27192189c7b004c8ae4dc78d62371a6bcc0831af138ee391921e9b3b01846ce4e3788de4caa719c5bf26a138c62d193769c5f1ae49cb4e2d88ae4baa715c44b25b538a601792ca9c4f0a949604e2588aa4ba2711c06b24c1388601f9264879704cc1e54e1f80ca4822413c23b104d0d9611d836485cf08e41734547890e151a70ec1bf22dd380e2278e029b77114c6dd49b780ee26da70dc0412531385e03692ce9c2b1a749874e13807e4832708c1db2159204e03988129c1f1aa496b4e0d8e224ae2186c04d0619382e150911e9c1312348b347958b321cb4193879491ef07fc47b4231840208c22bcc7170af125fe38c897e9b2b12346ca4e0780aa49522a2c2d10a89381602a91569c071a8c9ca4e018d46479c9ca4dffa1a6415c1894dfd88fe086405c90a49be70a0c03882d89be305b410d4def88a61a94429895504164b948224de98d3a0514229820a9bcb09f48a64ddd88860d7423b4db38d4636ca6edcdd70dea0dac82a4dd985d211cc3cf905506d236fa6ebc2810f3a41ea6eac1812029374635886990d91373621483148167115c10b400f816600dc0074dcb8d72060c1114dc98c861b326e3c63b20b9371623591a89b87066423683de9b8310dc2158251062936fe1a3834b01724b7a6dec45525b20e926ddc6a5041936de21984290f0a0c626dac0530be64c1a6d9c0d3041936a612882de9b4b11d41154da388be0d3c1718477084e0ec41964579809a0c4413445698ad215e43474da18582468a1e3c0350dfa258439386fd22b200d448d8919211e442424e863f13290f161e3841d078935ee3b087929af31d0c84e86bf05230a441174bbd80661bfc4b0458b80be162a4dbc5171b2d0c3e38b830f04c926d684790d123f125fe0299228929314a48e648c180821c2c24e48bb80e604b40ec81b4908f46248c9927e903b2f0c1ab8bda80b7080c102805a8f7701b48c6468da3de09da13cc3b504f11a2e37e84f9129d042e385810a8d031c2c02086808d0f029c05481eb05ad042e020810a8d0348341c29266801300246c18da51be110e6020870b220d07e6010912e8217126c8439106801300243d88df081df1c2c9404009810e37c460b800909ba415c6df8def09e213f44db8e2d0d0200444da810b0d19016e11e804d005500266f78c17010e37c40ff820503f2123440e8009005a00d401980311b2a37cc3dd80ef0d1637f2004c81d182e00243438439182e07e440e80090d0e123402d8d95009e211a02dcc1703f2207400486871be2080c102884721be1a2c78f8e3d1c42384437f805a908f41f470e868d82263702345c715254d1a1e6f88df3002244d2004c81d03f2305c6f88009002201f46d488c08013207400484398872372c83e868c887337246f8400980121bf440e81f9182e021c4a4843b086a0d1c21c8e0b1c4238a402f8681009601346ea82d91176388c289810b1b662ef2340cda91be110e683e81131b7a1a0402dc05f129d002640e81f9091a305c0418d950096377c089800920fa36d2004c05b091a3654026874301061bf44a481130d021a1c391891b1242456c86888310ba610e404a907d0011016e2468d95009a012c04188470d16016c460ce210d1b044c6e2405b929237c40ff857702ea03b417a868d00b6044c45d8e228d1b36ec92f8dc68d1737540898db48d0f4764340400980b600246e246818d1a1a1c340868b20fa373221cc439028e093240ec81d0022047c08a90bc903b207460b88c11be207fc102811f01ce35ec8438da0918344d460b481d982e37c408f897e8f77380c6eb8717128e0c44134839705b907e660b80871be235e40fc87bb005a00d40198031103a1684460857d1bc923060ff820501de0c447018dd10e2a415c25d85ef0a7520767008df08f7725246f881ff040a1eec08f80e91b52039c6d182f50622230440e8f1e9b47153c6e98df28f7737c44a48011009636dc6d1854f0f76423c6e9811f1be5) (ReplayFast.packedGroup 6 0x115482a907306d61bd26a7c6a10d3a353a0fcc1f90dea06d424586210a650afe15f8d28a26b1a9c25091350bed4786878846926490e3698f885086671144352911f20f21ffa15fccd306660e3415f5147888e16449cb438d871a16443b5844707d61ed48a3877b0f021e9c3d88417115a25543ff87fb0d221a9434e87c916861dac004924325be115c360847524be418c83991e10c464e7420980a1013635bc250816f0bfe086c2e1936a9c1f115c7078e3d1b4d4ede355821aa76b2d0c9d9c8ad2753214c88f539f818202e42c151e188ae1aac83990630dea0dac3e1843d273e1a3a8a3c38d0b22111c1f59147082d1eee063821a871b0e341e9472588ee22b442993888797288c513938e871b1ec42da879f08e61dac1f5838d2752100c20487250d820f2c26a4725888e0e5423d88ab115a40ac4aa87ff0cd21a943928b0a8797102420182930ed6111c1f593b1045e05fc26d87bb094214dc2998087058e0b3431c8655068e0f2c84291e1085a4eae3e483aaa3c31fec4ac884f03aa2afa3ddc7e523c231741ae84171e7e3d1c7a18f3d1e9222ac37d858d0f7622541e28cf4a753111c1f593a5082e22b44aa87ff0d4a2d0a91bc16924c5188e3f89236871b1dac004847308ae1aac83992432752100c9d586c120c64ec41c6821b0ada036c070857d0d1e188c01585330b86171c330438d88ae41cc1c6816b02b210f4177802aa76309fc07f8348a75f1aac22b8e0f11ee11fc1188e3d275b056401553ab88ae111c1f5839508f611fc10c88ad18ba0e34063888106ba10f41708308a753111c1f593a5082e22b44aa87ff0d3a115c7078d6ea74b0d7c1ae8bb49047208c45953a3868e237c1a5539f8a92152c179539d8e7e1fbc8a4c537229214ea9cbc99108ee451e4568881228d4e2662e911f1685188e26a868f0e7e1f0c31187f4a5f311cc3f887ed10114ba67bf8f1f05363cba917c04f0a7924de23f93a504312026839922f08791c9651c90f315ad16ce67a80f716f10e56231845f16f10afe6698333057e0e543ae87250b661ee2392c75d05261e5c3cd87af1006202440387248ecf1d9c17980c30b0d1c962c884dd1e8a377c1e98f43126e3d2c37c8ecd0e4a041c3a58da7123602e48688ea10b0a092c2518f1707264d428a3cc9f18ba356417188a88b230d5c28cc35d181d0e561ca914708262f047a383d30b6a1ee479f87570ea60a2c97485910b1a3b3479e81070a1e146428e807d08ea4db49b95147978211bc49b8ecd020e1b0411783d5101924de079921525950e561ca92f9126d38ee22392e495e333d407c8c6c932311849c44937980233fc9cb8c9e872b1e5c5e084dd075e0d9c23787ab0f5e200c6ef8f431e96458c7a48395087a1d9c17980bf21f90afe6698333057e46a42d9c5b507a731741ae917d1ab10afe669833313220afa1cdc07b23450afe3cf8473063e0ccc1f5839b08260f4c3dc87450ea616cc921939d06be3cfc20b88b110fa24dc7668349022a09ac15f49379e7e3d1c46f834725d20bbc2c6810300fa3cf246fc07b117d16ce600835f228e3cfa1e9c4dd0f6e30041af8f451e8e3d0c3b087230f2624cc48e8e3a87371e7c23983eb07361d5c3a987b70b660f4c3f6939f069116ce239831f09aa19ec3428c0106be3d147a38f4b0ec21cac3c9893711be16cc57893a308ae086423f937b274b012c07545b39e7e13742a785810b66143c2c68f3ca7472bc422b8aa7843211fc0259140873710141d7879f08e6111c1f584dd0f7216d45538c0115e203cc1af845706923d0c20b83d3115a25541cd539f868e0bbc17881f9020526463cf84730d82264426a539d976a2b8c1ae911f273741ac20b4af1888e4e6c1af8417115a214c5788b2b223e310a578c95510a64c746d98af0954f16842da939b06be105c458883b024a023c534917d154d4e6e5da8beb27330d748be4991845e40cc11883d509b642c407e8413068e4db40ed81e30322077c21b842d048226443a987b7219e14d470383aa932314e44c88e0700560eac25484ab21214e5e13683551e510cce1998d28a3eb094416c4333a3ea0cca9cac4bb0a7943f687e8ea11e7e0444766538988be31b29afc11b1d4147d69af91f4a6ef12349bb51f58ed647d482d930d25963b349c3c357193d47d63b5800908aa1b0423a822f206620343da87b109b647d46d380bf017210f41c58312a3eb0f5482a907b06d647d43a087f50c4214ea82dc10708e60ba482d92f722654d7e3b580090f0a1e0c3be84550f521e7c3cd935ea6ef4c4403e87eb21394d7e9a881072596451c76a53518d8211d48198da720e6009c05f86f526870dac21e532b894e1f6438f530f8dc64bae36f87f4a1ef43dc1d552e5993e4b6c23092b8a5af24a443543339b420ccc972875d25ad4ba626e8f471e7e3d1479487610e5e1e4449b88c911be44b42d98f3d0aa6143c79d5147a28e359a972cda108aa1ee42d092e50806094418a83170866031c64f835721ce22c441d8123024e03cc04392cb1b4a0b64360807f12294b966d092d797824b5c96fc1071d9a4b2e9658c9301ee2daa96dcc9f25b3359c8788ba8873720347a5867b22c641147a487fd07361a8423f8b2aa5af1154360903788ea40da967cbeb1b662b8a81bd033206e369a199cda1088e1e2c19952cb81ea03e45cd52c19b1a)) (q (ReplayFast.packedGroup 6 0x359c8f08f010b520b841288ee50f520c523b3c76705e70dd40fc82f317264fbc96583671c6e4fbc9d4816108ae327c9d493cf0b22111c23e88ab115a22c481588d110764ff45c54b9385e62e4c9cb506d86ae45a25c9c45506ce4982179c2f317253f262d48b9ba0da21825c9cfc91f9d2e2e5c58b61173616a490681231726031c9db53fda33243c46b153fb97162e6c25f8ba4a7f32d8488f8ad6a7ef303c88f8afa96172c2c6144fc98d8211d47e453f583224bca9f9cc4d223e2cd29f8c5a9097e166a179d38705e64b2c17991689b7b09443b587c91b794f261d183a91b821f243b587fa9c332254443826d07e238628b4c1071d9924b63e487638cae16fc8b446698d2219a4350821b044a03945c942f38d8211d492f93c9270e08047d682f2884b1a943ff42f39322111c23e88ad12aa10943ff86a5273a2bec3c282f2884b26443b582f3193d0b9e3b182e7125a1de2179c44708fa22ac22a87f727e20b8421e82f31b823c02179c42505e54fc6223847d08aa2d0c9f5c8ad11561fdc0fd8def06c22282194c42506520f029f4c46904494f36101836920a94f0e35284531376082a9acc0ff27854d463f983e2a6634c74968920ca5c705ac9ac52db81ee3462716c36703fe115c0b08e2d07461c6c97c826509aa01349e6519981ea11a48cc526188de08046e18199087a3694175923b80f604127e5c1f91a5126ee83c904483f30afc66981f924c2030c4dd8fcaa28f220c42a4fcb9f963f3e96584470fee317464f8cff17524b6c0fe88612056218c44488ab1b4516ce81585b29f9742f4780810725963b3a4ddc4750d8226ec7e4d3eb1f5b37849944b0ba23e2c2a4ddd0bd0ece26ec780cc0107e233fa4ddc4750d82497c9e487e513222f04223847d115611543fb89ba9c334b8c212832c98db2c2c6d98cea937708049f2933118d926a62da923a922b097489b476788ea1b049f29350818707e466982bf24c2030c965810722c63b3a392c991088e11ec45684551bde2bec1ab8f38818707e466982bf24c2264422389150b22030c8b1872487971e2c1c640c388ea334c15f81f924c2245406183cb0d824fa21e5c4750d82497c9e4836122c6111c2c8899108ee22ac3fb8c9f05e73f2c70c8fb706522282061d1631376115c23a86c104021e5c3cd89a9087a0bcc00d8023017e030c11981b50d1e17148a385b507961d9a4ddc6ab228d26a63cd8797088e16444c8916308ee22ac23a820108ae41cc3fb84dd06c20dac40187a71c323f3c45089a91f5a0e3c4dd8f009f5b3f247d682fb18b926ee38d871d1f9a3f043dec7bd103526a64d486f505c626ea6f0d0330172369a48ac4750d8208044c884470fee11548b19033045e4f949a88079087a497c48a83610fca11ec4558c6d912a08bc7ac8de11e5605fc45083c3065231b29a8c79b0f2e115423a86c1040240cc6d39351017211543c1825f06354fbe3609040a4c349849cb53a9a5b631745a193a910b94fb66b9863f1add4986360846f06ce49849f493eb993e31745a186a520414fa6100845727cf10f49f2d033017e369a9d7c7db074d4e5e64f835725bd0e362c88c9f18ba2d0c23082e3071a447a930c6c1040211bc1b3845524c210f283ec15902d600aa511d0b5272d07e651182bf19a607e49d7907d275e4f6662e835d088e4f622d9cb7919ea1aec5bc85b3044941f626e907ca79b19ec10d53af8f3e11cc360925f279a4bac9d793dd98ba111c67f8b4308be4f8a975c20108ae490c0b09167265240cc9b692cf228201341d183a906d64bac8b953cd8f3e497c239835d18ba4ebe174907b0e824e8c85ec75d21794b3e83d90550e820dac3fa41f9888e13740fc907d27b9458e67f83f3157d41f63cf8473088e1154174930d20f64ebc97b907d2266157c081905520ce0c4c1af801327460e4479c925d0e823d241f88f4322c63d2a2afc79f05d24c3497b913324ea419c3b5878517d64b3c5f98ae3273a215406988d30abd4ebe22b81ff0f3e11cc1749055261a4bdc89993cd042507e60fc93af06ba33fc55f8b43276640429d7c35d22fa1b042398d590d56080422b907320c64eba9bbc91d0e9507e662e879f24be1b04100847308aa0ba482a930d20f641cc97b836b06d21d0495a875d1b821ed43be878326ee07e41174a23857e288c66953e3a23e4f86835847ca7bf40b423e4a23a7aa111c51193dd98ba0d749ec52198eba48629eccba91ace118c07b86bb27a611f2511ca2327b14f6e250858494470d748be879f24be1fb43f883671446289c6ac83cb0b6a4f6c6e181991b4a0cdc3dc87a10eae188a9edc35d22fa35643cf925f0fe21fb41e585b5235230045138a230d82080455f83fd082e22b4429911f275e2d0a9ecd3d518b94f5e1d48e070bf94f561b3879f08e60ba482a930d25ee41f29e9d02d04494836350877524194f464a18792a79f11842318b6aa79b115421b838f06254f2e2a58da6a79344f448a807b1b49485648a807b2429128e25191faa78f10dc216843b10114f1621b842d07494f0e07e802aa783096405182dea77f08bc83281b49037206c70953bd874a0e9c4d5c05104c926a64d489ab0de94eee61483f314d14ee62c4851f0b0d4e7635086a516554e5e174845520f60d2c93a8315047e02e403d8d9f04a2097492d90550dda4dae1b4802aa63f) (q (ReplayFast.packedGroup 6 0xd5463d53c988aa0e2c9e4538788aa09749c3506fa0de33fa9f1c0d304113616428902b1b094f762298db29b1f114c8294d8781263f2c6834d85a4ce3462605cc0b1b1e361415b8d86a7b3138c74453d586ce0f7a94cc0732531030e0618d289b73114c6dc5067818e419a400c95f10014f26185843ca76f08bc03c9032a75702949ce804504254ea67948ecd06563d1a9cec04301494e5e02180a6a6031d0403d828ca5fb45c403980a4907336ec41c81209e2b4bf415782a31e294bf672782971c9944fe89f82a50546397289fcf330576393a0e8c45303a2414a85ac38f087941be1fa8abea0cf215c6dd505588aa09740b583a29bff02446834dd98e720d1a6d0c0150369353e1438346945b01d445f49d589ba1d324e9c2df05ae01d489f466983524c02061c0c31aed0bce238905482df1e0c85a40c3816a36841798a2d22c619a4174906701be039422a8251062a07fc1ba80c31bfe274c22f844720de05ba4e9c9d513a637620b7c455062a1dac6a787fb0d5205bc3e485ff0bfa16fc33242f385e602d49928da10cd207fc05a92fca71302b47284d4f86260c54072876b1a9e1ffa9c3c0df06254bf619f84131e714b7e238879f1a024e8a92ac1ad07c536866d08d76925f24bc4924ddf81ca4b2a6d0c0b506ea030c9c380b50cd22afc8b386671a82192c7a04c6d9a82192e3258d6e97cb1aa492a4a298d42155c3ff4289a6764264144807f0c65258e047809117c919a6334835f12c628a46008a2d88d60ba422a8251080609f418a907b0f4a0b5a514c36706ae11545e08ca115f609442018447074a0e8c3e481391376414a4b1c66906be11546ef82e912c628a451692df1805258e05a866906be377c4b18375018631b4174835f08aa0c546d0825125f931b6223876b0f0a4e743ff895d12be215c45a8c6d2613117c1f9847aa5fb2a345f280ad0122394a4b1c2e908aa25944b18a5525bf094418a876b0f061df400484731bb5377e9c386689b73414c822813927552a7635392fc951b2a341fe83f3179d2a3654683f114a91c960478093153919a63928db91bbe0ba4239879f1b4219a46eb834b0f0a1e0c3be9067263e006489b4db98e4a02d46dc92e4a42b1b0423a92148e4b02d4392930925bd4dae22387fca613377c22a86c108ea40cc9848403242a4f9c12884371b82419c3c287b1226e010c16c530988ea1b046ef8f3922c60d9c9f347258e4a4b7a975c7f310191c9605a845504021c94209836726d51c96100930911561154975872526d711b44c8c99108794c9655f83fd1801264636093e48e4b02d48b1872513214c2664f90e71aed4bae05a836725cb458c79c52958ef64a52967c0c72597094418b4daf880a36ba3d1c7a309a92e6e07b8b9aa4cb4f846d9526184ae0e8a71dc257075135a67ab8f19060a3a8a680c4730f460d1c5d5c74124bd26468158bc1132234046508e3b175643c46b451f18f2e4a028f0c27d1b8502d605a8d76a34711146d94e3b910e300c6508d6904da03e419a8e1907a71e2c3f2925e85e70d7c60040b5816a0bcc71d924307a538ee20483eb0cd2416c5e08e3aa0b711d43608fac85e702d4202840905e64e949ee504b83c608ba179c0b508120bcc334c79f1b4219a4986876b20b519a623882e90f3e4bdc92f91a320f50bce05a840907d6111c5e092e50d8211d4100844707d610144c88409178211dc456885308aa4f9c22a84370716499418941f988c6499a05ac2f3016a19a41ba81f927b2058422b847124864ca4825916726da19ec81991770cba07da511c67d0d121622334c2f30cd2288c839c36704fa37946e1819d0f3e09f4235905fa6960d1c7e7c2ef02053c06429835d0761288e05a8a231dcb0d7462e4b8b82d20da49fa4a23816a4f72334c37503f202d433493a5088e288c9c48853115a11f42318ba894474e940cc8da501e6288c6a080932712215441d81250b52359a511cbb515c62f945c58bf28cd34e947808f388487090c9b5455fa0f236ea1c6c67b261102d617980b508aa058419781ff088e11cc3cf93d5144641cc3b5877d0f0619a41ca855f06be0e344af88b508f63c045138dda871b1ffc1c686a117d519a63cf84730d824bac92f455f8f3e4c34079816108aa111c23e88ab115a40ac4aa8ee50cd21ffa05ac2f3088e02d41af93d50abe3b963cf84730402497c9b692ce816b0bcc3cf847320f608fc9e682e9261a115418f80b508c6117c6dc8b7913aa080492f935920aa1d0412e836b26220c526dccddf067d02d6223847d016a2d0a626c69120992e4e176843c95e31aac6ac476790460492173c19723e102d6352845505ea22b49f5885312aa36ec6d990450ffe02d438082e6879701c4054438d88aa09449e4432f81ca4eda179c2f30f161d9c197838d020e4b2c2c88ecc871b11bc36081991f5a3694079838c865f1d9c7e789910ece1644179878b088e1b0423a8fad07962bc41978c0f27c62bea1d8c8ad08f90cbe22387f701f24fcc6268b3510a2214c17181fb110e2284456832f076211da5c5c5a920bd0f2e17984750d823eb41e5876785e61e6c3c5837503f211543b3836708de38dc93084d3279e4b2c0838ed31716320c64984bf19352e2e1ab8db91da610f49fd82e1264a4ff23b3c2f306ea07e43b38c9f06ae041c96584550f16111c5d492e51a82) (ReplayFast.packedGroup 6 0x9f42038dc282030fb4716401f804a007c08054258046007408243c387de0f0aa03c6a70d1e15ac2ff54058ed60c5a8c2c7f32309500e0258172a3e334a48f88cfe87c30dbc1f053f986c60e1a9f5c27d08d641ea9edcea31ea2047479c538b86c64e2a9dac5d320b94e2e1f6938aa74b008c00a80e8a7131f4c34e81470711499622292649677051c59d53259bfe41e470a52f987f24ff471552eb813a0b7a972cfbb23d54b6e2a085a50b394b4612980e3062d47c61f68cd2a29712148a551e1814607ca882d02b2209463e07b8e2ea2fb11bc975516f8eba128432d853ca2c711b4a02515da05a361219cc27d1b8a0d2421b8338a29701b48c78e16a20b22ac6ee50af9b8a10dc6f24fbb88a63eea83bc36d1bc941ae2e185c106e5417e22f8ddc86770cec8f8505381e6371219ac71104cd07460a181d086630cd420f83309f9716d49ed4fbb90a625548298383208938ee256871e9c5b23d445784769bff112c34f814b0415368622f847a9643114c352885312aa2c826c3c04502e53616233915c98db1b7c3ee4b219b7641dc3ff4b0b91560b844504af1802a007405248018d4a114c4008dba94d3013402583a29493045472849e59dca34a24b1c0c31b4203aa184c443061120e620491e08e4b0e9c02883a484e3011416a419d86960d1c03d91328187006c00880ea816b35dc7dd819d07d609c405a847101860dd49f586c1242e1e7c7e58231045e03cc07e925f23a2504c694835d22fa105c7a38f3d115a22c4429883b223e1c94578845722de23dc49b472594722cd4590858d012204922d9c4af02e2427a24ac471092916b635385890d1217fa0cecd7704e216b41b380b526ea11c410080c306ea1b0490b879f27d63f2c117866524be06740d1932128263174694835d1e8216cc513935925f205c47e445ad816a030c1ba8fcb27d6292479c8dff1ca64b6402180471d463c6417f8c5c8abb115c3254495a75603fc039822a857f4eec02383a2816b35dc24a80c306ea02d42028403274a0afc2ae40b584e21254235836706ea02d43cf8fcb033a09f46f283e1068e504c9fb87f3085a0bc40d8914b00523f24311419d815a4c942d640b584e212542358367016a2e0c3cf87251bca067482f4725816a0dd4138879f13ca030c61b93a517b238b46c38b1901a24b6c41c464b82c242bc994455d92c64e2224ac55d22ce1254061837527d60afc62e86670b6650a47a045b398da2afa2aec49507d6030c2ae8c2919be16cc585455d892a0fac0618c5d0aba2e0c9fc85b3872a41ac6ee455d8e4a119c9da8ddc892b125406183751f9615746148a6919bd15762d99167018615743338a491e723d4ca12835d0c96341a524d1631a5116ce0618a491616337c42883950b652926061855d1b0a2e0ca018a489b0b1c94534c35d25c91c966c28b188b5b1c94729455d9c7629a45b094070302394c7839171220912561ba80b51f962e0c68380c3016a30dc6c28b1922ce490c9948d1f1a1e031c3ba85ad092a1574968931c9b0b337c0618d85186d50a61ae8d28a8070d74a014d859b0a447a3fdc2ef01b6466a17dc2fb0ff5509e388870d0751501ea038a689bff37fca12835d280d509654b835d14d14e969d2941ba83630da817c34706920bbc81754238de21ba43fa54218caa16fca0fc4a1213d507668c93311a1d506e1ad8bd8a83309841d454178e821fd2a0ac07f06910ce64018338a827090411f8346a0bf09f482f53f7850a4c5c03c8348a7770e8c7e48264a75b0a041a4433986720f829a8c5bf0caa1a9c25085f6835306a40d1802aa5c74b8c03f8344a3c30d9c8f0534988ce499a98ac04b009a0ea2971c34b068a1cf445f50dd8d4e4372649c4751bc12b06008810492c72b0415f87258e4a258c52a4ac199262b0296cd299014d4afe355845725c5498623a81ad26a144762e3868ea17f115c0b592609c774eec61b4e0f888611f248bc26b223923de8b3845703fe1aac92188f71c7a42fa138cd77193e030c2c8827103fe0dd47e58fbb05c6245c71d86c108ea35649218e0e9c7709c406185911f760b8c48b8e3b21ce22ac81592d89c772e0c6878d0701ea38ea85fd3ad217d27fe3e48139269127ee4fd89ff005545be0ff90630d5627fa857cfc9257e0e8a7e4c3a30e360e9a69ac5a50b5a34d271dc6ab0186164422b8219170631ec0638d191f9243c2334c46d0cd132861b3916e8b231644607cc0f18f5324e0478c0299070b5c16f8075215d303e1ab8351186d2dae13583e094eb059471d4271968635dc3528d2904e240847dd4271816a030c2c883751942303c9fb80d110a22154815883b194229d41388fcb242e320c0798091024109c69e78b6b24ce324a137c27104de4c52a08c0710149503e827847c9bff37fc54b540da09e411292ac36724a9502e3fa925ea8131a9c2c05407812230f2a02c6bf035a08ca940c7f3252526ee4dd911ea28f451c1834fbb81863172737c2b11f75200642c88009cd74a0421e4e639cd6398c1588e6ea52b1e5c94a513fa27e394c79582a71ea9500e1f98f38a8031b0483147358e661cd29ffc5a501f2048a9fed06b08f536162338d84a7e71a7c9f9506fa4a64e7403a83e8923b24a448e4a8d951a41bc5ec53fb8d3e11149f9c14504154fae05a8d28a7cf067498b5325a64a34a25e0cbc117b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c96644c989be154c38184c90002126a39bc7370ebd1a36394868ca98b118c35a90949f5311ac7d4493f81ee16aca364869915a22cc429895511aa05f482242ab86020aac43448eda372182436b864f0faa24fc476460180e6011430054c38dae1f5244dc89b233d530603880a6a2571cc489554bf85a2251a373c55900761b9c8e445218a421e5214ccf191e560a6472953e1a7c2405aa5ec63b1ba152ee344867f0bed52e69128d96a96f1a9c2fb51e9a3d21b1aa5ac18108ce3ed287bc45504a243daa59c6a50d8a422482254b19b1e448c11154af88e21b0490b822f03224d62a56c3ed08f1526e25e859aa63338543e99318a7eb112c1054d358b5e34d29f1c6a327c546b635491aca433101c90c4bbd85662ef2720c2a11c8138f60ff8e3ca70b1114a4d5077880e41da53ac40914e9368e0ab93f48f430bc43d0443b88964e12217c43b00121dac2178318816f01b405b488b9116368a439c06d10e5484603c9210a54b01049524dbfa82636fa5e6c17f1799063e241818e9c03113c700532d81024cb29fec44527f952ae535864318b5472e32691caa95311443fe54a7889e0832a4dc44f293552960c98136a7fb4ff410651d182aa4742a2ec0f528b9525e83c931ca887118c6e54def90a636ec0638455063210dc6f750299bde36ec21b9028a7d303d49f45225803600440734e9ba44a1b2a723c6b510a2214c8158901044a045c3654e43a886390c72381191d354abe2fd85f90fb2013c25b50078afa4aba7f3d0b10c59292652490071c8e047c76a4e779cea138c73b4fe19fc213947f34e859fea3a14a4b8e94a9471a2433f85faa9430d745dc549f8ac6105a48ac455062a245418c4b258d2e1a64592549d886e0d9c9d1549b88a630ea9ddc01506d205749dd4be588ae2f92907c5c3241d1f1e04881d4854f39447a182a71e510dae1b587c6994308046505499a0fa11fa7fdc44504193fd67fa8ffb09ca400aa4bc4e31d153fd627884fd1fe951a69b38acc968f51a41af8b46a92b4c548a051d18b8e4742a49c1a127a93b1618082ff1d892f762d88bdca9231c3438883a4a91f1c3c25c548d8d2e1a4c691548ba05a383a594c6990d2a1a4c5945489974218ec5d34e459c8a39c408e8e78a8f7113c1ac8e0082d7115c0b5804f04254d7ea3d935ea90f51fc71a5429881205a4a14548581a62b1aa41c6b5104a08828d8c64123614ebe1b3846f07bd483e1b4920ea4e71c5c1dd51d186d249ca5ddc2a1177529a653480e8a00f292408981171cb134fe3ec83a4965f1a5c34c8695165d1f1e3eb87c68bd74ebc321864d1a7d178e2f585e29fff497c23a91d1045d2cfe34b86990d262cfa747cfff200e13c474747159f121c9c7b844b38e2a12ca957c715255d52061f5847aa8c72e14a318b5087c311bc3f683e09c87044c0878e428f231e44266547f888a110c2238af48f2314843c84fbf9f7e51fc754810d1cb151fe08881151c854d4e03b80470151489642d82229f7f3b5474d811b1c8d29267668a491e7d3ed635a935304453ec606a80d115a13eae23193d29f53188c4064fa7808e0f2a736c367244939a698790909ccb308c9b38b089cc71ac436442a3854639a4732829b0566398a734c2a305760a947314e659cca0a9c7d342a3854639a414b82af1cc539a67de82991cf90a8e7d88fab054639a2733cfb51cce0a6c1598e6c9ccf399c1538fa89f6b3ed474a82991f7d51f6a028abb0c762ada604cb55181151eea3d8ea902323962a3dc11d023e390aa3cc437085a0eaa9afcf3f26be3942a2bd4571a4d34f6324864d1a7951de0cd86590c5d2d1e1ae8b46972f1a5c34a8b96a8eb1a5c34a8d5a97630d4463c4baf975e2ec2a39c3990bf93cd634b86951a250c9e19383231e6930265ab835116cd2ec6604835506a22ec2604cc0906b62eeaa38c6eb0dbe1f6aa07c447281e4daaa37ca4b0c922e825a5cb4b06ae0d7c5a44b4b96ce0d545a54b5586ba0d5c5aa546d8d6a118ca35c6cb10b60892a34cb4b06b62d5aa33c2a11c2d519669086471a11518e1f88b7a8783117c1e0546195321924690545f9b1a0892a2ec4690469516e22f8c6ea8b311848738e0f16c92f762d78bdc9aa71a5c34a86931aa5515e31d8d20a6ab1ad42319354a75f2aec3208a9e9f930e9c3e08fc9275d501632186491ad92ebe1ae835706be2eba697c5b10b5e34ba3b3c767082d3ba635886129d7f190c6934e7b9dd239ec0868ebea553006c954442588a6214c4aa8dbb084a031ca025455a572499aa29d119287151460b1821aa89f1c6c3ee544d8fba1b7c8674e338d5238caa25d0ef07ad21a604a8869220d51263548218a88f01e40d8544581be057c109543b87aa103a1ecc3d92875040622f8100a8873a84728810d1d992b060098ac0a883077c117543f80260044081543d808e029294fd063253e1a3aa1dc13328710b562048257013a0b52a1cc7c506e50856355815f042941de0c99076a86f413c887432f88b20cbaa1ac3f71a5137c6354845901be37c259dc143167550ce35f9182842b038410a51d3846e474c13a5431888e1ffa2e2c5c50d1d4f2e34293caa85f0b8c2248828a3031e148c04b6b90ba2184414888906c22dac19648af87f24e6c71543c59b4222bc1e2542d86c6117c6d088af078150ae0a183f91de150a632d90129c5b) (ReplayFast.packedGroup 6 0x1aa42d186b313da1b2c480890b12aa22d437286f30fb607fc5188a19088e4c7470a89b1139e00844b5896513b20d9c19f89bf08c2439c23d835307d638944c94e9b8ac611ea73ec5a30d952546a6e8fd2804f1a644a8402188ea1b0401390411b4e08bc3cf8020940f1a5c34a8a069cef03e496d48e58d8e236c21d45dd9bfe23942ee4a15942a3f8473e43898712257c20e91ea9b831e7c1a54aed88ea4db250ace7709e213f47ee49fb89ca39724e4c4751b4d266e2239302907b113441e8e1492f31afca3b496f9b8238924b2c447261122f62d188fa8ea309441d443ab91b61b321d2c3ab03d20e9214ccf1505311c1e48089551c291bb616882668033006451845e38e0a532a2ebc30108711626238936c8abf248c13b45358cf611fa19cc46f0671133680284e51ff9127e7fa84ef0a0a13ec7fb44918d7a1a3a247c4e109da3a1a246d1930999122e27c8e8c83133d8c7b884e51cb500a635a84671d35008637686f30336502a00cc9790a6a137437686e5091a008400c848b0abe1d444b7848f1ebe3d9427884ed1caa3d8c24880290d9a240442989551b1e411401b849f037607ac0f08f4d1e123874796858924b628b478d83af1e76537c0c445898916123c2468f5f0a6a157c3a88f6509da00a4366890110a6363c2788e551ec6137424889551b2241143e4849f03d63d340f08f091c3a3cb41c1813905863cec21283a90606266a24fc0210032029a014c9c9091e122c2468f5f0a6a157c3a88f6509da3d8c2788e55040e0dd40148ef30286127c4b281eb1e9900a6014801903ce05ca24fc3750dca1bcc24583830fba3daa248c48f091612347af85350abe1d447b284ed1ec613c472a84dd004200646dd885310b224044af91bd014e1b348228ef303d627241c18f4c891f14d42af875109ba008424784e509c2138c7c48e5d09223d5424f80c71b7646f442988591df624044af86cd208a0e0c4e4449f8a6a123c271855f0ea213747bf84e11f12139472e84911eaa00a40108019004e3ab401d85e3237a4a1c0538efb1e1e06ec094849f12021b344e489fb06ea4c942c48a14893f175c7dd88bd12aa175c8228707093d178e2ac87b51f251246010801903d6029a247c535091a157c3a88f7309f23dc4245896f0dca123c37984910f921f6c2f186af2966289a248c535091a157c3a88f7309f2289c366890110a6175c9c68dbb1432280c06384908ea312343a887b71edd1d463a884e509ba1bb4372875f0f560a4c3db87b11f06396479f8f8105a60b4416587031ea23c7c797804100da2bb4883475189161edc7b0455f8a6a137437686e525ae1d7c29a92d7091a122c3d587b11ece13dc2af84df1eea395c79e8f770e060b4c1688f4f0ea201041809079220d3d9e14992d7091a122c7af8f3b1ed23d9c275858d0e5a1d8472a82cb1e5a01b419291c312994b5e246848b25ae3d7c2748f64a5af137c27a8f72a0f34b5c8d74a1f89fa4f622c4c6e50de61f74248c48f0916124435385ff0b1204e43b590791b1d27d6a4b8e0290031014a4945358a6a289a2e7c5cf111d14d629a86a51002287c50189f50916240442989551b763644063876b0b6a161250fca1f26f224049c6c85312aa36ec2ac8d90a6f314d43528800943f14d42458f61143e14d451386a51b76214c480880190021b2a50fc0d313ea16d4501453593ea289ca7485350b4225546c8848b10a6287c6dd4535920214d431c86a5144e200436445358a6a289a4e4c0b5139114d62d0848b100214d4480885312aa28a46dd8d91143f031c3b58585140520063598a0e8a6b14d42d08a1f1002286250fd4bd143d14d635286c90b42122c24685350dca1bcca7694eb26f219ec9c687db1432122c324896b03b2538a514c45310a625545148dbaa9db1684400c80129d7280ca74c5a3141d157e2aa85530abd41e683c8d908baf214c4aa8d8f0bae4112a73c7c929cb04e49e15379891e122c9bc85830ed65026063855f8abe3642400c48f0916124435385f72812160c3e4876b018e2002917c5d7093d23a6021922e879f13f437e88e885571c1415543c9879e0f228e2c0752389070e02e81c2a4172434884920b23c5070e01981c3055e0252a69c70521a209241ba87dc9e171c4c8a848358aaa20d2305c70329a5181e3038f0b0c163dea303c6090c0e3c4aa71d4e31de6174477e54e38baa174c7b554dd855a5372a70c705220d537e15682a91ea953767e982b11f893f4e7f582a91fa54ade37f82ad2079441e18082a9220d365602a8d95256d48ae3019210a43f4a6c8e7511183d602aa87fd4cf211e246c90f4dad80e636b283fc3250b15206e888907f21fd1b5e37e8e131036423c36b922a8b1f019c2c79120a9a700eca6951a1838e46e286cc3af0c0622ea474c91b12322484847910910621c9c01a91a121b226546ce849b0b761adc2a0869b11d1536e03080310392025294dc0512535452e11b914a82eb020c0ba50d980ba070c9554777924e43643bb54d9874215e2a6bc6fd09fa468281dd03b1a1142de85b912aa9ab1ca402f8919124224348848831233e132c0c292aaa9a7156424d52ab89fa4aaaa68c6f90e91446e30f911aa4fb146c93e54cf8e0217442a98496a99b0a84036868ca9970c0488354c99246382aa63c06505420c8c34652cd80ea011c16180a8871f)) (q (ReplayFast.packedGroup 6 0x5400881b4a517011c945521f815e0b3490f4d7f855a35fa9c7c43b11b64e3a8c2c6bd230950b63e4895326d53ae622288ab115a40ac42990150382082a513ca271d714a4e220942c84f301a413c4e1988ca3862013c5ab004d4a263539288a4f718ec93d498d8d824a4a34fc4411319082634f820885e70804179522f807e48ba247c4ef091d46be37c91ae943f13d450f44f389e6533a8c2c1a123094f0639194d08eb71d6c9e050ad8d6a42b29bcc05f26f136b60228daca41311cca7550058a6240128e2c2c72389163e274858e8e1b1c348a851ef886647ba376c7110dd944963bf920884df145c89240b7852a02da11bc23704dd41be021906ea77f4edc9df4ddb82de376a445c8b3111546c630191b0a85b0fb4a164279854a09e24b1d2a912c538661a98e18979b09ac5e6524b88ae492a218c431293904062208100a71711049c553f18d6e4fc2454c45111510ca62328328a78310249e04fff8d823ffaa7cc163065d4f4e2318f14a3031a5c602517f9bc24d1a74dc2e9230127a674d86c8937b09044de89e8864f0c9ca7c4f9580d225347d0917f1f294e2622f86b32129201e22284630d6a201c23e811127a5090611f8241271153e67658edd064a3b329f0c44527c1009e1a880f9004d537e2258db2a71311cc78b46dd8fa21f3436e504f88a60fc423d49bd86ae26f24c3c40329bd0c0e18189871d391076827841d2711417617f905ca9ef1a5c9b5540da81a11ea96bc64925ad53d634b940ea9e71acc3634ee781ea3b9aa78c6210cc953be3d5925ea9db1ad49f452898b6a4a2227dc7b326bd0c264ad895f110622d4184841f08f1062627d8188a09f38548278e6ea5f30d5c9d45105a20a499a7d5c69b0a82228a4dcc44b25f1261e1808ea09303261c4c080f71371261e07a80f9130d3c5e3cf8346860b3eac20b4303860a0c0c78b43c386c60f0aa75c79f101953a69119216a9bf09f48744125824a20fc3654e81891e3a02a09c34b2826488a00dc01b002203a26c6cd8d044553761b3931691cb1ad434c864d11c9534e1618a2ca7fb1a8c06993fca7bf118c1ab93df27d1532e35b85a9097e167a9c0d38110a12e6e93385ab1735530e32094bd8b621b32a59c6950b5e5312a57c1830c863ed2a53c6c11391087e0bf821ea9330d3c88754978e1a4242a49c85b1f6d51de04881d6a81720fc09254018c861b229ecd033276e37f29e3c6b125ad4e9e3f787eb0dd14e3e3218dd0a5ff111c97f847c9e0311140688f01294d267e2fd899f0bed4e368159014a0b3214c4aa8d8f20b21ff29c0d02b21e1177634f814b0bb9026604f809900554de614f894ca6b31c9c37e84e30e8d4d3e42482290be2152c08253418172012c00c531fa06610a410c531986ba4e6c9a75313882a3ce26e6c2e91b9a41ea988c1bd20c54c2e03e90c4a60716147028f1ea5af1a4c364400f9b1e003c6dd529388ea419293dc5bb0d62185281cc6fd0e4615648404019803240e27d4c0191f51496600c94aea4970064a4c42438032090a83ec01920f906a600c81a885cf006417348f7803223da911c01926b147f600c931e9013006440451ef80324f1a311c0190c4547ae00c93129bfb00646fe4dbf803236fa6edc0191bb5471e00c93108f3300643cc513180324e020b3c01902cd449e00c938ea14b00648524833803244c237ac019224d1ba600c86f48057006401546258e52017c37f82af006618948f186e9012a0fbc92592c28dd31bfc41946258e521bfc15791ee8ad3430c86286e90c5218942b484b70966004c2a685f0a38701dc8fe51bd8df6530c8f2510780a24972376c0470dd913ee27d8e5709c2395227dc4fb09de3d7a85dc49b2682127283cc69d2631418e019805d012926d609681d9008a26d280cc3ed1b41401603a82cb238d3ff639c82cb14593fd6a1788ac9fd70b1c8884fe18e4e4b227eac70300820c049d34fd3808a01cc7dec1d9014d04c60989065085211fa7dbc5ab20310ec623184450d3208344298e47076126361fc898c9f4b086c2fc85fb009e1c642b584b6841305141044f9380320c6418a80b921753dde18094d29eeb10dc21683a29ed30154703927524b13d9e7838e53037a3bc2799ca5700b72f1c1fc8bda802f006402d8016854f0a9c7b38e5d053e3cca7b3c2b90542393a79ec16126153cb6202927a9e370d7c20b4f1586ba383a1b2c36511413c3e2368199080a4a4a784c46320e93bce91189009d0711c48514e6f88820fe423d4a07888e4582193c0f3064e4ea214bcfa5052e0aa415682951f790a5e50382971cdd28c679287b51e920c047cd4a27860a0bfc7ea40198032289a373c7030dcd286627485031d01283e34e85bb028e4c62503cfb705363f1a501c1fb084d27b695c944293b33fac7ef84e31fc90eae1d5843a82170c0408549cf88c211f24dfc14527c526c622783030419264e7558f410232396a4c6d443205a38d24b5c6432105201e34c844529891f6e34b8447298900862788e828033006434b8a30803327b400c802103fe1aaca008a0f127e2632010ca03140e008450746f385d21b962398dc0804327b400c81ff0042500483188070b461acc518898d28da1b2c07980fb120226fc4aa86e48043168c35989ed004228c44c6946d0d9603cc07d8901137e25543cf86e5a63a4c344d840218032) (q (ReplayFast.packedGroup 6 0x246c2c58f7b0e861d2496493110e463c4c7d09049134a48e23a4c4dd0759162e2788fe08ad302a479b8f99055a15a4868891b0e92162c7bd474980f649aa2b4c2ad134202242f18eb505ea3e742be91768647072c7cc83231e4e1bfc15685690226398428885231ef63e1c2c7918b20791a2e7d087232591162e37f87270e9115a61918f2703963e6477f803d01523cdc0878eb50ad215de8c38f7a8ad31c9c15686ff20ae3e749d085e286471c7402a81cb1f3237e40898e6106460b0c03a8d9524b63dec39e80671f42166496684dd2242043c4638eb51266251c3ca8f9c8647044c730871d01e6072c7cc8f370646382c43c890d119224642b48f7b0b1e3e1c29189130aed15a60e58f991e6e0a84394871d1bf2470c03b85110e763e841a4858b0d161d249e086fb1f3a15a47d1468b9eba3cdc0e58f991dfe3c4c1f281bf076a38745378fa3222607c22c5c2cd26a5147670f8f7a83973d2c0e58ee10a3a3e1c9518577821e3ad228ec1cb1dc20cd608b8f4a8397072c0388e61045308a47a541cb8a3a3c9c7a581cb05a23984114c58b0495072e28e8f2700aa072c7c8852521a63d2c6fc92a121b63dec93683350d1608a47c392a3079615dc75a468b8e664a42114cf4b1e6e3e84114907b08e21e14899927484530c942c68c81177e13ac14e8e61044f44447ae41cba1b63dec7a5851d1e4e1a2c7308df925423cdc14f8eff039600c402f86391b0243942778f130c060254415890d26f23e8414f805f012a20ac486919f075e385c18f88490452089c3d2805510ea0b3c0fb921090eb243470b831f24da0cd422a923d1bc240d2345c05505a214a41e5451d87723cdc7a5851d1f0e4a8c75a91a70aef0464730451d87723cdc7a591a7299d0ee60548f4a852b076477f40b78a22195c98540a981523db41dc8e61016e3dec28e8ee11afa3e8414a8f8712923e64024851100ee0914135868726b213fc7c8451d852a045c7c342ff86023e7214ac3b91cc202dc7bd80a91eda25247cc87290dfe0a5417f94c91dc10bfe1dc8e61016e3dec13780a91eda25b47ce89490092144403b8295048a09ac1e583ad05ae1a1c05391bf0dd61b7c0f281df0c6a12dc78985bf1f2a473c7bb8874815302a417f8f8681531a2c77083b91cc202dc7bd829501523e8496384dd0a3a20d47cc8eb50e5248fa054c68b1dc20ee473080b71ef60a543978577106a3ad4021923f1f3214740544577816e3dec1dc8e6100ee137427a90cb1f310bfe3458ee100820ee473080b71ef60a5428a826f1f323e8417f808910ce4344486891b1f2a476478984f924fa3e4217fc2f506020bfc7ce8eb50aee45da345c0b71ef60ee47308077048a09ac032810f1d6a010c08b8f870a2e09bc7d090cd1f321a1c3458f909f5709bc7d048fd9f0e145430743b991fa0ee47cc48fd91fa3db4385805f0e5213f47ea894f023e3e747d0894d8f523e1a47ec05f016e3dec14a83b91f321ca447e894d1c163e8477092c71c3f142c12548fd806621d448690d11f5e26842f184dd0e1f3ad482b8f9c8c1f044c77043b9816e3dec0898ee10a2a092e08f8f86816f02dc1dc824b1cc213ac2728f871eda162e95190b684970ee426e80b70e6201b414a824b1eda010426f84e11f0e3e448b68f5d0b1621d48688faa8b1709dc70f927f063e3b84789807123da4a1a125c0b70e1e0ee426e80490972173414a824b1f0e139c7c8928722da444c8ce8f131eba3e8c77f803d025206fc384424b816e01b414a824a877302dc03682950b16398447e8f8707723db4125c96d25463e7475a824b10ce24344a687ad1f410ee605b858b1cc223f47c3852f097a0a541dc860f1eba0b4c0ef80ac8b17047c7c3858b216f046475a458b806602dc14a858b10ce3eae2f189078f663e722c5c73100da243413b8e1f063e3b8405c8107247a01e48cb40b79f32241c2c58e61023202da2c5cf99120e1cc447e8f871afe162a483cf990e620a54122826b09ba13c427484e309da39847c38f6d1f22162c0248687134201c44338ee1121a387a2c5cf99048a09ac75a80b709ba13c427184ed1cc23db47c880430ae61a1c00d80c325621aa422c85ef08fd02de75a86ff0e6201b414a8df71bf63eac73080331f5e2434483858b1dc20c7c05c810500f23c4c90580b701293ebe37f89190e953eae37f829524262f8e48692851c163b8247ec731052a3ebc77088fd1f321bfc81e8d7f12324a1475a48fd852a3ebc7708071023a3ad4021928510ce22e49528f6d0a52415c9228f9d05a61c142f183011eba00f41248eff070240fc7d1460f8c1e3bfc077926910ce21bc7c89109029e44ac46086030b9a0784331460f8e6201b44da8875118a478c86c912a81530a548e683b900e64a1c05480a71f220b4c0ec94ff1eb90ee67bd829507720b4c8b68f910c66181c5f143b99e261c2c14a8df71bf63d7447e9201076a21d485b908f21a2183430788c11c36175c1dc85a51f5553fe9348efea6b301dc122826b129214447cc80a9014e1bfc4a782d703be01a478944c98b1a4d6448d8919211e442426454fda21244aa18ec7271b120c7448c8eff221253ee6d691891e2553ae77f89b5123553460e581c51dfe4d0478954cf823e39828bdc1ff0d7a16fc1ed8e3292eb01740e2917b12e9178625b84b90ade15942f0868ea93b) (ReplayFast.packedGroup 6 0x3984019929721a2246c4368941070217342f791bd0a0a3e42113c0391cc2070411f8031207e3e8c02e80b10df6014c30d90d30b9a17bc8c38f911ef614140e787272372258454f8f13005e055c0b4807f1d6a00ac06e8e0480730704018805300ea00e4793871d0c360b0c1338169015500e61138f91038201740588031207e3e8c37d829b006240fc7d18381252e092401c8eb520ae0bfc7a5429ba1a2246c4848576844f00c481f8fa300ba02c437d80530bde205430d93071e96153c7938f9d06020e04124886b21a224a448d89970ef1070679b8031038217bc30d81cb87723c9a0e0cf370062017405880531f22070428284ed09fe39847bd8f8700ee25b41378f9d1f424f0448c890d11863ef478941c180ba0fac3a28031207e3cdc3948fa301621bec0298df923ca09e44f88be712323c4c486812d0382398403981d9005621cc1138f7b1e960b5c70590d31dc2152c98586290be507061f58be7010e0b7202ec0b1006240fc7d186fb1eba0174793823d0c3602dc2e685ef059a0b047c88f4b1cc23cdc282805f2586253c48c891f1f4224344778e0b02323b8475a92c726825344303864e80bb3d740588031207e3e8c37d80530382072c1dc8f37058e3d2c730803300ba17bc40a93070a9e3e742f1830110d64344494891b0ef21b543a5405d83820b1c73080331e96072c0188f9105363c4c02e81c502320aac387429b847e014c0968e1103b601fc1e881b500561afc11385e7230e18b2113c053102a38f487d41cb8382034416382271cc107060e08e6107723cdc0e5822789e215da0e5c0b117cd070601891c501a30ee479b40b180620a4c0588f5d016e3c9c159829b1cc2471479b40b78e3a4a6a058c2930062014c15d82b1054a39847938f3725161c7430d816904cd00c60188f4a8113163c7704055a30e3cda018c1cb1f320c8c77080891e4e00c405b8f7b0e4e02c430180551f2213b406885231f0e089c0e08f3720923e842c684c7119224849108fa3015e48cc7ae41c189da0a840e04265815e3d72113c4ed05260b0c79b81c1a40644aa068c0b71ef6072c7cc80551f2213b4058860300620224793871d1dfe186c86980d10b9a487c7ae82b7039a2f9c32782c311d653f479b405586463b8401880891e4e01540e58f9903823bfa058c03101123c9c02a83231dc2072c7cc8eff0162070629391131f460f2c16682c3250e3d7479b8e1d1e25054614982b7044d02c605b8f7b00620224793871d00aa0c8c77081cb1f323e4427680b10a463e1c1c892ad03820a4c16682c31eba3cdc42386d11e26054448c41c19f323dec7c884ed0e4e3bfc1328f130c0e388c0e088c9124248847d180af1eba07c4529426584ce0dd41328f991f2213b403880a524a606ec7ae82b70da2246448f890d113e10044d483572092519c79b439183963e6401880b10a463e1c05b8f7b1f2213b439383231dc2022479380551dfe12841c882cd015e3e8c37d87471232442471192531e250e462e68f991f2213b43938f5d056e07348d086d11e26246448f88ef0ca605441a1c5af17d9054616180a324223cda058c0b71ef6072c7cc8f9109da1c9c01880891e4e1c7402a823d06463b8477f8df90c36434c2e686a701a217ec90f8f5d056e07348d08f1317ce0b0c79b806d12763e840a88e05204a01c454f8b23196e04f40a48343063e452c81d80b120ee00aa1a1cc8506ae34220a8c61b17ce434c038837504a20e7c1c8889b067610f41d78343269d03460448f270c36173405b8f7b03963e647c884ed06463b8401880710e3a015477f85c30bca437c7d180b90df63ad48da80d1059a49c413380ab1e260dd40dd88ec81a33e647d18f5d056e0e0c5f38b23196e09440688c3e816f00c40448f270e3a0c8c77081cb1f323bfc6fc8d7d0a2218d48e18fa121a61d0c79b82a102a23e1c05b8f9109fe46fc7c885cd0c0616fc90f8f5d039a431c04540b78e3a470c3a18f370c6a1444390807100aa02dc98580ab0c06187c1668f1310ee3d720a8c71d0c6a1444869807100aa0f2c2b282cd014e46fc05b81f10c5216fc2f891ce8063022479383231dc2072c7cc8df91cc205440188f7b0ad2137428185050c36434c7c38f910bd2159430c930a8ad33cdc7308f990d16162c2b4873b1f411a2e1258e608063398412581cb1f3213c40a88f3700be0ae477f80891e4e1a2c0188f9d1b26248408c873c80633bfc018805503963e644b888451f211a2e0e58f9906463b840448f2702a23cdc2b48fa10df21ea47ce456980be01544a781190df23ad47ce857d062245020a8c1cb1f320ae477f80891e4e15a47ce86f902a23e84391868b1ef613c4030874b023e04644908f870e7b3ad441892c523be3e42345c3231dc21d0c34541518ad23e740e58f9901123c9c1918ee11dfe412439e82c11eba05447bd868b8b16092a0a8c2b909e21c9c0a894da8b17142c1d6456983963e6415c80891e4e15a441889210b164aec7c3458b92f636aa2b4c1cb1f320ae40448f2700aa3bfc08f8f871b6236ac4b88f7b09ba3e4403091de81130c8c77081cb1f323bfc01e82ad0ad21e547ce858b123643444d080891d6a0bd4027857d2281162e7308f99055a1a2c2c58f7a8d1702a479b8f99055a1d0c3a487a70d151e5673080a91e6e3e64156803d048a178c43790d11062)))) (q (q (ReplayFast.packedGroup 6 0xe479b929d1eba0f941da80b7179102360418e6100a6491c31c808d1dfe4a740588dad0c65023604687331f42020c7308053248e3dec023805d01a23e1c29783cb1dc23d2c3d991c10a423e72068c08d0e663e840418e61248e3dec02e80391e6e00c47b6858d225a231484784990aa615547ce94bf1d6902360418e6100a6491c7bd804700ba00e479b80311eda023494e80af1dfe3e8c70988b9221244ac9298606811b02340418e610a5e3d747c380831cc2491c7bd805d00723cdc7a5829d11961eac7d040b19eba00e479b80831cc2014c9238f7b0e621514376845500ba00c47b6882f1f4617448d08f131176204c8ff8ca0811b014c947405d80a6020c73080311eda137402e8f9109c247347bd40538106398401c80531e6d017626e805d1e4e1c4404687371ef5023601c8f37011a3d740418e6100ba3c9c02384dd00623db426f8f870f5a0f2c7d08ee10b3202c405bc29d1e9502c601c80831cc23cdc7ae91791e260ed41f28bca811b020c8b68e60811700c47b6849b1c42154c2aa8eff1f3a536475a405d81a200e60188f6d00720b2c7308f4b00ba139427b88fd1ef501760458eff00720b1479382cb1cc20b247ae8f4b047e046475a80b1105a4344046805c8163044c0e18226811b00c47b68039058a3c9c7a582cb1cc200d41648f5d29c2241a045c0311eda00e41658e6105923d747a582c51e4e0a4c05b886f1062044c770808b1ef6145402e408b89ca536a01ccf4b01de3c9c058808d011639840188f6d00723bfc01f81131dc214547bd84e500c20aac48340ef811639846fc8f4b0232044c75a8ee1009a01ec92e40b7855e03ba058c08b00bb3e1c02e8e60811b022c73080391dfe07240de8f5d011a3c4a045c08b1d6a02c4770810f1e9502c60458eb500623db46fc926f1e4e1c2c39c80391dfe41247a58fa1023a3e1c29787b31f3a15648e4892b029e45d49178fa2811700c47b68df924de3c9c38580750dde1ce4516846b075e00e477f80430162022c82483371b7e49248eb80a51ef6137429881931f223c4c03580b6816314bc6cb408b9dc2010c03a8f870162022c8db8f7a81173c4c03180311eda37e49378f270e161ce451683af00ea00e477f84bd09be02dc7c885311fd6022c05540b78c0e063a045cdf924de3c9c01c8eff0e723d740f8808b0a6245d47d140b1808600c47b68df924de3c9c39c8a2d00ea00e477f808d1eba0bf47bd84df016e078405840b7808600c47b680ab0a6202c67a58f91055249a2045c0311eda137c34082a91e9500e601c86030106398480282f71f2236b430340838f6e020a01cc7b70072020c7308075008a07940524039811600e47308f5d00623db46fc807b2092441c7a58fa101623c9c08f8f870a2a1ecc7bd8f9d09ca018439685d72216132a045cee10072070473040399b5a01d43778739145a11ac6fc926f1e4e01147ae823f00623db41f1836d005600e426e852f1f0e0cd477080b91e963ad41548834807301148eb40318116398401c8f990062469c79b40319e96073c01880391f3246747c8808b1cc214a405b86010c0e18cc78980a91e4e4a747ae829d179902de01c8f9901163984029c2d1039500e60e78f7b0116398401c85231f0e014c79380b71192248495b8f4a816f02dc0458e610072149c7c884dd039e3dec39394fb006102de0298f270116398401c85231f0e149c7c884dd039e3dec3938031016e246488491890b1e3c4c77083b91e6e08fc9a08f4b1afe3ad205bc29300a63c9c37f803909ba073c8ac8f7a80a700e40458e610062014c7d185f512fe0d341d0882f204a028c0bb4053807213740e78f7b0e4e022c73085271f22014c789918911922484910405381163984018805300e6076405b8f370586029205bc08b1cc200e4018812d03b208a47d186fb00e613740e78f7b10e60a4c15280b71eb908a62fa8870839f022c73089490a2200e47cc408b811608a47cc41c182263d2a058c2b51e95022e018803909ba022c79b80b11ef61c9c124897f1f46020c28f8f9103823c9c1598bbd1212073c0e289191eba3c4c884807f07a227e48424249810600e426e80310a3e15cc2b88f911d6a3e740e08f27056623640dd81c504923c4a0e0c08b03823cda045c08b039509260968053094215cc2b7895721f5022e7a581191d6a022c2b9824a811708f4018808b072e15e47ce86f9007213747a594c71dc24d047898d931232442439492ad0bde3e448c4851c81173d2c85b803909ba00c412480b1011509263a280871eba3cdc16e86251e4e08f44178fa30df609e4a6382279e264d04770408b83823dec7ae823f01163e843a2808705be412430741c19e9602c411f80310e3a09247ae90b71ef61c9c043803909ba1d140e08f13044e3e4429d85732342173495642278072147c12541c180624d04307408b85721c9c01c84dd0062089c7c881cf011624644909109106246248e08e291e260704770424985824a6a113c061007200c42f7851f1f0e411c08d86f91d6a401c7ce41c1a6823ad20bac2b91e9502c601c850b01073e1c02ec11f1e9500e60188053207e3e8c37d80b100ba070401c8e61044e3c9c019929721a2246c12493071f3a4f047d0817522b23dec04190e282eb141427885031f223dec0ba8f868493089c793805d006240fc7d180b10072) (ReplayFast.packedGroup 6 0x3e4426e80350c3e3c4c7ca8f370e860b0c1d694d31b1602ac79686f324a100d601c8f9900623db400084fd1cc2138c7bd84dd237d000e01a8f5d000213740188f6d00723e642718f7b00d613e47c884fd1cc2000c0f081e71e263bfc8808867121a49fc02a4003800213740188f6d00723e642718f7b09fa398403b93971d6a3d2c01c8f9900623db400084e31ef61374001403580723e640188f6d000213f473084e31ef601dc27c8f9109ba07ac9cb8f4b1d6a4b54793800381523cdc3a1810f075a3b82000cf4b0002398412580031e6e01740008e6100623db401a803f02263b8403d80391f32246c8478dd30a9e434411f8df90082182c2eb8eb51e4e02e4899804d020a11c4911913701d60cdc22c843d026604bc029c535045d01062d080031e6e000473080311eda00d401f81131dc201ec01c8f991236423c6e994d71232442411f80530dfa37dc6fd8f9d0f523e8439180411ef6144c7c88e211dfe046475a9133268235e2020c69b1b3a26542cb85930b760464451403f80ba00e43688f98800700c47b6805d00723e6437e92c3000239840188f6d00723e6408f8f8700a6000c7bd85131f2202a4793823d00be017448c8921121a20c470592ab02323b84a688eb48007000473080391f321ca40188f6d00ba014c6fb8dfb097a0f1c29c8003123253541e7890d22123c4c7ae8e0b132a078c9158ee0800700e47cc805d0e5200c487c8f6c8003017402980391f3200c47b68f4b00063cdc0548f2700023e1c29685171f223dec01f89091c4e09947d1403f80a600047c385171ef600e47cc80031e6e1ca47a5805d00623db448c803f17c600ec75a400180023e747a580031e6e02a47938047047a00e47cc872900ba00c47b6900f0106390475a8f7b1dc202e42bc831100ee45dc8a9857f2495000601c8f9900063cdc3948f4b00ba014c0188f6d0dfa1d2ca63891b12323b8484780710c163ad494280b91ef6145c7c39227000246ac34640039e96017402980391f3200c47b68df900ea000c39087271ef6145c28d8f871f2202dc0208f9d0aa6042c79382c324b61c6c7d1922d09e5010601c8f9900061c8c3d38fa08007000c02e805300623db401c8f990dfa1d2c84089190a9e442401f8f870aa6403c7ce8eb50082146c7bd858f1dc248fc8bb83111e4d01060188f6d00ba00e47cc80030dfa1d2c01f8f87201e3ad448d908f1e963e4440d8fa301163c9c91f81171dc100fe0188f6d00723e6437e891b211e12742e6891922120174029852d0a2e3e447bd881b1c4246247d18eff1e2607644da812d10e23c9a001c05d00a600e47cc80311eda00ec0208eb51e4e0b0c4a38f9d0006154c7c3852d0a2e3e4418e8f7a800701740188f6d00723e6437e803b1d6a010479382c3128e3e743a589192212246c847803f1dfe20bc7d1800300a6120c24b85d10eee3e443b0851b0a5a3e847bd8f872092022202ec06100ba3982030c03902ea3e6202ec0391f32053c02e8f9d00c23cdc14980391f3237e44a38717008e49cc7a58eb504ce0c3c18582b71eba4f241e4810f251a0cf47704061807202347cc405d852600e47cc80311eda3d2c15c82a1055a0adc7308f371e4e3d7402e8eb5021e1b9c77090491f4101760578fa300ea014c01c8f9900623db46fc830d051e3e8439180611ef6145c28d805d1f0d018601c8f990e46014c0188f6d00c23e1c296939d1f2206ec0ef85d123723c4a030c0391f321c8c01884c91ed9014e01c8f9900a639840ba80b11e96246448680611ef6014c73080391f32044c77092c7075a3e843a1907f1e6d01860188f6d00a6398401c8f99078e36247c8891b211e535c2e68060816300c47b680391f321bf48ac874d1ef601ae01c8f990e520152030c72700c2246449091091062265495586030376198a029c05301de2f9a029cf4b01de00e47cc80b11ef61c9c0298f3700623db416182c71e4e3d740358d89249e53aa035c2c31e4e3c4c03580391f321c9c0188f6d1faa010437e8df71bf6362471f891b1232423c86891091c3623044d084390996153c2a085bb1d6a0bd435b9177011242ea077c0391f3203bc0a7cf27055a3d2a077c2930162014c79b807500723e6401880471e960adc0a88f5d1f2202bc93891c50c0e17f4a7186331a7503461568151008e3c9a05bc0391f3200c47b68043008a011c75a8eff1e4e174c82e40b180aa014e01c8f9900a602361508f4a80bb43fc7c8405380a63e7401c8f9900623db437e8f4b00ba3dec4d18fa1129a020e01c8f990e5200c47b686fd207a24648078be31d6901767a5808300ba3b82041c0311eda00e47cc86fd1c8201947c3894f1f55017603b83b91e4e3d2c02380391f3200c47b686fd258e3e844a791d900d2246c789908f24fa3e447108295014d014e1dc8f27008e08f401c8f990e5200c47b686fd0e96246c48c908f121a182c75a80531ef64d4c1668f4b1eba382c4618ee11e264d049438eff116e3e42029c0311eda00e47cc87290dfa1d2c48d908f0c163ad448c8be31e9500e601c8f370396017402980831cc200c47b68711008e491c7bd808d1f2214c40588eff016e07ac05780ab0ebe3e8c03887331c263b848ca8fa0816f020c730808d1f2245e4789853100ba00e479b8f5d07ca0ed467340b1810639840468f9122f23c4c298805d00a6)) (q (ReplayFast.packedGroup 6 0x434448d87471df604262878108863b0c7450b831d0d2e1fdc2448487059a28045769243131627340fe86b526090c769a3831d13be45ec4f186410552277218ec217087e058c34b87f70c721224243831d03fa1ad42318301111e05fc455948103e10c769a380c7042e10a4855869707724db41e7831c8773132435883b88993058c34b86390992085c21493471402085406d84a109c2262436081bd045d138632089f289931fdc2418489090e378c2fe888f28590b3650e863b142d0aa62da82a8852b0fb414a422d8d7e16fc0ad816d045a421c085802b09a20b2a116c6bf0b7e1aa40ff822d263e4774085400b80160b34517449b8d7a16fc23a810b24be08cca1984978c6e195496342cd859a2872211c6b311790b3651282cd13d6289434b898b15da25a424b89cd0846138224bc49707d60fcc4eb849988ea1fcc92a44978992108e3598a0c8833122424381fd0d6a48d21dcc6b314150ede98e834f286d0c362e381a502b247ca166c6b507710636359859a801725dc24c82cd0936108c51286b1092e06ec24184870016277c2d786c511f624044ce88d108b24ce42ad400b8d621b6c006800b09121b64242830d098e106447f88e71dd218541db818d1096252c3f443118906121c18894308847126c0b081630846284c27a89c68847058c0af84970fee120c2448485090e1ac491a8ded1bc6108c6f3449b890612245028a2b0b5e1ac434a849b0272058c50d91e90bb5126e51586950d6216bc241848709361b1c48088d10ab603544d984590425126e51586950d6216bc24184870935125e34b86a113f90c76241848712fa0c744c244238a1a12d2186c7f708450b3624c8a250d620b3418683b983fa1442186c2cd043a28944f78463142216ac18642cd859a0ee424b898e87730b34a7c8a250d62125c4c1897d088e0ee224bc21509e64d1a166ca250d62146c24b82cd248640944e289a7089a0ee44f044f381b613ca1dcc6970fee1224243835d246a108484142cd944a1ac428d84970d62409492182150772120c24289c1059a1f4c6f18ded1bce37d438c92bc87731a5c3fb8489090e131c1dc923512162664210851d916a3c5224bc98f1436490c349902513a226cc224849713b627bc1ae845f2105125e3498485090e4dbc50880f30b56125a28dca25145e07f43588511890e12243fb8697246913e6238818f045513d634e83b8859b1fdc2418489090e1a743e982cc89e706f48cb4499893225a2211c489090e07f491a44198912121c364842311fe106c20c888e89931a5c22384228933132451286b10c0627ac51784830912121c3fb8697088e48d421184991bc637b40df85ef1b9d138622083f90847122424389e90842108c91a44c9944a121424486b10c2a207c48186cd0d921a5c2d58a10898f1a5c36444b3816e46d224ec79f27d5126624184851bda379c24c8de28937031c2ad88d123ed1266286865e892f1b1c46b859a887314144ba44018a9202c21f1cd8f0d4a48721e8d217258e3ffa1e7d17b268d0f26077802b095e17e2186c98f061a28421e3c62f0e7e0eb21dcc483091238543e99116861b03dc18643b58fca184a1cbc8b524990e4622283f923ce38aa1a6c10b067b12a49be4335835a1fcca19432386ce101471b42a589420a943e4913529761daca0490f4863b4c743ba831192b6234c2b0430f8f921ffc3b59134861b121424386bb21720892185c6cf01610c060fe8489090e19e4432822285ff036c070807700550bf62238e3485ef0d5c93242e78fe618ca168c54b01dd0b362ec88a485971afc97341d7811e0fec0eb42c584aa1d6416f42c3831e08ca15dc2e908560db418a9071009a00aa15bc6a9016e17fa158d15f1e650abe1aa9228855b1194136835506590aae243848910fd0aa6250865b0d4e058c8d680a90e9e170c2e080d101b602643a9853c854b1a9c9e1904502722574833874e8543192470a907912ba19cc46a92d685373d347aa84e31e9d0a5622391f926d50a3e14783ef07e632c2147ca8307da2a62146c07d203d09e67628a2684df334c6b787d31aed099e1a080b9247509962b884b2826307fc098868e84970d44171920d110a22a2124c02b02e605e406c94488487116410c424186c64c6a00fc01f2681026600f8098847f007c9d3423d803e53a2114c01f27b1089e00f8f928033007c00c41cf803e3ea20e5c01f24b1070e00f929e8383007c83e41a9803e06a20dec01f05cd064e00f88f6831f007c9114175803e188a0b3c01f23d5054600f8dfc829f007c6ed4133803e471a097c01f0f31042e00f913081df007c0b340d1803e449a05bc01f214902c600f86e88057007c01540af8a824fc2055c1690cb602a69448689283d009633d822e803f0094120801f137a26047664025804a11d436082411b4d0236879902d2021022e1fb947a8113117c35980838b564252035c5af2141018635a93de80bf1a5c7db405d8d2e4b7470a405588aa39b2020c69725fd00fe70380510bf900e68468fe6806b0974121403185ba011c16b4003847a00ac177883324ee0a32000cf4b000600e47cc80311eda000427e8e6109c63dec03b84f91f221374068400380723e640188f6d0002138c7bd84dd00d61bf449180391f3200c47b6800109fa398427a8f8709c63dec0018f271e96011c137807709f2) (q (ReplayFast.packedGroup 6 0x2e64a768c908c6f111c23e88b311aa017c59988b311aa017c34b8f01189518d6223863188fa122645988d5091117963e98d6c89c31ad427045d78bae1792314c79f08e60ba40ce92748c4b3edc42d93488c471a5c36590892639187e32d82a48c37214c8144619a2464dc2307c26f0fbe3d22305c8ab0bcf40ac5d38463174e499c6b2438f9266179a18dc1ff08b20394197843d071e0c6a300c251204d177e47985de8beb118c5d34005800a1b72007c005001d17ce00291d2846f001411b45e9800a203a2f3c005114d179600288f08bc7001448745df800a233a2ecc0051021175e00288188ba712a42fe457188c611845b4453388e208043c2845505d205bc93a934301c615c2290d01d1b75143e299873f23f511962328d7289e71e140728fca88cb2aec6ba852109e6349c28784648ba337847e5446588ca0d749cc85d1088e1a5c10086c1241235946ab86b300be4254480890b08be255445a8cfd29ee50c420b87f10fda1f243b583eb07fa0fe43d08bff19a202c412c9321278a39b22e8c35d2732111c34b8c9d08c24934a079095008222cc3e486b30ed623546a386cd0c7219243268d5d1a6616d489a446588ca316c22c859785d211c410086c124121e7c680843d20f61f141eb87f488cb1514232458f88ea1b042b04465888e1a5c64e846108ca42522c5c45f18d511963598d64878711941e1457785d21164238820102de4d0c9c38571825e4f34a094569831e1fea2b1cda923ea100c90a45619bc24b2a2adc0b70f75156606384930ab5155e1ab846105c643546ee4553a79a0cfc0da4521957635d427985210d8211d48cb93b71682154c904879f20f624441ee81b5279a103c693942b19a1154e2a99217232e11d436086970402369c05f92a900aa155c02f89011216214c45a843b249a318a2abcc91198a155623089b88aa7485c8cb84750d8208046d38d17017e4aa402f890110a610ec02a8cac8a8b0d5c64e45218a422d0229ac7df1f1d14c63598aac82a303fc0a845298b5616bc6a345278b5e23ea290cd6526ca316a28dc4a10cca528a288c5a10549143e2d58d648a1b0a942f544f39ae635d45d384f31a4d13d61f992c089e71a5c49f8d6489c31acc5cc430f861e1ff2030c44700c10ec61d8880709b7043c08e946c89930d745d844bba8fa19847a0448980be359205dc0bb0879121e09982ba890b1a5c98e90891cf91066231834f291643c21e7c7c9239d0b361f58dbc85571a94428895313623642127c4af0b59001616689eb09c218e41558005144a1a640fd8489090e283435983cf12d2093c19a89d7097622ac26d888e879f1324166c4e1144a0b3450e86b1083228041e78a2e89071cfc2414419941a28941558005090a121c20c44e1800a289434c81fb0912121c50686b309b648d224dc23f0935132657682aa879f1fdc0028a250d3207ec2448487246a18e41e744bb800a111498444198b46485c07990a8879f001422987f7144a1a640fd8489090e223c1e7885111fe254c09c8dbb0d9641143ff80c70b421f243b58a9c8557262c0028a250d320aac26d84188557289435a80050d3207ec2448487099228bc3fb84530cf22234155885912ba2404822817d09762782264c4c909b71fdc51744c9800a07ec2438489144a1a6435a888d12ba136c26487c9208a28ba26dca250d6a04e41e78a2e89930014264844508a627ba264c6390bfa00140fd84870912289434c86b5111a2574264876b1b22136c50284a1239e27dc2df86411441136e00281fb090e122451286990d6a22344ae876b1b220aac48084da8993001451286990d6a121c24481fb0cf2216410680c70c72528c15589010d961684446895d21d613246c88a0509b739f450844c9800a289434c86b5090e12240fd867910b2083415589010d96155c50044bb800a07ec2438489144a1a6435a82ab120219e445a88650019125e23792808907427426d83e380fa36921e7c00503f6122424383e2877311140c586b91b190e2623787ed10190dfe92f85bf0d82369424b8630869b1fcc90442f788c20bda002c00514490cf605e802a863b027483b809700550c461fc830188c64412119c6bf021608ca002c00512ed08b606d80e1005506ae10b842926d900160028a2e82d71aa40d5810b016e0cf2005cda5059601f4060818f020900160058005049e25a435486390c9a190c4f989eb143a05ac2df86bd1316465c90b822d210e0d32127c9690c92285a0b5c6970fee122424381fd0d6a118c44783011156071c17e414d888e1a5c1c494f682133edc2b18964801b1ad434b844708c61b2c23e8117044900160058005063a285c8559347018e27ac34b83110eea26ba002c9eb0d2e001409c8161139a120c24487d31c2a44542ef400580160c74223863b0c8e17342a781bb0d2e1fdc241800d000a122436c8487049e254c4ac895b12be238c46988b50772177c0b5814d06ea1f7c6fa8f6b0212223c95686c31e4a156c1bf8d7f082d05ae36d84830db21b4c4208843128a246c3f38747000204243e0816b292e3d920b5c719097605ac3f04109890612147bc8f6b02123e5a1dcc6470d2e1fdc2418489090a121c3e487d30baa538c6e78ef5111e1b0c2ad8ef7018e142c99489c2849f17342a780050db21b4c242931d0ffa38543e485d529c63bd49568eed049e) (ReplayFast.packedGroup 6 0x6941f5854500a21b6ca31893f28da03d464a41a5804a0c8c22c8aed0ca640946a980510d3622ac459902b11aa1ea4085cfb7173901465c28d1b29261dfa012d0251aa60144a30856104ce0144a3081a50eee11d40289461204a354c31c86bd08b207fc38786b30b563edc47f90930e8e0ba483886e501be042c079818f004a171c88e862f0a7e526a3a3cd530e1e3edc48588b5082e0d5c53b86491931099e0289461204a354c13385618f2a51ba133c5770ac21c3c7db890b116a1d1c13347c5927e35aa373c8ff0dce40ac3d447bba0461b2a3cac93f0e1d014622c80510ca640943dd87948dcf242c45a8b6d08c20d5c92686e708f91eee6a9873d11fe242c81588b50f522db49268bac8f5353b43d2c93f192915160b082510a8a1a2c7ba90270e2645ca3ccc8ff205653b45c247959aa61cf447f902b170a53b463e4787970a1dfea768c752692319a18dc28f06351d1e3bf924d0e8d1a6e0b090251aa6116434d8251081215147ba83a322e61c4c18a473d8d9a1b247db85af0d6a2e3a34dcf1b082e0d5c5a5893f177d0ab635e917d0fe611bc19f81070f5e292487e82ad1ea2163e76783c1822e3ce2156c367080641ba028c2ad0b1e01440d2caed051e0fac35e84590eee0c6c8be87f322c606b40d2431b951e0fe46544267882e0d5c1334051a6ea2bb42c782ad0d7a103c18d925f241201443d786db1f8a1b341ab890b116a099a18dcaed0b1e103c156847508b207fc3f2831b0db61b3447f890b112a22d420b83571006099c174907b087a09ac1b083c119da33e467b8ca90d36340a133cc6f1946259453b41a5a4c20f9421b82670631014692f87af0d7a482457686ab01ca0cbc028873d034a369218dc7ef0fd62bb423a80e5065e3a6c18d873d05d636941198621008a39ea2c7c58f0ac20ab457685770e8e11841ab877f0d2e111c84186b315620fcc67b477f9a060fcc561474798de0fcc53b458f855a1ddc81285770db61b3448588b51e36105c2c7881c8ac311d435e845922fa1fcc8b185e7035a0fd6824874886371d1c18d42ad95da0ab454c8cb11a5a0a846904329996234b43e98d20855b2bb423a86bd055a0fac24c8777153215dc67083f50ac22f6a156d0250dd21b3447f88952126221c3bb85770d7a344463e8d1b0d6603e496d878b22fa497c67087e506520ab42c78bda8eef1df43c1823f0ed31e9c92f47518f2e1da23a6c74d1c651c4622c816123a21c423a7c67d24f11d3697d87628e930d9c1f447478f0e1dfc05847438e8600aa2c1c5831b6a161a161d40b0d9900867fc8a1f00423fca085c0d9021505e623882c280a3116410d817900a2011486b873d1f7d0a860a382a0824f1b3441f81268e7b19cca12873c8e8b12b4a5b47439066466a085c0df02151cf68f681788e6f037c1298316801b254c4ae895f2056235445a800c8e67110480c46d3833e1b4a388c21b0cbf036432f470f9abe1924558470b949639bc5ba46fd92ca31ba377c5b71ea11bb635f8471206608bc0d2818e8dd316ac2d78d0c8dcf11045bb46dd8d261a545c846db8b5616bc6a546d98fa62e4236acba10fa62dd2329c2e90d7a11cc3cf92090fd61fbc32946d3832a00aa368c19502a607c2361c6590d851b3e419843c8d8700ac04c933c8d371acc2d1805c8d1b1f4c55b40c581b2031433f82428d17116479e46818d6a2094a764679825e0d1a339c01d002205e205bc2ef016d0b46a3e8f7c81533f2c94480a9244a0b42334c5ab0d99198e22190828cbf037c0154637850e43a231acda50ff606a2305c08f07f607522f3c201080609441b38e6d1eea19a482a82eb02b200aa294c7e31de112262448d7489b711ac99144c98d660172244c4c90a5212246938d730d2e179c231893f09b6391c6dd8b328bcf2e6402f85e711fd14a626484890a52349c1ae8b5f18b2312c2b8c697127d14a62b884c909123a6c693844706be14a45fe8ba51aaa118c05a8ccf1ac61aec07b926710c240ac41088ab25b61e2c9f58cfb07da11ea294cd270ae23a6c264869705d21b94079852928da2e9a1ebc3d70f8a505a2b8c4c90912349c1ab8c9b16d21a5c49f8c908a8b05843a844c98912119426485450ae2182c1ae8c5a8c17349461a8b1726ca345a2b8cd2706be11c43cf907b04d6165c22a842b0d8248243f28571199e2ff49498e2d19f515c6238879f20f609ac17486e501fa165c22a842b0d8248243f28d011682182c31a878517fe0ba42388e2d25a21fd4a0981bd1b4617242b894e48c6b32ec5f492931c5a33a2305c4fb1ac915162a28d2689f74f74429890100bd132624484c906ba349a264c465099217d462d40538322054c02944c98912151424484c908ca31e461a835517ae116423a86c1242e465c64990411b4e4edc0c88213242a02fc11381db03b213ec16e45f58c9e072a2f2c44b041912262448d748b1712bc2fe45718bca3342244cd730912349c2fa860a891315c4693846503961b0482084890c6a18dc22f858b168118d610a863508be309c9cc8ce88c17111c305847c8ca704cc0ce9070863b1d6418e93928b1733cc9b28c268913111c2cb84550912105c23e845f19fa127466883f717fd15c66b98d2708ca162c2b8463188ea3eb22c5c4470d82410431884610b15193e22c94448ae3111c2b8847d115640ac45988d500be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc7b7872d00ce16643c84777a1864b4c00d8fbe8ea316fc8c1862d0102461c8718f2f1f060cac1d8cafd07622db2388c24908aa0094100875105d205bc23887108ea30924012873f8d7e115490b84750eee50945609137276e20cc18c400b8cae16fc8b5819b05961cfc8e88455242e1ddc3f58ac100fa44ec419800b04be1d4405845cfa722028c9694335849211542e786530b9e0cd434c83b1088a1e5419a8699116623542e783b102151e5625e8b6c8b9f0cd42e786991f6e24044298ffb018e1e5412482e90402115490b854501fe03f401ac03506251e5619a84450d32173c7db890b116a24044298ffb018e092425e877726ea4b2c3ca835f17851e5625e945b08f9173e100824908aa00942e782e908e214cc0b78711a68604bc1a586d58eee24522e7c335088a092490b937501e6166c2e7847d06ae32522e7c7770d3222ac45688b310a6255446a8ffb202e031c96585cf27f61b5436685b1023a485464a8d3719ee2fd4558865904da3ee236ac5d529ee35aa2e7c887191e33c45f8835704da38641e983308b37117c2308c68866b009419a85cf0fc209240128533167e166a2e7c7e1004a2ca449f8ad90fc200945948fb71202255412484550402173c174847102de4d0c097834b122a1daca188b448b9f1f840128b290b373edc48588b50b35167e56594ed15ed166e57e924d168914fe591864716791326892823e879f1acc2a085a30b3509261e7859f0992092401285cf0a7e1a642258fb71202214c9fa820d0272508438845cf8492346a2cfc4c90492346c29f86991f6e240442986d48a7f00941248b1a89930924658418d81e60634165434d8d3207ec3598db301a615049f1841b0b9e23e2124c025079e09242d58b37069a13242d586db0e8635aa264c5ab0a7d12f61ab89ce869b09242d58cc684930f3c0128249069a1a641d884bd0992167c7db890110a6468c80b813928422e522cfc69907622e72264c69907622e747db890110a637fc5d044bd8d320ec45ba434d8ae22b6219ac79515b1092625e86990fce3edc48588b51202214c8d18249079e195480b8139284232fc399833519d9092625e86990fce3edc4808853121622d41e782491bfe10ec399859f0cb21a647db890b116a1ccc48088531bfe10ec2cf819b11fe424c35986bf242e03cc2648cf8849312f43f383cf0d323edc4808853202e04e448588b512aa13741a6824889931fcc8be84c90c650d3632c86bf1996335c3738807069a32a2403c44508be368482783eb20262f1a3f3ccc7097a0f3c26e82490cb214fc19a8d6b19ee1d0c22f83ed27fa352a29fcd5f264a35aa124c24926ea1ed440944bd804a485c07983cf100e195419a85bf0fce1f8435984dd10221ddc4098979097a166c29f854125122cb2409c249034a103c3db87af1eae3ce47aa8f590df20d5c1af87610e464f443a5481191ba208445a89050e66017c5874807804a1f8440387e6901f1fcc1f24807967e3edc4808955167a38545a247e7804a2c120c6c4bd03191f860128b368e874d44a7394208ddf0fdc78d459fa6ea2a2a264c78b097a167a1e7c0250dde0f3c2d585b11a0a2e243cc8b1e879f132401283cf0e861f8458d47e38d7a0d323f0c6b50d321b2c47f902b1a363424658934911ca33848c28a988e870f3c3778b84879f00941e787990ae32d142b88b36879f13242df80250dde2b6422283cf0d9a24044298db3202e2dd40a182f514962e5432b87850e863df21e7c4450d3218e45ce8fb71202214c4aa8db3202e04e45d68b95079e4daa264c6ef004a13242d585b11a0a34c45c48b1f0d260ec23ccc69907611e5659b893f0d262cf236acdff1a41132637782f50fbe1324a3283290d9a3e143cc85b70f6a1ebc3db854f1f363e7c7cb87610e4646bc4978792899300943778b3f0f2a13245d686d5208a25743d4c8d50f75132656a8acf15b62b4c564864709911e5635a946d0d9603cc47f902b0de61ea236ac6d517591e1e34b869916391dfe34c869316291d9607a8c748e873e2c3d787b71e823e347c4835f235e24749e046ef8e861bbc2df80250eca195c1e392168ecb16fc35f820104921ed42db87af232e1a9c92f868f0c421fac2b3899f289e0c5a3a3c4af01c616123a1c5ab0b6234da377c02515da199c9ba86ee878f066c35f83c722d509269ba82488e2334440698b1a8de31d643dc46ef8fbe05dc20781a5094e3bc47ad8d3d0baa29fc3468ab88dcf493470a8c648dc312a429c469b8d361b8427189fa8dc33dcc27e8e568d373d7c7b284f11ca9080e101911c81bb1d0c06e802a8ac3102485e454585d24692268c75d10061ee2253c40f034a3d4a147c6b528d5099e16c840c849306942078f50804b1af422c80250d5237c412494f90cae38cc0b187630e9a129c10d80d90da6460c973915109a21c420d2c31b0349092601286a904ce090c06c84592272459c6f8847f049240940ff86bd0b7e1a3c2a687650de21b84176917d06e61f7421e8473051e18e42fb84b709a22014316428f881e0a3c18d8f530caa34bc377428f8dd21b3447f902b0f0d099e22c86bd004a11d411441a5851e3382012c459204a00945768653034a354c08382670dce408c36d86ca84cf1f7c6a986bd170a346c19486e900a203dc77587af22f9069622c802515da194c8128d530646) (ReplayFast.packedGroup 6 0xc9622c832490370e7485a468b88121a2a40cc63b278d18fe31f8a0e902b002c244481380e24e72408c46b130d201e221888a8613110c18447e7888a50323f0c4631b1919fe33f8fa48f8f114c43447bb88be413a01dc03b20711c262389412807b00f438447a98d321b1a331c6930cc51e561f98cec8f2311842318b6c8e171a5c22389e8818b1c2c6a585ab01891d8634c844513d11c2e2d780c4892f4c7453042cd828652c2125c2cd16a103163b0824b0d6a118c38580c50d9623fc485902b116a088c0bf8a771baa118c7378ca305fa0fac637849718c91c2ea3a876104961ad4365890b116a1cf4a3680fb0016313a125c24b172a092c5b687610496292c34a870b16c61ddc5d6470b88c21c2c3a387a911651c2e5d68b510f760b3622389011216255445a94310ffa1c2c166847a8eef11843bb476599c64c7461146d588aa109436a861a8ec331f4688824b0d2a1d4436588ff20562e148788d1a8ea31acc35a8b7e8dab094420946758c464c743ba86752505121e34a86931545092e2438c8b090e092c0058d4b0d66356c34b844708c242541a78c44890f002c1258751090e1b546069399192d1b5634a86b31cfa23fc4859093116a1b543b286230ec11d966098c7108864c22243ca5b14e6121c53c47518016092c3b287511ad64cdc62747518d2a1acc3a88e7d088e110c47f890b212622d436a8357202230b23b2c4610eca29945598777869e1dd402047658d2a1acc73e890b116a1cf49268a6c8ec32594603475188c21a543598e7d212a23fc485834f212622d436a847b07e630aa37ec6fd19451d1e1a991028e8b242c45a873f989e1cf6230834f1c1d1c5e4dc84450d964254480835310a63fec0638317198e09445fa424b9a3634440058c7d1a5a092c61c435181aa0d449ff46d58d7e45f48b1878b0da91c4668d8b1b004e30e2378c44329310ede22383b68dab03cc28b46cf8952015a333ca61152629c499b8a9a8c5b18b468e46539ad6352c9cc8c4e8c5b343499b8c30890f1acc31142dd8232394a16bc2d705ba011c053401785d2005a1f2c6bd22fa1fcc1f2442f835a1fcc1bf40098012121c217461b92aa4bb430d459fa8721b3a2ccc4a50a6d158607a80f7192900960128c9501ee2db228bc6b325c102c63ac80b085cf3c143e34017850a0b9c00b843c8a171a6c5f343e586820f92264c009182e121e3b58d9e85cf0dbc1438486853b3cc47a0829d1ea50a266c5828903420b9a21ac64919f10ec633d9190869b1af48be43358b5616c45ef4325a272197a189c049008a17e2176c6970d322d12156d0571ec1089e4198226854f3b7c7a481131cbd09260118015284a08ca0dbc07b00e20b720d7c1b71c92394c0e68e5a82bb1a5c34a8aaa81bb0c6438b8312818b1a5c34a8c8c80cf0bac0624065a2ce5182012c0f901ea2e72005c249004a002c0b786bd24120a9c17484550ca61b5437240518d7e066c0bc400b80ce092402881690cae16fc03283230016041c13b80dd283e1584374828905da3b2c3db87af1d9a3b6476e832517750376124806700a2002c032808505da03742db40858b5616c46824051804a2cfc033824906460194028815d0e7d019e12482ad010a0924156802500ca2cbc37486bd0e7e041c13b82ed0f6a1edc3d785b71db63b3476c917d09ba19540d780672676104c5a58ecb1d9e24d4a4142ad80ca0ab42d58d1a855b09240329461055a0cd433385b502ba0bb219ac0650492057408382771dad0ab60329461004a092437486cd11fe2404815885311a20cd4a76873f05590cd663a8c7715f20d3463942ed820e09dc76a42ad97022b3452189bf16f909de13b876516fd09de07b80f916cd069e0b4942082bb1af43c28455206d019e3f787eb02661154128875d062a4cac176823e80cb092422a833500ca019c3298249066a0194042c08501bb1af43c286a70b7e11543db87af01ba2034153825f0fb238ea06ec433086a418418c408580ce092408387850e8e057432a8657034e188430e88030fe60a9c90786f101ba02b499d8084834f1af452480a7250e01dc9bf415d8d7a16fc14582a704ee03740d3815d283d0a9e40184c885171f643a242778b7e18b40409182834f1a9c2df80dd23a2057410180a7213e15ac7df406784921a9c2df82010d7e14cc347854b1391019612484550e22194c01287110a160cd4597810700ca18e432a86570e7a16dc47f890b1daa37ac81588b5034e0ec4033835701ea03e48088a46834f0094124845506ce39b415682eb07d629a487e40678762167c22284bc80cb00943888249066a069c083850b165e1af403387eb0fde1fcc099806507620d5c3db87af04ee4b9c89e93a884ef145c84c91f5054e4be45df893f1691019676a84d11f02200c1458f831e5e1d84397806506561e4c49c887b04ee0d7c79f41a78e22041c0128249066a2cbc03381af004a1c440d3850b8b5616bc5c78799164d06be2df86bd0c5a460c04087b50f5e145c285917d101a390c219902704ba03a401181af02d251cc82141a7866a16fc35e862d23060204012871104922cbc033810708aa37ac2cc917d1cda069c3d5883311d243f22ccc0810b32158479f835706be2d2c3cc8ade8b3345c40d7802301d243f2033c6bd020e180c2db8d2f1daa1d443f587ef100604cc7c18f810ec2)) (q (ReplayFast.packedGroup 6 0x213c480895511a2424c22c8c95194615042d187f729ee15443e485db18ca1b9c1fc8e6f1932108443f85b90c1a414419041098c861ac4364890b116a042492684271a0504262308e6f0e8e04242f3924d19ad04269268c04819b209c002869500de031432186b10d9223fc815944308b207fc066824316d9033632186b10d9223fc815944302ea2eb2037c06f018a12243218847000a0314066848880df1a54062800509121ac432186c91202214c03782e908e61e7c1a3826b027605042cb925f087e11543f2919702fe0f740848cd729be2c3a0a0c6950d62190c36488ff2056510c5d6413b80de11cc3cf82e9068e0d2c34a80c5000a122435886430d92240c427890112aa50c43b5813b24be24548cb817f07ba527420781a5226e3ce4751811903a904ee34a86b10c861b2447f902b28862b6434a86b10c861b2448088ff2056510c4298b211c5611545ba406f818a0014244806f168a033634a86b10c861b244808853234501be0628005091206140378afd0d2a1ac432186c912021094066825f0da9033632186b10d2a1b2448088531c563192037c6950d62190c364890112aa50c43b594f70f92111c48588b508c21d1c737847b07d601bc582896f15c901be34a86b10c861b2448588b5088e118423d83eb1cde24044aa94310eda1daca7b870112ca1fdc470885311aa23fc0fd820914521c5c80b8ffb1bde15040a0813b019a106c91a85bd00dd061634a86b10c861b2447f902b28862eb434a86b10c861b2447f902b28862db40bac6b10c861b2447f902b2886242c45a84610e8e092a002c005018a122475f86b10655059e360847527c902be02a8da6800b0af406282eb08b2165c40a800502ce11642cb8c7d08b2165c34a88150c8616bc35886c71206213c482883b11fe424c68d8ce1055e39dc07c818517b61e2c057825124be34242b1875d07d6274a0b3c6950c8616bc35886c711fe22548498d1b18fa39dc3c5925f0fca338465881850785001617584590b2e205400285e70d2a190c2d786b10d8e241441d8d1b17b60abc63e400585d634b422c85970d2a205432185af0d621b1c47f90931a3631f473b80f90f1602bc92f8167000a205432186b1196234240eb84d117b5001640a86b10d2a190c2d786c711fe424c68d84590b2e31f473b878b24be059c07c80af079e1edc3c5925f102a31f468d878f0f1a03e41d784590c861ac4363890112aa11d410089e7196218fc22681d71a421ff45ed8df10f9a00143e8887b0bc6467c48d915902ea369489e8ee282eb509411381b71be60f3412a8b9302e90bae36084750402485c8cb93b707ae01542a9810480ab0bac02a92a887af1a5440a86430b5e1ac4363890110a62c6c21d93dd19650af615e8695104e190c2d786b10d8e24044aa88ff205621148c78866857b209c06286950c8616bc35886c71202214c47f902b08ba2e1c9ee8acd03fe116415e824385d211cc3cf854520f606741eb82430cf6482222ed4af1c5e1174079827705d23702413c0c509110abe04782ae8c1b05fc3068da501e60f3a0e9c13902da056c0e9817f02f12076563931d15b5158e22a85970d8211d40ea81d3010e04e42b187350f621eac8ab90cf24bd1f56004833e87eb25544298db884bf094422a8ca105d611bc1b382011726097c12e81750352497c1fa8da4857b2e144108c7c841307ec2dd93f30412051415e478385de20722acc35d082d109e1ab901086431aa410d85590bfd072632189e8837f0d9c2018251074627fc712406f8d62190c364890112aa53dc3fb890b116a235447f846121ce11ec0e481bf0faa24f42ec88270bd2109c2628273064201ba2edc1ff067e2db42f38bc28aa30ff478d43a7886e10b41d3441b847208ec5018972865716bc195438586ce100c85f81a91bc90cae61c88fb1a590aee15d90ed0f0604cc0978d4e85770ba4236845903fe41c418a80d9002e10f41a280ff05750af62ed841b0aa1075e364890112aa11343fe86c51206213c482887d011e0d540eb83fb024a0e1419582bc90cf347498e8c30908f2cdc57984231689208623494ae818b0314433479591560aac707418d831a3692062c0c51042211c3ca800b1ab633b4622905f1166235402f8d4a90db16ac6a6486b88c613d2410c0c51a21071e22286990d6a118c0e386c913d220847da484b9202214c4254867818a2aa2425cb2d1c5632fa329ca6326c628da062c5af0016031442586b30ca62a521e2c35d10d503162d780c482130fcc1e240c58d2a03143f1886700160424221835d2732194c9c48d0290d7117c84a410980161a546278c61021230aa433c86701aa21a633a8d2c90cf002c61c48658d96240442988649097212c535486594d6380c51d485986ba110ca5946238b5e188a425c623158521263ce93ac903b11ac894427f84fe0d220e6ccd7263a307a0e3c445039a207471a8851038e4e320e6d017088a20740e68e34887710ec58d48478fc60312422cb8711f62d5a421ce0505b10b360c084670599210681186c88ceb1a5433a483f94d6192462a483599464c74608483381aa5212417cb8d0c9a292a416c453105905c63ec8171283120b62268ac8905734f48e58a9e904b110c2238c46904306fc77945e788aa179a1dcc4670771207634c8eb8883b0fe420e467f8d1219fa28bc5a30a2d) (q (ReplayFast.packedGroup 6 0x1fdc27d86c71a2223fc4808785110e239c44788531b76031c9658bdb06aa09b4198878b0b260ed61da925e8d6f08041b3840503323c3c7368dc31b4a02fc98082830209146e020851b004d199e2d684bf0926142228dc6c108ea3eb438844a38eae128a060c6890181096612c8d3e81831a9c28d85fe80ab2cc49b38c48804f010436084750402485c8cb8de102ce369c5608d1b004e002c02a4027a42e03048cb82010dfa4aa4736843f08ae1bf424486b70b56009c3668697120225543ff876b0e2e1cec0a086668e774a2433292d913251c5e24486b70cc22a647be8eab028216d425d811925b2396a37ec6b308ea1b049db8201018a43740c994610efe1b2448088530dce2a62013cb1d004e30ea373cd211a5a37a458d46d591aa0fca35bc643153116562ca927a8cc7349c3208d088c8b2c4c2d38b108c6312fc9f886771dd1186e31d8b3c8c1b1d9466c45e795424c7453245db8d2e1a4c8b38d228b9f16ac07c935c841f1a9c94484a11f961a2410785fe8a6316d4152450d8c72143224dc4af095a126a24cc63b1995001666080051509075635885308347068c90741ad88ea458c1a684990fe606b43a48403209101060208c65008208746518c9500be2404485885312aa22d42e788150d82075457e85db0c6229da2edc1c90aa2176c63741d592aa53dc3e4824b0ed6214c34b81d5202e3fec6378139018e1eec87b8bc28b9f304441a937119162bf492185e6808301041ab85cf121622d48738cd68b9f0104663805f19ad119634b8699160d0b2e9678ffa8587010c8a9423795824502095c5bf0cae066c16585cf22d5020e09582368083010482d804106ae118416188150d62020c34b844729ea428484187c90b6216ac2d7863b1a6e352c91b8d5e81071ac41ab8461168a35ac34c844501050b0e1ab846128fe11f445688b310a62354057805f189e447c59b40e598a24dc459c40af98c24dc45a24041815e010440a86b100160d5c23080e50d2e111c85090830b5616bca3e85eb09e6352a072d16728fa0d5c6b58ac30b5603e40a082c301ca023c3c292cb180901061ab84610c361194358860d0d2e111c850804129ea420c2d085ab0b5e1dac3e4863928fa17ac89a8d4a8c7f31843318d708c3703142f3d1670bcd18361ab846122ce178a2f3ce3d294d178e6308d6b1ae2110c2d586b30d2642522ebc5af155102be1ab84610402175c057947f08fa22cc46a85e308ca2cdc2d5805f1b922b0a2f1c201018a1afc23a92171b4e030486e8b3f0bbb3edc59b45d78402175c057c00b08ea1b0405791968baf111434c835708c211f481088b311aa3edc62745bd8c3624022c3c3f311ae532a2b1d243292a4ca22aed47f167e420a28bc44314d913463c28dde87e716aca7941c98d62117c223869707e60722261c64d2979130623189ec88bb40b4a2143918d4a0e42200c7f10fda034420042fb86c6112445682fb11224fe214dcf391eaa3cac14d94cd1e9d10ee235879f07c210ce8f7834687931a9c1e442fb8fee22ac45688a112aa0bea213c2f9105110062c290eb095a1002212c42b240d04de21581368843005400881b88837116c21e43f59d223a3c2768e88879f0f3c6b943e9886610dc20383de87af1b4c9ab415786da055c97943cf8c8a35021e6c5850b0e12bc2a5802a87870ce4669438f83da18840fb434b86ce157219cd435180108ee0aa8165005508e611c823b1141083e09c820e84bb0974015432b8d6e4d12190c7d30bb90bae2299058857b10b41778936857750fca6042438486134a06bc0d7228e380a157d0f101f6218c403425f88c20fb41b18ff50de107363f981cc84874c2c12142519d0a127c74042438e76461c1a4420981aa034c519400f8252003a0c2c459045105d60ff84590a8905060028d5b018a1194002814119da1a5c066890b116a2594688414182ea05040c2824322ce354c0628489019a242c45a84571942001410482ef070a15445f6424b8d2e50c2121c1850282001406284891a22090c68886430d6204246ad8cbf188a131c1fc835d293d090e32186b1041222cc46a86cd098e21b2104cd5b249a322a0c2c005172a00140c280c50282355c8b38d53295e118c68841cd88de203448b83e8830b00140628d57030a1a5c5cb8f350d3e33020a0c005165a00146ad8141039a2cbc06280051aae033448088531b76075480d41d78982130c2eb41d586ce097c22a83f4839b2cbc06280051aae061606688ff20563444a218b9482832cbc06280050282355a0bac0051a21050642580cc82770fe42208476821311b422c820105d20aea066c6b1280101be20193d4800b001434a80c500de122435886430d9224044858955116a4c7422193090e7a340c6518d6b0b4615441ae80d5180a105c9ae83eb01e60ce2037c0cd00de001434a80c52956042462d86b10d92242c45a813b18c22594615413b82761a5435886c9121622d4480895511fe424c34a883518c226b4627879f286253dc3b8876d0aa22edc9a580f301fa145c1e783850e5a07343c987cd071d04ee34a86b10d92242c45a924d18c1042634a8c5b0d621b2447f902b28862d8a066c0cd0d2a209c32180050d621b2448588b500de1164062859702121bf40628695000a01bc41380cd021211642cb86950c861ac436488ff2056510c48588b51206) (ReplayFast.packedGroup 6 0x485c8cb8231277e52740d480fd00321a2406090cf0e421cd4140806f283e029c16b839905b101be3e482930b9a1ac430186390cca17b426e85b523521dac0da806f1202214c4aa87f90b5603920dacf7f1dee456c7b041a9a5be10b40da4193886e09648f7406f9ba21b2434b85ab167101561ba8083242e03f42388055032609f4201806f035209c49b4803083270154016860309760dd4041921701fe064ca3e866106820b4436092090fe2465c85883d5053a10ec2518334868316842da87b70d9a090c0568f8912023dc472d8853057213c41a04055805a180c25d83750106485c07f819328fa198429986b109220b4459f86c90d821e7c904826d232e23fc7c687e51ee205fc473858d1b8e0152248c0ff03261984299831f0b6a1ed43db87af04863e2c38a8f8d0d8248248cb8d7b261e527449891530972249c75591c91ec5104e2da82d6836b104c9dd81b485a319841684341949e2f545f093fb15c109c612b82711ee90cb62df82010d4e12442a4849a861b0d045d588de85c3461c16b424d850240c2119d36514d50206040826c83130bbc8cd402d86ea020c244800b018a08cc3768189005a18e4165883f0e1e4d9451d418986ea020c24480c504661bb4005802d0c7219241658d5f167a4d9462a402d86ea020c06286ed0d7e11c481980fd045e08c401680150a9e0c7c1ba879f24121fbc3f586210c5603447c58f8d1ee21e84170872d047e35ec258826112623d8c790908f21a2386c12684dd03120a4c05642e18e061c147b190df1e410b2e2df85b2846711c418692bf031e1fec11941bf8d2e1a6451e408d811a06fa155c05f156106fe0df85a10d62180c3648ac30a1a28ea0dfc6b10d96023634b8ac28107009c0318083011a292c0308ac2811b2a64041c03700c6009c32181410d62176c23081bf030620846e5866b0d2e218442f902b1112207c45588ff0c2a1cf43a391810556459c04187850c024b2c17080c706ae130c07a85cf011a432419642ab904219142688b3e837f176c230864302821ac40df91670dfa0334480890b10a622d43a384c70f0a0b2c1558ad885972d4c1658ada837f176c230864302821ac432380cd1202242c42988e1116a1d1c2639025037e2e8c1558ad4837f11549fd8adb158a07240df8aca898f131c2edcb851042176c3c345178d621a4c31d90830a36145a322c4691b9640ac47f88ab1042206434b948d0e7a315a2dec75d0a75157600f81f481f703ec5b2430b818a18e4a37830b105d03ee56d9365173d00de24480fb00c600dc17cc69502f900de07d82f900c600dc40a86b5104a4f7a17cc0371e6a03ec688817d00c50abe22986b5046a3ed436488db001d05f62d7868081f7009c031803702fa03ea155c76107d60be20bec17d1759069e81189e882fb002c5ca877716c503ee0138b84806f00dc244408394da071c57a403780c61bac01b808306460aac40a81bb08d20abc2ae863902fa16fc3538169034e17ec3e480fb1ad6503c1a78c4e81f703ec878946d10ba40ac2d3895511564dac39e8c4082fb0abca3f84690d6a05f411290f1202a2cdc39f88ad0b7a214c504800f1ac105f6a3f86b510ba40ac4298955115623fc39e8c6129ee2bcc0be8c548abb15742df86a70cae1912157c1fd0cde1a5c34c8b39161e0abc57a4645a8fe1ad49aa86c922c203ec480834f15de0bac628455d88d21ad459f855d26aa0d3c07d8c4e8557490c041c815055616fc353916705da020c31c864521e22cdc62781c70e7a2acc17588ac8c8b18e442e902b11561cf457981c705d629b2155c1cd010620fc20c870e839b1a5c065c6931ae1020e35a93550d9203ec3a240378dd6018c01b9167102a1e1c35385bf0106195c0d38d2d1a3611a407d90f1051e21741758644810716fc04186391a3643c442e8d2d05d62c6a041c6bd08d21ad411a86c91f6a03ec47f890102fe2a545898d1d1862221c4298955296a36441718cdb1362073201bc815291a11a435a8d1b01f643c411a885d10c240aca30885312aa222447f832324862c6c9c2820b041a34b4822817d19ba30cc4aa90451b221c043fb803708d207f417180cb055620a43b7832d0f7e020a375c063004e1bac5d346fd8d2e1a6456d46eb970a002c5aa9459116623545d6805f173919a645988d50cd22e7235bc6990d262b52323c6970d262e8a2dec7c71ad5164e28d8b38839b0d9c0e644c78e7a2d8a1ffc6970d2635821b2c6470b621b1a17cc4550b7a131a0c3c463088e1ad40fe86970fee18ec40c91610e163ed447f890106b2062c0c3895507fe53dc125889d0f960be41b240639946009c5b68c7d0d2e1e92007c063001e082a19ec23b03ed030e35e85bf034e47440ff86a917ca46b400580c30d1e12a419e43f38c86463c42d83f286171a9c25085bf26a24d6c14587d701a20c2a28dc697140d01060208afc89f74f2c86e4041a6e23042013c027008231f21dac6eb18d90d5636084750d4e03049df4027804e0104658426d8906486c92f40278082009c57684890a361b0423a8fad04da0d543318d1b163634b427d8d110f0a02aa1aac6b11a362c6c69685ab01f213ec3d48d1111fe1e1484988e701563424198c4bf29964fc43c58677076909b622a86b70d8211d47d68aed0912515c3bf86b11a36338458d8d211a5a16ac07c81fb0b76)))) (q (q (ReplayFast.packedGroup 6 0x4e1498c841718c222b4459885312aa235410590451f6e1754624426183aa09443f792df036a1c64a3c405782e21fbc9c180ed00ae12ac0da425988e208041c9838b04c22022107c0ff000603f411d81c1081205c4095815d261e424410792050f6e4dcc16892de841f05c4001812b02ba4c3c84881c101fe03f411d8409041e0936a3c92de841f05c4001812b09121ac40e08483167e10241f58e0704a214e40ea820f0b5634da107cb3f0d96242c45a8f1b1a1107565ea8bb326322b820e0c0030256485c07e80ff067905761b38199080a4f9c6d281f701fa08ea095c6c108e2000c90b904b0256115c10b8aed2082158c73481708257000c9f781710d8211c4001904b02ba04ac0e58a750f821fd439a824c825704ac0288a752122525c897415d8006485c07f80fd04761b04238904b02ba06fe7ba92de836734043fa415d82e2000c90b80ff01fa08ec3608471209606cc0ae8735219e06fa0aec1b309121ac40019217061a1b04238904b0c7244fc0ae41bf874e4b7a0aed1810d92057448041b38006485c186817108e201443f587ef04c204bc21941718d8248220aec853176e4dc45724051a3a201420a7cb8b037a00ac04b939080cb2e2c32b82cb00a100b61ad835f18710066615936519ed000e1ba8083000600b43ea802d0006002c40a806506ea020c1748019036611cc3cf92f70c521b9400485d720f61df412c814f256a1d043da800102b33c343088f6e805b00640018375005a020a032c00306ea020c00c8141005b1e14314400380ca05040e08065028205640ae80c506ea020c0ea879f00321b2401688ff1202242c1b3902b10a6255445a8341037e083c17e94f7202a4d541f587c902fe03cc37290af27ee4ebc90793c502e2000a107c497152506fe8b381be838303140ea94ab15522b0c2428ab0837f2aac5368e03147900b606281d50d9223fc480902b12aa0d0401683851b0a07020acc065018a05041ba808303aa1e7c243801928fa1b24480895502b206fc54c802d26aa03cc9a581c1041e146c1258a6b0eea0d64528420f88c62ae45368a5906b2145a0e0c0c5154a2af42118a66837f00640328159018a05040ea848728fa1b24480895511fe40ac1c28d8515750566062814103aa121ca3e86c9120225541a0406582b218e403281bf22ce07042f585b515860a9451d41c1837e056431c8375010616fc145879f0d7a13543f587ef047e47bc94a41bf82b20dd4041947d105616d43cf86bd09aa1fac3f780d10f421ee43ab823e82b301941ba81c10b9a05648b381bf15322b0c4b3820f147509fe3cf86a70d7a13543f587ef01a21e8411f87d9095a425a107c463055d056603281588383019400c83750382292c54c8ab715762b0c0c38a6a838301940e0801906ea020c3f18a4b03fa1ad419f86c91f6a24044858955116a2a645618a6b151e1fdc223851b05fa092c1d9842683831a5c3498ab882b3006452540cb985a0d6c5e94065803207048b380650196190c1ba808302b251f441f86b508c6110c27a87e30869070603280cb28fe006432183750106056435a81c708c613d4201415986162e9a032c0cb00ca032c32186490c9a2c6c6908d271a121d0c69640cb86ea020c0ac86b5041e071c23180cb0d2e1c2ca5a9355295e3ed41f583fd01e605fc20192410ff60704a6e8bd10f3e09fa065c159041e071c1ba8083168a459c92080cb038e2d14a5a935501e61fec0e086b50d92242c45a84631f6a05fc1c68367262e0fac4f4848b88863182201cb0d0fc62d021c6d3d31855083e0ac86b503fa0dd40418d2d0fee1a5ca5a86c911fe40ac473820f22ce33843f18d211a36349c0c18e2f0b2a0caa107c1590d6a34b434b86c91202214ca5a837501061b9c73287e3163630e44aa84510ffe1daca5487c910a626c410786651e8105661ba80830f3e00645c28403248205648b392bf08ae07fc1c68697063e2d8c5d090230d9224044858955116a52a412589650f9e1f2c3b78b7b0fc639b433082ef00560a147c68f310aa21cbc2f9440380320f5656c8b6307634d945ce438d80322eb2185c82f0b6a0c2a1c2ca8914be4c745484341948a293498e8a3e867f118c2338a8685a3381ca3c42b98d6213820dac47310061fac0da42b5a232511a14ec6a7296e52ec2c085c101a109c670385ef075109467428251093e123c2454259a182476a118c4eb20050826115822f22a60e3203ac38d009e0ec202ac055041201d47244209856a0ae47aa41b5a3de4e8a0d4c47125c608aa0d1c437085a03920b8c437085a1c92072d491277901d672e8e5f0dae395202acf491e761ef4777402d8bce2aca00cc055028200b4301820106ea020c00c833f242e03f407f85d700ea115c8b38aa7070a070433082d10cf6125410987b70b6e48242418539009e03aa03ac1410bae1ac4329869510c9006602a802d0c060dd404180750aee115c90b919701fa527400c8963042501d61ba808300aa050401686b10c0611c4100831f0bae1b043cf92090906485c8cb823128464c3c07e949d0aa615343c491410ca64efc10486ad1d523ac47538eaf03521edc2db872d1af60a4c75684dd12661be49bb406f80ea029202ac05506ea020c03781a30d8248243f89197047a0f741ea8171087501be02a86a706ea020c299802d0c0611c48b386c12412) (ReplayFast.packedGroup 6 0xa4023c4630f3241d42c9803986be0d7456e4029802a00fc5a386fd0d9224044858955116a105c1f5946301f6092ca7b876b0f9200a4016c5ab173900a6001836727ce021c01f8127024a031c0798029031208ec1d480471c0e00ac51194a4805320cc7d88b58802b000c00a840507d600fc016863900720584826924303de1a440bf808502563384374802882571ad43f08447091502165ca8bad170a4e645b14039805a18e40018015080a0fac01c86b5025605a40f7817f02aa000c0b481ef02fe1e1c0d181ad08ce00a410585a10dd2021458982a51a3906b6584936519b5068e611862518610556a3f87e0825700e40168003002a10141f58b3f04c22cfc35a863928fe521c3f088ad02fe214c0f78139202e24fc59b4039802a0fac01f81b4805b000c00a83eb02aa00b482691670d2200e40d18bda80731ad4364890b116a070420b82fd294100b60168003002a101401f81ad02d2195c2df81ef033e11cc35e879f241200e43f7812a835b055435a8003002a10141f58b3f0d92242c45a9487035a2f6a0aac02d000600541f5803f168e09c40aa93292486031c0a78b8716ae2df42d7867484e3000c32b8f4082ab005401f8b4707d605543a8820f807e053a0dacad90d3209320aacb470d6e1b2448588b5082e083a016c003002a10141f5803f09120554016916705da09340da826199c209663128d1a849b2b645c28235a6322d8a107d46916ad082e2d580f7051d068e001840507d6068c0d6c1ad0d6a1b2447f902b0382081668d934919c1070635a86c9121622d478d41a38006101401f9023034506fe0c587e0836b24fc78d915d19ed01565c68b9d175a2d8c1549331172900b624480550c765224a2b8d711abe00b42d587da80ab1ac40d18055035b5234065cf0907fd015635881a30d9223fc485902b116a3614670805508c61c2c06541a3968e191c364890b116a01545c24165809e4bea0aad18116a22f6c49f8bf4825704ac9d1414f8cd2105a095cfcf0691039678f8279176d01961b393e700fe08ea00ac065000600540fb81f5007e1e7c0aa847301ca08ec0dc82ef0d7a4e8c1a387412411039603c941480cb00541ba800303ee0d9c9f3823b040a11cc177881b064612240b0816502aa410c01f81bb0f3e36fc0328f230f6e4d7a032c06516a22fec5ed8187176d01fe102878280ab053c20b4015800603940ee81a30f3e11cc01f8055084201fc32d81ad22360054a13926d0ebe3dd46ec4015802a142a03fc03f01ca000c0ee81a300aa1084239879f00fe18e432e812b0ea649b47ba93a283471af41c7920882572cfc0bf82b9002a1b2447f902b025501fe22b93290c9610dc0ce40159e4644fc03f81b9117e005493b4055800603940ee84730c7200fc1a580550cb606b40d19427240a18dc3af41a386ce11cc0018323265a0ae40bf869b164a1b2447f902b03463c8c89f8c0b050e42c4904836b0d0619ec2ff839f0e3620220d6c5ed04e1068e5a6901517a9015601f800306460ae4072834b03ba05fc31c865d167e1b2447f902b02560154a13852b0a4a1d4c21d90b1241219ec34287b10b020576076935e80ab1374001834b064600fc791913f1816381c858909b000214dc2da80ed00aa0e7c73690ef1c8501567918e0706ea0152095cbdb202a2d42072c00303da05840b48b3f02ca1e7c2398639007e057407287c9074251c49d182ef01ce068c8ba8f23066a04ac36641a3a8e21f2459f86390cb20ae4364812b1e460a6429588df21f904ae480895500ca52a45db40e58c7206b4001816102ca05a43cf84730256197435e92091c121fbc21893a3036a0e9407282ef0e3a039c34d8be7227e237c721412b8f3e11cc09581a30ea64e8a095c00302c205a459f8639007e11cc32c82b90d9224044aa81650f3e04ac9e28f23033a01945db845106061ffa095cb3f0c721b2448089550f3e11cc18f89ab1c0e4c9c37b86df0f724e8c2da851301da390c07990ef0256518c14d41ad800605840b48b3f02721e7c239843f085a0e741a393a30e821ce49048f230d5e1b24480885304162b920aec00303da05840b48b3f02721e7c2398639007e0d9c1918f2d27ce453415c865d04761b2410282ef26f62404a25819d01e6214c4aa843f04162c6c9af93550b6a2074568414fa8c60fc428d8d02825708d49aa84670c19014602181ca807f485c001803f25321b04238944101fa08ec09581ad00a2027402381be825700fc94c800301fa08ec0b880570d8211c4a20812b1072027498781bd031e053c2e490910fea0e9c680412b807e4a6400180fd047605c43608471288204ac98783bb07523dd43e081b282574fbc001406597ee2b9c9b28bb880af07848cb403f800604ac0ae803f08ae4ca410b8aed02c205c40e581f7261e01342049091049900fe90b8003038210240b8812b02ba11c407e80ff073608ec02b8b8b031e00fc10780650b7e03b436783c6841f0fac360930f0906075439a9205219e174a0eac4890dc20754733864105da198c61f9319164507563709181066a075432082511d1e12bc2db403f873200fa02bc0ff000603f411d81c1081205c4095815d041e01443f587ef04b2015ca4b824c80af0704001820f00a205c43f587ef04b22cfc07f80fd047610241cd83eb0256057402b90c304c2399c29f9465005a)) (q (ReplayFast.packedGroup 6 0x4d9c60f4041897a010203ac489103224044aa80751c2a214c05740cb9f6e346a061c3ed161902ce84586c480eb003c582403f8c76168c2a086c511fe424c473859d07a6371a01cc5ab160100de1f686f0805308bc03a8208802b108c68a400f805200fc007802906ea005401b86b1004e018c37e8039175a2b6422889f5172a2e14230834f01570494841403986ea00e4007c0ab05da003a055c029007f02cc001400f86ea005401b8063001e030c22886b1015600fa061cd2d083235aa01fd3df1635003e1ba8015006e00fc320806308d2000c01481690b9a1ac40dd80c3001d00fe0018029016600fa007cc6115e6114c0079044818730fc3e4817d24c6311201fc2ed018500a61ba8015006e1ac4301802700c600a4a448647007e1b22014c375000604ac0148015006e018c06580c28257313459f40cb8c0606b40aa863b248642b46a840c386ea0054a2e8062807f242c45a8b630e7a2e12014c375002a00dc3588603004e00a4a449367007d02ae30c919880530dd400a8063006e1a640148699040e06d4a2e403f86ea00e600a802716c500a6301815528b900560148003007e0054095803904ae2b6201cc0ab0072030c244812b0052032c01f800315b22dec5d6845f06ba4e648508b950b620aa45c640c3825600a401f8ad9002a000c06585bf0cae10240b486a901862f92095c003002a102401c8029007e02ac8398699041e2dea092c6390c822eb42988b8c807300a401c40ab805204aa007c95312ba40ac42b822320561fdc0fe82250472003a014c003019605a400a84090052095c0558489029e04940c48697049a31820c4c4630d6a1b2c36486410312064c1028222832718e40bf91e12361062661f85af05523112092c14f08c600a400180cb02d2005422b84090d6a23fc815822501e6212409286e4829f00a4055800301961ad4110814f0d2e34b20a7c6c9013230e2055c0cb00522f9400180150812195c71981f3009e03ac8a081928053005435a80cb000600a423194290156217481588531156053c24481c11e2a06220e0c8ff0d9219040578c3f0f2a2c8a0a7c003002a07040658029015640ac45584631e2a053a055c00308c6102435a8169202a08940bf80f3241e07b404e8097032600aa014c22100521ad4065878701561b22110c0150d6a000c47f902b044212246c28ce108120962110c8ff2056005400186b50196474432b840902d207c4821817f033e0274110802b01e6064e17786e480531ad4065818900521b2c36485a10c72064c244864118c22bcc61f85af054a31120c9c003002a07040a74029802a000c20486b511fe40ac0c98489005209661b3846b04fa41dc9f383df05aa00ac0bf82ef20a608820c9c90110a6000c065816904fe064a126c2591a0508ee34b8c60818707cc06192ae832730ec57593dd185d04960c987d7074d032e01f80cb0c8e08ec001812502c2115c00a8409049a2dec22f828b16c609c4a448e6309110a2e01f8125019608ec00a828f05162d8a147c003081218e40f980848517117c1388647108109c628e890a84af102422b836720ee01fc9f390bf005508ee01c80cb824a08ec001816108ae032c348821b018e5234231835d17360ffa065c003024a490c0658463002a08ec35a82570476098406542599b0a081681588ab27a5032e06586b528ae1b2447f902b0006049400a840902c2115c1268204819709640928003002a102413880cb0c7207cc6a94271802a000c204823b04b2118c35a812504e218e40f982578c72000c204844306ba42542d08d2f0eba1d6c0518257272909c611d825904c3110c1ae916084af095c9754259824a000c00a8c4d0382098211dc23b187107ce8e8816108ae4afc355821b01b608b436981f2847708ec49f8c4e849b0d9c7e4881083e7025c0f9423b8d2e1a4c62b41cd986618ec61a41c188d60702092c1cd024a08ec0e68b3f166e24fc58d423b839a1e649b28d1a841f117c78041cd807e0f520e0c27d100106b630d8b4082ab055462d412595e61e6461c40299b0a30aa00ac01522ce00a204cc663055234b43118d1080530054092802903820264055c6b5000605a431c80ab1b5e1e1c12c81ac8157000c3318d2d1636188c1998d110ed602aa0e0c0291871062634b869915e9053e1768188824f3edc5ad40158052005401f8003029e049c5c2948d04c106d631d861b03474d946af41899856119c1058c4e82ab18ec62a414f81322cfc092802904c2515c1918002825700fc5b14125805234b404c86b50d2e1b2447f902b00060054092812700520812093c16108ae0d9c20282be824b026435a802918724d9c58d4099805200e601f8b84805300a48b38125007200a400a81270912073400191d10d6a03ec231820b0256318422193d3298a22ac2d8902b044a03cc36d87fb013234e2095c00301f61f6c92186da824f000c31d8c551ae24e649218d50824b00fc01480032486021201cc02922ce00e423186b501f6146c31f40fb86be0d745db4039800600a40b08457002a00fc5a3814f07d6518c1b382be805351fc01484630f3200e423e88ab2056011e0fc8b36805300a401f80030dfa011c07d824c808f18e4001948902d22eb40da8ad916c60fac4dd87c927ad00a6023803f168e00a42448003041e03ee1919462810f16c45c640298d62) (q (ReplayFast.packedGroup 6 0x1ad49f4800f291a0ca468d94a9269231fc3f18ce281332dbc5c384491c2a1a5c3fe892d1701015624488ff205601546c2800f008224044aa80190d62239c84980cb0552026465889e71a5a346c68484490d2e1ffc3fe80f7097e532c9f887730ede1f3433b8ee90e56177c3f440cb8082003c4808955291a0ca4a548d2c817f523406540bb8b563edc02f86cd291a19041548d0a80ab00545c280418032015402080bf0d6a039415480ba81cb03c447f40bf80aa013205dcc3f0b6208ec3654041801e015405d80e5002a02fc02088ab01e340ac0fc8c4e80831ad402093df08c611f4399835f18aa30445db8c2b0d260d9490c8c3e81cb110460f40bf96ba1a4c09340bb80aa005447f8b63205607e46278055803201549e9835d115640ac0fc80bf01ca02ec3ed40e583f235aa05fc05527a622ac81581f9115a255400780bf198e38546af40bf80aa118c1ae85e2817716c41548d368167061c043c7071031015600c8015001e02cc5d082a9010e005405d80150032003c221835d16ea02cc5d082a902c62eb45ce902300aa017c84a89011216117c3c88955116a2dec3fe8417230a0e0c24484bf04863c0a05dc697175902ce349810b120225545ba8e15175901d60fa81ed0cb605ea00cc01900ea2c6a00cc0190f32006400a80b2803315c400c40b387620132054c5a71a3501768158ca321e235aa026c01516c500fe3f18d02806f0fb40df401995b2005623a86c1002a00fc8bf803f006e11d436080150402003c00c9217033646142df862f04920dfc03e9439020a02fc20d4019a7de003c00c804d08b600fc90b94251a5e168401b84750d82080490a812524be1e6c3d591db23f614ec702944101460a5c1a1404d8032003c22d80ed007e485ca128ac127de11d43608201242a049492f87690f5e1e6c3d5833b087a0dcc371826925d20134a208266809b320c072403f806e1b0400a800f007e06ac35481632082072c9a3804f0bfa17e42e0944d02e100fe57686c12412485c07f801501fa03bc0078037007e013407f826d01fa03bc0fb805d26e614ec254875d037a00ac0ab840c80bb1b0490487b70dc206f40158da302ae0dc421b81b2807f1b04904921701fe005407e80ef001e00dc01f804da7de072c987804922a217f201fc0190b6e00640ae40378032005490b803f046e4d1c01b403f802a195c24486b10d8211d4825865b242e015c31c80190402003c0b880fd01fe1f9401b93470d5241048cb81cb09020134987817f009e15348a881c3056e1cd43a085b905b60a8c30b8bdd230202ca01bc01901da005432d85b700ae4d7a00cc0150d8211d401f80370032485a01fd3470072378201bc4750d820054007803f0b4216c42d5805d1a6e128401b87810ed2143c8a887350539017632d8d36807f465c007801508b60174054803f08ea08040cc8191024a485a01fc4750d82497c3d787970f4e00fc8cb40a980ba003c22d84750d82005490b904b284a2b048a980f10d4e497c3d787a70f560f3498181b704f225445db405d801e116c23a86c1002a01740b884830152369407e80ff01de030c38687c1229e4544a278f0b261e0c7401b812b2972454c0fb83eb22aa075202ec00f09121ac400a8639242e03f407f817101de1b3402e88fe807f1a9c1008199032e064401f83cd20d602ea095ca23213d03c60789196824b508ca1c8e6a81e311d410083d91321030e35385fb0bfa170c2578178815308040cc819707b24c3c21e915105de03bc2c581bc80bb239c8cb87e50d4e05fc0cc81bd0c2e4c3c25785b922a217fa01fc6a70d1e152c1e440198032195c2df86bf033618bc35383c700fa041425085b5273d006632b85bf0d7e066c317847101e20f1c03e80fd003100de32d80a8803303bca0f401580ba00645768137006e4fbc00a8d711932354401f933702a9005602e801915da04dc01b919702fe4fbc6b88d510256030c4a9889502e21f9447a801481874c7462a4015824a005202ec037003204dc00780c2807f005401f83ed076e315201fccf10846309200ac015186500de00c813727de2bb40a78489232e05fc90b80f30c761ac40138693001e017401b862d22ca0d5c2cd9082806f18ec35886930b5600fc01b405d8c761ac402e8c87181a149c64b405d8c761ac401386930b5600fc02e8c8c806f1a4c362805d1216311c6898cef116a00da0a7d19702fe2bb424481710fca371c40f8903103104de8cb819108ea1b049db8aed04021aac01c93cb045a02043478f1d0b9607740ec925f0f5e1eac29d8582825733c49988c24824b07349988d148187306c6618cb926623332057c5ab1ad500e610a8039032215a40de403988e213e4117815300a61a0c09b4019803200e40d18c5480732cf400cc039003201d668d93651871006601c8693088a00640138dff10a622b448084bd1f6e325200cc03900ea066c90b8693015e37fc42989011f6e313c6ff8853115a1ccc349931907d60f9400c40af8d26003c3f18c1f26ca3c0422f8ca48083003c60f4039963600e401386930bba1104480890b10a622d4020403980720d7457940398d2601d490b819b007202bc20b88b311aa1772057c3eb07ca030a01cc00f15d22c0401c835d08861acc7db90951216117c45a8aff082e0fac1f24075801e1224358863b1032240442980751bfe) (ReplayFast.packedGroup 6 0x5d41ec8178813311841ab908309e617aa046ca990d2e292c49f8ab080a701040d68697001a0bd400588150d6228ec54c815d016604445548a77011a240448581411f7622d422f8f1b151e127452b4041801a002c24481ad0d2e021c02982e9008217d404c8e9b021a35445d085af025651b2086c00d00a6010422c85f503160156174847300a9026622c85f505d211cc0058489010e34840c580558f3e0672020c053035a003400584890d621a5c020805501322cb42d786cb121622d43998b0d093a1bbc57240998d2e02cc36d86cb1202242c0a08fbb116a117c78d8ced093a2fb202ac041035a1a5c02a8b3700be24fc4858ad9116a1ccc9f78b0c80ab010402981ad001a002c244808700aa357c02f8901121605047dd88b508be3c6c67c849d17f50156006805305d206b40058489089a1a5c04c80551202214c4aa93f5041a1ffc3fe8139018e1dac3e485ad164212bc2158da30f3e1c2202ac6b10d2e017ca6186cb00aa34da04cc799173a017c480890b02823eec45a845f1e362dec24e8b50808306b4006800b0912021c358844d0d2e0dd469089e7163602cc6888d1b0b56017c480890510a6255446693f5041a02643ff87fd0272052406380c91a12198c3b587c9097e16b424985090a0e04f40868007012605f42f4804080a700341ba81bd0d8211d402981b3035a003400584890d621a5c17a81bf02222bf40598c8a822311841ab806b022106fe0d981ad001a002c24482f50a9e044457e8c95010e3264226869706ea16ac02f8901120a242c42989551f76233445a93f5041a02643ff87fd082e04e40638119190a1dac3e486410ccd0446358844d0d2e1fdc230924d06ae22ac45688b325fe503c850908310a61f443e685ab166e07ec9f0820d0472052409e837d0192046c088882905ca1de449285470bb217a444784c504e6181440b41bd836606b4006800b0912021c0de90ab193201845d041bd836606b4006800b09121e440df81bd00c20d5c56c9265172906fe3c88087089a06f403080ab174106f65b6879915f902ae358869700c20d5c0558ad8836706b4006800b0912021c6908c7d036642ac58d41b59a220be45c241b3835a00340058d1b0912021c69086b10d2e02cc68881b1170a0dd402f88ff1202424c47388530132342433181aa83631a5ca2e86810c72144433141ad801a2b0c005848906ea34b40d681b1194617d40b88d6b05da2d143f28fb711fe240484988e710a637fca6f8d711ab6026490b8d4501e6190431841b1888212f445988d51032530c6b88d452156110425e88ad10a60dd41768b4505ee02646ad416781fa368c077818f01c6093a029d04108b2014c0b38de10ed20c620d6cd2d175a1e645a287c50d2a1a4c6ad94f91ae106ae07c833083473cd4a4694f90f0d00360d1844d0d2e06ac00a8375001a2a64535939906ba2aa435581ad14ee2ac435985ab00be4254480890b083e117c4408955116a1e7c5478e150ffa105c55b83eb05620e049a593b1060e4c8407e855a835b2a6439e88b311aa0aaa006c1a3089a1a5c00a81ad1532292c231939906ba003435a90951552146ca0785a10b6218e4346830f153d06ae00a8a3b002a06aa0d6c01514d506ae1198ab083470054561419381ee331a0c8c64305ce1ac42d886410d8d014e1008459276e193c029859e83171aa4a284189a03a17920c3c073036105f6320858682f711041fb835f08ed05a622083f7221d035e36993350055022e1ac808b048e107c06b415d80062a0c330947d02ee2adc0a58ef882af16ec190415587f21184385415392aa092a0a7cad90d3e2c6a041c083004e29020a0c44b12024b94485413788ce118c670412b81e61b92032c40500c9049e231847681af113c06b41258d3a090205dc4410175042e186932e81e350149f6408386ea020a065c1bb028102fe28f85e0816716bc9b093dc8133196c25093f50bca04e4063809924c61c4c09540998cb6498ca0f85c10fb901562d0861e809b195c0fb40198aba07da00ac0151872005400c80d50b5e21a2020c9192781006600a80411a21005605980190d6a005434a804d01320154220869508c61ad447f890b205622d480a82251c6a05fc0798c2b07d60fdc0be8bb7215e3042026c6950032005402640b3802a010462240998d2a1ad439988b311aa01562d786ca809b003c49f8c188033013400ac01510b2006200ac019002a026200cc0550082006400a8b9508c602cc3b187c91ab61a5c1ae940e8167003c00a804100aa2e542318d53197e35440598d5b29ea0a541a78ced0fc6322a059c7d31ab50156059885900a902669cc8bac80ab0054059801900aa058c8da80c701322eb2059c0411aae010400a8b9508c6356c1ae86db2141015624480411aa601540dd80b304c218ec9cc8d708167354c6a884630d6a110c31d80b326aa45847da89e901e60d641a7817f03160fac5f78c8d215e33ba02ac015174e003c00a804129121b7435886c91202255402a8bac8177117ca564099a63a1dd44ad88d31c622e7202ad31d29ee1b645b84041808230e40208019001e015404c80e5017d026600c80550082122404c82a9298602ec682409989122064a468fb71a2901560208019002a003c47f89012056255402a80990196039635e81ff0cae1d8c71990dd095e453c2a583d68197))))) (q (q (q (ReplayFast.packedGroup 6 0x34a2007c0031a3100360018d7680170ba422a803505e500269f5907b000a067414282870026435c06e925a800b0ba423590ed20f60a1c00b81330629000e0068005001e115400580030b2e009a001c005001e000c40a86b10016115400a84730f3e4f34314816f05d241ec03287850efa067497b930d0012426c8fe90d7037203cc3a0881b0f6a482433d821b165e181c00086c911fe40ac0ac802d231a1ba200ac005001e002c40a800d00c6005401f90250082017423086b106ae1bf422390830156522202ecbad00830014007803f204a0054006806300c21e645a2403f801a018c00a8461000a003c40a803f06ae018401690a0807f00340318bad05f2356a00ac00d00c60014007800b002a40943c38d2d170a2c6ca2e81b128ad005600681b500c50016020800d000a009c0358697088e005424488150fc6331c60f80871951005601f806b0d2e0054020800d000a009c3cf86c12412180c02f8a83183e0724066835d1952242c1c487f1116a03442a884170f422f1c1f5805d039d017e01f8015001a0014013879f0d82482423a82e920f634048cb83dd1222433c1aa866128fa129a01fc06b0d2e0054020800d000a009c065803f14f612249cc86b114ba02cc2cb845914690056020800d000a009c36092090fca1e7c00a85f5102a002c174930d0b2e119435892f7085610fc03587f700fe1e1458289cb198e017c0fd88ff1202239c4298955041a363c12594f7019e03243e4870102ce126466585bb065604fc3e586130a86075a03fc015102a1ac401385f5160a02cc65f406b801a335a02ec75904fa1ee49d88412800b00345ba804100d6017400686b508c6001424488150fc630540d2819328bd0016231800d0f32001403f8697127e52bc53e407f88c63084542845d1e290016231800d000a1a5ca578a82800b00340028e9b160d01ae006806300fe01ac60a84bd115622cc81588d529da2ddc02f8b7280d70034031807f08c2017440a86b106ae01ac0468465011220b44b5808280ff003403f902b11fe32cc02f8caa80bb0034020809900ba2dd204cc041013200543cf930d01e62054358800d1d36116402a907103161dac6a984990d924d54480815316ed02a622c865f20e101ae006806a81330034031809901522dd4044c061011102a60068063002a205404c806ba04a0d5c23080a916ee01ac5b840a985f201846604099802a00340d18b6f08d2082c655407f801a53b45b7406588aa101403f806506ce48c49f3825c811b2a145bb81c7160d02263cc8b0680bb1e645824041801a32c201fc0c500160052006c375001a00fc02e844d0542023404c80a90d2e002c05781710fc6010462a8cf91abe021e1ae80888083032c0578375089a0a8405483f90d821a5c0ff81bb0b7e43742a580410c721954a788da501fe021c3e487fd052a257436a8cf6815f0dd422682a1015207fc0578c99249a22cc46a805f1abd02be23a86c109f6032a054c6c10d2e032c35581ff037634842df842f21ba346c0d2854b00be0cb4480890312aa213c3fe87c926a2425c2fb8d09027218e4a3b4099811a1b04006805d0542113434b803f01960dd424486b10c86033447f89011206242c84988e712aa213c45a87ff0ffa1dac3e4809907f2055420b80a902e21f94057835d1d363152057c6ab03fe06ec0e980c10d1e16e42e1861702fe05e406180e127721992054cc9906ba3044279832f190a04e4a3b40998376032c24486430d82348404c81710fca346c05481d302b605b40d2818f0c6902a624486b10d5607fc060868f0b724a2430984bf1a11026663e84890c861ac423a86c10196346c0d585d11a110236006805d089a0a84046809907f21a5c00580a90fc6408c0578b9d16c62dec2d583c4815f21ac49f8cf681531a5c3c8847b115a25543fe87c9034e032c0dd864d01524d4464c806128dd02a664280611719026634b8b851a36082c09b84690fc631f2046c00d00ba1a5c01f808d07f2032c244869f019a40944858b63116a1562046c6971a4e2e141f98d1a80bb00fc0068d2d08820fe402e8bad011a026465181710fc61f946818d6b0016117c39986b30b56318445588b306ba424c46a85e302024254366817f0cda18e40c640999a5a110400683f908c211ec45988d5007e01745d6808d001631841ab8d6b0bc63edc217866f0ce2097c681408d9a5a032c6ba808d19463a6c6b58c610b560d74a4f8dc8811b34b46ba84bd116623540578dc880bb003469683f908821ad434f886b1c6a35d468188ab0fc60172043c5bf065a0ada020c2010d7a437419694bb0152427a01fc0870d7a003401f804107f20a8434b80cb001602341008475232e026435385bf21ba152c9e5832d02e218842fc94b7015304e43e4814c8133315498c8b3c811b021c005800d007e01041fc8697011a2bcc56c8311166d02360e38234810f003401f804107f21a5c06584890d62190c9c781c9029e03340aa8b0d232e240c57e817f109e05c40c8860b0fda1fc40688b2315ca014e2da91a880830a840658b1b1a424e3c69387431a12193405483aa807f003469682ed168a4e3c4dc8d7508c2117c01f8ca2801b00340298459008206b4226869706ea002c40a86b1010e2a6455b808d01322aa42d785970d9629dc1cb890a81331b046f88a99065e056c04c8a7702e2) (ReplayFast.packedGroup 6 0x36432f86d3012e07b201bc4cd1d2d00ce0018033006e001424487ab069a47c401d804d010e0192026c2d3081900ee0028489006e1af401d80c4806f00dc019800509121edc3d5804d0ec6195c064404d80061f7c1378088806f0014244865900661eac3ae834d081a07dc0b1809880670014244804d006600dc0ef81eb03ca01ac35487630b7e085c9a38e33062610ac38c914f096e4ccc17f863280d7013401b81eb03be00cc03f8005091201ac206809d012e0b1c04180ab0f3e11cc1a3843705de035a041c0030c1d01ae1a687f30f3602d201bc033000a122401b8763268e38cc0728164806f000c002848915da00cc02683eb00fe1f7c13780cd006e01ac06a8085017a04e4041835d183a30a462f812518a502f610a81ef1e3a036c36940858b6e0372035c00300fe01341f5800509122bb413780330fbe033401b800304de1f7c35e80cb2412187472f8f9709e23de2019c04d00fe001424481ff0d7a00ec0198763268e38cc15484a90be202f4075403b8cb2077c0f280a3081a1f8c3f982890e9e109423f4033800609bc3ef800509120134086840d052600cc0cf819503b600ec1168f1c8077000c03f804d07d600142448aed04de196408687df081a0a4c019817f0d7a00ec702806b241218ac29d811122ca02143f08a31214d04460018c37283a34aa035c07f00d6000c61b8d2b1a1e4cdc63d403b80060134002848904de196408687df081a0a4c01986bd0a7218ac904803a80670014244865900fe06ec0f7815f0065020e0018caf1a3e34ac0928cde807700142448aed020e01ac041403389ba3c4472f8f8f1f2e00ec7028f2500661bfc83184391062000449088030e961c8c7cf403b9f2e137429e8f6b0f6a1ebc2da8f9b1f3e0a9c8a0803b1d650436001826f0fbe0014244807f019b1f8c065c0ab1e91021e35481630b7e4d1c32b83130e9a1b440f8819f0459013600284890d7a013406280870d5216fc32b80ca810f000c002848915da1af402680c500fe1f7c13780cd021a47c401b8ff11fde021c27692d31fd104360d087f321650336002848915da1af402680c500fe079c0868049096a02643558f1d0ad6025c066410d8006078413787df0d7a043404c809d012e04448f880371fe23f8c2718fe90d0e18749049098822338dc1a6880f06de1e9c3cb871f0de90436001826f0fbe1af4966880f23e200dc7f88fe31f9a138c0558fe90c3a4822062c005091207fc32c809f01461b4436180990ec64d1c71980bd0be10266001809500cb1f7c1378f5a809b0014244806502c60132032c003018a00142448aed00fe1f7c137806523e23d6a032c00304de1f7c3f18099020e019416f40c58006001424486bd15da01fc0ff81bb09ba19640fa86d103ee067c0d0815f02c600ac8f887df04de39fc7f880c5010e3b0c40283d90421040635e847324120d1c178823e81bb03740808e9909fe3a4a080c5050a02402a06ece97201a140c80440378006341c61e8cb51a8633941ca803681ab3f6c73985051fb1033e2b992b0819b080c11640cb862603943a64087800648240558d291aee35bc9e7808681931af40ff87df0e1a058c71985f1101a10a433f40c5818a0a4c15982631f6503160018fef0ca238a2061ce711f8a046c75b40b589ae18ca059c00313c902be0018ee48157000c2c840a98006506a04cc095175e3f3204ac003078501960018e050fbe09bc0328fcd1ce63f448f8808d09ee0d343d78fd680cb000c604809500ca146204ac003181d02360018d4081133e1472f811f1e91021e34e899a81071f7c19482771dbd01fe03f85f508b2001424481ff0a8a1af43f1879f2412514c986407f802a01ae002848915da041c02f800300d647c401a835701ea0c1435d8d6680d7000c8c2826f0fbe327c032c3571dcd01560018cfe800b0104002403786ba01aa002c003000a334a013c003180100160018015001a1134013800523e2015401c8e9b072a018c1ae8479115640ac0328ba90d7200da035c44d08f201ac4cd406580062de40fc8cf480ab000c00291f1002a003402a826f1ab201948558c5c80ab000c0068015000a47c4013805500fe000c8cb817102fe1f94041835d00ca04046754083800611346148c4311ea1a84978889680ff000c226839500c60d74032899b08f233ac035c67105f50156001800523e2005400680270bea1164226817506c2015486b9071048a1dac1c38893221900160018015004e001401c8e9b00c22ea462e8d6706720c02002c003002a0034013800500c6018419c8d5900cb0d743ba80d506124c72031c00318b901863cf847304fa101c99f83e1068e1fc4177831d23dd0016013879f03fe116417485f502ea1274002805506da4bdc054801325de435a02fc0031751009e013805d807e010600180b4807f000c66940278006327c00a800d004e000c1ab837527de47c423a86c108c220f48bf8016805b137404a402780062ea40018027002a4f3c22687f706ea07f401f8163020e327c6b3856106ae00b48cc83eb23e22174430846f1076010462e82e3285e2dac1bd837706f21fb4763944f1d910106001816308b20cbc0c58d59018e4ffa01fc00306ea09bc3ef8003193e03d41ab92f4806b000c64f402799462eb40138d2c805b0d5c23092b92331009e07a906c802f000c6b740158006)) (q (ReplayFast.packedGroup 6 0x4fc8a0803b226d00e606180651c8900c60fb81af027d00a684d91db0689008625f808c803b0084018808d0b6a007404a8041081e4f6a00ec041006202342da80210d824824987801d006e025423891510052027c01c80490cb606547f640498072196c0ca8ec3023639fa01cc5b526e612840ca807e8053412ca2085bd081900863608029009215b42bf8471277e008402480290afa1e14018808d0b6a00e400e93730586485a010c049005215f42b6857f0f021dec018808d0b6a080401081c3241100863a9879d0402482401b868f0e8200841a4804300ae063c2e18660809300a42b6857f0062023410086bf00a21d4c267804880a3171406840298052014401b407f9f9a3fb408f8e7e803b0074008819702f100de3608483241100a60288037005201fc0208031011a16d423882010d821e7c90b9209021608f40ea919720f6204c8a9930f22a204b409a86ab026203041ed866126e501fe0e5802980a200c404685b508e2004425280e10086038c9b9802100521d5ca4e81e30cb601fc3ef8195012a3d6a03fd315212253ba028c03700620234238936d0dda0384025942100a2014e020841080a301040a040498062023402485b50b321bb2024c0430dd900de0188053011900c6018921701fe137423882010d824824020840f081a412c01b807f0fd6066c1e390c301a24b9c33e86890b8e1e843ef81c3031e02c4258825b0e3d00de360847100620104207904b288200e420692090f3e485c07e80ff09ba08048628489261e508c8a880490f6e0b24058907b0f864d7c0f29153009e065401b863d002d0126238904b288208040d982510aca15bc0e18dd70502210a018c1ab242e13740188243075a1afc03f40318062079c028921701fe137402483cb248a010c07c404980a23ff40248039242e03f407f84dd08e202743ac802b023a368c25c80f903ba0b0a08ec43706e219e207cc0310f621612024c0510062485c07f84dd015a029c9cb80490b0a053c07c87b113b2047476084e91d75053e86582e081f33f0c7e284df1f81019608f81191d790146018921709ba01441e8814e80a303f407f935f0af6013c2b5898d005500c690b87b70062137423882010d8248241e89197142a15942b790650d1e063c31384af0b9500c63da87b70f5e485c07f84dd006201449cb403189ba465c7e9817f01fe11c478e81f101f20d1c0188437085a3e9c1d1806481f309ac9668d69026e04f479c938b008203e20f8c47120f64b3418b406589ba0f4407f84710402116c21e8337006202a492b806480630b5c01881ca8367510482581b2829f053c9a68e7509d63f720f7c53b036602320cfc19f027d07b634d808c825f101c09740218a6e008404641e79e9e3d442748f5483cb366ca034167a74a500a0a9d43b1e71052e2058e52828b05dc0a0c003027e3bc402dc05b07fa0fec0a64003800605040a9814b02cd000e0018145019907763cf907a83b711d4360879f1b4d07661d7831f09ba0a4c3ae827d1d5a3a7c3948275121a246496490f91d3a3814752415d82ba035c0ad89f5026d075e2238451026d07568cb8079242d074e0e9814d088a03320e9c4410896035a0acc1550116056204cc0e503f202620e7c1c70029073608380251d99072607690e11d45071e1ab8034837f16d4051916e81f305341ae8158810f003c07c808681f705b41ae813c815303ec0544055830201520dec1bb040e050c29441b990ba217c44c83bf109a20a204fc09f039505c600a8171001a1fc43cf80950d8203fc23881b9093a41ec0df82908373018c1ae8417115a214c88f804c836b0104a6f814c836706cc0dc81b5037a3a2a0e0c95502ea4c7403140d98292056406689f502a9022e04a80330116053406686a32631022e0198095002a01341ae91a30116380442a841f110622a406c40b18eaa02c20a7cfdf1fca139473c4145828a053a0dfd0b1209220320dec1b909d23a520dcc1b3036a13fc2738e8c836b140c280823083670fd4747850509de4002010c1b30042287c50c41b3804206cc27b84df1d1906ce74384eb1fed06c67788e5315e2361a078c66101e2065429a41ad834e04fa04ac1a7027e01040d58015012a00cc030804d006a111425e88ad007e3eec00641ab8082064a097c46b04fa066471690af07d20dbc07e9323063a04ba0d3c01507f201720d1c18b032611ea0d0c087001e4e046c7400380062cea0cfc003079d0656001826e8327000c8f8419180062a320c6c0031781062e001839482fb000c6a44175800635620b7c003194d05b60018cde82cf000c55a4165800631620b1c00315ad05860018b8282bf000c54b415d800634aa0adc0031a1d05660018c1c82ab000c65e415380062a020a7c003199105360018cae8293000c66a4141800628e209fc003157d04f60018c288273000c5b04137800630da099c00314a904960018bfc821b000c5e240eb80062ed2072c003169d03760018bce81b7000c5ec40d98006300a06bc003163103560018b2a819b000c58140cb80062fe2064c00315c503160018bea817b000c59a40b5800633d204cc00317e5025e0018c888113000c57d4087800631ea042c003155d020e0018d6680ff1fbc3d1406b9e720b7475140659f8e3f042718fc2809b000c5a1403b80fe0014204868b02c212241b493290c9e) (q (ReplayFast.packedGroup 6 0x4440068417038222b2003c041012a001c0048001003e054c8cb401f8f5e497a003c0090b6a06ec051801f0056009c560921500921d7414980011e8639447948ea10f6a00bc00387291e8a00b437c8164804f1d741498001063e1e7c3da8f431e8e009c7a2402b803e028c01d80092432101c0cc9425158201d200fd217001300040e682e90dca010400081cd003e00243d793ea803f50fc3ae8293000216d40dd80a3009239447508f43005e001c3d787b5005a3d1c7a288310e461be449089d4801304fc834831b02da0fbc0a640018002007c00d813f0082073c23580090152002c02d82e920f6428c0ce943f00de105403540098b6a007c0008009039e01049f580ed21c20762004c5b50002010400f84c9003600e401580090152136c9a5842d05de02c4a1f810322821aa43398212801311ac22c82e9001100ae020801b027e02ac0c6810708b2019c01a87b5064e1cdc141802b069a44e40784039803e0004020801b0016073c9ba813f09b64d2c216815101e100c60fe81812692119c0dc4001802a006c09f81a700021d74020840f1eaa007c7ac829306ae009c3da8f56804f1c8c37c8d7b12862752010c0d30099007e3cf81ce803301040b7400b831a0004054810900ad000600c800b003606440c680212822394c000807b00f203fc7958f07053e04cc06e818101c90006005801b03220104010941100d602e472980a9000200ac013813f01d2023c192810d0196051c778801f232e040a013c0b90aea159c4c681028043010400580a905ea006c0c880010042004401380311d4601ac08c852f0a4614b4a1e81b11eaa3d347a993b51e3100c60c88813009600c409f81451ece1954a4e40278022116406f93ab00d5002e00c818d01520ba400d81910002008418f81a91d9e044c0878e531d4626dc297852d25fa010c9ce8f4f1eaa3d4c783806f00b21c9c3048f2b0262464ca3340018036064400080191d9e045c7a840018032006c00588130001002e00d8191015206340059411003200e2005c19100260044a1f800b08164f6a000c19100023d4200cc01b00a5000600085a126bd000601385a11492000400c4027823e06447294021804e008400d80930082052a01bcf51023e394a013c01b03210086056801b802a071c00d8095008200cc000803700420034239804f002a0d741af8139007a009c6eb86830b821fd4904404f801a16fc00a803d812a01040e9818b034622b402693fd01221a9c0ba402180c205e200dc0150036025401b804102f20184006818b032a1f9a00dc04100660132000c0010cb200140268041007e000432d8659091218e400b8157001900160028488800302cc01b817900820a4c010809500a2078c00d8e4b0002395c04e8e5d230e393c0348729007a195c0278e5f0df600541ab855e809f0ed4269403d832a0502000c1e31c9607a4724812900820a4c0dd804f1cba038407c8e551cb200041608e4d007a033c1328316807b17342f6803d1cbd000672e80f91cb2038472a8d83052606ec16c8e4f04a6095496290d3077a02fc7218db70002202c83d8106809f04a414982c9059e393c72683bd00021c3472f808d0329006e0bc8021006e010401980b3012a01440f481e3052606ec08c811f0226006c03e82c9059e013c3d987ad1b9a041c1938034809f4d7c7868ef71ede3cbc78f812901c60ef47b08001009e1c34a478f85011b173401e407d82f601f40bf9057011a1ee4060c79f020d02360278573226d01f6769811d1db1006e089811f016600dc0bc80410066008404e80c100fa390c76c808d1da24a9c06785730dbe195c00d84d880fb0eb403e81070b6e50fc88c8dd70f0a10a411340c194924d7c7bf92c7011a0ab43dc409d82f2008401b80b3012a01443ac82c9013a292403e828d26be03048a1409d8a2a1eb41938349006901461628e5300d6047c0898f511d9e244c7a680e3011a3d3c28a8f548043014404a802080a3195c04a804103d61f7c028402183d607847838489013a0f9c7a78021010502760008611237e07ac04a8f4e806f00dc0e7405785d21b940b892de806f015c2c4804108e20804085812f001a00743fb86c1006e485c8cb81cb241207544018033012a074c07e9423261e0f648a8809d01f6116c07690e101b205746d0845f087a36641b18b0a813b153404e8dd720f6070c35680ef0bfa00c425485b7029d042e23893ef0d82485c9048803021641ec054405780ae04bc0bc417f82fe3d940718f7282ff04740468f5e82f73a9c08e8eac80af1624020847100ae1b0401b81cb2412412c04a930f22a201ac7298f4f1eb6013c0ca8f4d0cb6038a0bcc02706be00520b4c0b922661bb40824165a3aa27520b1ce531ea60714783414f858e0b240f740938126019409941418fbe397a09cc137027a059409c83b915e5049609284c101c904d609a840503be009c00a803f232e017c231817b115640ac0fc8082808f011c0b1413580821032098c4dd0995023627e808c8127024c046412d8b52023208ec4f101190406277808c81f313a404640e389ca0232070c4e301190346282808c8053430401440c3a34606d2060c79f020102c617482bc80db1cc4036409f86a605a2048c6a505d501b6036848d04f501fe0b0814d001e05b40af80d70d760b32032c091011901460ca8f5a8093) (ReplayFast.packedGroup 5 0x9c0148e9b000a01040d280af20d1006609e80b500320c440b64029800a01040d2800d0002013409f805d00ca01540e84005805a009c00087e30012409401480050166067c7a0402d806a00b401080aa805b00d4026801b005a003201ac561043a45a2016c1c7034200bc0af4021a04a009a00fc01f0012000c005879f2696136c2168150803f485c00a8003001202549f7813f22ce00d41ab8461003e22c441d80f3007e011c2ab878b24be00b417a803506ae118400f88b110760082016c0f30006002c9f7842f080200b4a1280c7045a048494c80650eba4522023c00300121b04236818500c500fe2d0800100ca1d9a01ec04d0722017200bc0090819000e0208003027e00540068017083a00fa001c041006601040ca87df0006006c7a4400b8082002a01cc0ad0126394a005c00b00660254989402f80720132014c0050cc90026014803b009a006c013800700123cfa014c02900764fbc01d801b039900a601d801b012a010400a846f009a1f8c3cf802f00c200f4174930d0f0a41ec79c819d005250fc18b8e0d026a3da44d481ec807b1114006805f08c6018c9d98476807700ec017803b009a005402f81ad1c7222ac81581f90fc61224a2180848077003409f804d0d4a017400a8555006900e60a1805c805f05c490b40038fbe000c0bb81951df900b604083e304d900ae21491b2804f00042db4021806a05d4041835100c5002669a812d02f9001e02e800102ea008400385a51e7d001e0008175000e0084004813f0186214c456800f017602d420380951e71002602086a301a606ec0a180090b4a22bc00740218082034c00d813f00ba050c01080099dee059c75440078012006c00080071e7d00862d280828013000409f804100b610547a88007810616940ba4001800e010400080330011007e09d8477088e0522000c5b502ea000400385b5003e0084013804d00820fac0e9939b1b65009e02085a101b6056c007814d01ae00bc35180d3005a062417480f301ee05842388e83068a1e74959822a804316d40ba8021003e010400385b5004e00bc01580c5011603aa017c1370116056a015c0410b6a001c00f802702b20fdc0e440278082001c00085b50b42009c015802d01ae02f406a80cd01124ffc411809e805b0104016815b029a021c3518188805b0104016883b024603cc90b8024805b215445880c302aa027c04b402b8002001c2d0802b024620dc815802d0a420032016c0d700ae011a015c2e90255009e02081d30b42031408680db019236cc3518851031240ac07992170131007e02080070013000409f805b1e72001c0208414800f001c00085b5012a)))) (q (q (ReplayFast.packedGroup 4 0x9f414191448017002c00a813f00ca0004524400b9ca202cc52480210013005400580410012103a005c015027e00bc04a8ef10016012c0228ea31ca6019408d80011ea1002e04a8007002a010409f802f1de205cc011803b001a002c767800f01ce3a8c03f810f031600f2007c007012a3b3c379802480174464003c015008204fc04a801f081e001c8cb949d001601340de805c8017003c00f8015000e465c95481db24be485c23a86c1000608a422c80150082007c003840f0016005c082801f261e508c00091a9003a1e2200bc75d036d001e007800d0006485c8cb8017009a1d0c00340178d7e16fc843816a801f005409f8065003e010420780950006394c0ea800e802b010400a801b006601340068095082e22b442980290036005c01686c108ea025479c94411ca2412c7a0800d0066013400191a31b7605d406381bf0f0a0c5c1e880d102020b3c7b9402d802e00cc0e9804d00360254004800d031611dc4568853234600a46dd8175018e36dc3c28f39062e0b040ee81cc802f00cc00d8095002e3ce2014d11f00c500660c381831e0d003e8dd93971de246d40174005802a003c00d8005001a118c22380410106064ca2a400f827e00b4002800d004e00a474d81d7008206943fb879f08e6006401a814d001e0d8c0184035805a) (ReplayFast.packedGroup 3 0x3c0018009002a001c09f80950912060c7838187227210b415a8ecf0dca0092002c095000a3d440058015000e025415d858e800b0014007c00700bd00360038003012a005409f80090d52002c02084150072017c578800d00321222006c6030b7e195418980a5282201bc03b80731d9e3cac7a78f0701ea03dc0c0806c801700540038041027e0254001800b082a00e47298001011e3d4401b810d01b6039408a844108c6049c09288ab0caa40ac10f81628017001c005800500bd002e00a813f0016019472c8d351ca200240ba90250165002e0058015008200043ae935f001a15e43dc80070181003616f82d9081e)) (q (ReplayFast.packedGroup 2 0x54020840f0012001c0018001064a44cc007802501563b32007c6a90056371405b847e800300540058003000e002400780a70002003400282c70d52086487e8429085a3c5c083400f8026004402184b2800b003c006800b000a026c0508001012a005c767816927b5005e04a800500020f047a8400f8016) (q (ReplayFast.packedGroup 1 0x1420782c7000211ac3cf902e8003002c000807100ee003404d800505a6002400380251db23b3476980ab01f240940138ed4800300340058005058e) (ReplayFast.packedGroup 0 0x2a0104003800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33077 : (runProg 6 (evenMask 217) (s33077,get4 s33077 0) p33077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s33077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3183,Z7770,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1439 u60 60),(R (R (R Z5409 u60 60) u112 112) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2188,Z6358,Z2188,Z2188⟩⟩,⟨⟨(R u65 Z129 65),Z3528,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R Z4986 u112 112),Z969,Z969⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5543 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),Z6839,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1108,(R Z5119 u103 103),Z1108,Z1108⟩,⟨Z1836,(R (R Z5700 u112 112) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2527 49),(R Z7227 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z518,Z4198,Z518,Z518⟩,⟨Z1322,(R Z5261 u96 96),Z1322,Z1322⟩,⟨Z1971,Z5962,Z1971,Z1971⟩,⟨(R u120 Z2772 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R Z4687 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5441 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2225,(R Z6462 u88 88),Z2225,Z2225⟩⟩,⟨⟨Z183,Z3589,Z183,Z183⟩,⟨Z996,(R Z5021 u103 103),Z996,Z996⟩,⟨Z1749,(R (R Z5579 u112 112) u126 126),Z1749,Z1749⟩,⟨(R u45 Z2337 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3799,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1151,(R Z5152 u112 112),Z1151,Z1151⟩,⟨Z1856,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1856,Z1856⟩,⟨Z2575,(R (R Z7404 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z548,Z4336,Z548,Z548⟩,⟨Z1353,(R (R Z5295 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2030,(R Z6054 u88 88),Z2030,Z2030⟩,⟨(R u127 Z2828 127),(R (R Z7484 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4924,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5471 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,Z6674,Z2247,Z2247⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1017,(R (R Z5049 u112 112) u126 126),Z1017,Z1017⟩,⟨Z1782,(R Z5623 u126 126),Z1782,Z1782⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6986,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z470,Z3847,Z470,Z470⟩,⟨Z1193,(R (R Z5180 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u45 Z1873 45),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,(R Z4427 u96 96),Z569,Z569⟩,⟨Z1382,(R Z5335 u112 112),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z6130,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7633 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,(R Z4955 u96 96),Z929,Z929⟩,⟨(R u29 Z1555 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z6791 u16 16) u80 80),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨Z1042,Z5078,Z1042,Z1042⟩,⟨Z1820,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2507 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,⟨Z1254,(R Z5217 u112 112),Z1254,Z1254⟩,⟨Z1949,(R (R Z5821 u103 103) u126 126),Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z600,(R Z4527 u96 96),Z600,Z600⟩,⟨Z1408,Z5375,Z1408,Z1408⟩,⟨Z2164,(R (R Z6305 u16 16) u80 80),Z2164,Z2164⟩,⟨(R Z2997 u126 126),Z7691,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u127 Z3246 127) 128),Z7800,(R u1 Z10 1)⟩,⟨(R Z693 u16 16),(R Z4621 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,(R Z5420 u96 96),Z1453,Z1453⟩,⟨Z2198,Z6382,Z2198,Z2198⟩⟩,⟨⟨(R u8 Z146 8),Z3540,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z983,Z4993,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),Z6848,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3763,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1119,(R Z5127 u96 96),Z1119,Z1119⟩,⟨Z1840,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z528,Z4231,Z528,Z528⟩,⟨Z1330,(R Z5269 u103 103),Z1330,Z1330⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R Z2785 u126 126),(R (R Z7468 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,(R (R Z4702 u112 112) u126 126),Z768,Z768⟩,⟨(R u93 Z1484 93),(R Z5449 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2233,(R Z6478 u88 88),Z2233,Z2233⟩⟩,⟨⟨(R Z190 u72 72),Z3613,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1000,(R (R Z5026 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1753,(R (R Z5595 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u109 Z2362 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1161,Z5158,Z1161,Z1161⟩,⟨Z1860,(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z555,(R Z4350 u112 112),Z555,Z555⟩,⟨Z1357,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1357,Z1357⟩,⟨(R u8 Z2037 8),Z6070,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2869 120),Z7494,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,(R Z4932 u112 112),Z905,Z905⟩,⟨(R u29 Z1505 29),(R Z5481 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2255,(R (R Z6749 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨(R u8 Z249 8),Z3649,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1024,Z5060,Z1024,Z1024⟩,⟨Z1788,(R Z5633 u112 112),Z1788,Z1788⟩,⟨(R (R Z2458 u16 16) u64 64),Z7050,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨(R Z1197 u88 88),Z5194,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5791 u103 103) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z579,(R Z4452 u112 112),Z579,Z579⟩,⟨Z1388,Z5353,Z1388,Z1388⟩,⟨(R u109 Z2128 109),Z6146,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z7638 u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,(R Z4961 u112 112),Z934,Z934⟩,⟨(R u29 Z1567 29),(R Z5524 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z6800,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5674,Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z7121,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z501,(R (R Z4111 u60 60) u124 124),Z501,Z501⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,(R (R (R Z5830 u103 103) u112 112) u126 126),Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R (R Z7449 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z607,(R (R (R Z4542 u60 60) u96 96) u124 124),Z607,Z607⟩,⟨Z1412,Z5384,Z1412,Z1412⟩,⟨Z2173,(R (R Z6314 u16 16) u80 80),Z2173,Z2173⟩,⟨(R (R Z3021 u60 60) u63 63),Z7702,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z714,(R (R Z4643 u103 103) u126 126),Z714,Z714⟩,⟨(R Z1463 u124 124),(R (R Z5428 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2209,Z6418,Z2209,Z2209⟩⟩,⟨⟨(R u8 Z159 8),Z3564,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z988,(R Z5000 u126 126),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,Z6857,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z357 8),Z3769,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1140,(R Z5138 u96 96),Z1140,Z1140⟩,⟨Z1848,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z539,Z4254,Z539,Z539⟩,⟨Z1342,Z5278,Z1342,Z1342⟩,⟨Z1987,Z6010,Z1987,Z1987⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7472 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,Z6542,Z2238,Z2238⟩⟩,⟨⟨Z194,Z3617,Z194,Z194⟩,⟨Z1004,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1004,Z1004⟩,⟨Z1757,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1757,Z1757⟩,⟨(R u45 Z2383 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1171,(R Z5165 u103 103),Z1171,Z1171⟩,⟨Z1864,(R Z5761 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,(R (R Z4360 u60 60) u124 124),Z560,Z560⟩,⟨Z1362,(R Z5316 u96 96),Z1362,Z1362⟩,⟨(R u8 Z2048 8),Z6086,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7516,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4943,Z920,Z920⟩,⟨(R u29 Z1509 29),(R (R Z5486 u103 103) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2267 u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3672,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1031,Z5064,Z1031,Z1031⟩,⟨Z1800,(R (R Z5640 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,⟨(R u8 Z1204 8),(R (R Z5205 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1931,(R (R Z5799 u60 60) u124 124),Z1931,Z1931⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7436 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4463 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1394,(R (R Z5360 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2150,Z6178,Z2150,Z2150⟩,⟨Z2964,(R Z7649 u88 88),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z954,(R Z4968 u96 96),Z954,Z954⟩,⟨(R u93 Z1593 93),(R Z5530 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2301 45),(R Z6818 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3733,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1083 93),(R Z5097 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R Z5680 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2515 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1962,Z1962⟩,⟨Z2751,(R (R Z7454 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4578 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1418,(R Z5390 u103 103),Z1418,Z1418⟩,⟨Z2179,(R (R Z6330 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u127 Z3043 127),Z7720,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4664 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5435 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,(R Z6449 u88 88),Z2217,Z2217⟩⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z992,(R (R (R Z5009 u60 60) u96 96) u124 124),Z992,Z992⟩,⟨Z1734,(R (R Z5569 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u45 Z2333 45),Z6871,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3793,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1145 u88 88),(R (R Z5143 u96 96) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z4319,Z544,Z544⟩,⟨Z1348,(R Z5286 u103 103),Z1348,Z1348⟩,⟨Z1996,(R (R Z6041 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u120 Z2817 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4916 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z6582,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1008,(R Z5040 u126 126),Z1008,Z1008⟩,⟨Z1762,Z5618,Z1762,Z1762⟩,⟨(R u45 Z2395 45),(R Z6974 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨Z1187,(R (R Z5170 u103 103) u126 126),Z1187,Z1187⟩,⟨Z1868,(R (R Z5766 u103 103) u126 126),Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,(R Z4390 u103 103),Z564,Z564⟩,⟨Z1374,(R Z5325 u126 126),Z1374,Z1374⟩,⟨Z2083,(R (R Z6110 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7571 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z924,(R Z4950 u126 126),Z924,Z924⟩,⟨(R u93 Z1534 93),(R Z5494 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2277,(R (R Z6785 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z281,Z3682,Z281,Z281⟩,⟨(R Z1038 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1815,(R Z5654 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2497 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨Z1212,Z5213,Z1212,Z1212⟩,⟨Z1943,(R (R (R Z5808 u60 60) u112 112) u124 124),Z1943,Z1943⟩,⟨(R u120 Z2667 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z593,(R (R Z4504 u60 60) u124 124),Z593,Z593⟩,⟨Z1402,(R (R Z5368 u96 96) u112 112),Z1402,Z1402⟩,⟨Z2157,Z6210,Z2157,Z2157⟩,⟨Z2992,(R Z7670 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,(R Z4977 u126 126),Z960,Z960⟩,⟨(R Z1628 u64 64),(R Z5536 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2312 45),Z6831,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3739,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1099,(R Z5104 u96 96),Z1099,Z1099⟩,⟨Z1832,(R (R Z5690 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2523 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z509,(R (R Z4180 u60 60) u124 124),Z509,Z509⟩,⟨Z1310,(R Z5253 u112 112),Z1310,Z1310⟩,⟨Z1967,Z5883,Z1967,Z1967⟩,⟨(R Z2757 u56 56),(R (R Z7458 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z618,(R Z4592 u103 103),Z618,Z618⟩,⟨Z1425,(R Z5398 u112 112),Z1425,Z1425⟩,⟨Z2184,(R (R Z6342 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z3179 u64 64),Z7742,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R u127 Z3242 127) 128),Z7776,(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4612 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,(R (R Z5410 u112 112) u126 126),Z1441,Z1441⟩,⟨Z2189,Z6362,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R (R Z4988 u60 60) u124 124),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5546 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2318 109),Z6840,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3760,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1111,(R Z5122 u112 112),Z1111,Z1111⟩,⟨Z1837,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z7229 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z519,(R Z4211 u96 96),Z519,Z519⟩,⟨Z1323,(R (R Z5263 u96 96) u112 112),Z1323,Z1323⟩,⟨Z1972,(R (R Z5970 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 Z2773 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4698 u60 60) u112 112) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5443 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2229,(R Z6466 u88 88),Z2229,Z2229⟩⟩,⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z997,Z5022,Z997,Z997⟩,⟨Z1750,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1750,Z1750⟩,⟨(R u45 Z2338 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3800,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1154,(R (R Z5154 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1857,(R (R Z5736 u96 96) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2576 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z550,(R Z4338 u103 103),Z550,Z550⟩,⟨Z1354,(R Z5296 u126 126),Z1354,Z1354⟩,⟨Z2032,Z6058,Z2032,Z2032⟩,⟨(R u127 Z2831 127),(R (R Z7486 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4926 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5476 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2249,(R (R Z6716 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1018,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1018,Z1018⟩,⟨Z1783,(R Z5625 u103 103),Z1783,Z1783⟩,⟨Z2440,Z6989,Z2440,Z2440⟩⟩,⟨⟨Z471,Z3848,Z471,Z471⟩,⟨Z1194,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1194,Z1194⟩,⟨(R u45 Z1885 45),(R (R Z5781 u112 112) u126 126),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z573,Z4431,Z573,Z573⟩,⟨Z1383,(R (R Z5337 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z7634 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,Z4957,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5515,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2292 u124 124),Z6793,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨(R u29 Z1044 29),(R Z5083 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R (R Z5661 u96 96) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z7101,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,(R Z4102 u112 112),Z498,Z498⟩,⟨(R u29 Z1255 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,(R (R Z5823 u103 103) u112 112),Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z601,(R Z4531 u96 96),Z601,Z601⟩,⟨Z1409,Z5376,Z1409,Z1409⟩,⟨Z2165,(R (R Z6309 u16 16) u80 80),Z2165,Z2165⟩,⟨(R (R Z2998 u124 124) u126 126),Z7694,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3254 127),Z7805,(R u1 Z11 1)⟩,⟨(R Z694 u16 16),(R Z4627 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1460 u96 96),Z5422,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2199,(R Z6402 u88 88),Z2199,Z2199⟩⟩,⟨⟨(R u8 Z147 8),Z3542,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z984,Z4995,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5556 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3764,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1128,(R Z5133 u112 112),Z1128,Z1128⟩,⟨Z1845,(R (R Z5715 u96 96) u126 126),Z1845,Z1845⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z531,(R (R Z4243 u60 60) u124 124),Z531,Z531⟩,⟨Z1335,(R Z5272 u112 112),Z1335,Z1335⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨Z2787,(R (R Z7469 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R (R Z4703 u112 112) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z6510,Z2235,Z2235⟩⟩,⟨⟨Z191,Z3614,Z191,Z191⟩,⟨Z1001,(R Z5027 u126 126),Z1001,Z1001⟩,⟨Z1754,(R (R Z5600 u96 96) u103 103),Z1754,Z1754⟩,⟨(R u109 Z2364 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1167,(R Z5160 u112 112),Z1167,Z1167⟩,⟨Z1861,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2586 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z556,(R Z4352 u112 112),Z556,Z556⟩,⟨Z1358,(R (R Z5305 u112 112) u126 126),Z1358,Z1358⟩,⟨(R u8 Z2039 8),Z6074,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7495,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,(R (R Z4934 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1506 29),(R Z5482 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2257,(R (R Z6764 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z255,Z3651,Z255,Z255⟩,⟨Z1025,Z5061,Z1025,Z1025⟩,⟨Z1789,(R (R Z5635 u60 60) u124 124),Z1789,Z1789⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z478,Z3856,Z478,Z478⟩,⟨(R Z1198 u88 88),(R Z5197 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2651 u56 56),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z580,(R (R Z4457 u60 60) u124 124),Z580,Z580⟩,⟨Z1389,(R Z5355 u103 103),Z1389,Z1389⟩,⟨Z2133,Z6150,Z2133,Z2133⟩,⟨Z2952,(R Z7639 u88 88),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R (R Z4963 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),Z6807,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3725,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1076 93),(R Z5091 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z5675 u112 112),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z7149,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z502,(R (R Z4112 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1287 93),(R Z5230 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R (R (R (R Z5835 u60 60) u103 103) u124 124) u126 126),Z1957,Z1957⟩,⟨Z2734,(R (R Z7450 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z611,(R (R (R Z4543 u60 60) u96 96) u124 124),Z611,Z611⟩,⟨Z1413,(R Z5385 u112 112),Z1413,Z1413⟩,⟨Z2174,(R (R Z6318 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u127 Z3037 127),Z7706,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R Z4655 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5429 u126 126),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2210,Z6426,Z2210,Z2210⟩⟩,⟨⟨(R u8 Z160 8),Z3566,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z989,(R Z5003 u96 96),Z989,Z989⟩,⟨Z1712,(R (R Z5561 u103 103) u112 112),Z1712,Z1712⟩,⟨(R u45 Z2330 45),Z6860,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3771,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1142 u88 88),(R (R Z5140 u96 96) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1849,(R (R Z5723 u96 96) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z541,(R (R Z4304 u60 60) u124 124),Z541,Z541⟩,⟨Z1344,(R Z5280 u112 112),Z1344,Z1344⟩,⟨Z1989,Z6030,Z1989,Z1989⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7474 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z4906,Z776,Z776⟩,⟨(R u93 Z1490 93),(R Z5457 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,Z6546,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1005,(R (R Z5034 u103 103) u126 126),Z1005,Z1005⟩,⟨Z1759,(R (R Z5606 u96 96) u126 126),Z1759,Z1759⟩,⟨(R u45 Z2384 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3821,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1172,(R Z5166 u103 103),Z1172,Z1172⟩,⟨Z1865,(R Z5762 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,(R Z4363 u126 126),Z561,Z561⟩,⟨Z1363,Z5317,Z1363,Z1363⟩,⟨(R Z2051 u56 56),Z6094,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2878 120),Z7519,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4946,Z921,Z921⟩,⟨(R u29 Z1510 29),(R Z5489 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2268 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z3675,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1035,(R Z5065 u103 103),Z1035,Z1035⟩,⟨(R Z1812 u103 103),(R (R (R Z5644 u60 60) u112 112) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2493 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨Z1206,(R Z5206 u126 126),Z1206,Z1206⟩,⟨Z1936,(R Z5800 u126 126),Z1936,Z1936⟩,⟨(R u120 Z2660 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4494 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1395,(R Z5361 u126 126),Z1395,Z1395⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨Z2965,(R Z7661 u88 88),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z955,(R Z4971 u103 103),Z955,Z955⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5533 u96 96),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2302 45),(R Z6826 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1091,(R (R Z5099 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1829,(R Z5681 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2518 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z506,Z4137,Z506,Z506⟩,⟨Z1304,(R Z5239 u103 103),Z1304,Z1304⟩,⟨Z1963,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1963,Z1963⟩,⟨Z2752,(R (R Z7455 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z615,(R (R Z4579 u60 60) u124 124),Z615,Z615⟩,⟨Z1419,(R (R Z5392 u103 103) u112 112),Z1419,Z1419⟩,⟨Z2180,(R (R Z6334 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u127 Z3044 127),Z7733,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,(R Z4667 u126 126),Z722,Z722⟩,⟨(R u29 Z1472 29),Z5436,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2220,(R Z6450 u88 88),Z2220,Z2220⟩⟩,⟨⟨Z177,Z3581,Z177,Z177⟩,⟨Z993,(R (R Z5010 u96 96) u126 126),Z993,Z993⟩,⟨Z1735,(R Z5572 u112 112),Z1735,Z1735⟩,⟨(R u45 Z2334 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3794,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1146,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1146,Z1146⟩,⟨Z1853,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z4320,Z545,Z545⟩,⟨Z1349,(R (R Z5287 u103 103) u112 112),Z1349,Z1349⟩,⟨Z1999,(R (R Z6042 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7480 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4918 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5462 u96 96) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2243,Z6586,Z2243,Z2243⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1009,(R (R Z5044 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1763,Z5619,Z1763,Z1763⟩,⟨(R u45 Z2397 45),Z6983,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,⟨Z1190,(R Z5173 u112 112),Z1190,Z1190⟩,⟨Z1869,Z5768,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,(R Z4404 u112 112),Z565,Z565⟩,⟨Z1377,(R Z5329 u96 96),Z1377,Z1377⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7572 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z4952,Z925,Z925⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5496 u60 60) u124 124),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2283,(R (R Z6786 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z282,Z3684,Z282,Z282⟩,⟨Z1039,(R Z5071 u126 126),Z1039,Z1039⟩,⟨(R Z1817 u103 103),(R (R Z5655 u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2502 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z492,Z3877,Z492,Z492⟩,⟨(R u8 Z1213 8),(R Z5214 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1946,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1946,Z1946⟩,⟨Z2670,(R (R Z7441 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z594,(R Z4507 u126 126),Z594,Z594⟩,⟨Z1404,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1404,Z1404⟩,⟨Z2158,Z6238,Z2158,Z2158⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7675 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z962,Z4982,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5537 u96 96) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),Z6832,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3741,Z320,Z320⟩,⟨Z1102,(R Z5110 u112 112),Z1102,Z1102⟩,⟨Z1833,(R Z5693 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z510,Z4194,Z510,Z510⟩,⟨Z1311,(R (R Z5255 u60 60) u124 124),Z1311,Z1311⟩,⟨Z1968,(R Z5907 u88 88),Z1968,Z1968⟩,⟨(R u120 Z2763 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4602 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,(R (R Z5400 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2185,(R (R Z6343 u16 16) u80 80),Z2185,Z2185⟩,⟨(R Z3180 u64 64),Z7748,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u127 Z3244 127) 128),Z7779,(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4615 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1442,Z1442⟩,⟨Z2193,Z6366,Z2193,Z2193⟩⟩,⟨⟨Z139,Z3533,Z139,Z139⟩,⟨Z979,(R Z4989 u126 126),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5548 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),Z6841,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3761,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1114,(R (R Z5124 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1838,(R (R Z5709 u96 96) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z522,Z4219,Z522,Z522⟩,⟨Z1327,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1327,Z1327⟩,⟨Z1973,(R Z5982 u88 88),Z1973,Z1973⟩,⟨(R u120 Z2776 120),(R (R Z7465 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4699 u60 60) u112 112) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),Z5447,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,(R Z6470 u88 88),Z2230,Z2230⟩⟩,⟨⟨(R Z188 u72 72),Z3594,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z998,Z5023,Z998,Z998⟩,⟨Z1751,(R Z5590 u103 103),Z1751,Z1751⟩,⟨(R u45 Z2339 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3810,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1155,(R Z5155 u126 126),Z1155,Z1155⟩,⟨Z1858,(R (R Z5738 u96 96) u112 112),Z1858,Z1858⟩,⟨(R u49 Z2577 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z551,(R Z4340 u103 103),Z551,Z551⟩,⟨Z1355,(R Z5298 u112 112),Z1355,Z1355⟩,⟨(R u8 Z2034 8),Z6062,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2867 120),(R Z7489 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨(R u29 Z1503 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2251,Z6720,Z2251,Z2251⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨Z1019,Z5057,Z1019,Z1019⟩,⟨Z1785,(R Z5626 u103 103),Z1785,Z1785⟩,⟨(R Z2456 u64 64),Z7011,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z472,Z3850,Z472,Z472⟩,⟨(R Z1195 u88 88),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z574,Z4443,Z574,Z574⟩,⟨Z1384,(R Z5347 u112 112),Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z6138,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z7635 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,(R Z4958 u103 103),Z932,Z932⟩,⟨(R u29 Z1564 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6795,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨(R u29 Z1057 29),(R (R Z5085 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,(R Z5667 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z7110 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,(R Z4104 u112 112),Z499,Z499⟩,⟨Z1278,(R Z5220 u126 126),Z1278,Z1278⟩,⟨Z1951,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,(R (R Z4536 u96 96) u112 112),Z605,Z605⟩,⟨Z1410,(R Z5377 u112 112),Z1410,Z1410⟩,⟨Z2170,(R (R Z6310 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2999,Z7697,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R Z3263 u125 125) 127),Z7820,(R u1 Z16 1)⟩,⟨(R Z695 u16 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5423 u103 103),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2204,Z6410,Z2204,Z2204⟩⟩,⟨⟨(R u8 Z148 8),Z3553,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z985,(R Z4997 u112 112),Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5557 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3765,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1138,(R (R Z5135 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1846,(R (R Z5717 u96 96) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z533,(R (R Z4244 u60 60) u124 124),Z533,Z533⟩,⟨Z1336,(R (R Z5274 u60 60) u124 124),Z1336,Z1336⟩,⟨Z1983,Z5998,Z1983,Z1983⟩,⟨Z2803,(R (R Z7470 u16 16) u80 80),Z2803,Z2803⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R Z772 u80 80),(R (R Z4704 u112 112) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5452 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z6534,Z2236,Z2236⟩⟩,⟨⟨(R Z192 u72 72),Z3615,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1002,(R Z5030 u103 103),Z1002,Z1002⟩,⟨Z1755,(R Z5602 u96 96),Z1755,Z1755⟩,⟨(R (R Z2381 u112 112) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1169,(R (R Z5162 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1862,(R (R (R (R Z5750 u60 60) u96 96) u124 124) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z557,(R (R Z4357 u60 60) u124 124),Z557,Z557⟩,⟨Z1359,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1359,Z1359⟩,⟨(R u8 Z2043 8),Z6078,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2872 120),(R Z7501 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z4935 u126 126),Z907,Z907⟩,⟨(R u29 Z1507 29),(R (R Z5483 u103 103) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2260,(R (R Z6779 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z256,Z3656,Z256,Z256⟩,⟨Z1029,(R Z5062 u96 96),Z1029,Z1029⟩,⟨Z1791,(R Z5636 u126 126),Z1791,Z1791⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨(R Z1199 u88 88),Z5198,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5794 u103 103) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2652 u60 60),(R (R Z7434 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z581,(R (R Z4459 u60 60) u124 124),Z581,Z581⟩,⟨Z1390,Z5357,Z1390,Z1390⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨Z2953,(R Z7640 u88 88),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R Z4964 u126 126),Z941,Z941⟩,⟨(R u93 Z1591 93),(R Z5527 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),Z6811,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3726,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,(R (R Z5677 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2513 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,⟨(R u93 Z1292 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R (R Z5840 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2742,(R (R Z7451 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1414,(R (R Z5387 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2176,(R (R Z6321 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u127 Z3038 127),Z7709,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R Z4656 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5432 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2211,Z6430,Z2211,Z2211⟩⟩,⟨⟨Z165,Z3572,Z165,Z165⟩,⟨Z990,(R (R Z5004 u96 96) u103 103),Z990,Z990⟩,⟨Z1723,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3773,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1143 u88 88),(R Z5141 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1850,(R (R Z5725 u96 96) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z542,Z4314,Z542,Z542⟩,⟨Z1346,(R (R Z5282 u60 60) u124 124),Z1346,Z1346⟩,⟨Z1990,Z6034,Z1990,Z1990⟩,⟨(R Z2810 u56 56),(R (R Z7475 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3366,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4908,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R Z5458 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,Z6550,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1006,(R Z5037 u112 112),Z1006,Z1006⟩,⟨Z1760,(R Z5612 u112 112),Z1760,Z1760⟩,⟨(R u45 Z2386 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1173,(R (R Z5167 u103 103) u112 112),Z1173,Z1173⟩,⟨Z1866,(R (R Z5763 u103 103) u112 112),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z4384,Z562,Z562⟩,⟨Z1368,(R Z5322 u112 112),Z1368,Z1368⟩,⟨(R u120 Z2068 120),Z6102,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7546,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R Z4947 u112 112),Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2270,(R (R Z6783 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u8 Z263 8),Z3677,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1036 u88 88),Z5066,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1813 u103 103),(R (R Z5645 u112 112) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2495 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,⟨(R u8 Z1207 8),Z5208,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1937,(R Z5802 u112 112),Z1937,Z1937⟩,⟨(R u120 Z2661 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4496 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1396,(R Z5363 u96 96),Z1396,Z1396⟩,⟨Z2152,(R Z6186 u88 88),Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z7662 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z958,(R Z4974 u112 112),Z958,Z958⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5534 u96 96) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2303 45),Z6829,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3737,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1095,(R Z5100 u126 126),Z1095,Z1095⟩,⟨Z1830,(R (R Z5682 u103 103) u112 112),Z1830,Z1830⟩,⟨(R u113 Z2521 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z507,Z4156,Z507,Z507⟩,⟨Z1307,(R (R Z5244 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1965,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1965,Z1965⟩,⟨Z2754,(R (R Z7456 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4580 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1421,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1421,Z1421⟩,⟨Z2182,(R (R Z6337 u16 16) u80 80),Z2182,Z2182⟩,⟨(R Z3049 u124 124),Z7734,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,(R (R Z4683 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1473 29),(R Z5438 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,(R Z6454 u88 88),Z2223,Z2223⟩⟩,⟨⟨Z181,Z3582,Z181,Z181⟩,⟨Z994,(R Z5016 u112 112),Z994,Z994⟩,⟨Z1736,(R (R Z5574 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u45 Z2335 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3795,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1147 u88 88),(R (R Z5146 u96 96) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R (R Z5730 u96 96) u103 103) u126 126),Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,(R Z4327 u96 96),Z546,Z546⟩,⟨Z1350,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1350,Z1350⟩,⟨Z2001,Z6046,Z2001,Z2001⟩,⟨(R u120 Z2820 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4919 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5468 u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2244,Z6614,Z2244,Z2244⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1010,(R Z5045 u126 126),Z1010,Z1010⟩,⟨Z1765,(R Z5620 u112 112),Z1765,Z1765⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6984,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z465,Z3842,Z465,Z465⟩,⟨Z1191,(R (R Z5175 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1870,(R (R Z5771 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,(R (R Z4410 u60 60) u124 124),Z567,Z567⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z6118,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),Z7582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨Z1553,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1553,Z1553⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z6787 u16 16) u80 80),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨Z283,Z3688,Z283,Z283⟩,⟨(R Z1040 u88 88),Z5073,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,(R Z5656 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2505 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,⟨(R u8 Z1215 8),Z5215,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1947,(R Z5817 u103 103),Z1947,Z1947⟩,⟨(R u120 Z2673 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z595,(R Z4515 u96 96),Z595,Z595⟩,⟨Z1406,Z5373,Z1406,Z1406⟩,⟨Z2159,(R (R Z6294 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z2994 u124 124) u126 126),Z7688,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R Z4983 u103 103),Z967,Z967⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5539 u60 60) u96 96) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6833,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨Z1106,(R (R Z5112 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1834,(R (R Z5695 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2525 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z511,Z4195,Z511,Z511⟩,⟨Z1317,(R Z5259 u96 96),Z1317,Z1317⟩,⟨Z1969,Z5935,Z1969,Z1969⟩,⟨(R u120 Z2764 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4603 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,(R Z5403 u112 112),Z1430,Z1430⟩,⟨Z2186,Z6350,Z2186,Z2186⟩,⟨(R Z3181 u64 64),Z7751,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u127 Z3245 127) 128),Z7797,(R u1 Z9 1)⟩,⟨Z671,(R Z4616 u126 126),Z671,Z671⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨Z2197,Z6378,Z2197,Z2197⟩⟩,⟨⟨Z141,Z3536,Z141,Z141⟩,⟨Z980,(R Z4991 u96 96),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2321 109),Z6842,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3762,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1116,(R Z5125 u126 126),Z1116,Z1116⟩,⟨Z1839,(R (R Z5712 u96 96) u112 112),Z1839,Z1839⟩,⟨(R u49 Z2530 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z525,(R Z4222 u103 103),Z525,Z525⟩,⟨Z1329,(R (R Z5266 u96 96) u126 126),Z1329,Z1329⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨Z2779,(R (R Z7466 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z767,(R (R (R Z4700 u60 60) u112 112) u124 124),Z767,Z767⟩,⟨(R u29 Z1483 29),Z5448,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2231,(R Z6474 u88 88),Z2231,Z2231⟩⟩,⟨⟨(R Z189 u72 72),Z3595,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z999,(R Z5024 u112 112),Z999,Z999⟩,⟨Z1752,(R Z5593 u112 112),Z1752,Z1752⟩,⟨(R u109 Z2360 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3811,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1158,(R Z5157 u103 103),Z1158,Z1158⟩,⟨Z1859,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z554,Z4343,Z554,Z554⟩,⟨Z1356,(R (R Z5300 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2035,Z6066,Z2035,Z2035⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7490,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R Z4929 u103 103),Z894,Z894⟩,⟨(R u29 Z1504 29),(R Z5479 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2253,(R (R Z6733 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z1023,Z5058,Z1023,Z1023⟩,⟨Z1786,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1786,Z1786⟩,⟨(R Z2457 u16 16),Z7039,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨(R Z1196 u88 88),Z5193,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1894,(R Z5790 u103 103),Z1894,Z1894⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z575,(R Z4451 u112 112),Z575,Z575⟩,⟨Z1385,(R (R Z5349 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z6142,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R Z7637 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,Z4960,Z933,Z933⟩,⟨(R u29 Z1565 29),(R Z5521 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6799,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3716,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1065,(R Z5086 u126 126),Z1065,Z1065⟩,⟨Z1823,(R (R Z5669 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2510 113),(R Z7115 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z500,(R (R Z4109 u60 60) u124 124),Z500,Z500⟩,⟨(R u93 Z1281 93),(R Z5224 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z1954,Z1954⟩,⟨(R u113 Z2720 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,(R (R (R Z4541 u60 60) u96 96) u124 124),Z606,Z606⟩,⟨Z1411,(R (R Z5379 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2171,(R (R Z6313 u16 16) u80 80),Z2171,Z2171⟩,⟨(R (R Z3020 u60 60) u63 63),Z7699,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R (R (R Z4640 u60 60) u103 103) u124 124),Z696,Z696⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5426 u112 112),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2207,Z6414,Z2207,Z2207⟩⟩,⟨⟨(R u8 Z158 8),Z3555,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z986,(R (R Z4999 u60 60) u124 124),Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6856,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z356 8),Z3767,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1139,(R Z5136 u126 126),Z1139,Z1139⟩,⟨Z1847,(R (R Z5720 u96 96) u112 112),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,(R Z4247 u126 126),Z536,Z536⟩,⟨Z1341,(R Z5277 u103 103),Z1341,Z1341⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨Z2806,(R (R Z7471 u16 16) u80 80),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5455 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z6538,Z2237,Z2237⟩⟩,⟨⟨(R Z193 u72 72),Z3616,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1003,(R (R Z5031 u103 103) u112 112),Z1003,Z1003⟩,⟨Z1756,(R (R Z5603 u96 96) u112 112),Z1756,Z1756⟩,⟨Z2382,(R (R Z6941 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1170,(R Z5163 u126 126),Z1170,Z1170⟩,⟨Z1863,(R (R Z5758 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z559,(R (R Z4359 u60 60) u124 124),Z559,Z559⟩,⟨Z1360,Z5313,Z1360,Z1360⟩,⟨(R u8 Z2045 8),Z6082,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7506 u88 88),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z4942,Z908,Z908⟩,⟨(R u29 Z1508 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2266 u60 60),(R (R Z6780 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u8 Z258 8),Z3661,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1030,Z5063,Z1030,Z1030⟩,⟨Z1799,(R Z5638 u112 112),Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7071 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨Z1203,(R Z5203 u112 112),Z1203,Z1203⟩,⟨Z1924,(R Z5797 u112 112),Z1924,Z1924⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7435 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z585,(R (R Z4460 u60 60) u124 124),Z585,Z585⟩,⟨Z1391,(R Z5358 u112 112),Z1391,Z1391⟩,⟨Z2145,(R (R Z6173 u16 16) u80 80),Z2145,Z2145⟩,⟨Z2963,(R Z7641 u88 88),Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z113,Z3495,Z113,Z113⟩,⟨Z953,Z4967,Z953,Z953⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5529 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2300 45),Z6812,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z298,Z3729,Z298,Z298⟩,⟨(R u93 Z1082 93),(R Z5094 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,(R Z5678 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2514 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨(R u93 Z1293 93),(R Z5236 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1961,Z1961⟩,⟨Z2743,(R (R Z7453 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4547 u96 96) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1416,(R Z5388 u126 126),Z1416,Z1416⟩,⟨Z2177,(R (R Z6326 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u127 Z3042 127),Z7715,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),(R (R Z4663 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,Z6434,Z2212,Z2212⟩⟩,⟨⟨Z175,Z3574,Z175,Z175⟩,⟨Z991,(R (R Z5007 u96 96) u112 112),Z991,Z991⟩,⟨Z1733,(R (R Z5564 u103 103) u126 126),Z1733,Z1733⟩,⟨(R u45 Z2332 45),Z6866,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3774,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1144 u88 88),(R Z5142 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1851,(R (R Z5726 u96 96) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z4316,Z543,Z543⟩,⟨Z1347,(R Z5283 u126 126),Z1347,Z1347⟩,⟨Z1994,Z6038,Z1994,Z1994⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7476 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4912,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z6570,Z2241,Z2241⟩⟩,⟨⟨Z218,Z3620,Z218,Z218⟩,⟨Z1007,(R (R Z5039 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1761,(R (R Z5614 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u45 Z2393 45),(R Z6971 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,⟨Z1186,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1186,Z1186⟩,⟨Z1867,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z4388,Z563,Z563⟩,⟨Z1370,(R (R Z5324 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6106,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7567 u88 88),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z87,Z87⟩,⟨Z923,(R (R Z4949 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1532 93),(R Z5492 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2272,(R (R Z6784 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z267,Z3680,Z267,Z267⟩,⟨(R Z1037 u88 88),(R Z5068 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1814 u103 103),(R (R (R Z5650 u60 60) u124 124) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2496 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z489,Z3875,Z489,Z489⟩,⟨(R u8 Z1209 8),(R Z5211 u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1940,(R (R Z5804 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u120 Z2666 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4503 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1401,(R Z5367 u96 96),Z1401,Z1401⟩,⟨Z2156,Z6194,Z2156,Z2156⟩,⟨Z2982,(R Z7664 u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z959,(R (R Z4976 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1627 u16 16),(R Z5535 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2306 45),Z6830,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3738,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1096,Z5103,Z1096,Z1096⟩,⟨Z1831,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1831,Z1831⟩,⟨Z2522,(R (R Z7194 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z508,(R (R Z4179 u60 60) u124 124),Z508,Z508⟩,⟨Z1309,(R Z5245 u126 126),Z1309,Z1309⟩,⟨Z1966,(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),Z1966,Z1966⟩,⟨(R Z2755 u56 56),(R (R Z7457 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4583 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1424,(R (R Z5395 u103 103) u126 126),Z1424,Z1424⟩,⟨Z2183,(R (R Z6341 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7735,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z4684 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,(R Z6458 u88 88),Z2224,Z2224⟩⟩,⟨⟨Z182,Z3585,Z182,Z182⟩,⟨Z995,(R (R Z5018 u60 60) u124 124),Z995,Z995⟩,⟨Z1737,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1737,Z1737⟩,⟨(R u45 Z2336 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z372 8),Z3797,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1148,(R Z5149 u103 103),Z1148,Z1148⟩,⟨Z1855,(R (R Z5733 u96 96) u112 112),Z1855,Z1855⟩,⟨Z2574,(R (R Z7403 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z547,Z4334,Z547,Z547⟩,⟨Z1351,(R (R Z5290 u103 103) u126 126),Z1351,Z1351⟩,⟨Z2002,Z6050,Z2002,Z2002⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7483 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R (R Z5470 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2246,Z6654,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1014,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1014,Z1014⟩,⟨Z1770,(R (R Z5622 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u109 Z2421 109),Z6985,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z466,Z3843,Z466,Z466⟩,⟨Z1192,(R Z5176 u126 126),Z1192,Z1192⟩,⟨Z1871,(R (R Z5776 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,(R (R Z4412 u60 60) u124 124),Z568,Z568⟩,⟨Z1381,(R Z5332 u103 103),Z1381,Z1381⟩,⟨(R u109 Z2110 109),(R Z6122 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2902 49),Z7612,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,Z4954,Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z5501 u112 112) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2290 u112 112),(R (R Z6790 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨Z290,Z3694,Z290,Z290⟩,⟨(R Z1041 u88 88),Z5074,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1819,(R (R Z5658 u96 96) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2506 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,⟨(R u8 Z1218 8),Z5216,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1948,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1948,Z1948⟩,⟨(R Z2678 u124 124),(R (R Z7444 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z599,(R Z4519 u96 96),Z599,Z599⟩,⟨Z1407,(R Z5374 u103 103),Z1407,Z1407⟩,⟨Z2161,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2161,Z2161⟩,⟨(R (R Z2995 u124 124) u126 126),Z7689,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,Z4984,Z968,Z968⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5540 u96 96) u126 126),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),Z6836,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z1107,Z5115,Z1107,Z1107⟩,⟨Z1835,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2526 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z512,Z4196,Z512,Z512⟩,⟨Z1321,(R (R Z5260 u96 96) u103 103),Z1321,Z1321⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨Z2770,(R (R Z7462 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4604 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1437 u60 60),(R (R Z5405 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2187,(R Z6354 u88 88),Z2187,Z2187⟩,⟨(R Z3182 u64 64),Z7769,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33077 ok33077)
