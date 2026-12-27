import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 84122707067016) (lf 1144019866924638272) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 7896107275837910876200) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1107994370387132486) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7822239241346715402292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 127552744914956) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080497675) (lf 900809545336029200) (lf 2080497675) (lf 2080497675)) (node (lf 7315234853) (lf 6715389545532692463640) (lf 7315234853) (lf 7315234853)) (node (lf 7449747531) (lf 1071941932593037320) (lf 7449747531) (lf 7449747531)) (node (lf 1675403390463279156) (lf 9445624760937472376854) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 86321931657349) (lf 783718705078321192) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 9371765730346996776988) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 13153894427) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953199) (lf 882795692824231972) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606868) (lf 14362632278) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 1099005862830047336) (lf 942187) (lf 942187))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 8264925050528321617936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 9529917454) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1062934733606715404) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 11140792358) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 900827139401121836) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 6346436652957855711262) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 16509788278) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105537) (lf 9445624769733565399078) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 999886538786652302) (lf 6198790635077291409424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 109962706092076) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 9127526408) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 7046766629) (lf 8265006115321614434320) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 9371900858127027437632) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 9445615749340171108366) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 756694358065217564) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154485265) (lf 6420178592157042720796) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 878301994975412276) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772715033) (lf 7822284265248361283614) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 882796796832153638) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 1044942872669519940) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 7084252365015470014480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1044909887320686600) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246859) (lf 3539327) (lf 10537246859) (lf 10537246859)) (node (lf 127554691563656) (lf 6715317487938654404632) (lf 127554691563656) (lf 127554691563656)) (node (lf 1925323) (lf 139653010145376) (lf 1925323) (lf 1925323)) (node (lf 140203773452463) (lf 9445669795834234535956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 783715955963707422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181884648) (lf 15570108504) (lf 17181884648) (lf 17181884648))) (node (node (lf 7896026205551422750854) (lf 12215148598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 6641611585233067819048) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 135250333057080) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 1153035862406791248) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 10268885128) (lf 963880284506996808) (lf 10268885128) (lf 10268885128)) (node (lf 12685058221) (lf 117659019165736) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976316444752) (lf 1071971070926241872) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 7822284277342989189172) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 9445471633052583362572) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 954842291477438480) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 9371720692151699734552) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747471) (lf 698136016963354636) (lf 7449747471) (lf 7449747471)) (node (lf 2007283) (lf 91270471270436) (lf 2007283) (lf 2007283))) (node (node (lf 117108257235077) (lf 954870334661230632) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 105563585773596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 13288562758) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061708849987774) (lf 1044925280483475492) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 86321998758028) (lf 1144031961552699459) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341855) (lf 7822239236948668891180) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9076428662987640897544) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782949) (lf 7084360451406527102992) (lf 2751782949) (lf 2751782949)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 9530179598) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 864774695835664408) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 7896071238244798824472) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 698139315632504846) (lf 15101206673) (lf 15101206673)) (node (lf 69826975031351) (lf 135251071254566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238247673863) (lf 11543273516) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802505322647) (lf 7822194193255813709854) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 90170355810340) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 1071947978161979430) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 9371900847131911159852) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 9445471630853560107016) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 7896107262643771342864) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639370194860933164) (lf 82473304375316) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114358941237384) (lf 900827138327379996) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362444841) (lf 7822131141761518780444) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610181) (lf 10403086356) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 114362497499206) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782161559) (lf 954862087988478004) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 9371846796239801221150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 1153029265337024580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 2617434119) (lf 2617434119)) (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 9371810776238875213870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 9445831918823750402056) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 734172510832263184) (lf 95118293082253) (lf 95118293082253)) (node (lf 7181017131) (lf 85772107743256) (lf 7181017131) (lf 7181017131)) (node (lf 13624713357) (lf 698140414741495816) (lf 13624713357) (lf 13624713357)) (node (lf 139654017663150) (lf 108861718052886) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004497941) (lf 900806791725080606) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 6715398554930970476572) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 891797948437413910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985325) (lf 17180917848) (lf 17248985325) (lf 17248985325))) (node (node (lf 48929945346069) (lf 900825489529700416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 7895990182247599030312) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 1044942876092203076) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 1153051255569743960) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 221203) (lf 1144024269602144328) (lf 221203) (lf 221203)) (node (lf 1548461) (lf 7822203208151649861676) (lf 1548461) (lf 1548461)) (node (lf 17181712606) (lf 127553751547992) (lf 17181712606) (lf 17181712606))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005338443943) (lf 7379472327789397770256) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1152998479011446796) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 10939924496) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674276) (lf 7895990173451506008088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054918) (lf 738675560435449868) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007269) (lf 11006574628) (lf 2007269) (lf 2007269))) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 7896161312436369653788) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 1007704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70927023611969) (lf 1107975676206186532) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3178809) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541159) (lf 9371756716550672252944) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745221) (lf 139650191573046) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 135249460641806) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140957193) (lf 954846689523949592) (lf 1140957193) (lf 1140957193)) (node (lf 855780147877691534) (lf 109961363914776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 113039213249465437307715638) (lf 13959299128) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 47832446984211) (lf 864786796906020910) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161174) (lf 7822203200455068467230) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210438467608) (lf 90168208588836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 1153029265336860728) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 83572547584016) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 139649520484396) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9445615746041636225032) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402149) (lf 117657408552976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 117661166649416) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941733) (lf 107762072190996) (lf 1941733) (lf 1941733))) (node (node (lf 3422740499) (lf 963859940924637212) (lf 3422740499) (lf 3422740499)) (node (lf 1369119578441187344) (lf 6420223628153316507676) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 102762974726248130400632900) (lf 882790749048438804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001717) (lf 134153707094086) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488007) (lf 12080930868) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 9371909846634584522782) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 1107976778201088038) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 9445669823322025230406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 125905424130181) (lf 7822131135164449013776) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369576645) (lf 9371846805035894243374) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246853) (lf 774708755769425936) (lf 10537246853) (lf 10537246853)) (node (lf 11745452171) (lf 7822131139562495524888) (lf 11745452171) (lf 11745452171)) (node (lf 15906513037) (lf 747682759421771784) (lf 15906513037) (lf 15906513037)) (node (lf 7986896979) (lf 6125057705276382412822) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801187861) (lf 1008893184392585246) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1071941933532561430) (lf 48934106587159) (lf 48934106587159)) (node (lf 17181802684) (lf 135255903092846) (lf 17181802684) (lf 17181802684))) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 7084369471799921393704) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321375) (lf 1107993270875504708) (lf 15101321375) (lf 15101321375)) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 6715425585324827770924) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 140747891277912) (lf 827459) (lf 827459))) (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 6051198666989325418510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 734172511369134104) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1062952877763625100) (lf 98966247473176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 891797947766325260) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 135250937036836) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309074) (lf 878301994438541356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 16375832692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 91265371144230) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 17046986878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 9127264264) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 9371846814931498893376) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 747675609374965774) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 10201096216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 117657945423896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 936833944174329870) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 17180917816) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421443301523) (lf 11678277678) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 130849266401336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9445624753240890982408) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3408255) (lf 86321394720907) (lf 86321394720907)) (node (lf 127554691580068) (lf 5829873772398985314328) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044949476249747592) (lf 123159530176596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735147) (lf 130851816718356) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 9371702679952213475356) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 1044920335634071572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999134952) (lf 127557308317776) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7895918115861830975622) (lf 864791188510081078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 6641602578033813061672) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 114359611818040) (lf 6510338135) (lf 6510338135)) (node (lf 3490067) (lf 1153030364848652358) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 6346436645261274316816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295801989) (lf 117659421818926) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 9395699724) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 819734301515366416) (lf 1171471) (lf 1171471)) (node (lf 3020251149) (lf 7379454317788934766616) (lf 3020251149) (lf 3020251149)) (node (lf 129756332376204) (lf 936833943771676680) (lf 129756332376204) (lf 129756332376204)) (node (lf 16309182643) (lf 747680007421476886) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235091) (lf 1144001175226966046) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 7084369465202851627036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003799) (lf 11006861348) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634747998) (lf 7305658340891777351716) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 7896071247040891846696) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621446814) (lf 1044943975603830854) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 84122707067016) (lf 954873085252239432) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559213) (lf 109962437656616) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695256) (lf 114359611883600) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7305658333200028598407) (lf 3211609) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 7895963147455695224848) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 100067638165556) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 134149814779916) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497671) (lf 900799095143686160) (lf 2080497671) (lf 2080497671)) (node (lf 7315234829) (lf 7084324427007554584600) (lf 7315234829) (lf 7315234829)) (node (lf 5436432399) (lf 1098963530357309448) (lf 5436432399) (lf 5436432399)) (node (lf 1675403390463148084) (lf 9445669796933746163734) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 99516339658901) (lf 878297596123529256) (lf 99516339658901) (lf 99516339658901)) (node (lf 846776247694688404) (lf 7379562406379015110684) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038389123694614) (lf 13154607172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773386943) (lf 9445615761434799013924) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 14362001475) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 9371756731943835041836) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 1108013062084804712) (lf 876611) (lf 876611))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 95667175669776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 105565330604086) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 107761669537806) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 878300893584719896) (lf 1187857) (lf 1187857)) (node (lf 7449468943) (lf 9371765728147973521432) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791027728) (lf 1071941932861472780) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 954857684640227372) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424633159703) (lf 7084306415907579953182) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 17181139072) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 9445669805729839185958) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459926) (lf 6346364587667236257808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601592) (lf 9371846803936382615596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603))) (node (node (lf 80396297311661228071944203) (lf 3211639) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833158153) (lf 105562780467216) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 8265105220901695832128) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 1044913185855569934) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724123619464) (lf 774708756574732316) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461225) (lf 6641539521041959993372) (lf 4362461225) (lf 4362461225)) (node (lf 8929188018558074372242) (lf 1098963530759962638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 134153572876356) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 864790095440904244) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 105563719991326) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 1062957271447437380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 7822122127965194256400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1062924286098604040) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 734170311808974864) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 7084252369413516525592) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 698134917183275016) (lf 1663115) (lf 1663115)) (node (lf 139654017663206) (lf 1153002877057957908) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 810737553727979550) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154714497220) (lf 747682760361295894) (lf 134154714497220) (lf 134154714497220)) (node (lf 17181868264) (lf 15972810840) (lf 17181868264) (lf 17181868264))) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 7084333443002902364200) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 891820488761327684) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 9445831958406169002064) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 548871) (lf 548871)) (node (lf 10268868744) (lf 13422362691) (lf 10268868744) (lf 10268868744)) (node (lf 12685058205) (lf 123156577386536) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 1098992668690514000) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 6641602564839673528336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 105565196386356) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 9445480640251838119948) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 963859940119330832) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 6715398552731947221016) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698375) (lf 698139315498287116) (lf 7449698375) (lf 7449698375)) (node (lf 16443662517) (lf 11006312484) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 963877533915988008) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 9371810766343270563868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 13959913552) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708313116862) (lf 1062939679261392932) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 103364630364308) (lf 1144031966183538774) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174565) (lf 7379508356586416799760) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 9371900852629469298742) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257833) (lf 129751902421006) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973577) (lf 878307490654584856) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085524113) (lf 698140415144149006) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386390102) (lf 140748629475366) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 882795697320525860) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1098969576328855590) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 117659287601196) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 9445480638052814864392) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 109960827043856) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035269) (lf 139650862661696) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941739) (lf 90169885884436) (lf 1941739) (lf 1941739))) (node (node (lf 114358941221000) (lf 954852741669879836) (lf 114358941221000) (lf 114358941221000)) (node (lf 3020234769) (lf 86871887822876) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 738675560972320788) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 13288276038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 954862082686738484) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617518104) (lf 116558836432926) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728667) (lf 1062940781927301158) (lf 1728667) (lf 1728667)) (node (lf 3457291) (lf 9445831951809099235396) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764917767) (lf 3277139) (lf 4764917767) (lf 4764917767)) (node (lf 95119098552453) (lf 6420178585559972954128) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 7822320302841473335342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 5460875833932270125068) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537279629) (lf 756694357259911184) (lf 10537279629) (lf 10537279629)) (node (lf 11745468587) (lf 9371648634557661675544) (lf 11745468587) (lf 11745468587)) (node (lf 15906463885) (lf 10402988040) (lf 15906463885) (lf 15906463885)) (node (lf 139654017630382) (lf 10067050518) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190542357) (lf 954849988058832926) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154714382484) (lf 936833944711200790) (lf 134154714382484) (lf 134154714382484)) (node (lf 17181868268) (lf 135255500439656) (lf 17181868268) (lf 17181868268))) (node (node (lf 31337759301641) (lf 900825483422752832) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 95668786282536) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 1062957274601717828) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1108016358136594520) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 221195) (lf 963886874261880899) (lf 221195) (lf 221195)) (node (lf 1548445) (lf 8264925065921484406828) (lf 1548445) (lf 1548445)) (node (lf 17181712592) (lf 130849266401307) (lf 17181712592) (lf 17181712592))) (node (node (lf 79791760605869320014209030) (lf 3539291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 7822194185559232315408) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 9445795892225754628108) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 9664225296) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062944631225090188) (lf 95667712540696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423588385046542) (lf 747682759690207244) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007253) (lf 127554355527716) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 783720904101576748) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796951) (lf 8265096193911231774748) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 15570526312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105599) (lf 1153011673150980132) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 7822284272944942678060) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9445408580458776805384) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 2751782921) (lf 7379517363785671557136) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 140747018862606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 9371846792941266337816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7718215763) (lf 85221681070094) (lf 7718215763) (lf 7718215763)) (node (lf 17114783987) (lf 720952) (lf 17114783987) (lf 17114783987))) (node (node (lf 30238650327047) (lf 864786790463569966) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107986125593821334) (lf 95668115193886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210304249880) (lf 1044925283906158628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326211) (lf 1044943972181000248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 9371630615761105649680) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7822230230848925761582) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7674737322161552801800) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747652) (lf 139651399532616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676909) (lf 108861583835156) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 963877533110681628) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 6641584557038233780252) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 891797948303196180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896681) (lf 135253218738246) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532423) (lf 12080144436) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1153012774474874918) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 1044943972181147718) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 8264852992934283558928) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 7896161322331974303790) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 9445408582657800060940) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988677) (lf 783715955024183312) (lf 11610988677) (lf 11610988677)) (node (lf 15772016811) (lf 86871619387416) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 85221278416904) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 738672806019235862) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 1107970730551590934) (lf 65426915254343) (lf 65426915254343)) (node (lf 16376496316) (lf 135256305746036) (lf 16376496316) (lf 16376496316))) (node (node (lf 48929945329673) (lf 963875879145463872) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 7379517376979811090472) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1153029267149291588) (lf 17114587351) (lf 17114587351)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 140746079297624) (lf 827427) (lf 827427))) (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9445408583757311688718) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 878294296514854936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1433647) (lf 9371756720948718764056) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 936833944040112140) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 140748495257636) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 864785697394393132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 9371909845535072895004) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 16375570548) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 882796792335859750) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 17046683715) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 9371810775139363586092) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 107761266884616) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 9371765723749927010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 7896161332227578953792) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 78071231610894) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 13087473688) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 9371909843336049639448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 85221681332238) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 108864805060676) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834835) (lf 11677491246) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 7822239229252087496734) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 1098968479434702884) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 891820484265033796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 6420169578360718196752) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 936823495189987336) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 6198808653873847435288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 139652204838996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735143) (lf 134150351650836) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1071941933398343700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753999134952) (lf 130855843250256) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7896026205551489900690) (lf 900819985864613942) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94905178124558540946620442) (lf 7084324435803647606824) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 10402594872) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 9445831952908610863174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 6420223621556246741008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9371909855430677545006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 108861046964236) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 864780748316999696) (lf 25840603766799) (lf 25840603766799)) (node (lf 24741897609229) (lf 7895963151853741735960) (lf 24741897609229) (lf 24741897609229)) (node (lf 129755929673868) (lf 85221278679048) (lf 129755929673868) (lf 129755929673868)) (node (lf 1108019665060905138) (lf 8560036930209727168534) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626131) (lf 1144021518340046878) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 7379517370382741323804) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 11141341222) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 747687704002871332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 105564391079976) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1062958374113345606) (lf 1843297) (lf 1843297)) (lf 3473695))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 10268885140) (lf 963880282359513160) (lf 10268885140) (lf 10268885140)) (node (lf 12953559197) (lf 7896161319033439420456) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695248) (lf 1044949473161969744) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 92368640737296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 9371765743541136310324) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 135249326424076) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154370575) (lf 900827137522073616) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747527) (lf 1107970729612066824) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 1071939182068957206) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525703317) (lf 819747494782369827) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675319574692) (lf 7822284264148849655836) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 13154345028) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061708850118878) (lf 8560181053094384680996) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335435) (lf 3195187) (lf 1335435) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 14362894422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 1108016360619688046) (lf 942147) (lf 942147))) (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 9371729694952907980816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 9371810780636921724982) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059530792) (lf 108861181181966) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1107970729880502284) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260727) (lf 130853024677926) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650343447) (lf 954870334929666092) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7379454321087469649950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 17180917883) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 1044926379995103270) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459918) (lf 6420151563962208682000) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953567420) (lf 7896161321232462676012) (lf 12953567420) (lf 12953567420)) (node (lf 8929278100447367282850) (lf 135249057988616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999397) (lf 9371810759746200797200) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 117660629778496) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1071934784022446094) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 810737553593761820) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3154452497) (lf 7084261378811794538524) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 1107970730014720014) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 135253084520516) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834823) (lf 864790088998453300) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 9371810767442782191646) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 936839992360697894) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 1071964470836396100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1543626759) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 85771570872336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910847266882) (lf 8265006131814288850990) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 1071931485487562760) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 684626312694005776) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485291) (lf 7822122132363240767512) (lf 3154485291) (lf 3154485291)) (node (lf 14027415749) (lf 698136016694919176) (lf 14027415749) (lf 14027415749)) (node (lf 1144045712696983726) (lf 90170020102166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 819741998096760862) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 85222217941014) (lf 117112082825364) (lf 117112082825364)) (node (lf 1040507) (lf 16375513176) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 7379481348182792060968) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 936856485035114564) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 1071984262045827160) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 1548469) (lf 139649252048936) (lf 1548469) (lf 1548469)) (node (lf 140752589668560) (lf 1107999867945271376) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 6715389541134645952528) (lf 100617059377319) (lf 100617059377319)) (node (lf 963880284776317062) (lf 9371810779537410097204) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1062926485121859596) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 963849490866397200) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698319) (lf 698140415009931276) (lf 7449698319) (lf 7449698319)) (node (lf 16443662549) (lf 108862657576996) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 1008898681950724136) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 109961632350236) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 720923) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148553160883421374) (lf 1071946878650351652) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103364630364300) (lf 15033172003) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3260777) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 7822230214356251344912) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 130851414065166) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898505) (lf 900809545872900120) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746023) (lf 105563317338136) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329702032) (lf 10403037198) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086116386390070) (lf 13153894456) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30238650327059) (lf 810743601377476654) (lf 30238650327059) (lf 30238650327059)) (node (lf 855784546461073558) (lf 9371720695450234617886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287234073) (lf 891802896575283236) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 1153012772662607910) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 7379382255796850196496) (lf 352291) (lf 352291)) (node (lf 17181450430) (lf 9371909854331165917228) (lf 17181450430) (lf 17181450430)) (node (lf 7047258149) (lf 1152996279987929096) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740152582155) (lf 3449251) (lf 24740152582155) (lf 24740152582155)) (node (lf 57728185999369) (lf 116557896908816) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 116561655005256) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 91269397528596) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 954848888547205148) (lf 1204243) (lf 1204243)) (node (lf 4362444817) (lf 9371657643955939688476) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610133) (lf 747682760227078164) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 127556637229126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 954870335466537012) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710483300376) (lf 9371900839435329765406) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 936857580050448454) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 7084261372214724771856) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 7896107279136445759534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 756683906732064784) (lf 11611021453) (lf 11611021453)) (node (lf 11611234443) (lf 6420178589958019465240) (lf 11611234443) (lf 11611234443)) (node (lf 15906513093) (lf 9127813128) (lf 15906513093) (lf 15906513093)) (node (lf 1144045712696983726) (lf 134150485868566) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 963857187447791646) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 7822203199355556839452) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 85222218203158) (lf 1761367) (lf 1761367)) (node (lf 140753864851644) (lf 135255768875116) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48929945346057) (lf 900827140743299136) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 7822230227550390878248) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1071964473856475204) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 1153052355081388120) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 963886881576763476) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 130852286480472) (lf 843877) (lf 843877))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9445831921022773657612) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 13087408144) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 9371729699350954491928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054862) (lf 85221546852364) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007221) (lf 130852890460196) (lf 2007221) (lf 2007221))) (node (node (lf 6641530511650192507012) (lf 810742501865848876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 116558702215196) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 15838961772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067233) (lf 9003083054849314373668) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 1144037459110920259) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7896071249239915102252) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 90169080578056) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 7046766631) (lf 7822239221555506102288) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 738668410120208398) (lf 15638012073) (lf 15638012073))) (node (node (lf 5435957261) (lf 963859940656201752) (lf 5435957261) (lf 5435957261)) (node (lf 1071952929991475342) (lf 116558433779736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933395) (lf 882790748645785614) (lf 5704933395) (lf 5704933395)) (node (lf 16577880279) (lf 16375513144) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447049751) (lf 900815593925050414) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 9371729702649489375262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 1062939682415673380) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 127550328864824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 5829873768000938803216) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 891787498916200456) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104447385737) (lf 9371954874934276915216) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 117661971955796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941677) (lf 114359142055956) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 1008892084880957468) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7084306414808068325404) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 936833944576983060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001705) (lf 140750776959046) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 139648580960286) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 107762541953080) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 1062958370959065158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 86871082516496) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 116559910174766) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567))) (node (node (lf 11611119757) (lf 878297594512916496) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 9371657641756916432920) (lf 1417261) (lf 1417261)) (node (lf 129756332376260) (lf 882790748243132424) (lf 129756332376260) (lf 129756332376260)) (node (lf 16443662547) (lf 8560027923010472411158) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 8264952078723155656732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1153006726825377814) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 140753863966836) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846101) (lf 1008911876090257472) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 7896026211044618059816) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 936857584546742342) (lf 14967038111) (lf 14967038111)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 1144030862041055299) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 7822230229749414133804) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1062977065811017832) (lf 942183) (lf 942183))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 7822203192758487072784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 139650057355316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 90169483231246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206245908618) (lf 774708756306296856) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7449468971) (lf 7084369463003828371480) (lf 7449468971) (lf 7449468971)) (node (lf 5436416017) (lf 85221547114508) (lf 5436416017) (lf 5436416017)) (node (lf 16443547861) (lf 11140530214) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 900814494413422636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 16509747227) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358772929) (lf 9445615762534310641702) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 122606218043535) (lf 17047249022) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 7822320301741961707564) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 108860778528776) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3195253) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825541157) (lf 7379562399781945344016) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745161) (lf 8265096213702441074752) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1071934784022183950) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 1143997876692082712) (lf 114908697059469) (lf 114908697059469)) (node (lf 3154485289) (lf 123155503644696) (lf 3154485289) (lf 3154485289)) (node (lf 14295916691) (lf 1044920335231418382) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 114362363281476) (lf 17114783927) (lf 17114783927))) (node (node (lf 118207768879251) (lf 13087653934) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 1153011674963247140) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 9445624786226239815748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 29140078338053) (lf 6641530507245635469328) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731940491) (lf 3473791) (lf 9731940491) (lf 9731940491)) (node (lf 1044928033423917192) (lf 6346382606463792283672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 135249863294996) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 1144000075715338268) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 10403102742) (lf 134704470319301) (lf 134704470319301)) (node (lf 17181884660) (lf 135253889826896) (lf 17181884660) (lf 17181884660))) (node (node (lf 7896026202252887867526) (lf 954870335600754742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 7379472340983537303592) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 127553751547960) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 1044949469739286608) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 6641584550441164013584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 114358605185036) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080514063) (lf 864770297789153296) (lf 2080514063) (lf 2080514063)) (node (lf 4094009381) (lf 92369177608216) (lf 4094009381) (lf 4094009381)) (node (lf 129756332327052) (lf 1044920334828765192) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007157) (lf 1044917583901818902) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 774711505823563816) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 7822239228152575868956) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1269816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457138711704186097745982) (lf 891802890870915108) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573028832560971784) (lf 13087801408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 9371810772940340330536) (lf 4094074909) (lf 4094074909)) (node (lf 70925010280529) (lf 1071965573368102982) (lf 70925010280529) (lf 70925010280529)) (lf 3490079))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 90119) (lf 90119)) (node (lf 84122707067016) (lf 963880277192015939) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581245) (lf 116559507521576) (lf 1581245) (lf 1581245)) (node (lf 12987084341976450662480) (lf 1062963871671484496) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 22541666230281) (lf 3293529) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 9371702673355143708688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127007083520135) (lf 7379562419573154644020) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 140746884644876) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 954852740864573456) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238057828838834188) (lf 94568200896536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436399631) (lf 1153006725885853704) (lf 5436399631) (lf 5436399631)) (node (lf 1675403389523623988) (lf 1153003976569585686) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 99516071190661) (lf 900812295390167080) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574676) (lf 7896071240443822080028) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 13288824902) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 9445624768634053771300) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 1144031964036055126) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 7379517379178834346028) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 6715425569931664982032) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 109963377180726) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353596925313064) (lf 114358739402766) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1140973581) (lf 864780748853870616) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 7822284261949826400280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399313) (lf 1153006726154289164) (lf 14027399313) (lf 14027399313)) (node (lf 69826975162423) (lf 134151559610406) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47830836387863) (lf 11544059948) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 92369580261406) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 747687708499165220) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 1062940778773020710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 6641512492847125954576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 116559775957036) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 140746616209416) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 3825541129) (lf 7822320286348798918672) (lf 3825541129) (lf 3825541129)) (node (lf 114912455614601) (lf 9371909865326282195008) (lf 114912455614601) (lf 114912455614601)) (node (lf 200118431989860) (lf 1152999578523074574) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 936828446616682632) (lf 864776894858919964) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362461201) (lf 7379409283991684235292) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610195) (lf 1153006726288506894) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421687) (lf 140750642741316) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118207768879239) (lf 900818886352986164) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638497305) (lf 109961766567966) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 91269867700262) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 1098986069003272260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 9371648630159615164432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868501719538221060) (lf 105564793733166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 1152996279988191240) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940485) (lf 878285499884830736) (lf 9731940485) (lf 9731940485)) (node (lf 3020251147) (lf 7895909108658213191704) (lf 3020251147) (lf 3020251147)) (node (lf 15906463941) (lf 698139315229851656) (lf 15906463941) (lf 15906463941)) (node (lf 131407344877742) (lf 10066788374) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 864777994370547742) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 9371720694350722990108) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154714497172) (lf 882790749182656534) (lf 134154714497172) (lf 134154714497172)) (node (lf 1007731) (lf 16509747288) (lf 1007731) (lf 1007731))) (node (node (lf 31337759301653) (lf 1144014369366499382) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 7822203205952626606120) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 107762542116932) (lf 1040479) (lf 1040479)) (node (lf 3522841) (lf 1099008059235991640) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1144024264971190339) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 7084333445201925619756) (lf 12684992669) (lf 12684992669)) (node (lf 15101313232) (lf 1153035864219058256) (lf 15101313232) (lf 15101313232))) (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196615) (lf 7084324422609508073488) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035937878814244998) (lf 7896107282434980642868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1071933684510818316) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 1008885487811190800) (lf 96216999387271) (lf 96216999387271)) (node (lf 846771849111306380) (lf 7822203197156533583896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 10403020812) (lf 7449665551) (lf 7449665551)) (node (lf 16443662517) (lf 114360215797796) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 11275624488) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 9371846795140289593372) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1269848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105473) (lf 1098968476817227812) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 15033720928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 9371765739143089799212) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 9445399573259522048008) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 98965710602256) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 134149948997646) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 954852741401444376) (lf 5435957263) (lf 5435957263)) (node (lf 131403384938639) (lf 9371810764144247308312) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 13288128568) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836371475) (lf 878301994572759086) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 7084333437505344225310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691760790363645214744) (lf 90170356072484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 107758045659192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 7822104113566684741648) (lf 417827) (lf 417827)) (node (lf 17181450428) (lf 123156845821996) (lf 17181450428) (lf 17181450428)) (node (lf 7852630117) (lf 882780299661443080) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 92919941079177) (lf 9371900831738748370960) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 9371900862525073948744) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 9932570644) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 954870333855924252) (lf 1543675923) (lf 1543675923)) (node (lf 4362412049) (lf 6346436651858344083484) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 85222083723284) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 130855172161606) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 963877534721294388) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 117658348077086) (lf 516157) (lf 516157)) (node (lf 122059885199514) (lf 1098969578946330662) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195149) (lf 8560226107782356140102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 7379409277394614468624) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295834821) (lf 109962840309806) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 639588118806249484) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 878294295977984016) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 14027366541) (lf 738675560167014408) (lf 14027366541) (lf 14027366541)) (node (lf 7986913395) (lf 135249997512726) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 963877533244899358) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1044920335768289302) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181868220) (lf 140753327095916) (lf 17181868220) (lf 17181868220))) (node (node (lf 48932092846103) (lf 954868679756505152) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 98967321215016) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1098986071620747332) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 1153055653616320600) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 9371729710346070769708) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 135250333057112) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 127004935774343) (lf 9371720687753653223440) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453701) (lf 9371900851529957670964) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 81373390077966) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 1143993478645571600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 882790748511567884) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443547861) (lf 134151425392676) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822122132367603810436) (lf 878300894926897196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 9371900838335818137628) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 15973179502) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067201) (lf 891803990382542886) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 8265006130714777223212) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 8264961079325340647440) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 8781388847497343172622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957257) (lf 963853888912908312) (lf 5435957257) (lf 5435957257)) (node (lf 1071961176664260750) (lf 9371900836136794882072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 891797947900542990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 16509747256) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 11677319203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1062939680268189732) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 129749620555832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92919873962120) (lf 139647641436176) (lf 92919873962120) (lf 92919873962120)) (node (lf 1044945627757707400) (lf 9371909876321398472788) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 9932832788) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 92369446043676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974708232082422267924) (lf 85222083985428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248985321) (lf 13959364688) (lf 17248985321) (lf 17248985321))) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007679) (lf 6420241649148895789096) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 108862053597240) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 1071965570348023878) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 9371657637358869921808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674949) (lf 9371900848231422787630) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 6641584554839210524696) (lf 3020251173) (lf 3020251173)) (node (lf 114362766885004) (lf 891797947497889800) (lf 114362766885004) (lf 114362766885004)) (node (lf 16443662515) (lf 747680005273993238) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 98966515908636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 11007123492) (lf 65426915254295) (lf 65426915254295)) (node (lf 70927023792239) (lf 140753998184566) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 48932092846089) (lf 12885426211) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 100066832859176) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 108862053744710) (lf 17114587295) (lf 17114587295)) (lf 3408159)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 10478020865789331144716) (lf 1144030866671910996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 7896017206044386557996) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 1071984265065775208) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707362447522) (lf 7895990169053459496976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 7822284278442500816950) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760168) (lf 91268994875406) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 783713206245908614) (lf 878296495538143256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3154436111) (lf 7822239225953552613400) (lf 3154436111) (lf 3154436111)) (node (lf 6510223377) (lf 1044920335097200652) (lf 6510223377) (lf 6510223377)) (node (lf 16443547829) (lf 107763280150566) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 900814488306475052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633258007) (lf 139648446742556) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603545) (lf 16510050422) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105569) (lf 8560181054193896308774) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 855771350710796430) (lf 5756068777307456864272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 2751766537) (lf 7822284257551779889168) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614661) (lf 116561118134336) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 882783598196326414) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 1144021517937393688) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362461229) (lf 139648178307096) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 13154058308) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301511) (lf 819754099167117364) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 91269867438118) (lf 679963) (lf 679963)) (node (lf 3178761) (lf 9445669822222513602628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 55528894341157) (lf 6715317483540607893520) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 9371765740242601426990) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9445669789237164769288) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 127554691580040) (lf 6641530511643681980440) (lf 127554691580040) (lf 127554691580040)) (node (lf 614411) (lf 139652339056726) (lf 614411) (lf 614411)) (node (lf 140203773485231) (lf 140747421515796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 1144021518205829148) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 10067337238) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510779624) (lf 140751448047696) (lf 16510779624) (lf 16510779624))) (node (node (lf 7896026205551489900678) (lf 1008906378532118582) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 94569274638376) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 130852286480440) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 1098992666073038928) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7084306408210998558736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839069255) (lf 139649654702126) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 9395961868) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 3154255887) (lf 3154255887)) (node (lf 3020201997) (lf 9371702677753190219800) (lf 3020201997) (lf 3020201997)) (node (lf 5436432455) (lf 1062934733338279944) (lf 5436432455) (lf 5436432455)) (node (lf 1675403390463279188) (lf 9445615753738217619478) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117110136283283) (lf 878296496611885096) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 100066027552796) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 1007672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457101795695841518534718) (lf 90165859516452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84122774184073) (lf 1144019869408149568) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095537232) (lf 1098987171132375110) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p34019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d431b802ca2cf0c6c08d516588aa0e8c89e9155228f451c43045858b0a173a8b1c6bd0dc645863998644a2bf018c8a6515d9082232a87ec89511910a8e12982a28007000c0db40958d0243f2049c093000202528adc6bd0dcd45663f587f6a1cf439c4285157806e436a8aac24b0d060a2a876c24b03d60e5c8768092a2a70c7c1445151863604828a7c04d2179453622a867f0ae612028a5c8a90d41452621e85f7048522c64588816a28f225440a51459e4622a28a1c3210511436e22986550a9211aa2cbc45d0986436a2cac5950b86165a830c08120c1450629c85928cd31bcc3348644a27f152c23546eb88b61baa899c3a3226522c642088b10d3d44f633f857b090144ee04887c7912a1f1a1dac69300ea12421d9c3b307ca0ed2863c249218d44ce1259132a273005400881d6a26f00440ec513584960adc14490eb012144ce33b80690515122e22e848aa26301ec247438d84de064c1c4c38d07be0e22897c20f0eca1774214877b1ffe08d2896c5ed0c1d413e040904ea257070c2fa8592a25310dc3c441df83be3b3c0f98f3283bf07c40fb8ed683b7077c00e81daa1271cf4849512784a2013c13b5125a24a3b5c79981e71dd544968928ecf03de3b22892c1f503d23b9a891c1550329448601180e12021206645d8818a23f19d4351511d8cda09fa2afc55f0b9d446e06280f6a1870db4861511988660eb288bc641005944560aa81d8a22721044584265849200ec1828264a22305540cd510f83220e1a886c0c50235442e062811682bb085c0ae85cea2131e94309510791c220fe1ed884d107d44161d288db105b2334416422d842a08b2881c53b0df522f646888bca203031408c47818f021b8a87fc25505da00b287ec399051543ee2168444a1f3007c32250f788aa01b424050f5900e230645c88c0a1e70d641f850f187c60fbc18750ef84a61a4432250ed851643ae08f87be9c5304d409b8e28a1d3023c401c80321cf23443e04821918a2082872c6a10512438e08f88a8a1c3023c86fc85b119e1efa86ec01d00460462439c8cd10e5436e025847aa1b3226430150d787f2110a234c45308d143564008f23919e216a789d0d51e460aa478950d585820ad478450d38b9a13da868c24904c9433e03880b8a19b0cc437350cb88a6192c2568468a1931f4440250c786d6193401f8266a18b192c25886a2a187092c0348397051243061e4880d119e20c285fc7210edd42f60aa8196a177070c2fa8246a17317dc21e878aa01b10d480650b788de13da85ac5f30e961e22859c20f0842069411a50b1841e10940828236a15f1e6c3c450ad8e3a1c3432250ab913e22844244243842e090a853c5ef214d42a63898772a14f1e74218878aa14b1604227c7b70ff1067e3b787710de6198c3224199833200540cf444d889e0f7422650a3804600742fa81188f571f043d4c00f0f561ea2249c07f0925428639987890b861bea84fc6050efa427646a8896a137226c3f2c8cd0fc9124e22e858d0d26124a84cc43b0f19425e33082d10d6d42563268264a12710dc3c350918aba173a847c6710d4942361b083f0a1170d641d7508980aa066a843d07d1065221646788a88f5f1ebc44285ae906b22e441a508588b6094402b802c915b22b42d75083898241e283fd07f0d451f6e46887daa10335042e7507fa0fa22aa42bc89510ad41f64688802a0f7131483cc68920e9202e029838103351ed63da880a8193086c06448ad915a41de45c8884891b1174246507588ba123a839c68f20d71a5c199506188ba41aa3dec7ff0c0a1ef445147f5a0c21fd2838c6d7066d41be289900b8f721fea433d00b10cd41b635e86e2a0d71a5c24750698d2a0a8a152c2530549419e292860ea0cb0bac19b5063881e08aa432c86520c3235c44b505f831e05f4016505d82f20624016505b88ba124a82cc45d0d2e124a82bc4050895415642987d1918a1f42825c2152095414e46b8864916b231445a482b8f7a20aa828c8d110a1413e34b82a2a09b225c43bc8d710ed21fe3f588988f731ee4433487b914221fa3dbc7b710f520be43f88a1105d40d610a9034a0971014116504990ae225440450478806408a822c6b509b5410e2d7904190a22344441503f905223343f6503d8386082281dc6a32073214446888aaa06f085c10d8118a06b104c11650338d1a1b8a818c2eb066518ce31986390dc540be314862b0dc540b62018444a0570edc814c3eb0675409e078822ca04b095412b83f0a0470bac18a502195960d34620501f88221b543b9501d908a1fae46987eaa03709a4204830e82bb0574121482791a6209a80cc45f08c2173a482c905120200b280bc35506ed40562988580a0270d64175840907e1060e20581831fe9404611682290816066a807c18b0415403610b81c104851bae334847a8dd3200408fc8cf1019047637486310dd5006e08e801b023d212e3de884aa01722ec46e5009813a0714104481d9176207240dc8d71035401e0aa802c848b085c12250058a72159a801c8432003235c3fa4fff91be1ff645087fc91ab235c46a4ffd880211127fdc8d511ae210a7fcc21501ea1fc6207822c8f771eec3f84ff78bb61812115c215030a08aa7fac21504553fce10685d307f208827f8c20f0bbe106c11a4609816a082a303c4e109e916d630485b50c0d) (ReplayFast.packedGroup 6 0x99a90dc075099202ea90cc07522f92fd61d9839717e9485e2058ff4a42b010c32692138d424846455920fa0a211a2906c64d0d4546b6021846b04ce15148d650e38cee438a905c67705760a22904c0610576467a903c5750cfe0e6c42851df823e48148aa802323bd4816341806d023e459c14442a5865e1a44152503982aa40e488a48d3865e234a901c43507614676035919ca4031c2432248558dde436c397886d10a93bce2ba8ef2a3ff180c4128898a3fb1a54150510386c2440a8fdc7550c2547e6217844aa3ef1c6c2b150558d0a456a820c651018200f418180d720aa11a2778c5751de1119e2d9904108cd454e8a98e9ca3eb18cc3a751f38fd63fca8f8c3e10459454e8a991f11d39216e034885aa3e301d4787850920b61a3c78a51ef82ae0eda871d0e3230547b682891eb91561a928f4c43d0bee09128f3c8a9223d479635e8668a3c722bc35251e1a0a222ac86251df871e07728eec6490d45476e01e90caa3b3195423551d7835612025d2caf91802069c5d251d58c9622928e9c31f051147461ee83b6a39f10147fa51cd885e08fa8a2d1450d49472e1698073017547262b285c909ed21a62e2860e8d4f21a442946a58d4e18543525153a2a63c3a8e3c5610dd5471603a848c919b01d446651c385a61a2c35b51c18bee091a8dfc4e3019146c66d685cea05710cc81551ab8cb61ada871d0e322ed466e8bb864b008222ac828846aa307019c18f8677051145de32586a0a2e71a3c248516f85f20d9c3d651658ec61bcc3b051538a0e3c3289ec37f0ac544d621983aea1db036401650e58be2091284ac7a5089940ee01e864b2076432a808c7990c253ade28385051d6d235e2e1856691a71a4415048d18c8e1a7a467c697092123363448490918f07a48b948c580c244d245dc2b721d922e610a9010914b19dc87248a18c8e45ba44fc677235522560369176912701748cd468187321a02448c06122a5186e034861a8cd3116c334488f80da4592446c4552279222e03691829113092484a4221841a088211bc20f046d098e124826284c3092413042678492099a111c20d044508961068224843f083410f446588a61192233c45308cd11b6229846c8473083c11c4235841e08d2119c20f04650a16125828489031154240428984960a22143c24b050d1dfe3b2877e8ef71d943bd47798eca1de23bec7650ef9213625891b08fff21343ff47f3909a1fca3f3c84d0fcd1f5e42687d69073228441c41539142054a420c8a1113d1ece42087b28f9321043e447b1912a1ec2430c89510c11f4e44a87d2818722ec0614829919a20a2412c8d310491eb646987ac9077235c41d47d991721f62436c8b9118d21a6462886886af23441ab47cf91a21f3a3d3c8cf0f4d189e45286268b83224c2e0486b911a170241ec88f0b8120ee44485c0907322442e048259116170229bc86d0a6d1f66435853687b720f41ed47cb90760f6a3d6c83907b50d5e412835682a71f640a940c38f96030a007c7ad001d1e9e3d3800e8f631ec400747b38f66003a8aac06d22a90ed622e83b4a2bf129c8af513188ba44c288ec251223909963298264a177085c85d50b18bd242c2863c2c5218d40b6216902ca12f1a2c84b47f1842a1fc20b0c21902c10a8612982a0853f094c14f4229842a08a2117c215045d09fe128827e84fb094413e427984a209e213dc25104f50a76129829c89231174248436384ae0d8a2a1c4610a8509de12882768483085c1204247842e091a11fc217047d41a603e9068a3171a4c8c550b5886e42d28dec3eb07ce0eba8ddc1b9005940e6084802c863312c481c428b8cee092c8d3828a86270c4c1f08318a373058c10251b7898641d28dad0db208216ca8d9c07520b544fe258913ea363010489f50e5856a43928d7c075110b1a3c83a480d8cea2034442911ea02710cc80951ad86ca066a8b7c2c90d41216e15c916e901b092c22a880d10b60a2c240838f0ada07728d5c2b50d494396125832121c946a6324869ca2bb17cc84c50398082431481c913ea13f177484f47e3a2ba1f8a8d3d0e30d4541a612983ab20d1469644c887191a621c289fc4530c9644fa8cec45523394166040905888d7114c23551a384960a2a8b7c24b0cee45ba8d0c125011d467e01981f3012146762ba8480a287092c8a1519b8cee454a8ccc07b20b5465e32591958ce21a828c9c131011d1e0635e8780a2271f2488986a0a323444c3e4518fa1ce0242453d0eb011516162c48584902f205c3138841114d4636344849520e9462e22e807f0b1a12428bdc689091f117403a848e8d030adc030868122f5462616384410795461e34286b69167234445947d5919e1f528b5c3030ca245aa8c2c023024120de46b883707b51f863f088b90f89454e12582b322a545de2ba8455056e1a0c8bb9183872e4552428c45303ea21428c0c047017145fe35a80b8a2fb117434484c9091d413e129904ea2f70254377872f22ba205a464c7430765221e0ff80bc9107011c05b48518a9601042d78883110e234444a8851119211ac30b872ea2db01b48b651798e86165223dc45b08f545de8a38480a2eb17242e2858ea2e701042a5814f08d606dc42787dd919e1f728b8c39b0e5d186e30d861522df0e5c14550fd90c243f4397516da29a451c04ac24b012945ae35d86c8a2d3)) (q (ReplayFast.packedGroup 6 0x4fc81b4cff8432086c6908cff005a09446da82ff1a7d372e3ab87889a7f0f8c1f78315134d33fe1f183ef062a4e6c6e58d210436085c22d845d1bd637ec01e868300da33fc6da82ff0cb20aa48688d3f100133fe6e5845d1bf601b4341845b1bd600f4316821b042e09ec1538e071c3a0b5467f8131093a023c3df8d3f823e474c14491511a7d381e1538dcb08ba37ec22d8deb007a126c325939d1c0e4e8642b84689c0f01b4341821b042e205445791830512492c69f831b1c0e4e7e09f8116a73b1a6c16f539b8b9a086410d8253005a116c27d507f858241fa9ccc7570ee54e5e1808d10a72b048c81b53938436085c04983a10246046468450bf881a42fa9c8c69701024a0a9c7c28d05bd4e360c58206a71719943318562a71317d43a181d50b251b0636085cea70f09541298330a70b174c9735383a06a01349a05381839a074c016537f8bba1d9410685d310494d4629c85648e3f0e049a8470f8e1e1c7c322537d886a17d40ea8242a6f717642ee8cc6a6f3136c26a868920b54dde2e99358a6eb10d40e0823ea6e717d40e18240a6e3144c43ec7b910f94dbe2fa81c304854db621a81d1047d4dae2e9935910fe180a9b4c51f0bb6174c9ac936790fe18129b2c0fd0a3e08dc9b1c7f50b691f5e3eb88a2a6c303c4117535f8b9217142c9535d846e4d6e3fa8602a6b30ffc0688222978b17742ef8bc4a6af1e7c389935588261dba9a9c5310b3e1552980c3e107ba0a3c98053518cd609fa9a7c28f05ad4d3621d83398e7617cc3c4433586720f9c19a534b830a08a29a4c28d07654d1e14691bd06654d160759034a6871e7c309534188263fd299fc413206a13c43b8533d81d608a299dc4310f3a4ca20b0c54102c111263d08448a673011c05d533784b60dca11cc5eb08521ca411c53358f3a4cc214ec07905394cce21485eb0ef94cc62f78610a65f10c43cb8448a65b199c13d442d885a3ff2995c2f706e54ca62008448847306d43bf8fff04710c1e0658306a0e303e483853278cce09e2992c73d0f114c8e33586670ee54c86075904aa63f101c87d531d88261dc21ecc41304550dd61ec82f706e94c6e0b18552a6331e7c96e53178532446243dc41d0ef5160643d8580a62b1e8422640e5834246e206dc0e501b600b2989c359070d4c46332847aa61f1c8c0d083b2a61b0a4c1d6530b8316159a984c5ef0f2a1842983c82d0ff14c1646a877ca60714f40b05301821e0cc243ac7f310e94bfe1348384a5fb14e42c852fb81d240d297cc5290c2521a643484f8a5ef062c1c352f580f200b2979c0ed062947d634691f4a5e310ac22251078eca1ca41aa91068897101c22552ef88521dec7ff8236a5db1a4c245486790ce1442975c6dd0ef94ba62f481b508fe41bc11c52e782d2088228ac77d10ce1452972c3eb06214b8e29c8562a5c30f9c18852df83223fd296ec7150edd4b6e41c88dea5b31c4c3b75107a20e1dfa225c42d08954b5e394877aa5ab1e9430852d38c22170c2b152d18bda1842967c111066d40be817918690f721ec46f52cd8cd609e213bc05304ed4b2e0d0872307614b261468330a57b1e9495e52c78f4a4afa962cc150dba3142961c7b90a254b063308278a57f10ac95ec40708914aee03f848ca57310ac22452b780c2129c341809121be120295ac659248d4ace0ff9114a08707d42a58041208611aa958c661009209ea957c2bd248d4ab646684c9039202f2466c4c911991f2e92d836d210d0e8602e812b01150e760f892451006024a17ec04324b6412486d41b1849211543e087bf20fa047c79190d122aa120417e82f707420e740d887cb0f52137c061500780ee401a955c68305114aa6923813121d14a9e3e38092a54b01e4152518580ee46140f052a382b20652950c035026243a493c529f8262024a94ec67724194a6e04787c7115e447a94cc07b11094a5e34292958cc21ada8c7c03703ee463c86d51d98a9e4762469c07911a54a4e33b86a2a18b19dc8625291806612cc918528f89761a92946c36b04c149b6336926ca517200c13351ad8cb246b2944c5f504894a1e168827ca50b11041e652838cda015c564528180a619ac1c0827ca4ff21e42be527d811e1f1c4579176a4f7193488f52798c9a491a93bd1e3012549d604791e38f8e478a939c675095200d4938c64d24d546563269194a4df444c8d0c03100ba4682936c05708f549ae889808ea4d307dc04952678cb248c2932c0572451471e02a91c6a4c7195c923522985a248a28a1c67d2285498617f80d6a4bf0204841525d8cfa224292dc36d24b549463449250a4b7195c13352598cb211a292bc4e10d8549561ac83b0a10f421c1e44bf387660e5c5f95253811e43ac1445251898a44c2927c6890d6d493603e9228a4971284350524980de04ec0629204a48f00ec17f90d0a48b01041b58266a48701a41cb91a2a48321cc435523f8cd609f290ed21d115548f61ac8433076148ee0c59004a47306f40b0523785aa01240399228a46b1a5c8db523380861964918836b10b21ed413352318a9611aa917c2c1096248aa916c677242948ae32c90d1209211aa83fd07f111148a6345866115930a8c150827d202609ea537cac9149a069c53752278cda09ea912c1e90f5f46742ba87af10bd488e0248276a443193483f521fa0fa22ac34f521da0fa) (ReplayFast.packedGroup 6 0x12742598df6a3c7378c2538de6936f001c8f189b724f213b424a8885275e4f4625e84b51bcd4ebe67b849b19e949e68f1927919f212dc67d5279a0d6478a90fd21f096a12ec6f2521f99f212b467a506b897a12ec70149b7a3c612544db93d1097a12a468e921f1c2a41ac1658daf1a760bfc93c93c1275d487e16585cd0b8e172c8d88dfd0c9a49e4338921ea7a326dc6718d0119de19c432682c1243e49e24dbd1e30432086c84289b719ea12c467d49b7843608648428251092a0b2c25a84a91a2e378c22e802d136e41ae1f783e90436085c090906b226126de0298d51026200c46f683ef042a0fa419b8d350182017419189bb17d62dbc4db826f18aa059c0b487a90f82022a9e7c50f1a69478e8f18d8ea79b04840a153cb80ba34ea9e4c11f11254f1e09b81311a354f160988d0ea4e7018c93953c3825604c468453bb829640da9dcc68d0f014ece3c486e2a7630b0493c529b88e600b28f1c21904364a6c8f18ce319ea421467782c124f241f4455821b0432421467782c10d49478e16591e31a2e1a9416588af0f8e4a7c9c9c1f71ba9478e1658219042a086c84291e31a22193401a86a5115622bc83e87c704ce4e4c1b281e303da07cc6868d0b23d7015489151e38596478c93c907d23d5478e10d8219210a0b2c8f1929f03ee36a2712ce250d221a346e84e259c4a1a546e653a180c6120294dcd7d0c96086410a82c927421a8c18c88ab115e414483e87c72536338c673803d256a11ac86d8cef0a8a340c029838103394e8616491eb0cee19d416482190436414483e884d0d4a22bc3e3929b19c633dc6788ce7256a094c677805308ba00b294dc03703ee4a7c9c9526f8d7a43ba88bc219043618fc88b516980c60b0c8b4526b856e45a60fb80909bff086410d91689b971ccc6e586fa9b6b0fbc1f4821b042e1a14345833302411f863f081b69ab31c4c2b34cff9006022a1c5c38b04c9001e6ca8cff0b9a4ec40034d4b8182049c06b4007800e33aa690cd870936364a411c49b223d001e0038d0e903f018c10d821702420cbc68980d385661a0c9d24007904633fc0178131000e348440f806301a6059469e93ab06360cbc6e482b30d060a249d2880f093a41f46f4826500ae36ca0b2c0630c8e0b2c254929a81a7018c22a8131060600bc0608d4b1b6a37a402b80551b66356412482bf04ca200440288090f4e1f443e380d302ca022a6dac131093a41026a5c647059612a433a926e903f00bc6ff8131060637e4165926b0f82207c1a8831b1b6a01546a993ab1a6e352c1d0526b8c8e173410c85c70b96086c828907d04ca46c48428de3096a11a26ffc5cd0d1e41d425f84fa983b478c8d0438b90121f1c94f40078b9a13e493582bf0ca6491c40487c7104633fc017821b042e41ec00392a92342018c0308d372766370a003c007057e194c92388090f8e04c4017838b00c61274253808b1bce01546ab81f11bb50e2e1f1830307de0c546ff825907c60fb42e58df70966378c02a838b1aa6159c1b8854d1839001e15f8653248e20243e388050fa204c4181802f07c60fbc18a83e901ae001c06092a9011612543ab84472742129c0fb8dd7253234ca9d0cddb274238629d3d3a71bea12e46fb53a78946129c70153a1888230e2935c5cd0432086c93593a1274e021416b53a988d2439e873808ea74349ac181808507c60fbc18a93a91c0e2f7a935c30307c60fbc18a926b058e2f7c41182d127424ede10d821727670cbc09053a1a4d604c41818cff005e34bc06093a10f821f3c06b53a1858e00bc9dd83a0a4d749ac1688da8a4d7208c09882190436234c6d49085212e125469990411ba934862e684f89047173467f88231a420afc163926b09f54e569d088b6a4d7015c6d44d21904633fc9d98db508c64ee4459c2bd19e5208e1f783e9276e0cdc18d8cff0436085c411926b005e4e544598ce30096012468b8d211a2219441a890d1278341f440f48b386060d4440f88b320fa45ac13293b9a772015c0258ceea77333d40248daaa72b17349d88d0090470fbc1f493b706660cdc18d8cff005e4ea469088230ca64344402882106a20fbc1f49395066d49ae09181189a9707c46eb4823805e17342e385cb1a4234446dc813124d60d4440f882311661f1c8b58dab00aa352c9df929f0116125403193b8a77f07c46d453b7a7524edc6bb53bd8bbe4d729ddc1f71b5d4ee689891b0a4d719bc34b868b1b5a36cc0318647095249aa9dbd3b327524edc1538e07057e0b04150868b19f94ede9db93a91b2e3484132880510424ebc10d8217024234b29dbd3b319fe4ea46cb8d2119c61aec6888653005e0afc86893b5900a22d4364539f8436085c9cf53b38b9a33fc9d8c04b09f54ebe191812706a14e5e34582a09b6b173427d4d219b6a4e5c6904db585fe0c0c6da53ada75a0c8c18f8dcca75b17342e385cb1a620c8484053ab8436085c09053a98b9a086410d93a6a73b370418f8d34a737086410d939c99ff33fc2e6821904364e6c18083031a224e9e84284faa19b0fbc1f490cca74b086c10b8121206e0c6c0919252a74743ac047539d84f60944316802ca7370f8c1f783150432086c4d389ab0059454620d84429c3b37ec2678e079c0e0aa415f8cf09c0f369c1598cee9bf737ec16082b51b4d37ee6d982a91b9137ae4d3802c9a7f))) (q (q (ReplayFast.packedGroup 6 0x196c6da90d30096133c988802d0d6e1c4c2b38385032a02bc4884b5187de0fa48ab49b78b9a25fe22d84f690c70bfc6d5481f8a0e34d2152c5071a1109ce10c821b12fa25fc016426187de0fa410d821704e633c41308df522be382415283330242143c69c42a584e6098467c8cf11bea018c15293c71a36086410d8253103e218c78782ff1bb22d444db802d08b6379424e93d4936f018c4db8055093a37925a8cdd91aaa2d4467f928c936f0bfc04792a90f82196483e8de5251a2f82431c273136e33c467e868b22be0fbc1f482d105424eec19b481f858e3762069cde300c614142838ded1a6a1af434286e7065e034c6e042a58432086c9d790851861098613985cd0432086c13082a519ce33ba152c26119e233dc15285051a010a961f183ef04b20c3c67182ff000e26dc1398cf119fa196c10c821b0d7a1a14869886308b60a942398dea854b0b5c35b426184e633c49d38273278e26dc6788cfd0432086c1308d19054a0acc15f8d131bba3442152c21904360a946889085186214146918507103e3422152c063000e196c01a808f0f82414492c8d170a0a348c35e88631a26141c34193a51a11098613985cd09ee09cc6828d4f057e0f8c1f78259061e2f7422d83e307de09641878273278e086410d8261005a052c478426187c60fbc12c830f057e00c413993c719e2085402a847308f22a445b08c3d028e0a946a9816b02e2024c4018260854b0afc018821b042e018c28292a9011e18543e0907d04c204849d281711a9a356c14682a497bb086410d897d12fe2f7494d90d29a9f09cc4db8cf119fa001c2e685c70b9641a48d880310cb614146dc86bd21a6218c6a7506984e6355a6eed0851bb9381e2828dec9bbb135484b4d0584e6173410c821b05fe34146738da89a9f018c7038ddc9a0b0bfc0188273000e26dc6788cfd0cb60b1c6a78d050a0a355c6dc86bd21a6218c6eecda70a0e1a0c9d28d2e90c7116c1f183ed0b96218c8774d578b9a086410d8ce69a0b0bfc2e68219043634126a7c27319e2173410c821b00c634166738dac99fb173410c821b1a3e33f417f8d4e99fb347c67e8e051bf24f1c2e68219043634146a7cce71b65341603184a30062086c10b82bf0a0a023c9548e1f0f8218543e78d4b1a7a4e94090832f1b91340e25c8e1099e326dc6788d9299f71c243b74cf58e121bea679ccf31bce12bc7014cf3896612e46f24cf18b9a09cc84184f699d3355c0fb8d4e99cf421427b4ce5858e36fa5f3c08f21d6450a5f0c0551aa92d466aa81f11bb1229e03088a72285260e70484af1bd9218e38486fb0eaa1dba42ac1f31b8d21462598e1084e726dc1398d928a9f0b1c6ee4273a2be001c1f783e307d2196c2a7830f04e6338c6808863258233dc42882d10666143c9d58ce490a3340433d821b0432421467a803d07de0f8c1f4850f19f633949d5833305460e3c4288d0520d21d543a18ce91a0e111c679857508823312428c6b7092a15cc42a8d03250233cc4288ce690c7340410d8219210a0fbc1f4868b0d121a1c6ff8cf10666014c1908ce71a0a33dc67a85c70b9633ec2c785650a9615cc639427390c60fbc8af83e9066e09cc3458689275a4f6c93c82b317d509ce9e2886327860fbc8af83e9066e086c10c83e30a9e0c3c8428c3104a2001c32d82150b964b0493c82a1275a260c016827300a615949ed82b300c22d445f0808f17ce1efc0b8811f1ab649746944983a75a260c15993db9b9a370c9ebc50f1a6149e68af886327860fbc1f48337043608641f1854f061e094413582d1005a4eb493c52c184a2086410d845d098a4b029e2c21b04320f8c1f7854f061e421412880070cb612548f1845d0d124b06016826b0d6d49e60a188f490c70f8c1f7854f061e457c1f48863092a425c8abc333275530c601880371a2d218e928821b04320f8c1f7854f061e42148af8d831b0e343c01b8063026230c48ab88630f92023c1638d7ca2af365c9288d870cf6086410b93a10ada07646ae85751b1d30c69288d8700c6086c10c90851b0600dc1f783e9042e078c04687c120a2048419982d11b1e455c10592811b31153e00384ed0a9e4f148af800709da153c93c865b07de0fa49f08333066e1a2c84b92510d6e4ebc15393db2582478c9eb8d771a1e368c17f844118614b063aa92c0a7c34f6c9d5814327bd49e61f783e90a4e49e419b93c327b64f7e5518ac327bb0cfc54a53db87d20f8c2225393a726379a9ecc08f27b2018c6eb53d9811e024c03181f71bed4f5e9d98d151bae37546d4806327ab196495453b3857e0b1c6d452c1a4a2478c9609021196d4b060918d9f1b0e43846c7454fa2be001c2a78ce2a193432406b52798a4e40da629c6e92285153e67a8d0107de0fa493c93d306664f4c678832118a61da42a74c5399e60f8c1f48d07088e1104633454f99e6094467a85cb1a064b049d9805304de339c2b4854f06de314a9d9c219043626f401652c187c60fb496093b327354f4e1f183ed05a24b049cd87152767014c1c3527999de196493c92af19e549e632c82ff007a201440487d110ae352c2348ce524a249e467b53af806a00c4688471f80a61c7a8afc9b7275e364a870c06321c2457a9d7c685000e1af42e383e9275e4ecc34280070d7a1e4c37153af87c61d543a9876ea4f3126467d51e3a3c6) (ReplayFast.packedGroup 6 0x12a42538e1090c70a94056808502862a12192c0ad000e0214152808100f6339416d8325028e2a12192c085000e020467282db07d201ec1f7833100b60a946ca844509da0c946e48da71a26218c6e04325800e016c1928e1f1b72348c6f68863896a4a82192d3af21e2001c02d80ad228620543e3808f1a060c945eb8863096a33fa672c3e9000e01ec1f780810662016c6ca8ce5088a13b41528d431c3a350469e8d3123aa34d270ec8b30f7e1f1c08f88af1c0a224c92e8e1e9c0b37246e691971b81350e6ca84ed27a221464288de89a0734f425a8d3499cb0214003808107d201ec1f78331015a051c672906b1a063812672c07b00fe020402d82a519ca347c6b78d3d1b92338c8744ce5854a016c040807f00f634cc10b8ce5275a29ac54d8485153e350c6988d2b1a8234240d38031114d350e45985090f7e4f246e64d339a7235ac68d8dc5116600c4060831f1c39339600f8d950d7a199c010868f0c8a01ec03f808100b60a946728d311a56342433b8031011e1efc3e3811f115e44cc3508d450c921bcc6a14ce581020a9445987bf023e460c6bd48b3a342343a2a7cdc5063e34e2152cd95054a4b04165854e854b0a9c32d88b304a233bc0038021249e1a1c8b182a519d633941638dde99cb0a9415388b319de33ac0038ce501024e6c03c850f1a654e6e1638dd69a670b1c699524fa49e0a9415388b319de33ac003807d19c9493e92782a519d61a2c672524f854e196c4598cef000e004413e8021054a33ac12883ef07d20fb42e583b119ca01e414f83370d7a191438586fa99cb0acc6724cef809e493a459c2a5276622cc67752c1854a33aa94dc04d028949e693c8ddea4fb072410252798a1e34ca938c1ff016d493e333830d04f535f64c38be11a03143c70442a59afa35ec03982a7000e34041524d7d856235f2910d037243f04ec0034d01861a34028d8c65b249d457e2838d2ca2af086410d863b0c7a00b289fc68d0dcd445e18d811f051143a601891a10182387670e87bea10b0acc18f81eb072e0e848758284a0d3050402280ba9ffb086410d8253010200b275bc659008643a486842ad855a023a70ec24b0faa047c1448285020e187c0d687a69c0f0ab425d867724e137ee2838d869bd717ac11b4ddda43e49f46f24db59c12450c6e24da39bfa355e6b88dcd04c238526a7d003088534fe4c38be18a1226862838dfc930f17342e385cb1a7242042828d36920b16940d38d6c91ff4ec49e083509143464445048eb8882349a44ac781033d1116347915a84e71cec2c7426d894e2252130c1ed0aea4ada056c0071a1e049c0988d2d00de33aa003c00704c209cc6878127130d001e003826104e613b4475826d016602b41f7821907c6086c222802d04a20c3c5f088f0888b09cc130826d098e001c27688eb016a02cc2688495054e239c6878d831b26361c3258d3f054e0f8c1f482cf1af611146be806d11fe0efc145426d800e098413984ed11d60f8c1f78905061e09ac6ff826d04a2445c367864508ba0b546908a0c920b001c130827309da23ac10c83e90436353c128866700920b3c16a827f005a11744828ffd1a4227b41a689a0920b117427682190436355c69089049aaf0fbc1f4813f1a5a0cc46908d7b063e31ba6a7c00704e613b46c1826104e6001c27688eb054e343c01e8d7705fe4ad440287d11a96261a69fcd771b06345e02186591a2e4ad24c3cd3f1a5925066dc850f1a5d23ae6ab8d4f04e609841f783e31b6a0944129830f1bf625f443188eb05fe34fc1298d1307d24e1c684831f130123ae10a89410c6e094468880d111d6149c83a8da3130d36d61308db5008e00bc6ab8ddd1a1e360c6a493b11012215c89f8d8e9bbb01246bb4db59aae086c10c802d13220b246be4da3893636b2690cd211b05355e6c98d4f84e6098400383ef07c60fa432d84d10d6e1a143458dff066601249cf830f275a2fac1f783e9066630541f183e9069211246334d17a09211a24dbd221276109ce13082730b9a094c4db84f69a0b381c6f14d0180924e6a67fcd1f05fe36ca431c8631a2d33f60e48743076133e66c58d8719ef14146cb4cf19b4611046be42a59aee0af46be4273854a09cc5a84be197c2343a139c2a504e609848698d8719cf130c94c4b618b9a171c2e58d1905fe46c2152c27307de355c6c58261000e0fa419882a516c24eb482a8c3d00760bfc67193b1100a20243e8885719ce476c9ce4ce79a9634dc0258dff236d338e69e831f1b9130f66d3831f1a5d2d8615283e907de0cc413983e31aae0c3c1308b610c6e264c17f8dad236e434a5b0c26121a626de10c821b08b6012c01642a587d20fbc19882731aae362c1308d191a26342468882a9025e0c7c152499d8f261dba152c45d0432086c1528dff005a41d44c080b311e50a962e6804b09ed09ce6c58273054a0fbc13985cd136e0f8c6ab830f1b16098427b83e907de0cc44ce81350432086c0258dff005a18f45b086e727592f762838d2e96c323cc4da80b31c3a26024cec2190436125c40f804b1bfe00b431e86e7275a264c17f8eb684e726dc1f183ef1aae0c3c6c582610b9a343c09a8b6109ee37ec09a82190436012c0168bdd133a35dc17f8273016623c24cec99d17c30bfc6bb4bdd8942127c7084b61800e0f8c6ab8261043208541f685cb0436)) (q (ReplayFast.packedGroup 6 0x466c83e87c70a961bcc048903727952e8604093b710aa26160958d3890ab13c46ca47b58106041c22e8ffd009a0c946ca87b509e235523dac2a5020e020c1928d95130a11747fe804d009e192c5d08081011e024c02e81f327964edc339d197075717342e385cb21020b6c7044325820e020c15287b5064a0044028804d009e215409b83ab276e19cc32586a5174322ac457905120fa1f1c235809319d21bce5d093be8ce736ac6a8864d1bda19c435088ab20fa431c6ea43ab80a204dc027804d08ba0a946ca83ab1b56354469a864d00ba023c3e087c720fa22bc13386a106e219cc3388def1be21bcc6f643ab826e0a94865821710b241443e488ab011e024c8bb805d00be078c3398d2b1a8a0eac89c4ba182da099a379c6bd0de6198c8774855826e020c192804d0f6a0a945d0808f0126018442a8d4c9743020c192804f009a014400b87b5020e0a943e388af17422f840308e0697c31f1c45787c120a211741528d951b8238146a686bd0d1e47648bb8dcf0ce6198c6e886f30c892e866d58da71167192c94943258f6a041c22e8083054a365410c821b1ffa13cc09b88b31742023c3e087bf20a2047c8658dab1b820944449802d00f60c925d0c2190436016c030802d04a2369a459c0830f6a04dc083845d1ffa0a944598d9509e60a943e087c720a222bc865929d1b8122ce047889180c235ea3dac10708ba020c0428d95005e00dc01a8ffd09e636ac16f8cee820f020c6ca81070f6a218e01b84f31b051f0e4478d948f6b0a946ca82150436218c44887c3024613c407b88b305ea0c3442c87b51e1d1f0e44882a51b2a1f0c031808f130b1f0482888b38492223a448c2a5026e22443e093d89123414444890cb1b0522462798d9490c73654152801100a2013402780e710c641441248de3111e36ac09b927290c7218c10c82170f82217404780910256078c6c38675090215b481b81d91a52079469548638436085c031806100ba370c69b832f022d1ed63da8888820f020c0838d95026e218c2788e0890c7365444782a5006e465c3eac64b24211f0e6ca84f11be9041e04182a5042a041c43187c31bfa1f548cb864b115622bc82887c708d6023c049854500be078c6b48dd703e2453c6a947d58faa36523e1c2a51b2a018c04787c10f8e4144457889104921f0a448c2a51b2a14148cb888f89e213cc6f2486384a6365410c821b005e00dc3e187d50a1e0c9403c802d08b613c42828de48fab13cc6f147c389e637b2192c4f31a690b6e09e9036820f041c0418d9700c23654452864b09e213cc6828de4820f020c6ca8dc31b9a13c42828dc481070a946ca8007015a016c192808300f201dc0838d4105b61f0c6898dc31ac600c433a808f0f7e3c8c8ce8dc68f870a94003808300f2041c6ca83251a820b6c03b805b015a19dc3e180311a1a22ec68a47c3800e016c05682a5011e1efc08f920b0642001c152807900ee368a16dc00700b602b468f8dc91c3e00c45f34107864a36546a080831b2a1af4003807700f20c9402d80ad054a041c16d8d191b8635a4018808f0f7e047c9059133063644fc70042db854a02b4003805b064a020c03c80771b2a1af40838d0f1b2a1af41528031011e1efc08f8f2305b6358c905831b227e35cc8708d6c85b719d46ca86bd111a46746e3920b063644fc70b41079bf2347c6e48d6f00621a0c447808f1c461efc88b913e81070c94083808305b637e23d4c5c707d20fb42e586fb0ed21e2216dcd37054a34646ca8d0323421efc08f91831b861f0c4108667000e004405688631a3234dc6ca8be11bea0b6c25a8cfe85b70a9460e4083820e0c94003805b015a0a9404184a90cea0b6c03e87a90062023c3df87c31e4620843ea8d2b233a34ea3eac00700fa36543338011015a0a9428787d51ae2218e35e86910dce0c6c147827b05ea0d423eac67500b60a046ca801f00420f8c446919d1c4a385470b86bd11291ea633a84a9054a342468688b30f7e3c8c8ce8d1c85b719d4254800700b636541f783e906620b6c0188d091a26224c28788151a46218435e8481227e34742b98d2485b70fa41f78331000e12a402d80ad054a36542e685c70b96023c3df811f05b634c48a190810d7a1ea489f8d448f53438469d42db8952001c02d80ad054a023c3df811f07d20fbc198850f054a12a46ca918327b61af43738e2521c2371a124c64b08d1020e003805b015a0a9468f8d3d0062339404787bf023e020c6b7807d1b9206be3418890810734f468f8007015a0c9404281a1010633942878e1f0d22016c00f80211b2a1af401882a507c6023c3df8f23111a22547114107864a001c02d80ad054a36541f783e9042e43c49d78d41011e1f043df907d1e46218c22a82db06360cc414c807d051e041c6d98d1f1a7a35bc12492a905fe03043d48615174206bc240410788aa02b4003805b054a4ebc04787bf0faa3c8c33a84811a8634bc6888d610182041c0d781b5130a1e9a6a1c0ad054a49ca431cdf916c222246d642db800e218c04282db052e02b41528d431c2249cc4a04e11a2b636525eecbdd1e1d350e003808505b60a5c03e80ad00b60a949d78d95064a350404787bf1e461f0483e801f1b66347c69e8d6f256a4aa4287888d1bd2195c70f8e2323ca38826a0cce51bf2340e25d84b51bea33fe2768de299cb) (q (ReplayFast.packedGroup 6 0x13b49d34083842e006c69f89870a1e37d202dc4f1015901460288083010a36541f783e908ba3ff416d8007015a01ec19885b300b6051c9d68aa280b711740288ffd1b2a034c276805b1b8212cc6e3405b854a020c069845d00a23ff416d80ad000e01fc03d8d9507d20fbc19885b309da0a7c192805b073a12cc6f69393114d0e766b690851bb50c9669a84b31a750b6e0698d9509e6020c16d925119e50b6e6ca845d00a23ff404183ef07d20cc42d980d31b2a13cc42a89831b1612bc2848d3481a701446ca808307de0fa416d80d308ba3ff42629251066211149d68c6e85b70b6c069c0d31b0d0b6e16d8051054a365422e8ffd09e60c941ce9037024622446c1845d1ffa086c10c802d04a20f3401b808f0f8241449d286e58c2a11a21cec45d00a23ff41ce806100ba34c21cec3e908ba01447fe83ef0662086c10c8325005a09448ab82db010636542798689054a1b9c1ce432585b6020c6ca84f308ba01447fe82a507de0fa402d807f00f60c9419885b3275a1b9401b808f0f821efc828811f08d236d430a82891a6214246e646e59ace37046f68dd50cfa22ea2d9c68922b50e76192839d0b6637946da803727450e766dc839d1bd916ce1e69143102a1f1c0478509006e34d21e6cda71b820e7601a90e724b10b6e152805101a6001c05682db00b600846fa8ffd00fe01ec69942db800e007c01080ad00a23654041865b010a0fbc1f483cd05b61a247fe807b0662051c54d93ad0d7a1b941ce864485b7001c02d80ad01a6020c15282db1b290f36869800700b602b40698083054a365426082db9a3200c404787bf023e223c02d8dfd2286370c03c8d3e81a7014404182a51b2a086410a806301a600c4019829f05b602b46858d1b1a3a34540fb80930f7e1f147918835229a349434385b3033a0d942828d230f0223ac1e645b381060b6c06980311a3a018c15280ad1a2a07dc04987bf1e46453469286870f8a41dc08f8d95053e346c00385450b5e16cc2ba85fd1a1a349c03b807d0f021f0a16dcd9510c6034a14fc4ed09e230c2069cd95053e13c4069829f08fa014404182a505b635f46ca87b504a6086410d821700f24404016812308b633dc03182a5011e1f048288de524b23c3a3dac2d119dd0b6e03183ef07d2085c19982db0036048c04787bf023e1ed216dc47d130e34fc16d8dc4903f207c6f24325826e2612069c0830d0a365435e829f00c6014432d82a507de0fa41928893112a048c04787c10f7e414408f86e706364aac4a0833121de26849e984f101a649645ee40d388b6365432d86bd0d0a224c23e80d29343116c03182a51b2a014414f889502460bd41868d831d6e35da069c0d31bc925061978d7a912b085410d86d501ed224e01090f8864b1a1435e863f0c820c9214fcd9501060a7c447c7a9000d0a7e03182a5015a023c3e288350f7e047c00380511b2a020c32d83ef07d2223c19b87c30d1601f444986150cf6348c6b892a912820b44943829f06ca377c1c781eb0791224e031808f0f7e3c8c24088931ae215d470a48938a1e34ac2ba8d3a911f018c056808f0f7e3c8c08f800700f201dc44784811126450c6b185751b8d224e003807900ee355a447c67b0d0637323e1c47d27b64eb495547b59b2e450c6bd47a9803e008432d86bd0d0a1914371839d8b8e0fa41f685cb1b95041e234904921a101460088007009e0134028802f054a041c3d487b50f860e740319279111e224c428894091274f3c6f6488f8022001c0268d5b0a1e34a2428c67303e244ec404439d9bc6354c6d68d371bae1964095839c8f87004400381070f521f0c10b91008f8704f467c47b58022001c02891e28f53020c3da868b0032365432d86bd0f5243ba3dac7c3020e005c00c8d950106196c3da80111b8637345a893d68f87041c008800700a2020c1528d95050201848f187c316a24eb442887bf023e450c14486831bf92146017808f025634b23e1c0170032196c3dac6bd0d0a19143d4c6bd002e0064192c3e30dc622543d442db80c20a04095808f0f7e047c8a189a11b69041e041801120f6041c0088007009e013402882a5064a04dc16d432581060044003804f020e014401782a5064a1ed40f980930f821f14828907d106a1f0c6ea92671b511f0e1528011000e0144026804f05b6172c2b2802f0f8636ac2a591d91b761d5c1f185c707d2111c3068dbd088217f465e47c3854a0dac339925b1bde1d5c9428df28f6b379c6d78ddb0de719641ce46738cb249121d5c3ab148e05ac52e43ab82e205b451f43258022001c0268d4885b737946aa8f0f1bb248cc701410780224634041cd950106041c27993d1020e020c6ca84f310a1041e6c980831b2a0c940838037111d041e04183250f860c940838083054a365433982db00b601ec27887b51b890b6e3398325020e020c6ca83ab05b6371403086f285b70fbc1f4844505b60cc2379c6770de51ed669c812b2746224a379c2a51b2a0fbc1f48445274a0cc21d5c6730c96118c1928083054a1bcc9d683ab00ba1ed45d0c12b011d1ed63df87c7023e22bc9058e04875734c41d5806111491bce04280f9206e0eac091813d0ce237140308ddc8ce70c94083845d010602047fe804d0f6a048c0958673206e34a2339cba1024611747fe804f0102192c152812b075619cc33888ab115e) (ReplayFast.packedGroup 6 0x354e42a913f217135460c8822e9a9b1b843224d49869e302a6a2c2ef24ad350e42584429a831ba48d14d3f883608da69ec40f01ea408a69dc43507e134e60d082048d870bbc3614d3788164b7a69ac1b50bca08d2699c5c909e934c60c5856a9a5f11bc2b54d2d8e6e1d043224d2b86b2480a692c42125d1348e15f92a89a431d9484f4d1f89a2470a145c6830515347603090849a37176c9b24d1980c249aa68ac4a722d10dd61fd83749a270b049504d11808648ba686c6752495342e168924c9a1312b481d4d05895a438a681c013224129a638d8a68911f17644474d01868e4f72224c407089133fe093904099f317ac9774cf787fa4b9a679c2b9218933c620492fe99d712f49044ce9807e4a32672c03b24b1338e021922a8fb30104918421180ce474a0a9c21102a514de22c87d88427116429b40c38426030a1abc24f06ad29162f58a44930f108c4c34c3d80864962618c06d25553076203932e97d301048ec4be780e24aca5f2c2b523052236035888c97c310bc8724bdd842a409a5d2c40504550fb633383ec96c311747fe4b5180ae489a54fc2d52561233e04088ce9537015c88e4a83885e4dba540c5f10c2129be7fa822d018a417a535c18f045d29a61ac910e948b10a43bd49e9881a26d60c58721070d26861469118930f178c96b49858bde44a24c1c5d526b126062f5900111aa08d41cd877a92831e442ee8602920b06947f848f58e7a0ec2477c5d90ba6180a475d0a5046922ee205822a914f17940d38234912b168c2da48938c06224684e877a911f166c80a486388664b2242ac5f7087a1e2240fc5c30e364c2a3e1c1c1086a0eb23d4c4070f0310bc22445cd86660cdc06292f48b97102413492e525fd16ce36a87708a9f1ce48b044e7887a47021f6c04f061a09fa1e6c4e70b9d0e8e331926e873b178429893710afd0c96030920a85b7414483e91ac854b133c8bd429f80e205540ff81dc851746748a39242815b004483a409f88de136a04cd1a70511020e1cb828a80b701dc090405180a233ac02d808300de487a041cd9501060a7c03a809f1b2a020c14f8075013237dc69d8de709da141c70140999b2a016c041829f00e602640388075054a13b405642a58b8e172c2c883e907de0cc415282db1bea153c6b5857517d10b6e6ca849f096e34dc6fc87a90a1237f214fc4950f86001c6ff84f109e641d414f8df71bea12ac6f1429f853e379c24f8de4853f126424b8e02815b360c04fcd8f0932361a041c05b0f860a946ca82190436020c00384f1013e34b46c580ad005a11746fd40ad9a5a0fa41299387136a0c7c6bd409f8f86086410d80b3013e00b422e83cc813f0fa41299387130235ec18f8d2c81070fbc2e383e90b96085c03a809b00e601c404c8097066216445f28ba50b99016e3e182a51b2a086410a821b0106125402d800709e203dc3c084f305ea02b4129802d08ba0fb491082d3013e23ba056c05b000e085c880805b000e1f0c6ca878101061254279821b042a03dc17a84f1054a0fbc10c83e90662027c0568c3d11e623d401640ad854a020c24a8d950f86016c00384f10f0213cc10d821501ee0bd404f821907461174488802c813f0b6c083829e80b7020c24a87c3054a36542e385cb00ea01cc050809f00de01c42c88325015a016c3c084f30746454a192c3e907de0cc410b8a7b148229a454181a70b99020e1528083000e02b41f4807307de01bc198839d064a01d42e385cb00e216446ca821719c616cc2e68a81013a29ba2e6cd63063e34aa2d9cd2109da153c25084b71bed0e7603a85c70b9601c42c88217153629ec54f8a6b013a241452243258106001c03a85c70b9601c42c883e900e60fbc0378331015a0a946ca87a9275a0c9416a8a7a864b001c03a806f07d201cc1f78331015a4eb41928a9b153e11fc5b040838f8636542e385cb09e21e04279839d1bfe01d4039806f00e216448a983a31a421a1404143a38436085407b82f5054a041c2e6439d9b2a1f0c279878109e20e741d180bb07da11747fe82d887db365410d821501ee1b3c17a8781054a34842d98db31bd2041e32c810687471f0c6ca821b042a03dc36784f100ea01cc037881e873b1f0c6ca84f12396123c1ce87a900de020a1cecd950f8613c43c084f30436085424791cb04320f8c2e383e907da172c10b80b903c60e7401683a30eae1d542b183850b1e0ebc0ce81e104090e8e1f183e9088e361c6c78d8b19e2127c4f6439d873a0f8c1f484471b0e363c6c58cf1093e27a21cecd95042a13cc3c082a504320f8c2e383e907da172c10b87570eaa158c1c2858f075e06740f0885522160c6c1ce89e1074635a46b38d631ae635b46b2849922d90e8e431839707463782431cdc31b8e37046df8dd11a9a127c90348559b2a086c10a80f70d9e207e86680828f87004402280068f03085410d830d01ed173640f8de28b67085410d80f705ea08646ff85b3005a17343258107122a40dc14f45cd922a40dc16d45b3a06e16ca083c043020d16ce12990cd1a7e261c6808df4879b362c8af8d86873b37147878e0d1bb235ac6fa8e0b0cfe430a192c0ad07de0f8c5448a7b05aa0c3a041c0830b9a171c2e58e091bfa141c840408387de0fa4199808285b737940978d34853f3c3c0978d2e81a7010c32c90d080a33654069805123c6))))) (q (q (q (ReplayFast.packedGroup 6 0x45b6210916c902f4d040ba881726e94ace0c092b2a5c306ec8ec52df838e01bc1044da9881e36a2535c40f01de29aa87cc42321f12e4e0b48b92a5bb17d48a051c1a6aa2e7289dc433238109de9669327224e2a6c13b913aa5af032c81a52cb880e4bc2964c35504d54b0620392d8a56703c41144817a706361a143c24b102e0a1a6f7c16d26a520b63fc882d1bdd4ac617283fb0f5937be1aa83bb1bdd0dde0b18376a5570eec1bb52a9a6824e0c0cd52a18d560b62908c0f92421370e219828d085217ac4d08dc3075d4a763a1875ca51b10148fc4cfb882233ea943c41107e109ae1fe826b2359045e012801f022d3ade21e8217204a3adc3b85285804649e600e811aa4e711e402c43a587760e9275bc6cd1d6d49ae1fe816922ee33da933c4110daa458480f5133885244ca92ec361075d37de14684331bed49663c785b2a0630a3421990309b9710746e5524f898e02e28bfd17f05ad493636a90228e33400446a8718a4971b5c3bc409f8d6a027a87cc5e321f12e4e0b68b92a08341042d9c4110b654916389901ea47f0f1481b8cf6a463094412982d8a07f48c4670426b82e240fa079c26b01e60c4a918c6dd18f944160d59104a45f0d7c1d8522b9002047c6185227816a081a910d20b0a9d23162538683118944761e68562a083410488e510187c2440290fc7130eb948460d087230dae40aa820c7a120810de612c8378a083112c820520b8da21c443b5478d886e1e32900c7710ede1b2c3689200a4130f7c1d852078e261d8a901c7130ed547f63c98df2a0d710d483551e58d6a0b7a8f1c86307d62682861d0c30fd947661af89a0a3ab1fa43f6883710524caa882c4230e5244144c34e0ba6ea070470587c2a3a710a46ab51c386be0fc28e0d00111aa36fc1f58718a37744342e490b6a367012410347178e2e1d8a8d6c3fd0baa05c411051a1882e110a38cc4290e31466e02381949a6b108469a518d8d0e1d3a8c1c7eb044145de3f6882906e545b60da85e5074a4c1c11a516990521fe281fd03f06ed458e00a801d016d458618a8311009e48fa8afc46108b6158a609c71522ad1c1e6f18c1322391c0e2778f2c8c2f1c1c30b870298274c7c6094d4d8dbe35328aec011032d455e20690850ee5453e1c380530709440619b833300f244028a6c5eb085208d28a3c40d0e421dca4c0c429130137ae2148deaa27713ec2e48568a273125461e51338886400c6f651298a121df2890c2f101c246fa88ecd551991445e36b80f90669443e29c910d88de15920e8c1d1262d372e6e5877ca21709541298332a1f31ca43bf50f18a7243be2378562839707440e5802ca1d3438c03e8330a1cf10846ab439f884617ac522839f04694396026804f0711438e19b83310d220a8a866c215219a4c72870c7150f264d52869c771219b1b2c75b418d88160632820d04118f943163fc90c38fca07ea6b6cd37081608540c18bdd1a0635b490b509f8e36427a6dfc5eb0852400446a8dbea17710dc9924df5886a37d269dc3591a7542960b193409c4317942cf8e20a13f06448025085870a199c6b94c65808e065a609cde32102304c1a38c37868230da609d0811bc6304c63250818f4241d620692dc9bbb061c6ee50718bea091a835c5f503aa091a3ddc7bb11bd1eae3d58090a0830d046274e0b9c160ec281dc5f7203140de80e8442a04f14c4475c5e511d540562ea90148a2b179c28a501b8baa0fe480ac16b04413ff60e293169d6f215485c85f70d1a377a223d2e1088d38de0b593529c6b18d431d86e29c4b006401581969b871c8c0d08dc29c47171406f80c88e1714fc39a870b1aed35ae80d8d6a9c4314c44754df7885237da70fc3590759387612180770489385e2e182429c2b0c847b84e11a21a08fa706c045016d382e34a8079054138263fe88df148937062f28429130e06d46e04e079c0e0b0c15b8f089c0f38dc1558e3486f70dec1f84e0583d6399a701c6b505b938062a186c09bff01c40ee4df785d60cc481880f90dae37dc6f54dfd80e647f26fdc073054537e602383889bef3ffc9994df583a24c326f9c73d10a937c62cf90149bdf06941d24ded8bd642ca6f4c417077e110a3c6c74b0f19379e206878f25b937963918a449bc71c5480f4de18e36062c1c4499d881a1c544ce4ddfa032067a6eec26f0711376636887729baf10ec2fb90190c8a361c370833a9bab1c846974dd18bce4baa6e7c06f00ee080a6e6c6b50ec5372e6a188e09b93413c2ca4dc7908640046ab4dc58836355a6e1ca451b833ffc11a4dbf948a4b2c11a4dbb8b9213ea6dcc439217536d60c5835b1b4d36ce12b8d6e8e334ccc8388dea85df0bbc1f84275881209d438c83849b5b06fc8dd4dab80de02ea6d4c0f5045d368e6d1847f0b7a160a6d3c1b92605368e28e847f0a25365e21282369b0f04546c3418d831a4d826cac17b031a00b26c9d003046d363e0ee82429b1740048584d87822600b26c1c0b505c135f626c84ed09ad35ee121815d03b935de1ae86fa9ae70e141c3805304f528be5198a2f0c8935c639d915c9adf0d6c0164d3388de34cc2b1428f851e045419a4d6d82f600b26b5c3331ad20cda609c347069a304a6b4c0790545359e1ae83f09acb353c8594d639ebe13c41164d618266391a6adc4db2366134a6abc0fd0bd208da6aac34d189d) (ReplayFast.packedGroup 6 0x2b432243c9872e0f2441886c9023e186a419cfef1fc612e41528e68805f4ffc3aa8007092a462c30b8397281e0a9c9f9836d0cae0a94017847b0a8a1b241e481ef1c091b264198831117a047c92146179e063c1c25c82a51c6502b6270855e805f00bc02a940d0f95001e693861724a212548c584ef27fe1d540568d751a8e497c6e986c91a0e01d400346c980623472056c4950c2e1b2430b84950d0e02b2693c61709de1d54693925f1d15349e27787551d224ffc24a8617231639cc0f78d270ea63a54a0782a7072e1b2401780570f963a22364c6c927e61d4c343847b09ca157ca0146c98b124bb230bc4ef281e0a9c24a93ff27e61d4c3aa941100960b54276847b0a8a185c74a8e891d260db432b83010d92098aa09c03b05fe352c86087d30c2a20249574f759d8e07bc74d4617a822503c16a87550c2e00ec78d4617a7e61254a08804b08f6503c3aa875327fe0a9ca098f750a8a0db492d88071182185aa09d40f05aa1d5478d5411a8221d547b484a71ea950463aa8e46a18308446a587d11021201686091548d93201440388b511821c1431086c8a81f12547e8d3f30d0e1ada72fce5f1fa23f642518fe09fa3129c25c8fd09cbf399c72f849f1cb15036a068e6703ea38baa06c1f703e23b8a9fed3fd1fa23ef42558fd8a81712cc01b8fad1a3a3c1aa04cfbd09663f62a03cec709663b027dfcfbf1ca2399c2558e5e9f7f501c25c84b31f7d501e7e484af1fc15016a028e67093a3f22a02c499094e39429fed3fd1f92125c7f053fd88fa127c9fe4f879f0e3e4aa01d0050915464e01882b323250ab601a82aca8030184159808ea1ef1a0c87b53ff8eaa3ce29cac03d272a45aa9fecfbf09323f429fdc36d0602098a7d8cfb11f963e0c77f8f9d03de0e5c1b683c8a4871c1430e9242a7f33e2c7db8fe721eb010c92d4267a1ea099a9fbc36d1f8d41ee03a907a95f30ef41df8af8a7eb166c47753f38eaa482a9f8c3bd077e2bf21a2c5dd068a21ea9f7c791193917262e485628c1b170c3065339a6c24ce29d6cb35167a169c59851b58bba4eb28aec5492369111e00e915c8807100c2234e4d9c9a07dc2598fb09c9b3944726849903de39648c58e32a7db12740f58fd923163c1a9f5c87f0c013e1e7c384991f051db6203876ca6a717442ec9353234a18029f4c1a50842303a9f3c79f26a94f963d1876ea7c7004c00880ab265d45668ac8234a7c333dc8ac88a6a20b0d5488252f786b24bda9d7c715275d48863c9920324422152960c7a125814f6e21d8786a7b31a2424553d7a6fa297a9e2c5d314c9495e3659256a70b1b4438e8772a60b0ff41104dd58316375268ac0351a29341615a8d049a07085468152e788224b9a6d3c1791b4d37462138dd094d3102c53451df87fa4e121f7c3ef00a21b141f18314836301b40d8480d80da2032885c07723bd173688585cca20f108c8834bf583422fd281cc0772071231e22988c697fb0fe49e24bf18bba4c143014ba397fa2fc46e08ba2a7ab107420c841718bd4f4e1ff8222a7a307248bc53cf882a0fc29e5c7bb1fe54f261ee83b0a78f4f1c504859b14054f1e2d085a714294f1681b82229cb705dc72d53c38bba177c2ec8bd0a78317742ef8a76a77f106c45350d78836435a62bcc5718d237046314d9781f6365a9ddc8990c0930162ef87e90fd6400444c8237025e18125ffcc0517fe166c6004c058b4e168460253b78c5212429d9c3ff04414ebe2068772868b0d1446f53ad91221812982d305112d4eae65c85a719814e9e1a4834f152d4e961f283dd07094e8e0ac819686230944188539f883a34826a8c40b1aa134ee10b8d3a9b2b36547fa535b87f2088a188c2550621396e2a08e5a96b74d6c5af834716b54d6e1a68b6b86822daa32ec65d0cc20e1291cc65f08f53f765cb85a915d53f367e68b270b4632ea7e6c5a90b362ca2552ca97154a0cfc5624f25881a1c3c3b948938bba224a713c40b1b660e1c1c282511b290b76128825305b9264e1288e2691e7177c3de823291e3264c479833f11e1264e1a68347132539f6073802c9cb70d6c91c4e2784a60b5a6b7cfcd1fba12a472d4747886e1d1c92e41259ade389c73e81251c7d389e094812d1c4d364e3fa82349adf3a9c73681331c55303e2ef935b04692f8e20d8d92810701a40414bdb97b639f40988e3e97b704d409b8e2694f7070c2c8433d94f60cf25ebd0251ade0fc2191c323063e3c921a2c8410c090cf65eb8345067a2f6a5ebcc0f17c60d2c54c4a7b97ae29ea9cec0eb04594e6e2ef841b272718143fa8236a6bb353c11b4a8f884a4ef253fcf9906423ee219ec33d068229fa544c5df08364d7253dca8f15120d2453d4bd7869a0d1c1a78bd6a6e317642be4a8f867e0d0c53c4345868a0cf4547530d815e1aac9865365a35a456469a5361803a00440ce50d3887a434a8eac20d02e247548d6532fa0ba082a995c17122ee46b28b4c35507fa05a46f6916906e50dde37e8376a64b0d549585317838a0a641d9465b8cb6198c3ad530d852a0b7a416c42110594126824867290a300dc428530b851a46f4431530780ee076297fc66704fd433621e82150826409486652f581de060411752ef8026004408c52eb809202da649c16b19254ba62b98f32a5cf1b4c388876ca1a7085c81290d2a4431b2c91052e586aa)) (q (ReplayFast.packedGroup 6 0x1c149fb8fae90af3c1c78180271daa18fc16a82d30c6a1d5c3aa85cb0d060a9c108881310da18ec7bf8f8f1f220e647c686ef0e5a1dd437147058602215a2e5cf991ef63e9c7d5830106da26ac2e589d48c87050405c463f88b63c04783405188724dba013c4f10c863c0c3628051054e3b5424a80210032117c22d8461004e173c31f87051c6638d47f28e8f05aa472c7c68dd71d8a04642f8852c8e0b190c7b08ed5027e3c0c31f8f07054e116c16a82d318a61c126ebc03b05fe352c3e9880921a2034c30a90c11f35314e73f8f211e66504c78847059d7e3b147378eb51d72415495a831b245518fe3218f071e060a9c76a845b0e0a04fc31f82d505a6143c75f8e6f1d6a3ae495a806d18a518fe31f8f068e0b117c23086c500a2173c24a852d004e00842f881191e0e143c75446439e0e126c382463f8a1e3b0a195c6430c7618d4316802b0042006431f802702360464371832b1bad3c1e22e8f4a9e0711747a584950c6a18b435b845b1e033d8424d8f3e9dff27f43c88a3c92df27940d281ab12dd3ba622e845b1e753b8e31d86350c5a18fc51785ad127538be328804306024ed47174ee18e26457a139c5f304e53b5622d8ed51dc2129c24c8e3a9dc3117471e8ed508b611742598f3a9dab117422d8f3f1e9612747204d4188720912364c5051ee1099e24a86350c5a11743648d411eaa1adc3ab82a700063d447a98f4b1e5e1bbc2598e3d05aa3c341b682669a831b2424c8d411ed11ba6374925a9a831b2424c849d092a18d431680030eae39047b28f671e6619fc35b82a705aa0b4c7888f21008601b41cc8d4124b51b2624a86350c5a117422d8f471e761adc3ab82a700063d0c7a28f3f1e5a1bbc33f84a71c760b4c78f806d0732468c409886d0d913b46126824f0f593b0676a81f51e613a6e21c824284e7117423082729d2b02c426a44d788ba116c35a80b509ad3a4e3f688730aa53a4644c8e8b8bb6180a5f6c41d08852d4e512859b14351c1622d8f3e88db010432c82bd209211b2133c6570086099c3824af797da2d4c0b58af69ce7017c7394e89823e3c8c8eb91a29ce700d40f582c3012139a639092f69ccf10145374a7d94fa03445a94e5f862631026dec6511b79392e7258f611eae12847a54e599cb23ba42bb8f529cb315d42b98eee8a9b153476885491db515362a6854b1e8539462838eb09c9b1c4c6cd4e4b9c963d642528f489c9712dc24f8f4c9c933aa42838f569c6717bc2964e2f86020af48684b6180ae2d849c846bb8986471215dc2bb0cee04dc35d4e0f80e249c2702c2b3026201849294dd3a3c2436a443c991110d36f601e84688f5f07bc3d74d75871e15b414f4d4780c600cc0f880909a4f458c0cd4d078a1620ea458c6dd19a5221e35486448d771a848c894008b5f07d42d7464f8c9e1524232428786421aec14348578d060aa410886e901a520ce20393e490630c04868482391622f92401c067056a0c7c04c47cb8f2221ea397c64b10451c162a486550e091b262b9867f0e5d187654a8a8506922b0a04cc6770131186e023929a8c2f05ac86190148b1303f428f939a891f103498c4285886242ba056c5f1085e090a034c1a521660eec862402f85560a2a003c071008e221a001c755281e000c00382d31e55001e003849527fe1d540178e4d1f924fb4733402f8eaa001c017940528123962017d40f0eaa1d4c9ff8495000e000ca028fbf005e0a9c9288e47092a00dc25994071fde3eb41d090970f823e4c83e925a805f0a9c7e58f9d1ca23ef484b92511f063b0401a83a11006496a001c755000e3d1c3aa875327fe503c0038003005e0a9c24a84b3093201a48c58e591fb60b5432a85491f0e010c92d880910ae11b2034c7550ea64ffca078007000600bc25980ad00d20b5472340ad8eaa1d4c9ff940f000e000c017849909663f6c7f1907b1cd101a63aa875327fe503c0038003005e1264153854900d23e1c780836d015901a63aa875327fe503c0038003005e152432a84b3054e01a4021836d24b602b440088071e06047c46092510e0a3a6c30e821080d31d5424a8687091e3922017c281092a3f247f78fe1005e50147338fd923164944a059406805f0a9c16a8f930086496c400811f005e462c7ec86831862084418d8ec7027e006c296823d0c2100be92d8801023e3c1c445839700d23f643e5828524a20c7c7ba4003854e125428c8fbf27fa0b5416988cd231615b401780031f923fbc7c98f0700860e5c034925b1002047c8a182851fda0c7c94c8ec6800712ac7e58f831f623bfc418839700d207bc3ee80030f9500be7ce84ab1f59001ea078755000e00bc30b85891f59185e30b849f0c36397c1698fa08c370a9425c925f1c95185e7d1858985a6497c72f402f800e1d540178f5e815b07bc1e4402f8eaa3da43aa802f093e3d52017c007281e1d4c3aa8833005e02b47078e191b7a12e416a8d06815b1d543a98007106600bc24a918b0c2e503c15393ff27e61a1c15285891cce3e4c0f5825124da15141e4836f015a3b8a2c4c7550ea6001c419802f092a462c30b940f054e4ffc9f9868703de162425c8f0f04a249b42a283c906de3b84056c48b08b602b22c4c2a50eaa1d4c0038833005e12548c5861708b6503c15393ff27e61a1c724825124da15141e4836f1c5e122c056c7350b12) (ReplayFast.packedGroup 6 0x117c2ccc89720022354460859888bf116c22e84d51f06117c3028d4109ed230622e87cb0e4616540d0896e8bf3008421b85fb0bf21ba441888990fd624ec460895b1e0e286a4afc021262a3bfa49fc0211f02175c2fa8a0d1f1624fc51585a300423e1c98a85991dfe180a2ccc0211dc2287c49f88990fd623042cc8f0712bd3e2e7c3845f08b61e4477085270b3213dc06586e911321fac9ad895a9f0f3b847c1c5991da93e0610b90188b33149c2cc4bed87f22fb27bad31513f9214616188509e87008451e4f2b914e168c9b14f1f8bb61802788c7a10b653c367538f5b0a1e3d22783d01507fe26aa781c3ff202924ce8ef91ad12653c0621488a69d77287c50a898713b93a562ee85d914551e1e21887869a8304ec1438d410a0a141c756497f88be25fa70cd20925e1363e32893948a2b109c36e80ff0a293506143845d1e923a942848f4e9423100c51949ed822241aa4eac791273d25ee4f687911421041e18081068c7704446a0459988be116c70c446187fe0c0c11144378bba177c4bd40f588be116c07a84f6850f18ec31a86e304e7100c0108a3280d304448f4402184e601a48fe8069087a17dc133802b0042363a034c02104ce00ac14381d708c216643c989770bb624ec4f289d5144a168c03481691d750a1e2cc8e9504ce18ec31a802b004210dc39e879306721e1c0ec86e7269225dc14389909d1f174c7474287927627f44ea8287144a168c0d393bf0fee1fe43f587e523be07ec75dc95b02da104c96c8a1a9c4b4efc801915092df3fc44bb45998f263a54133802b0042389421b81d708c224ec010802b03ae25bc75d446188ba11842f9873b0b313aee4fe8ee7077e2792712c2670056008419c81d921c242fc712912512753a563cd843126521e6c1338431067200ac01081d91276415c00c8195224923d649d85a91435099e75d8273144a3b8450d859b04ce256c2e985d9004e283422e845b12ee23d430086ef8a323a5437748f5983a27f47708a1b04ce256c1398a25112e226480087eb1a6a3fc48d689e5034223d44ea4ee9a7d646b2133cec504ce135c9a289fd13220d3c48a4ee3836a409a762c4311d893b562e985d1129d3b1e48a852114193b163cd90569d871e4c2d94ebfa156110a75dc217207521fe43f90149d7310f419c4e9182da01a2747c60110fe477a746c7f50c0139be21293e09c6b06ac30b43c18782096c1aa926a9c6705a40fd4e2f8e2a1e849aa4d318e3634c2629c18518a521b622e846110d918fe8f4863f217121d68d688750aa9386607584f69bb717e44184d5181d635426ebc35914f515362a68ed69b5f03ac1174c5388b611842b24a7f887a4dba53dc715081a0e1a47ac359086e23d2460c45f08b61b5407684fa90db17d453d48578162082a418c2152031204e80e8220900f1fac748476d9eca3ccc1b68f108e0b068439185948ddf147c48a46e996a6180a321c5dd0f9518fe08886e68c4342742ff45cb85aa09f2201d3430a4a099a143c9fd07862752133ca0d004f100c0138287094a126422d844d0f1e099a228c42f25110a1e20184511daa0a1c01385cb092a425429645cb892a18d431685290b9511462288ee88807100c4fe4451804e12c42284403804e18fc252862108061e3c22d826784ce3d0231fc45b0c42117479d462188061e3c0138499096211741338f4c8b971adc0578ee288a311747a644038806009c22e8f5508b612647a34403804e11742208f2f08b61264796432b8ca620c2143c027050e117424c84ab1e910a1e22e845b004e3cf424f8f3a804f116c79f8f07004e125c7ab40279e0e3c0c1538ed508b6009c31f82d505a60a1c7d78ddb1f323edc7bf80d30e0a01b44008ebb023e04fc8a1832b1f710a1e1438f031daa18fc16a840308a23e4a201cf070c4201b41438ed51e0618fc1698027054e116c2018fc91fd23864069870510023b1c08f813f22860cac7f64403850e3c0c76a863f05aa009c22085cb060227f420189aa8b971104783862100da172c7818ed50c7e009c15384950042006422d8fc30ea63db404a8399101e204c83e8835256a0f2c74681e30c8518861438ed51e0618fc16984511f59172e7818ed50c7e0b4c16a8027054e116c3748f9b1f323dec7d38fab0ca20db42e588071c5e230431087008dd30a1c7818ed50c7e0b4c0138f07054e01b434186ef101e1ba443646ef85aa0a9c22d907d0b961db47c945cb8b961bbc32b830101a6098c1b68fae8edb3dfc220876d13f91bbe7e190f51f6d1ba678386831e060a9c108806d22863b5431f82d300061ba46ed8ebb1f7204fc19546e9850e114622084508b973f1c0698fe688a311344fe42878c7e1d543ab8f031daa0b4c16a80271e0e0a9c22d85cb0d0601b4374886d101e41f41438f811f5e3f1c32993fa850f3c0c1538ed50c7e0b4c3aa8f07004e0b543ab85cb0d06215c036886d101e41f422d86e908a219440698daf1d6a3dfc7c78f91027e1bbc1cc832b050e3e32069c30101a521b631d863522860a2418d886d012a1b9c53f486d8c7618d43738fea8dd33f0c7c58f6d1f6e3f9c02186e90129215e7838f03004e3b5431f82d505a61d5c2e58683054e116c108880f20fa215c9fc8fc290af3c1c78180271daa18fc16a82d30eae172c34182a70422203c83e845b0a1e215c329830104c6))) (q (q (ReplayFast.packedGroup 6 0x146c5654ddb851a422a6d9c51f14a136b619b894f0661365621792bc9a9f353c11a4d93859e37ea6c5c5e10a3a11fc28b4d879b161fa26b6c2f324ad35ae20e8419196201a462e4d4d8ba216a46074c05980a40d26a1c1a70b46303a6a0c439022208fa602d315194603ac6028ab89a5b17c46964d3d8bda34b63cf86109a0f17443fad1d30fea1172629c405045a314c7fa4cfb8bb22732661c59b0bb222644e64781880a1e022a0c541039a164a65ec7490e8a19123bcc5a311dd13fe3b284ff0a0a209446c877898a702b44f88be0980b0d1c1a68c5d185a2fb636a8d3c97af1e4449f4a158f2228525d0d1a50aa90c3e175830e96a70bac832830f8662408c133830e965746e4110479d8bde1e74218878890270fe44098bec94df159c8f58562947b1b746904a33a0023fc23c2c5f30f0928ae3cf8a25a63a40d42788612943f106c50dd0c50469285620e889290eb17540b888748617069c710430986120c2c1f84a118bde0472506c2b32285282601e846a940700dc2578061275127f618180d693e30314026801893cb12cc93449dd848a0f74116468d882233ec97387710d9a19120cfc68d0ee21af40cf49858e7a26123efc05d17410e4e5f290eb07410d5e35e868f0c8904b67ae8eb1025a39120a8c15107260d5c3ef81b6939f1cf43b049cd8ba2180a0aec43d02b9235e46b8610838b06ec0e2831c9383177c6c98600911b22342bd90fc8033006480349bd8032399a4d7c019244126ae00c93e2934b00646ca49998032389a4cbc0191e49264600c8db293170064997498980322f5a0e5c019039525fe00c8dac92f7006490048178032205a4bbc0191a9925be00c8d6c92b700646c34953803229ba2e6c0190b99153e00c854e929f006493743a380320e8a4a4c0191a5924ee00c93809267006482e470f80321c3a495c01920bd036e00c80da922b006481c48ff803243fa47ac0192159067e00c819e8c8b0064322402d803200b2462c67700c219341618035118a468c47a80910776487494948f58c9a444a462c6770c9a0b0c8d34587891a162c2c383cc916317cc39d878490db04fc6d5483180ea46da3e5c05324511bbe09b92768b9701242e546e982aa07fc02382da8ccf0ee48d0463583ee2312316c3bf22650ab603082ac8c371944021830120fd17fe63c86dd19bd142e4588c6e89af049c201415982b205741ee8ff488bb147c7fb445b88360fe42e98c05044510de1e28e2488070b0417f88fe863b006406e8e7c81c7006407190ec84e7006430d802d01b20652013cfcd004d099e00c866724dd00ae00a9136804f32f4661859f165500662018a330056099c00c40219ba23ffc8584019880628cc418802b004e008444b840314663dd451e8791003210dc22e845b0dde1812013c021112e009c2018a331eea28f43c88019086e00ac139894918a6280c2e88605268a3b1a139c021112e1fa47ba8a3d080628cc3c88019086e174c1fc82230c0a032c28c897e8043100c5198f750042174c22e802b147a23543218723200209cc7f881a10b2a1e4400c84371dc21ba444c87eb050f46e47f9402188ba3dd42018a33147a23543218723200209cc7f881a10b2a3b84143802112a615ec7a5428788ba3dd42018a33147a23543218723200209cc7f881a10b2a00646ed427392ee006677080188043253c2cd8952803309cc98a840314663bfc010895b080628cc015886d1d2a008476a86e9112e23547ba88990fd6228c51e87cb0e4610743be8765041a0fe47f9822302c6032c143843503820ec4100925507660d4c1ef83eb107e0be400c830f132e46b44d240198c5a0064167827c850f3dd420e83f9019608343b282870c6a3aec8d685ff14f60d4c1f283eb107e0c7417c8a25130e26646b589ae8043100c5198021262a3bfc0158403146621b422e84d716a63d2a26bc02b080628cc010886d11ea060c74a8f750a16285451589cf0ba210741fa84d70dd2262c45183c31a85142e01584031466008443688f503063a547ba850b143e273420e83f509ae26241e184431086235497487ca8a1700ac010886d1d2a0a1c2e8859b0a623d8c6c88d8d0a1523d60138e95262a0a1c22e93c712f628245018f631e9636446c685310ba2142e28591fe8bff273c4c389c088bf0bac46043d590e24c6c9a0426982224dd207ac5e30eca14c42e885ff112e235443b877b0ef215f41ea8d0680574c5401584031466008477f402b942209a44ad80f50056457c47a402b8e2a00ac00c8ee103364d0207ad31513fa3d0c22f891501ea0d344d548318ba23b8450d40f5868e0d3c2ee8269137a03d444b900111aa256c14388311276264481889e5130e42cc51285f512ed03d64a085b50ba203d4770894e81eb146407a49238daa42a248fc8d51ba1246e2e9894121562fb2134d315043a00ac00c8ee1032e09a449589f111cf05ac2d48ed684d33b8447a8021147a087401580191dc2065c2e9845f0bba250444c88a30fd6212c4998bed12de239c491936b069e1c541c4891f04d2246a4b7c3f9202a0efc4e68dd713b9257e8f98898927f0fd449f4705a00223547f887050f9524fe1e28442918310e496745f98e864d222ccc5f50c75117e0138a111eea24fc5068021086e4c547708f8308be146477f85f90b32181222fcee11f06008421b895f0bf2) (ReplayFast.packedGroup 6 0x11344fc401f8c7a18dc3178641003e03ec517401f887e1e3c3e1846d0c7e25cc129801f004a095484980291372048408288e8805310ec6b889631442255c2e9802884ab11b431f863d0c6e1b9c21d89630672255c51085d300521cf4464402992c6255c1fc897304aa007c014825704a207844f08d35036a1fdc6ae8ee50fd60fc4111841105fe269a31fc63d0c6e18fa236d31508d923a674f83211d59235e9cc87708f8723a44fc446d8622235a07dc48f01f50ea62cd8c0e86ff1fac44c877885f7168447741d78a6221d20cbc20d1086211441b87eb05f64f4a08cc843200223544924017a62a005c3e188d6802f0ea44a18017005209440cb819503ae3c6c76f891d02320bfc18085451d0e3dbc2798f4708da3ce20ebc943032e48c44a281d686e31fac8ef41d7a62a0dfc0148017032a007c1288757120223c40eb8ecf224a3c2c79a83711241251698a92310eaa23244804197928610340cb4943a68a0ea249ac303060239d2497c2ff1a2124b62ef90b2924f0fe481b901a924b37ac88b93329233177c2e9844317fa210c42480cb2002210411b860501f2244628c814691e3094c12a843911e1242e46a89078bba1df2474c7911471238e2d489cc82330464474892e8233046447189c891af27e446b891086ff0dfc4df89d7078a2492480c9b9134e0cfc4fc42398dba041411c48fb8bbe365a47bc8d91ba123c6088833086231b54208831091d324840b8891891c705a44a548d7869a269a464c25304ae44d23e1c0af13251bb669c914c89231ca48b643a984a6005c00f825122fe48c21d2c72907490cf635a875e823305ac0b68944822f17940d38a1e81f71e7c51289d1002e00a407d8195067a0ea408b8491142d045e1fe879f02e21bb408b87c31dad045e08b81710462007c01288e3235a1fa48008119119203f42088e951cd51f0e80a859f0fd240043e148c984aa095c07e8d571a524f3a3e1c79f25a24c2448591d3144d1bb63cf86ed0f8616ac2cf92d10c2614ac50247c38dda1e7c9688613126a14ac2ce892c8ddb05c476b43a981f624640148017032a27443cf87c3129605b476b859f25a2254208bc017004a16cc07b40fb8f3e2a0407d825504ae4c2430885c7067a232496383a90dda10cc16e83f111f6104408b46ed93fe18f431b801f004a26c437681210dba041475e43a98f3e2a0407d88c911ae007c96886370c22416c2e3825504ae00947998f2f0aea15cc7738f3707520b741f8811908224e1c47848c99192235e3cf92d1144123263cf92d115024c2431b86410e9e00a400f81e120b60eb672c8f4b1ece15ec775433d8f3e2a044b940fb92e603ec16e89d10f3e18dc1298255003e095c96893090c2211242e383f120b6104419e8993016a23241d6811703fe23a44858901092211fc48381711da5232631b8017003e00a432081e10e9e081490f819c867b007c01281190c7a18dc12982550dc60cec19e42dd8f3e4be207dc79f0c6e005c00f802907ba4b643b8819d1a7a184c102820b03c20ea43b084d1235602bc2d983dd0f3e4ae430885d70ede1bf407d88fb13a20f0c1dc879f07ba1dbc96c841504a6232411a82370342263c16e80fd11ed23263fb87eb142e46b44ab4805839223223e1c79f002e00a43899357032a235a306c713200912463cf92030e2615ac2b384ed0c190e0e1fe923e86ff0dfc1dd83b9124d0dfe49083bf1385065e00b802904ae09441c283830e36065a0ecc5250c25045e12b825101f61bf408b840d0709045e4e8837f01f61bf44be8ed50246005c014825106ca045c05a849103b21f0c1ee899521e2066a3e1c25304ae1d0c1d741d98246005c01282511daa03ec24880f70052007c1bf897d022e02d43e181d9086a258a3e1c12301f609441298257075a446421a8804892339d41b68e78822f0dfc0918253002e007c12b802501721f0c08c825704a603ec1bf8123002e007c05c87c3022e095412984330661045e1288123022e124407f80fd12c1201608b849101fa094407d812304a6095c88c8117092203fc4b044919d420db474e437f932625f207dc97d04a6094416b897d1286094c07d82dd87661d4c91840fb86fe048c00b801f0172078c1c78ed512fa0b7421a843307ba0a9c31b825704a207fc0e48383092203ec4ca8e791ce239ec73a836b1009265600b80251fea03da07dc123022e094c1288f1d1e123a7c07d8ecc86ff25f435a923081f70dac07d42dd928625f476a812304a6005c12a8257004a0e3c1d783ad12c603dc68783f11cf2094473a82a7002e1d4c73f82dd1d022654738837f03fe448a4cac36b218e07d4843496384ae095410a841307e1250e76a8123002e095400f825704a200947418d991e6a3c5c07b8ec71332250c1f882271db60dac4ca834d1385250e1298f27086a10cc08b89431d5d03ee4b180fb1359250e478831f136124764ca891d02d2250a4bec1231daa3c944be8e771d76005c01280f712fa094c00f82511c0e3b1c706899b03060f0c4ca4f258696263a763c2151d8d39de12982511cea39dc1558e789e0f14147524e03816a380a77fce311dc307bc7204ed5934e034496b89569d8f10ac20290249d77094c1288f0b05523c7274ac91901a224721d2c355074939f61dc92e48e931d243c24e6787724b22713c7212475389634491989c43)) (q (ReplayFast.packedGroup 6 0x4dc25c81f3041629320d8cedd025e133c2608e451ea604dc0f985051ee2234c3048a50825f3d9c0978e4505a60a9446986c91ea504be0918519007e021415f84b903e6052c04984f30f823db483e832a807700ec7a981b11c8a098c7a282a51ed604bc7588ce71ee20c8415481230276100c74242a984c63d140d88e4500763d4c02589be825f06c4722803b1ea6098c7a282a51ed60aec7ae82a9063e2f9426b812f10223a1441084f306a20c047b642bb8362391401d8f5304c63d141528f6b0cee193415482bb10463ac215dc1b11c8a00ec7a982631e8a0a9402584c304b20a0416c886c84c7098c15d8f5c84c7098c75881b11c8a00ec7a982a9095a3dc494c8495099248b47b544ad84c63ac40d88e4500763d4c154867d095a345c7428045027648547b584c9138512b601d8f530362391403a8495095a41e47b542bb84c63ac402181b11c8a00ec7a982a924a225147b58f710576222483e88ab232e11162588f6685770c0417f8f6d09e23a12131c1b11c8a010c01d8f5300ea098c7ae8d0522fa3daa131c1b11c8a098c742806700763d4c15489451ee2450c407907d065613c47b642638cb20aa400fc2ff024e030400f4211928a3dc20d8c2111e8a04f41318f6b04223d1432c803500c200ec7a982a90f863a140d88eb124a23d7409b8a02836304ac0d8426384223d1432c806100763d4c33b84b50c36098c4528f6d063611147b84211806a018401d8f53055208447b5864d0ca6450c5f28f711d624a6424a84bf05763d72329c035101e41f4192d3b106560ab674284f31ed9084601a806100763d4c15484c104220ab4758831f0fbe1f043df907d023e0cac1448f6d0c2a13cc9238e84855b00ec7a9925125323d744dc8f70842300ec7a982111d6249447ae84b91ecd084601d8f5309821a2404282a904b20a0407c812b1ece12e47ae84ef1d0a050c16b82ff23560c4c53c41b1855219640d8832b04223db2131c2a90cee12d4192811f141908462788a031eb906c640487c70fbe04f62598f66807704f401d8e45094e3d9a01dc13d00763d140a0c4991ecd00ee09e803b028206c201dc13d007606c67ae849f1ecd00ee09e84950d0601b4154825909da13bc7b68e85126a099401d90c110023ac408f914305123dc418d801b023a14b43cc8854827b06c412c813d1c8a098c7ae84d104223d1427684ef1eda0c4c49a8c40842304f4722847d0552222c4fc8f36827b06c4341806d006a08447ae813d1d0a1f0c0988e050ca6258418d8f6d20aa3dc2108c03503621a0c03682a90a0a04dc7b882ad0d0a1f043df907d023e0cac1448f6d0636456a09ec2a909de3d1409e884f187904f6341806d023e450c14482111ee20c6c758811d027a031400d920500ee45220d8c06d1ed619345028a171c8a00d415d87c303623d7250bcf6b140a1a0c1318f5d131e285a502ca051ed5285e7b581b1140b12947b341b19d0a1934341806d055236746d08a051c8a00d4506811f035e0c94758831b027a031408d80771dde3a240d88090941b19348a54a058c9a0aa48f3899b823e49245f28eb084c71a0c15485071d62098c7b5864d1a1a263c45492491d09098e15485071d62266c74292491002213c61e8f45099e13cc7b6865306560c0479b803f04c63b741b691c71ee5266e15485051ee21a0c03682590196345c17f8f45099e266c400811f05120c6c82a8e5e9337498c7b987571335050634182a9028204fc7428eb105fe00ec86049ff8a0a143c7ae813f1d6127e64eb8edd13c348cc7b349d78d0601b4374880f10ba468c6ba90f693870aa48bd888b00e202e47b381ff13863cda445c88b1ea527462ca8e591801222e77782a91e6e222c40789c9a0a230f24e1d2331db926fe03a825905020a9426182d9017526e609b8961855a43ac4b049b79dba26c60f98f66935b0ae479b49a7a33a3bba4d2c07700f639624cdcf371eee11342208cb693331cdc1b083b08e2f4fcc38b42db8a4a13d20a6c4130ee5002601b814d00120b6c3e08090932b12cc8c74015802a00440ee4993829e0e6c0f381b6931f0b044db437f86fe477a1f7c43307be0d7c1b080db16a5086621982eb06620a6420883ef01b608648e143ef882210cc17583ef211a2d4a4c2c3b9102525f61fc8843108a40043f58ff103d208820aec5f702b910de1fa8436880310048fc464f8956193a4b9c0612325258e1dd910491a319c4468496180c228324abc0471c1d15062fa854092a31034734494b980a2dfa330c7991309172e33085ca8d9f1b3c6a24945898e46ba0d8c2a90361250e1ff91d4924338746bd491d8bc2368a480c5e3220d23c61408bf491d3102c4d248c9877645a23e1c03b1a451bce16186f28dcf104475b463789e640d2317c5f3213235b465e446d8be632f43c4431188da1b9c188862f0ba218dc6038ff91a6e2fec6048bdf17de0fdc21b46e78ba2301c31b86418a72104c31fd0350e2642a431ec4f30ac518de2e98b568c5f17449608c0688db1744603878f0ba61c4c9aa8b5688631e4c96c43118ba20c4460343238826358c98e43118ba62bf41ec8b5684af10c43cd833884ab37845a88d3082333afc30140fb88221b5497940258232454200fc03b2192434200bc01f004a0c4400b898e80530c8c474402584a6094475d82bd05623c2200fc78f003e) (q (ReplayFast.packedGroup 6 0x3d7409980d501ae0ffc17283da835f00d478c808b1ed6367c00f805502ca3bbc6858f291ece129c79b82b703ee06bc09592a7102905960458f6b1ece00d478c8f3703ee02140d0820902ca3d4c2ca8e5904da3ca416882c715f5059600f808b1ed600d478c8085034208247b38f3703ee197c02a84c12106497c8e3847b003a3ca47b98545056e0f241b28a9b1ff2065201ac08b1ed600d47a9925f00763ca201ac2bf01163dac7b384a700c600d401d8f2902ca3bbc0f680910f821efc83e8f23233a19ec7b881b11d62141c0f98f5c83630cbc82a832b1ed9059601d8f2904a6007c0458f6b1ece00d4042805502aa01f479b802d1a2a059405f87c11ee61f3c8e384cb1eba394412989f11d0a38a493041658cae00d468a836d05864a2a047cd191ecd022e02b84951e6e0b3434d8085003e0594742808b1e520b7c33b88c512e63c643e392810475022e02b849501163d4c0318d13011e3c620b2c08b04b1023e165808b1ea6018c33a825300ae125400f8d9f0cda3cdc0d88f7104b23a14018813102ca023c7b687c7129e22bc8ee8f730e3e1bdc37a83cd06121e0c196811c84b3021402b869b09de136211dc8af23ba3dca0d8c2cb0cea015c24a801f1ece07dc84788a9115e3c8c3e3919d0a1e4a7c77780931d6104fe1668f36825f143c758409393e23a12045c2cb1e6e015c25f8f5d1ece12540fb86ee80af1a6c01fc01f238e1d7a019d0611e51007e0458f6b003e3ac401f8f190066024c7a980570ada3d9c09784cd1eba06c409f8f2911a61b2209fc4a5056a04fa0d8c4a5054e0b3c794813fa28a43da02bc0931ea600cc01f8f190cda015c00f8eb101163dac7b384a5025e06c415382cf1e6e3ca414586a51dde04fc45441b184fa1c543af413f81660b3c05a910b1e5104be01f8f1924da356401f8f1924da022c2ae875e812700cc01f8f190cda007c758808b1ed63b746cf8ce70986165c4188f710d2e3ca415a80931eba3d9c25b91c51ece15142b68f3703ea22b484740938cda165c261806f00ae04fc27280b9238a08142c585392122159a019c01f1d62022c7b58edd1c8a00cc049823b1ea6098c7948e451ed609640d8812f0d1e3dc212cce451e5201847b582cb04b108ee11d8e4484b33d7409b92748477022c7b584a901163dac76e80931e523d9c67587c7115e227a097c67700c20c844528e050c8e0ab2049c08b1ed60b2c76e812f1eda191c11d8f710ce2024c7a984a900c61a8445787c7233e3d9a049c08b1ed608ec7b88671025e3db432382cb003e3ac476e8697056606c43508f5d115e1f1c049423b825e3db40458f6b0596007c7588edd0d223cdc0f8823b1ea60acc0d882a884770b2c25486751142351a0d8c4bf226104be0458f6b059604bc3e388af09da4a3c7ae412f81163dac76e823b01270b2c25d81371362024a01fc01f1d62022c7b58edd007e04bc12c8f6d036222ac83e93b109e63a120d8ce451ed60b0415d81b11ea50aee01d8f291ed60b0434b82b305b21a5c197915a84b3391401d8f291ed60b0401f8259065641f445581b11ea61a5c159920d0ce23dc417088d28567125489841b1895249ea097c03b1e523dac160812f20fa22ac0d882bb1ea506c603c9234825f0b04192401f803e06c472284c3099a04ba0d8c01f092a06c478c808b1ed6017468982b305590b668ca8f70803f06c478c803b1e52022c7b582c11dba00fc00f8f6d065641f4455808b1ed6098415dc64d0cea1a7a159c08b1ed606c478c82c11dba00fc19588090f8e1f7c131c4bd1ecd007e0d88f1901163dac160864d09e6007c7424261a0c23d4a0d8c0f901163dac76e8261007200cc7428e4503623ca418f8be5023e22a41318f530a0e13bc7ae41b18cda015c6cf81b084c319b402b8d9f04c2391415981b1859e01cc5b081b115910ace1308e4501f2022c7b58f29063e2f94407811f0f9e22a41318f530a0e3d7427684ef1eda3a1409380c113f9098e0458f6b1e520ad46cf883100ea130c3478f71066a098c46885871ed9098e79b8f291dba3bbc1d981e7072e0814585426181163dac76e89b104c106c67a98691036109861658263092a09847a984bf05531bbc7ae426182560982131c2cb07263ca409590611ea609860b285071eda08ee2768f5c81173b740458eb104763d4c1528e450066497c794908300fe3bbc68e8f368477022c7588edd04763d742778e85007207ce0f98f2909de3a1406081270996197c2768f6d13fa1f4c404850f1ee2461c15382d104ca3c620f9c4ef1d0a132c32f868309da3db418190c1054e07ca11dc08b1ca107ce8c381b18a1e3dc2097cf530a0e3d72045cedd011601bc03d80791c8a3d4c79480331ece2694253812f21be43da045cf672106022c7a9412f9a323cda045c08b1e3204bc7228d9f24ca3ca41598edd03e600cc0308261256e129c777856d01221efc08f8c3122aa0c6c1c79185047608f40d88f5d09ca082c49041b18566018404887bf023e45541c78c310636461411e823b0a32082c885814b09d22482097c05705aa133c6d582a51ea6133c32f89ff230e3dc2045cedd00763ca40978f5d09de49442658e851ea63d9c0458e4505a6012c436408b85fe00fc15f813103e6018c04587c120fa33a479b412f9ece3b7401d8f29025e06c41318e4505a6012c05d4263810a) (ReplayFast.packedGroup 6 0x2479490551c29007e00c813d1e89002600c8f4500120b4c722813d00323d1400482d11e32007c4e487c0803f007c76e80191e8a00241698e45006e3cdc1688f19054e094c3ef8e731d623bbc4f88d171d09007e00c8f4500120b4c72280371e6e0b4478c82a703e2017440487c707423ac400f8f5324a23d7401a84af0de5007e24e8d468013017c78c803100ae007c72280191e8a002476e812b1d6249447a9849d00c6214479b405f8062007c7228d9f026204ac7428eb1009e01e4914405d858619ca018c031003e391400c8f4500123b74020805f1d62017403588590f9204f4046406b80be00c400f8e4500123b7434580191e8a01ac7b691ab092a3cdc10586f3058e290478c87b5028501ae00f8e4500123b7400c8f450ca24a447b3405f80ae00c400f8e4500323d140048edd00821a2c6b49251071e3d4c24e8063011a1f043e29051106a2fa47b98031003e391479b875723123dda02bc031003e391400c8f4500123b746cf8f5d095e00d479b86f31e320b1c02f80792452013c0a5805680bf007c01a8f371c8a0b1c00480310292015e1058a40806b3d7409b8e448063007c7228009136d007e00c8f4500123b74020868b1b3e48dc78c801f1d0a00c475880351d623a147ae80191e8a0bfc6a587d110a633942558f66806b00647a2804109a246ac7b683051a9600d43e98f53116e25148b58f70806b00647a2814119fd00c600f8e8500323d14039868b11a63dc40188f5d09a249448d58f531eda05046c740318a0a015a00fc0191e8a367c91b8f190cb201cc9cb868b1bf610cc1c780091dba011401a801f11a60ca409d85cd2436472c05b8f53092a06ec7b38eef00d600c201ac4d120d1007e75880731eba007c01a8057a2fa3d4a01aceef00ca00647a28d9f246e3c6432c868b1bf60e3c0048edd08fa125c7b380319cb2231a00fc04500323d146cf92371e321a2c6fd807300123b7479b92ad1ea6125c7b382bd2465002634582530032367c004856d0062007c72280731bf6011c4668f67272e10cc72c815503fe255c5f383a7005a245412282f10b8617141f880c9044e09cc89e90bc803f00c47ae80191e8a367c0428037095e007c777805f00ae3c643e592811e6e01e47b981eb025a195401a808c80af007c77780311eba3cdc00c8f450cb212bc01b8e73006b483c3e0401f801215b4345807d003e416c7a9401f9e6e0b1c00c8031010a11f426a801e8063002434580191e8a00c47228037006a12542628f671ea63964031807d1e6e0a8c16381f7071e26540488f730f8a20d41e5875708823dda01acf670062391400c8f45001215b44678f53093a1a2c8d58f6d04a6367c72c807d1e6e1f2c01a82c703ee3c64758838b012500c6004856d09a223347b380071cb1007e7ae80191e8a12bc601400980623ac4004801f1c8a00d679b82c704c21a2c8d58f6d00323d1424e80370fbe1f0483e80d30a1e3c6494b8f708063002400f8e451e6e1a2c00c8f451b3e01e446987cb1ee20b1c78c80311eba49448d58f531eda1274031867b01a64354240403191a63dc428282608013007c7228f3704a600647a28d9f092a00c47a984c50102413c7b38f5d0f960e3c16381f71e3200d468b81371d0a27944f8804d0f7e3bbc10487dd00be00240db403580323d1417e8f731c8a07dc7ae812d13ca1f1483b87571eee17f42d84031803e3914031849500323d146cf803100f2234c3e58f711e3219ec24089c910b900c6758801f1c8a125479b8f6700323d1401b812b058e27943e087bf20a23c8c37293a0803f094c0398047272e007c003815512ae1344264802d02163d747288f52803f01cc9cb868b1bf610cc6cf92371e32011c79b825300323d1491e83b106be00b400f849509a213247ae8f530a0e3ac40628e85057a345a00fc04704a601cc3458dfb06be00b49cb8d9f246e3c647b380191e8a472c08583ef04c211f424c85951802323c12d8c3e8033367c00f8055003239140188f53006a3dac32f84cf1ece471c7b980571e521a2c91b8d1f00e60b4c1508dfb1e323d7479b80bd000e48f49e8836d093e396464740578062007c01a8f6b1ece006472284cf00ae001c72c85951dde3cdc15888f080af00d47b580191c8a00fe16a803b1e3100d602b80311ea600d478c803f10c222bc32684950cea1a7201fc03f006a3c6400c8e4500ae13347ae8f67092a00c47a98675003e46742838eef1d62255c09d8076807f00d478c80191c8a015c2668f5d1ece12540188f530cea007c01f88a91e4646742838eef1d6200ec794825313e201de4c78e84807f0a9c01a8f190c9a015c24a8031223e3d4a01ac0570032391400f80351ee6158438f838125023fe405a8198806b015c24a80311ea619d47b380351dde467443088af235100d600c8e4500ae13347ae80311ea6367c03880351e520b3c94186910d9100d600c8e4500ae007c0aa81ff006a3dcc3248071092a00c47a989ad101900d62b0880a8063006472282a5098600fa00cc08b1ed6059477780191ea601fc8414019803e022c7b580351e323cdc6cf805502ca3bbc6858f29056e018412581551ece07dc12881631b3a368422a84a7035e3ac403b89f100323a1405f80c700624a7c3d58635256e1f043df856d0ade1f3c08f9155071e0e541c881e102a608f42af926d0996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4542094c20f08b2115c2e087ff0fe608dc094822284c302c41034259a58620f2129c8fd268a251a128c45908aa069c2bf424b8dfa20ca124c087078e07f211ec5570b6e156a11dc0ff01fa2eca113c693106108660478246842b10cc146833307d6370a0d7c1af0b721452108c45708b220920ffc433268d07ce38985c90ac613d429d86cb008507c6799839b1dd5072e9d28e1e81c7038c8f880c8812b0aac04a41c5885626849a4828d07d61c8c9258332836307049ba8201021204340354159842a05642e741af884e147c51e419f9fae15ec782416587ca40a20a9c111066900c63cd8786802f005c018401f802e007a0a7c0170431050600b846c827f005c317413d802e27c209bc017038904ce00b83568263005c0cf412f802e1a32096c01718a5038e00b80e28257005c18e4107802e26f206dc017110d035e00b89ae81ab005c4d540d3802e265a063c017131502fe00b81ca817b005c4bf40bb802e25ea04cc017102d024e00b89768123005c4b7408f802e256a045c0171bbd020e00b895280f3005c2a74077802e2522037c017127501ae00b893280cf005c3874063802e24aa02fc01701b5017600b866880af005c47a4043802e1912016c01700590106205939c807f104c218403d8e2643c201dc3e90b8e1e2a01bc1630acd00d646a90010bd608d49878a44806710e494340318f42101c4bd401f822a044c01681cb23b10066324808280131d943b38730800f053c03287a6800300247b580191e8a11140008e4500323d1401b800700121f547b5400780ae00243528f6a800300247b580191e8a007c7948f67000233cc79b4001800e00047ae84c71ea600247b5801f1e5219dc02b80191e8a22a401a899b007a3a12000c0011eda007c794803b1e32012412880091ed619dc02b80191e8a34240188d051d0a3d4c758813b018a0fb4186807511d2446a000c0091ed6007c794867700ae001c00c8f450c961a8440188ab11523ac4828806f1b7a3a14924813b018a3d4c2638f5d219600048b38098803f015c00380091ed600647a28d9f00e6007c33786751ea6131c7ae8f67007e00cc7b681071e320b3c564866b1ee647b4327403380123dac003801f0cea3d4c2638f5d1ece19c47b8805700323d1435288ab20a2476c74280331e32010c86d8f730e120e8a019c2cf19dd007e00c8f4500ae00247b58033003d00d600c8f4500123dac32588ab20a211ac2a288a91e46015c00384c71ece3d4c6e987d9233a3dcc76e8eef03fe1ba40aa880b1e3100ce02b80191e8a00247b5864b00863c6416786a1115641440208edd25023dcc23285491ecd007e3259212800f00247b580071c8a04fc00c8f45000e391401b80091ed61f5400c8f4500123dac325911f0d463d4c0048f6b0cee00ca003c05700123dac01a8f530cea007c79480191e8a3d9c00382cf1e323cdc919872f1dba22ac45486e91e46269a003cf6700ae00247b580351ea619d400c8f4513a2001c18c8edc80af00247b582c91e6d00fe0048f6b00323d14022804700923a1476e8f190a9624ba01ac01f006500be1af8160803f00247b589ad003e3db40048f6b00323d14325802f1ea600c47ae867709e23a1401e9212806300247b5867700323d143258d0d115234244cd8e84805f00c40178eb0806300647a280091ed6192c68280671eba2294108402f80123dac33b80191e8a192c94c8f71114a0004909401f803e3c6412880091ed619dc00c8f450c961a8445588a920a2047c6de8e851e6e2f9442d8eb11dde27c476e884d1ecd007e0048f6b055e007c455802e803f00647a280430012007c7b5402f803222cc7a2401fa0a20922004c0571dba00fc78c8035003e39140048f2900323d1479b82ab1ece00c42648f53005e275c7774031807e3c640048f291e6e0aac02b8edd006a00c400f8e45000e2fcc777405780123ca401f8f19006a00647a28f370556278201fcf67003e391401892191ea62a7c128803500123ca400c8f45007e3b74940805d1ee615b42ca86550a9243dc038815512ae217406d905100ed00fe01f86851ee2007c722803124323d4c024805700be1344436812e80af00fc3428f71003e391401892191ea600d400c8f450a9600247948683244a3bbc79b807102c62a7c2e5840900923dcc1c3865506b60d644c890430ada018c0f0850f01760424758403f807e015c00f8e45006248647a98a9f04a200d40048f2900323d1479b80630ada165487b885d10be414483b806b1dba4a040aa89571ee6036c32a854900ef2824742406b8a9616ba031cf3700ae007c72284d11eba002479492191ea61a0c54f85cb081200d400c8f4500ba3b74020854b03ea1ebc777805f1ee615ac1c3915d06b60d640ee80b100c3147c566405f9e6e07d47ae80191e8a152c020803508ce17f43ab8f7680bb3cdc0048f29003e391401892191ea61a0c54f85cb081200d400c8f4525023dcc2a487af1dde0a7c5f391bd1a75015e00f8e4509a23d7490c8f5300de394201fc031252900d600f8e4500323d1424a8f67093245ec7a94031803e3914004803f1e51007e79b80091e5200647a28037003e00c440a87c7011d00c60048f2900323d1401b8031006a2162018c0091e520adc03080191e8a00dc02b86150ca20a240188f6c80af00642348f44806b1f2404740318636) (ReplayFast.packedGroup 6 0xab44ac8413059a27ec0c8939d0a3e244a0c8c791072a15142da88a31096064420e8bd712710e563c885b502c622644388a1905b3114c22c85d10aa50b369a08958830b06144fd82cd06a20ab42ee82d912b10b364ac8351055a17741ca90a505990e564ac8351007e0ab40c285dd07960f644f78395027a25aa1cac959055a0d441ca84291a3506161a882ad12b24d043c885dd02c606141668ff913460d341e442cd88a6116416643cb88a611649a083d902c60b3450943c9a68a242209ec5f508a210bc81a9341027a090a06cc0d900dd0d464ac803f06a10e9e22c8457041e177c8ff4351872e0d421d1c5390e26447485443519476288c9aa931d0c6e0d421d0ca1304ae27ba1cec7a10f2628021cbc79314750d46384866308a6115445881331f750cb63c98854807f25649a2803e81c708b41ee822b047e27740df80e3017908ae0868109005907960c2822b2566079218cc45908aa0c620f2d34b07be03846d380bd005a0f746e7823e825b10e4047823e807f00fc05681e50f1e04b42ec878f26aa1bf41ec8a1908b2114c2e8855110e22264489851f0c010b663c7931d08a62e949a0903502c613cc6c08d8514320b46229845908ae174416842cd8ba2154c43890d884a71e8482041e5815a28c40f285d908a6116450c85d10c060f5444c41e587b200fe01f8938820f04349b6403f92b20ab401f81e5034e06ac083825314324d141664253834227bc4b389d9086a08fc209825301050ac620e82b1127d0b3620990a912261b541a689a885632124150c84104db147c2da424b8dfa407a083d3210342069c12585d9020e47344ba410788aa115c07c8253020e242428f832d0b69094e03d84551e95092e3c7826c807f0ab40f2824b12b200fc3c7825304db4a344ba4253807e079415689590f1e114c9a0825326aa27bc2b08f3e84a7115422c85d90afe22043f3934102c607ec1e28190807f07941568959007e115422c85d90afe1edc44d85b504a627bc990851f1211094e96089fa807f0ab40f289590496094c01f825112d5094e0f28a19055a176422a84590afe2564440884b1476107449f8d3713a5092e22a84590bb215fc44087ff059a092c4a692c1128d092e119824b13de4c8407e8908849708cc12592c104e5092e07e8c1d04a508f6031822881c7171407141e5815a092c15081e512aa25c415885e30a8a02b4229845908aa104c1368d03273a3fd481a890f02c613cc04387710ee626343c786fd047a21bc46a8877130e15fc2be89df03421c8c21a8707047e4aa49a4927884db104c7fa903509e61dcc13691c68563114c79f41e5854236342e885e30eca15142b6862508a6116430f86190c46115422b83a105b20ac443785530aa205b40f291ff0eee1c0445f88bd116a22ac3638351072e125434e839d09861304730439d9caa133c7e9439788aa0e5c7ea8e5500964c421cbc3971cca398c8b9801126210e5e03a93b70b2d0d46229845506a23f147dd8e4f00ea45ca1a8c4530c3e186422a84950d3a3eec72784c91f810cbe3c884428543092c1508958865b2194289430188b211549b8904d19f50ab60568a30854328ec3c990cd12e909468a49035268204f48f4424b815a116422b820f059a17940d3825111021edc3ff82a1046a0f5c43585d1146a25544fa8797264204b6820890e815b0e9c05682ad065a0e8c19782a908ae092c507895d025a10149ce891701fa349495c89e68497092c1d18351065d092e156832d072e0aa41d3859d073902b6156832f060202b499a8a28815b0cbc15680ad07920f2c2f2824b036a4b1c4f3424b872e1754197845308b211542bf887910e2092c2a843cba66a0cba1e4c32f072e0aa42ce8a0f267619844e3936513b502b6156832d055202b41ced331141d02b61cb82ad07460cbc2ce83c907460cbc1cb845508ae2f841ce80ac879325e41a8d0a706a21e721d3c30114450e8e28c9109065d0d4636b872306a10e760d080f907390e8622c84570eca178c41d4397865e4b0450c435188b2115422b85e10a2221f42be42d988b2115416c42ad872e0cbc88487a512ea10a428c82ad06a10e5e6ca832e872b4c844844393a016144212cc45908aa115c15680fd0bd20f5c12c4391a6660e2e2848dea86030c044fd83818bda4b521abc975122610a41564351a5f2244a197c30113f50cb618087a513f50ac622c845505610cae8088795267d0c96035802d08f21592190c721203d0c0616e8300863f418497683b2863b179418cc1b51a6a113c2bf430d85460c262bb8a44860b1c4c53743038f3e16ca180c913060234b44ba43018552282c20d851d05590ace3b2845908ae0aca17ed12b0b221cfc89842ad81fa0ab216cc21124fd0b469208552859f012c03a80b8859b1794128844f277d0b2e3b2845908ae178c96d89868593070c50342c7820a0ab2161c0b120790b061df8926857b1d0c4b242bb88ea4d4215bc45308b217540b58e9320350ad606591ba856737442f392da8563084443c857e825b25e4096895c855b115422b85e920de08da154c79f03b10a862f58429114e167c15042a3841e116422b85c10ffe08d2150c7f90f6e0942145c0b3013d064650c819113a509b6229845504d909ce8a6823508362802136cf3f1e96130c72042638836189430f88d90fee2114522823522e2)) (q (ReplayFast.packedGroup 6 0xf6c1b3815084e715b400b82ad04e6169c1d08a1c84e7005c507825713d5098615689a30b4e267a12cc01704b2245a0b9c03102e6098413987931b4a0b1c1438173055a09841c585df006200fc2e9820d08b2115c2e082110ffe212c44c8605057a106c7f88443025206841a88207016202bc5ff83c3077a274c6eb89e2857b0ab40b98261057a09ca163c173055a098413982c7007d0a1e0b982ad04c209cc3c9803f050e0b1e1fc82bd983a0b32143c163055a177c018803f0ba6083422c845704421fa46d2883a84e7005c1ca82ac84c700c46d2426182e60ab42ef8017006200fc2e9820d08b2115c96082630b8208443ff87f3113218141438a01145209cc1fc841b277e3fcc2d081a1025224f40b18a0f04c2245a143c713007e0ab42e987930862480c1ee83f30442058c2b585670cca170c3c4878b0d7a01e2131c017147600c43c98da482e70ab400b8031007e174c1d3828702e6151401f82ad0ba600c41d385df0c06225c43b80170c4a116430f861908aa0c649b8872d118622f437f8e4c82e700fc15685d300620e9c1e885df0c0622643f5822107ae21c444b8877002e189422c861f08aa0af46a1831926e21cb446187db117a05cc8d68263143905ce01f82ad0ba61894229800d000a116430c81730e02154215ec01700620a1e51482638f26386a12cc03f055a174c106851f04b1005e018845908ae0ab401f937f11b217741ab87f30ba6005c0b18221079e1dec3919305058e098c3b2820d107621bc3d0875d0dfa1c5420189ca802f0b1c1318287055a1774018803f0ba6116422b937f0eca08348ff87f70f52005c376842a802f098c3d48017058e116422b82ad007e4dfc46c85d300621d9410685dd23fe1c8c522877b05a2108c15e401784c61e843b086a9002d0b1e9608262850f24e4156803f0ba6116422b80310eca08342ee91ff0b5a282c01f82ad0ba60834018845908ae4dfc44c877906ae1fcc67b87650bba47fc2d48a2313a60acc50c4263855a1774018803f0ba6116422b937f11321d9410691ff06ae1fcc1318287125211443bc8cf70b5a27cc4e289eb05671c6c8784287855a1774018803f0ba6116422b937f0eca08348ff83570fe621141fc841d08863fcc0fa893884c7078c14382b312ea0ab422c8457007e4dfc46c86430ba600c43b2820d0bba47fc1fc830d07921f8c13142b3855a1774018803f0ba6116422b937f113218143fb88d90722259a143c03f055a0d5c3f982b303820b246a08287006200fc15685d3041a0b1a164c2ad006200fc2e9845908ae4dfc44c82c908ba23f2164c2ad0bba00c401f85d308b2115c9bf88990c0a0d5c3f9935b026a244a159c2ad0bba00c401f85d308b2115c9bf88990c0a08341ab87f3108a0acc22e851b11fa23e448183f9083a110c7f982cb077a058c48688ed0386489a159c9e3055a1774018803f0ba6116422b937f1132181428d820d05660b2c16489b30b3227ca164c03f055a174c018820d05960d5c3f98ff302c6215c1648204858f0acc4d9403180620b1c3f98a3b06af00fc15685d3041a116422b87650bba1702163c2c72582286401f91ad0f1e41d44e942c780620b1c15684671401022e312861906de1c02018c08b058e27ec12b8a2300621c8c1ab83938f5225d21abc2ad0bb2116422a835680630ab416389fb04ae288c2ec808b0f1e115422b8855006225d436b83191a6a17f41c9408b858e1e3c4f190b5055a00fc22c899d144627ec4e9808b25821bf450c859b10e90d861b08cf4858f0ab43c882c7082e106c51d89e323fa25d2163c2ad0f2228ec235878f0e760b1c4e982d98e2a1d72163c46b0f1e0ab43c88465067210ec4dd8eb912ea0b642fe82c688d711ac15687911446286451d859b05b226744e942d9855a00fc8d681710fda21cc16c446b855a1e4451d878f08d3480c90f87170d9601e2232ca3b06720f742188a18889f1cfc39a8042856f0ab401f85a9056d11160b1860c8117101c3cb876e80771e2c01d83dd0116173c35f877087d31b4c3b941b78fc606da074c40f01d208ba1e5c0a925c2027401640ad8a4e46ea037c5f500de091a01fc0ad007e28c21abc1b51a6a113c2c142858e460a12120c08f048900fe4ac803f07d20d5c120438b871616a41e5438b9262168c5094357807e0fa41ab838a885725ac2d3896886af10ac22284650a3e0d5a233c79113f50d5e091835688cb4d0481a938326e605d406292df005911464f785a9125111169a28912885728ec01f8793206a4c7427984531e8e17f499f8f3c8807114c22c85d10ab10fbe0e3903507db0384078802c87d300fc1f483d912710fa62d185ad082642a4389903507d243c451143e989e64b8c50343d588de149c2e484f68577074c037806305750f361e685a90b46287412b8a12879b24f449882570797166c49b4241848224e21e4c00d0016116422b820f083620ec1518843036e0e6c22143959452166c50e438b9446166c50c430d88b2115c10792db0619038e99e80eb256605d4071430d88520c321a8c90d0b362422168c96d0b3625aa166c9f30b3627ba131c45908ae083c4128262848316a450c41918c0a06161c5877c81b317d4115824101b2277201fc03f144606141a882ad12b2064409e89752582083c2ee87651272286471782d102da274a0c8c18506a2) (ReplayFast.packedGroup 6 0x135c44c85a70fd61302272c4e509d2143e2e984f58ba22e52274c5dd0c0a225c80084e90b4e16245e544e9883a355c5e344e599b617442d385891791135e3fa8bc0899f164c2c781c71109015e96e873f00ad13266608c8d235a2e2a260ccb3170646b464342fd838617d417e442b9ff20c142d9851f0bf614b47ab800d0a3e17ec296821726fa407c26087090a820d8c215803385d600ca215c11d1eb6142c2d38cdb0dba31d2182c305038610aa182c539060a10ae208842a898b29848d68aa889831d4480f43e988221c441f444bf95e616a45e543ab8756298c5278169155912d60828a88895f2be455944ad8bbe4e4a255c1c7037a037c81a44578e7e115c097449787720462240d3d108f741844024475883a225c451898110960cba0c8d00111aa21040c8446d8bb60462235c41d17ad119e2ee889108b911968ba875f08b241e222dc45516460ee458d44598d521abc02144578e6a1d4418042198872086222ac3bf078a3212215d2dd085642a202bc53900ae113c229c4770ac51146241804288571b4c366844e8807053436986cd089e100c021430186020532201c53f0df50f361fa866681df071c1e640df81be03ba1f1c075249d0f5e66d85a719a50f461e285a902310f3e2fa8439048a090c0e6808e879b06f401643c9890a13521d3c0df0fe103161199373038616542a0807b005a03143f843a18bbe1ef447d439f872616ca1cec7a902e50e5e391924b06690e5698a817287271e840b9438b803a00440cd432d808e349a168cb3b0b52335a166d09b04910b1e146925c82e705cc5688cc50f3e16cc19642b7a406487c3658076855b104496c425d853240aa0dbc5d30b1101e603c93da82e705cc66e40ef81de00b20b9cad102e6097c12e8cc517320cb428f84110ba6337c2ee81b70c0a22643f5935b0196493212fc2d11989097656882ad056d06b61fd88d5266619e4800872513020e7c0d68373044f097412f8226855b2fb456882cd02e72b440b99259056d05ce1c58ad1055a33145cc82c7072605ca163cb990ba60b1a18cc79321722154905831887271e4c97390b906322152156c2ad15a10e2e56882ad06af104c3c99355241602ec38480930e724f6a1a8c793025d0cb61a68c4a86331ccc04940318a7a00c205fd121017d0c360b681fa86031b4c3668042859b331416682d18f22337a166cc790282337a165d1231d9d0b2634a874e856f0adc62542c79732049c5e742bd88720bac2078233057a04b404780bd1c46091215ec1751fe90ade1a68cc4855b31e41a38cc485470ff411142878096082a139c6fd0ab109ae0c48204830b10740c2426388e613f2119c40f25e9089e113823284c3179c6e54259883a106c5e840079ba2337a002c005000d003e002800e84af00143d94233800a189a113c0050f61084617680be83d3134c3498d5a836f0d1c63c4185883231ea0b9d3691895020e08a80828283147c0d741359b8e24fa099c3bf1ac9049e22d8127026a4e6a094c8d51bc903861cd826a811b20b4859408ba68205d481a9383025a038405e403f88521d94107900111aa0e7c41b403b86b2370a018c17d2219005e800800b91aa0612004c3e71b7d001600580171432002415b8939000a29fc01d8723002e00c41568a231432166c180403b865a001200bc0d70009002600489fa801b1e4c75c4005800a25d2004c393000b05cc00285390012002c2f98017271600343b7870d007e1e143a4803a807f04c4099858e801b17cc00640178be614e43b587710e3a00361ee83e302821b043c5400b802e28ea004c017072d001601f8129001200141fc8210801304a420d8210800b04a40f4821102e615b415685df002e00c401f85d30c4a114c00580050c3e186422a80091fe2353c1518d5f0fee40046c28d890b1a1fac44b80010446088430281f5026a1cac46188cb20fa22f43e492af011635e46cd866b24da165c24a808d19d9002609481e9042205cc15685df007e174c106845308b2115422b81a1001200340f781b7040a08240b182210fd220ec6c282271b1106de00b873b1279003615685df006200fc2e9820d08b2115c22188431afe20ea004c12903d208440b9856d055a177c018803f0ba6083422c8457000200342218843108a20ec3f580090441003600b8625001a002c30f81ef073606dc3954009800205cc2b680091afd084600b839c83d30ab4018803f0ba636441d340098016187c1cd89930fc600220a8c0af040d04a61568031007e174c0948da5074d04a601884551eaa00c42298f47055a177c01f85d304c605442618129079e0fe415189fb0342082400b83cd055904a60a884c3055a177c018803f0ba6083413182111132181428c845708b217043f9884b0ffe088c11080cb03d2106c094826083d300fc15685d30bbe115c22c820d04c617043f98223019608840a884c3092a00c410888990c0a14643ff81730ada07a415685df006200fc2e9820d04c6084444c860502e6358412b41e98246051415685df00620034005800501f208dc1198e47084207a43f0808c84af096412b88fc84c3058c15685df0062106c2218ff1046e07d40d080f9040e051c4724151807e0ab42e985df08ae116410682630b821fcc42587ff107205cc2b680310c4a002c2d9826107fe088413993d30836110c7f881f505f2))) (q (q (ReplayFast.packedGroup 6 0x1b1e6e08b388d7f1e3c6f9430b87760c2c67b45818b46177421187290b0216dc44946bd8e42455a200c7a1080109d621482748d5f174c3394581930e06ac2c046a585e200b2351cc5d067e30b2350c3c51c651a7e1df8e3486f71fa443b888e861705a486142ef905e37c213ac729061508462048217086a0d64989914f070a0bbc13a837b00ee084234ecbab06922e9a34dc59327bd1a6620c893e84e309c4049468d820a2a3a22ac4550d1a46841a68c2e8cab0bc432a4695869a3142349c61b127d1a3e617833f18bd1a361fb83f5184519f644c87eb0cf919fe8ef8b9e870f0fac1f083868cfb3fcc0b18dd684230844695467ba22248bc0cd461f82da187a2c0c7290b0119e69608c94872f0a341cb930a8cef04448748d408ceb4e0c88893408ce710a46a14671884a350a337c5d1023119b620d813283cf0fe42e985df083607bc301811903ce303a30ac615088519ae1fb81328cd32cfc3c88b2c861b0eec18645f983aa17e216cc72305b1199e29f8cf48ccb31443c88c388cb32b0c3c88ad68c9f0a34431833505e6193c8de465791aa40048a689250342372232ac43321e5189631291568ca70d245f74651851a02cc8f245af97861e445ea41ef87f219442d791510fd207bc51946519fe60fe42d781f522a1193e3a686e28c97177c325464d91c63252325c5a91d210a0e36e82831f51192621387652649191e36e851b1a41191636e8bd48c6f0f7c6df463595ea16b45e4456f8ade16b42d48c6a8b1b17ec9d685ad0b1918be59f85a919b5019e0338d7683cf079c4af455d91fe15721a2c79106890cbe20e832e8b5f174c4be45938b5e048c2c945518a3e38821bec3fd0aa10dee1be837a858f10cc16343ef8b3633ea0dec1bd07dd006615c801885b711bc16d43a588460e92313c791123506be20d81ae873f049c1cf43618e6e0d82167c4c3059d18962198dda832f0ffc0cb44ff8bce13fa311c41b1a9d03d62cd80f48c431774382461f8b464d4a1d2c1ab0749186e20c841d08362ed230cc41908362eca30ac4171ad517a62d493e88bc3174c1fc811889d70efc27545cd8776405a2e5c3c507ea372a2e4c7931161171e19f8b068b63406c62c44eb87f246820b5c16b191105663108dd081b317d498e9035270613ac0ac80d88b5f319c1a08c388b2f1c4c2b145939a020d3460a404f84fe014c0278228839f120c354873f0d3101c614d8070827316d43eb813880e31d341d9404b8a72012c03880b88097012c023856480e301c403a92fc805f073c017458f95d216a45ca4127824e16ca0efc1df1c5a38e40fa8e408ab7156c5d9458d8b5233322c5c9811e6516267988f5703ee38fa2c3c0ef0411049e3d081268adf2c3c2d38b0c8ac311643ac455f88b213622aec02d01be03222adc14117a915666c391ac8aaf174c2d38ee88aa30d540b492aa859b05b42d482cd0c01153e2d4816d0c020dcc41588a2824f4964093454b8b5232fa2a4ccbf0b522cb229dc5f50386086228bc0fd01fe2eba215c7150855135e269804b09b11306227876088570e1c8a790bc835f107420b8bbe824f378c0938ac3248a06bc7fc812714ca10ac44c88a30fd6212c7f991ad079a058c1d5927d156910ae7fc8127035e29942ed93c50c0a180c56685a9235a05c43f487eb11aa21141e68ec31b662b5c55c88131ba220141e18aa3051a2a120d7caaf024f10ac093853b0a92174c22e88990fd64c140b1910e824f14ec0938ff90a2e176c28f854b0ba6117444b88992002414c3f591ad0982135c07e90e7198223cc64f85f3034206ba2a5c5db0a3e2e145a285d101fa1fd422e84ad11e62e2c44b8421034217cc82981af16f1145e093853b0a92174c1fe845d11321fac98291ad23be088c0b18b270196145a2a4cff9024e2e2229dc127191511ee33f888c860b024c09f41af8e9611ec3c641278a3e10ac7fc81af060a14ec2e9812708ba226445187eb10963fcc8d691df079a058c8878af124fa2eea29dc4110a7617444918b948a7716245a545158be61e4c85d4305835e3fe428a85d3060a117444c88a30fd6212c9be935b1fe646b48ef83cd163e032c0b185168a3b105c1c145158bea085c7fc85150ba210441d18b948a2b06bc22e88a310960f349be894a835f3fe40d785150ba6049c5dc4515968616242e8924516e506be2158ff90a2a174c22e88990fd64d6c7f980cb02c6003430681af0a2f070c30686d50b66407c1f487512256165410385971b7506be20885d308ba22643f5935b01963fcc44b88d507f2145c0d786430e460d3c57b86b50ebe1d843b4902318a9145e64b9015163514567fc8b7688f7165436b847d0a2d10ae7fc842b278a11ec55e8aa914c2146c2ed860511321fac8d69245157d11ee2158e2108f5139628d8aaa88f73fe4215847b278a177c302889720023fc40d088a3109622643f5939b083613941fa83cd127e45441e18515235a3fcc0b18205248a293a28ac0f914be295c08287432616296a272c1a114ba0fe47f9915102c6079c1028a4688f73fe421593c509ca2abc92285db0c0a226445187eb109646b47f983cd14e20eac55a81c308f645e2272d3c514ba29542ed86051146212c1e693d689832f045db91ad168910ae922851f1ff210ac2fd852d1ebe3d5c3c984e5178a4eac26084e98ba617445c244c18c0a) (ReplayFast.packedGroup 6 0x34ec1c286cb1bea01dc8de87cb0ebd1b7e3988ff302c634bc36f872f16261de42d68c6c8dbf4f541fc88a31096110c58983bf18b916c62d885a30b5231ca2d8cb0f0b362c42275c71f001a4df4275856f8f2231fa275c7311fe6058c2b7872f1146212c58986df09d616c22b7c7311fe6058c36f856f0e8f4ebc36886cb0e161c54227845988b21d7a398c7eb108a2c4c2758c5c8e5f174c7454201886a0d649ba81c11c16041c100471f8e5e0e96206871e84c747a48a48e1d021205dc1d280bc821b149c086822b0256098a397c6c51bc61cbc6f387310e8d1d264a5898717311cc60c187450ba610641498733067e311c62586dd0e611cbe6f3872f0e8f0cfc628472f8e5e4d143a2c33f16c91cbe1fc833f0e5d1cde38d817f8a7a05fc2b347339a62378480780af16a10a4e14981870526070c05182028e63166c5f8472f960e106436e872d8ba617745f88dcb120e07d49e5472b869a311a38fc79321a51c7619f8c208e2f2d9c4c38b5c8e1b1c6c4da92f70ec61d741ae918c8dbf1c6c80246c58d8a2abc5518de327b91b16362834718a91b1621f86b19bc61a6a33bc5d108b918b628f8f1e89f716a4623415b88ba2aea052cd4102221b7c0dc812a81270a34219873d0e8e4c2c9a481ff075e024c085810f02b61ac401680a505bd0e8e105871f0ec504de09b830702550a5e89384fa837706ec91740e987be4742053ced71d9207b4716409b9cba35bc2528e52806b029c04d802c804b009436a901f006a078c9d787130c5a009480f80350746104407686d5204640fc389811d275e03a414b8f6303ea3b62316d2fb033115ee008819485ef15cc2bd81fa852f078c0cc82f71d9e324c5ba4035806a00946f180ed0daa407c3888b3d052e0c4c229d28104fa0e96051820a852f009480f87110e12104407686d520461dd408e86cf008616cc3ab80af01e60b7c07d829705da0b5c01280fb05da104407686d520464f321d1cec300490a4e9b98e5b045500d601285b30f263382004d001001200d46f5829301f204ac8df802c86eb0fec1728676860f0d7c0bc930280bb072427e805d07610c1626d8a9b05c10bbe2f183a50e5206ac17742f783322e4c76742e98d8a0c1a012c025262a3322163c64911b1087e0578208836714e4537413f8a7210ec2f9813f060a1d143868452807f149c699403b81661c72012cc4f058e1cac012803b17a6044401f8d41037e06e409586df0e2d00fe9a28b9d042e32bc670841d167a0efc01f8c9b081a379c27589271086336446a898719ba06b62fa83a2807f32bc59e83bf268a2e7421c811119c210743b283551286336401f878f24164b6490183e11b5a18cc460403f86aa083420e876507ee13ac4b181b319b900ee0128caf0e5633846279345173a06b464d8de7275e370436586d119ba00ec1de8c0b0e2a113c385875f0d56010a01dcc4f0e560094657803b167a4d145ce8ce1035a326c6f38dc119ba389c66c85d5083a0fdc8d08bfd10860be401f41ad883a1d941dc8355092233740d6878f2416250c66c871324061d74365844e8367210c42288370fd646b466c860d02c60be410f41ad8772124466e85eb07ee28b48d08623108621140d988d5007e1fac4138a4505d20b9c8d681ad088a336201dcce10bd6083c20e876507ee0efc31690b30f1e379c3fb8c9b104e0d543d682f706ea232437e91c0804b1cac1638c4f004a054c38b4025858e1cac6708bd300762f4c01282c70e5633846278c9b0e5a0f0c605930d088202bc9c78dc3042a0f7c37186cb11ad1cb69a28b9d07ee1cb43c782b719b246b43f490011bd6453407c81a10692478c605472d8bd610cc20e90d71b96188c42188450dae06846df80350fd635b44cc83df053646b4021938519b100965e9872b19c20b1c627872d00762e745e98b3d19c20fdc64d83c502d20d24605828d004a3b3c3c7819925b21c4c1ef9301253a44544d0472d8e563384163872d0077379c01d472d88262cf43958ce1083a0b1c6278c9b009e1cb449f83490f1e302c05d828d25411cb659e872b19c20b1c62788432002453478081a119ba1d0c9a487168e5701e416342f390aa42e4399913f0c0e38020a9c111051a218c985815305e640ca27dca9b264e13ea390c0b10e3b149c0a246e189261d7a312d0550eb5181e3c98468899f1c541ac80770c490ade90582b684e71b2c303876b08c609ca229d0f1099d10ee38e845280f310ec3c9920b00f202ec1ef86e1012635b402146e18f261c2485040798c621b8403c40d38da2034a38bc3491815185e2cf861680770d6438a803b22ad013e2099323009d0bf617e93728e1f0fac1ae8dac8cef1b744804201821202bc0bb8200836302bc0d8405f85d6017a32bc76921090b5e05e8208858f31f419f8c4e825304a432b400987d60022127c793049d017e6a08269087204440dc81bf0cee017c36f42718e7a4c5c057930b051a4b8416b82c703fe042c138802c8e0b1e4c37346df815e050a32dc097269d0d860d0820882ef05dc0c3802c849f42ec39e90930b861b8436f836100861c4432d876a849b093412788368e03293c1a68b048dff171c59646fb95b60f0c56f46f7a29e4e8a248c35509211bd61dc8ae08de701dc3b046ef88fe219a376cae3164e05c458b46e989b61a2426a46e58f324d32364cb3f1642)) (q (ReplayFast.packedGroup 6 0x103438d8365033e4e1436584cf035a064c39b8c130872103410b83f105e210c438d838d14f604b4016829f051e02e43714193881a4e148a3843906b61c3c08a808f03ba11e40c98568835b085c0d640b985221aac16f407d89463f4a00ac01520e901be088843920e2074c0e6806f025611f2020c3eb07c20102033c6030bba2cfa020c65d1ae5005610b8365033e0054809835903a202441ac840d182610ac4d04015933a005200cc51f150900561b2819f087210349d786d1002a04446a080410e1e10aa00ac01506ca067c9d786d10d961c5420680190eaa1aac3718043051e0d7403380910dee29ea00cc365033e4ebc38a840d0872085c03e826f079e0e4c170823f022604544c480b90652125416b8eeb1e663d947b080191e410b866ff829f06b629ea03ec6d1081a10e417082df047e1c3c03e8091085500561b2819f095e3504020830f0b32005485e8715275e4cb41c444af86ca067c21c840d1bc64ebc32b86cb0da20fac1ae8043095e1a2c3428332895f0d940cf871508724ebc6f1840d0cae1b44387811506b6023c33783eb0d960d740219073095d19be9758df8895f17ec1b2819f085a1c54872866f0a5a15447258bdb1e6212bc55e466f9afa4eba2dbc6a9205e1a2c19d426f84de37e22bfc72309fd15be35290e280e701cc05b45699c2e15a2282c3ff0ba6088222fc6ad0d66010a204c5511ead0b8608a81130872085c17082df065209bc4c4430f822210e410b82eb0812117c0768d67061d11f617891be833f42040cf433d977a16045ea41f9963a3704597419f9bc6067a0edc51b196d067e20581c9040226740cf84010dfe109438a840d0bb2168c0d388a71bce1dcc60787f920021ff483a85b70ba61f943db889711be23ac2bf85b50e46076c1ac8dd70cae058c0fc84a3067a2e320edc56d0e921d145c5419f83921bfc0cf81c908fa26746f3840b0ce21744534866e833f072423e8425133a379c205819f073234dc0ed43998ba2166c1cc41db963e370459b419f9bce102c2d181c908fa08042b681db043a103434d8daf01d6058c0cf447d839208042004399981e06d4602419f884a176433881a7114e16dc50d87f9200223ac3f287b7112e07e42bf85b5010a11f42828519033e051c9528ef90732252a290c021173d0e8628f83a0896b177c858851b1d19102e84081bc82b3177428d8158877b174c2e88b48837b379c0e481bd198a378c19f8c4a86432e542d38b8c837b08040e48521077a06f4385840d0e2a378c4ce87730da21b2c021844f06421d140f386ff1c4e1d7c33786a90b4e008466941bd8402072429083bd213e102c38581c90e2a26743b986d10d96113c0de856f0cde174425a466f8042336a2b7c4590b1906f620587150ee61b44365844f0e16010c0de875f0d1216521dec5211bc60ef2290cbc3133a13ae0108cca86430c842e984b48643041454485d1067e2e541908b6489cb146c5e3440197860ef619f8baa83c3147c53a41c998aa002698a800883171ca4771417f8b4e148430040099bc61ac4004820102fe34c46f08b51015e4e340d088bb031610342188e27217e25444f493c30f1e0d6c0f08dcf1766315c7f887f720021fac44b8b6f0ba64d6c30280cb122105fe100800902fe2ecc6f38c67077a31e438a840d0ee61b4436581c8877b10045b78c7508360fbc33e84e483931c2c227875f00861aac34481c90b2a06847f89001108631745b790d7077a2faa272c59b181e06d462e417f8306002204ec18b1bc234c438d8b51201e081404e8e2702fe25440f040178bbe005a200c5d30ba22db20e4c1c90e9a0ecc34b8594831b0fdc337400998aa42046f38b13040200245d98c6703ce2dba004c201133a08442058daf02f635440c69075275e2ecc63a85d10b52177c6f193e90c06225c62e83590cae31fc214800884233fe434d4201842208043d48c66874b261c39488db0f6e13fa131c5f7042e098a100c21104021ea464543638df20d8a054c0a920890e2e888838b1c210e1628f84e484030e94100431590fe238a149cae926d62c1a100c211062a0e142008ccb09d61e3c149937b040215bc6f18733198a32fc2be88db0f6e13fc3948ca28d3f166c65f457d930e328a275c29309d6047436e8de7198a32fc2cd8fec89ff174c10685310b3603d427f857c8b63166c9b5431584220c541c284010adf01045c443858422379c2008ccb02822b0a18acde704220c542008b2c862b174c2008ccb084e1b745f885a90b4616b46628cb7056632fa179c281064d0b5e2d182c18b362cd2128c5a30b362cda108c21104a23152131c79305e50946362825104220cfc1a18c2117de03b420886d5062a02bc07982ed05ad0946131843d04220944160878f0dce434c1f98b7716320ce406b91fd1932325435185a30d3d0b06131825104222ddc1088263087e1c1437f841901ae47f464a82c11905098e13182110d8a4d145bb426384224fbc1088c9d07f2106436e872d1631084638f86c504220e142b7843d0bee098a2b7c293040215bc6f1873318ea31e49fa889711aa31fc4c38c5c89d71ccc204870c84231b1438f8211070b01045b742118e3e13ac10883850f1e1034869438581ae0e12108c56f04220e162d8872f11321fac589901b18e9084638d8de70dbe08441ac8217081a451c9c28dd70d7a) (q (ReplayFast.packedGroup 6 0x1e2ed820d0402001c9ba937d038210d407c8c6719961d9421386dd0efa236446d88dd0f6e207461c82e525620c9c1a98cc5197e0a042bf83b6800f176c100820d18ce001c9b7841519961b7412a877c800f332c633820d000e095646c8c390c92328a120cc330c92327a003c57d000d08d65c481f98e8a2dba0e8cdd116dd043e2d685a116510106064810e80130d9484081f903a201041008009067e2f0a0fcc1d106ca01041008baa83e3182454841d1802a060c1b2804108160054840828f03a2174c2e8899d03e208d44a8850e83e32d8c5b389511b822d720e8c3650082102c00480150d1a166c0f881d112a22e520e8c1f106ca01042058009210207e4346859b051e08d40e88b94846b0d940208009084a102c2ec801505ae095412081a1046a1ff446f833f041715f45c541f186ca01042058009210207e4346859b002a26740f88951067e32fa0f8c1f907fe0d94020840b00124204346859b05ca0a3c212820f002a17640f8825513d209041a981a1046a1fdc3d68765067e332a0f8c33f03e2327a0fcc3650082102c159859b002a07e44a88c4683f30d94020840b0566168400a899d03f237546138dc1188507e62b6820b03f10ace1b280410d1a0022147c04121021a6a120c0af271902761a48b568093225c8008ca31a6a3312020c0150082012404e41f1884237040da83a91981010600a81830081034e1f6822e814b177c30180a52276225a052c3f70bbe180c23a894a808301240208bab133a01045b28015014a07c402080d303f2312c105c59b1b8230a20fccc490b363132069c015014a010498f8c3903f2314461685df0ba6181428c83f90e161c5400a840d002e1fa47f9935b02c6032c53d8389070e0f9406987730e8e36b4365926d1b9e113c23284f683f3106c00a85df112e226480087eb046a03960728ff283e3177c020801503f22d8c2e889cd112e40044ce80a516ce2d742148893229a06840f841f98bbe00542e98603112e226480087eb0e2a02940fc8a891fe23fcc07c81a102c629ec1c4838707ca0cdc19886911b26081a0fcc015014a26742e98041210230ec61285df0c06162c44b4041809207e41de804104160904133cbcb0b362f3a120c747178d082e2d38bca8083012400a80a5133a01049e18603112e23545e78bd5130e2ef2020c70b0e2a103406987730d96010c227875f0d0a1aac3458041210a0f9419941f9933a07e41058b95002a02941fb85df173e252c23a8dc1139a2e643a38320841707e44ce8015014a082c654826719b5082e00a80a50416166c2d3824104ce0a3a052c40d014a375a147ccad0e8e329a133c7650ba6106c1fb820f002e1fa442193d32766454417c816314f60d4c41f83db11c21ff4522839b1fe1005e2ef85d308ea181420d801684830f5c3a38cde84171c542e985df081a180c544889901f21fac9d9816314f60e241c383e506ba0cdc19882670ee507e60fc842d171107e60fc9081197d07e64ce81f90b36169c2168cc50e8e32da0fcc7150ba6177c301889711321fac9d9816314f60e1c1f2842d0e32332a0d2c5db26d5061e287860282ef06d431140a586b23ff40bb821b0ca9012600a81871a8206fc0528048831b35040df81b904d2044421c80a3015e15ba0c3c715002a01246ee8187087236d440f8240830f005438a818d009210343b9818702e607e40ee85a10b36069456341f9816a1ad410486e11af9012620687150ee6034c00a843918260d6c3878113022a023c0bb83890092082a0d2c18d002a061c0b9859b0e5632fa0c3c5f50386396c10c818723660e220c6c439089105ee17580fa802b378c00a414b97e2224c9de9211181d052612882d082672d3453b93591759019e20b846c802b379c38a840d06ca067c4ce908101a61dcc36584cf0266052469b801500ce052c3638c048297052c20d8b3b07322cda033c5df0bf6485c0bd8d3706ca067c3858043165a30145838b3f166a0fdc2e887f508ea019c3028a51275a146406480350906157a00ac01515e5052609980d306ca067c20687150ee61b2c267899d002a2bcc0a486c8829707e4594414986ca067c00a899d2102034c20687150ee61b2c267813315e6177c3858b2d02920acc5838ae9167e2cc41fb85d30a36181423a8b2082932c8422785df0bf62c1c59f8b3507ee11d44e68459275904ce0698365033e103438a87730d96133c840899d029234dc90b81630296177c0c6841b180a069409983bf143e0fdc27d418d980a32fc21081a51a99052e00a8d37178606bc60283bf17aa2eac25f8bcb0bba06320a4c0d306ca067c20687150ee61b2c2679081133a05240a5828f05c233146e08cca85c332845bc86af19490b5e5cb8dc116f9052e0a480d306ca067c20687150ee61b2c2679081051e2e24651814b0ba60acc9f482918b5a32da147c5df03ce106c4a5866b16c9052e2748ca30bd232fa0a4c0d306ca067c20687150ee61b2c267899d002a052419e8bce8293176c0698365033e103438a87730d96133c840899d002a2f0c5a58bbd035e0efc2f085ad097e0acc5e340c985e2042c27180dd0191043e29380350292052c087812a84df149c85b40d38c5218ac06941dd8bf614b420441d3a1ba4c1a00acde3002907462068430839b460c44c41938a36334205cc519013e154200ac015228e) (ReplayFast.packedGroup 6 0x478c4a54185813a2d3a0b0c7eb041a46b415193051752031c5e6415b81960a8a06ad1ad197d02a698b8433037600b202cd2cd00b100462e784e30649001e00380110152015e1ce82170bea070c29c85912282015c2708584818f0fec3b2841d22de0cba008c00703ca0042022c0d5129500463d480c7008a02a400880d595724da461640c78f5201144a58011838202a400385fb002204b434d40458f52001c38980a9008a1a6a05cd367044101160038137071e15b40c28161000e15b41c78137030a10e402285d30bb202a40df81b9017a023c178847d048a438c06585c30172159c2b1816309e642a41f9936704490116054804516de29941a08b64808b10e4224815a8023004c008818908f20354063852d008a47220adc0070e26056a096c12d02f208120adc007071e15b409b815b030b061409681790a7a159a0c2c43903720a7c04785670b8609120adc007026e056c0b0c12d02f2080a0adc007026e10e40548109071e00240df81b9017a023c178847d21c6091405c85c30ac62a6c23784ef1e1e3cc41dc836d170616847ef4137831211e42b5410980122dda054c0a9229247a408480bd014610f42fb8e1d018e001a083c26902c1038e16180e28153001c00480a9201a4dd408381c1036217140848137060e0a5c016806b014649ca054c007003208049608713007e02a407185ff195a33142ed83f50772372c66f40e38a720bf2054c0070032047410080e30bb202a40ad81850b72174c5c08b7b1ba21b7428d86ee830b32c465385a102b1056e0ad85bb0ba61d145c5820b058e2d7a0adc15b187206142d08b83197208341ba418585ca0fec66586dd1c2624020adc41f0bb20fd41dc833f0232168462040a9800e006462e80070032038c05485d316dd02a600380190402038c63380a9046a305a01fc713016200fc23785270dd21b440f940a9a7aa0ee405485a116de2ff411a80cb07aa31c2054d3d507f6176408c40198c76350406485c3037e06e41924007800e006404587a90d3501a6045869a8033038c003c019000e02a43d48c32800f056c00c800700d22a4c1a38c108153001c00c8069959a4da45ca40198032003400c843d0bee001c0348185073a17641f78897113221dc3f591ad015208aa0c2c0690f522e22034c069000e10fc0b985d90b360fbc44c87eb030a46b49b5818d801230820c2c007087e05cc1f788a3109601a400c815b04020f341a391fd16d1056e18c801880d3006421e85f7000e002456883ef112e226443b87eb00d21314054c24303420632034c00715a20fbc44c87eb00d208048d6818480d3001c56883ef1146212c44c87eb0032002403491ad155d01a652e83cd049e297a00cc069003202a49b48c46815300640038acc80d32e5400cc0070ba201a400c80a9235a1fac44c83ef073a2a0c22e8ac2815302a42ee820108720954115824103823864391815b0bba0fbc82684fe84ab00245418aa926d2306a120c009048209549b48c1e84ab1774004859b26d60e9460c424185662b42115c00902e62aa42d88c1a82b70e4c95f40a9801208ac3f588990ba202a4541845d158902a6004822b0fd622641f7839c803301a410685d1000e10fc00c8201235a1fa43f588d511320fbc0b980a90eca177420e86430c0a241c391912b0a5e140441d40a9840246b43f588990ba2117421f8aa4803301a42e88007015207040ad85dd048246b40b887e90fd6204c46a88990786190c302872326920062120c5d100120b441a6851f068a1c8c1a7934917b1056e2e8800904561fac44c845d087e0fbc0b98a97069217e454340a9887e1744120817302b6177412a91ad02e21fa43f5881311aa22641e186431282181439185a70a32150429d8019204211cc054425580120b441a68c2082b71744004822b0fd6211444c8255079a056a12ac00915624da4611424180120fbc44b889911aa1fac8d6822b130e2a9c1a68c18845746b45588983184501a61158069000e09043d482d684831ea4530422b80d210fc0038b5b030b296419f8a5a80d3001c028839d0ba201442ed800708720a3c30188a31096225c46a806926ea07040c287a914c22e2c28f80f50e460a120c2cb65000e07041a48185142a0d34391934914ad06161a49375022607045ac83cb041101a6004871700d21124105406980d20f341a68a5e80d30d3452e4007800e452453f81b900d2098a003c12b000e058621a8280800f001c09581850f520834100825502c233041208c6082c30804193816107720b820b0d36f07ca070c9b985d31026058c0b0822b04050c9e63b833f18910956100820d064e3304630825518650c9e1938c45067e31ca193ccdb046a0b86614833f18b108d64c38ffb079906165ca8007825608d43d48201235a1fac42287e911aa061400381c326e64df410083cd0d1e177443d87230a820824115c0a30455061610091ad0fd622641f7884507fa17442ed86030b4e001c0c2844305c20f0c0e0821f041202c460042e1879a316c19f8c2a846b1ea4095823485af2dac5af41d191aa0742168c009155d0ace2ec8ab1074a2a9a147c59b089205ca142c99926920ecc1d888d305360f7c6b680430e223762140d3750382087c1048e0b01460d7c115418d850a223a095c18d1a8204440df81b90256050a120c24111ed095665d8375193d))))) (q (q (q (ReplayFast.packedGroup 6 0x176c0848604825300240038bb9000e0f341a48bbd04e22e9a084c51b179602b45e34017800e176c0048bb90ba6005c42288490fd621048d68603000e06445e5401786920f342ed8bd5177a2e9c00b865109c9012602482030bbe002c07c841b046e1ff446f9001108600245bb83f5079a45441e181f9030a0424138894a821307e44a58b9f01cb4ccc36b8214818f181444b889920021fac0728ff0812f1fa43f581f32775005e2e9820d0c0a226445187eb10963fcc063935a8017002c00b80451712005e00b800b0092025c0db8a95036e0cfc03c8aa2812f001c5d58093a6d229d200bc00b002e2e24022cc3926d22b0a00bc00b0092025c0db8a95036e0cfc55181b70126002456b8aaf002e01140db85df0ba644ec3f488971fe64d6c3028163019614648dd8e20812f174c1068007001207845dc85db0c0a226445187eb109604cc7f9935b018e2eaa049c0070092024c0db8a95012e0cfc5514097836e00245668ad7155e46b400b87e922760112049c5d3001207845dc85db02c21812024ca65069a2d92007c4270c8d002e00780970126002c0948b8918ce01242e98cc5027e00440848cb6827f13ac6334129801e025c2ef80930252174c30180cf912e02a68008059a162319a007c0970bbe024c0058129001e30e42e980c9009233141128cb70a36181444c87eb088a1412024c5a1007e32da007c00f0252174c04b85df0c0622643f580930016002464582a3260a032c0b1813f0092032439e82710152028c23c8059026d003e09480970126002c2a285d30bbe180c44c87eb112e40040048c8b13ee30e466582a3260a05bc0b3842917e2224c8a68deb019e0194007850d26fe15e437885368253024c5c440dd800e2f0a04bc0071786024e00581bf012e024c06e860718a103760108c148127002c04981bf012e07e4303812902f20544112846f0a4e037427184f682a304a40a84179867e31e20a8c33f039231e463f8481002e3172094c5a1007e0276669802118dd0046058852708de135429c85f3221e089424281790436004204bc1bf0126002c04e809700123084064860718a2062400b8c4b185a08942404097813a06fc049800b0c0e00fc11180c902a2174c06480090e2604dc04b8017032614e4240860d0876058c035827f0a0a196c09487e88327064c12a8cac812f0fe420d8cdf09021834658806b0772025c48c4223819205440c4c0c9007e16842e9841b19a6005c3898ca7026e02a43918643236a44bc67c88d90a0615c49bf41518ba6177c00481510c0a062464c82250a3632420c4c5a1007e324204ec07916ca06fc0048b77031203242ef8093001609a45cc8225171a027428d88450c0a209c11142698b4209a212ac0a90e460d12112c0b108de149c88784d5090a01aa111c713026e00fc1fb80c90a721834240843b02c601ac4a5827f0cb60d541dc9337062106fe00382410126002c003800917722d2c0c8c191179e174c09f8bd5007e18342408163130a2ef20c8c5a10445024e04981910ba607e20c8c2550836177c3018c0f113208940d087eb07ea06fc08c8ff30786058c1038191015e2f7a12ac093000e0902049c00b0012024c12a85d316ca2ddc0c485b50a3609a601f8b8c84ab106c2ef8603112e228c46a884b044a0fd40df83cd02320f0c03c819118a230b41cb8bde844b00240a88b768127002c0498007044700fc5e340938a36001c04985d31695024e2da88a3109622643f5800700122ee45d58b4b079a0d241068ff326b62ef45d380c701262f52084c425020a146c256400b801604240038cbf00122e245e18c8b0ab2319a005c109001632fa0f2d00111aa0c248a6400b821213a40038b891786177c0048c8b235a1fa43f59001113201e43028ccb0852002a0ddd1ad1915005e1fc83cd002e210a0c8c3f90ba6106c2ef820f0012178460786030342225c44c87eb0442088c0b1836706d60be41038837015e488c6d84177877205da084c1bb021208940f28191188e0fe42e985df001246b42d387eb108a22648a88605078614645ef8c41015e090a0c8c1bb02120794112825503220cfc03c8c74832306ec084822503ca095466d85d30836177c19f8c7504d2210c0c8884884d30d241e68c071952370c1f5886284ab174c20d85df235a166c3f487eb108a226419f8349079a181412a807918ba145463c42558bbe400411b88d504aa44a463f42558bbe400411b88d5225209161eb8cb10ca230320f2c009192a174c2ef81510c0a146411285a70012324405881e504871ad4182415187f2174c0048897113240043f58ff1044206840b1815103c908961fc85d30836177c6078603034222643f58b2a83cb194c610410996ca042403c81f882132e540dd81e50212166c0dd8225045714845b74225837606242ef85d10c0a106c04e88432002235411b9129173d02761e6809d1732193c4a54189912e228c800884b1fe20f341a481a1031107960f281088377001c00481bb1772080c5e591ad0b4e1fac4228bab044a0f341a48ba7177a19445e341bb800e08ac0dd424188022eca115c00704060ef42ed860311321fac8d68bca844b0cfc5d941619132228c42581608407001c5a541f3a00223541c841e589ea06fe20d85df07ea303c08c81a107720f0c0c441bb80122ee20d8cb45235a2f020c4c1f9030a) (ReplayFast.packedGroup 6 0x576100885522921c1439181a103f2057463a8159867e311a0a3c5d30bb215b43c78cbf00b614c48d6804903ae05c43f687eb03421bf443988990c02146490582730ede01dc1ef93c881ab051c6518c67268a2e243c78159178642c43fb82b701aa03ea0acc147020e328a0a3d34517120834633878f083e051c5e18d35036a1fdc3fc87b702b2332c3b28729111e32fc85f82ad19164c9461c41598fee1fac3039075037632fa0a3d3451712319c100814702b105761bd91ac82b3332c106878f0dba0dd487c866511b20ab406ac7eb01a9051e2b691490372098a0a1c3b107660f7c14a80ba827f18943b541218dda05ac086c16902da2e12084c1ab061503ee6f38c8a81e7001406b820116320c3c00440d781e617dc10b856d00f2035c3c98d53217218e427086c102ba150a079d3450f520d9400280fb165e2bac08485a104a203cc5994109800a23bc44c88a30fd6212c8d683cd166e2c8c9228b09067e0d2458a815315fd03ee1b2856d000a03ec2d0859b02123f3459280f38e2603ca084c235021204440028b21029e054c583834915f904260028b351626040e92285c681f70014596841d07ea1d9400280fb15d208342e988ef0c4e2fc444c88410dae1fac460930505c60d9c1ed40fb95d223bc44b891f162503ce1ea846f1a5e039c951856281db0f1400940c7820a4d72060d2c115e102f60028b2c814b2bcc002d3150009028e3228bb2813b32fc2ab8c8a800b002c0bd800480b732fc2cd8cc4800b001402d800b1d8604fa002c00b1d86001201cc51b18dd0016005817b00b6001428c809d0162002c07682310b661b5480f84f907d21c243ab84e109c6010c26c84870242051a002c41b014a0fe42ef85d3041a04349cd8605112e226480087eb1fe24d6c7f980c10072352c3e680051da21d9451b409d80b6028c02d851b0139028e2ef80a50ba6031a02fd2450015017663a8dd119b5016e02d817b0015016e02d8ec30015016e02d8bc300b6176c00580ed014a174c1fc861b176619145ea89d517e2372c3be88d90fd601747f980bd037a058c2cd810880bb174c5d9864517aa275428c805f023a1b3c07683b9078603ec01f86d5203e2ef45d383eb07ce099c986805c80bf13944ea405b8016017c1b280ed01f61b5480f82ed06260fa422980a301e6016c10f40bd80be2ee202dc0bd00b502be2868103020220ec12b85790de2084a051c143062602bc051827c814b002c97d80a51696002c761817b045505562e8817e82a30ff499541338baa38da008c41b002100ce10b803282531cd4333410d85ea002a085c1e3002903961b2819e81bb057c1b140db8ba2153a056c5d1059902a622f80da814b029400584110daa42a428740a580161b540768411204616cc8548793014a0c845b78b8d02b22e7a052c0b110ae1c8410481550219017e02f8200813f0ff42e88171005901262ef91592359002e98a800a805b177c0e6860280271774024400b8026029404f8013005a002c1ec8cbf1a0e332a04fc007005a2f0a009c02d00262b0a016c02d07b2002a016c09f005a029603c8592805b001c016809f015202b400480dd20021ff442188df014a0fd461040a5a2a202941dc818c81bb001c016809f01523714056c677175102a604f802d000e225c8008dc5175502961a7859317be31440728c2c813f00b40098a94809f400442183cc805b013c1a6802c809f004c03c869a805b002c1ec8013159a002c0098009009e00b410e85d10d36187456b80a50b4e2b2c049c6b51b05012620e8118808b0f7c117402d800e004c1a68a74802f0f748804013a68a002a008c429084a31a2005c0110016001c022807900350046022802d0026005c00580f90012322c02485190a3632dc0588093002232fa049d1ad0fd201e405440498ba612b421084251946093c633401188de135426d80111c49011600b8013008a00b400985db002e174c00580f9001230e46458ccb0852025c25693d30a0a46b428d80cb02c632fc0568cb6805b004c06e40179712004e0498049002e177c00580f9083608dc800884321ae1fdc3f58ff302c6225c0db801300122a2c1e683c3151a29e493e802d03e1024e00b8007002601242e985df001603e420d82372002210c86b87f70fd63fcc9ad83f927360834004834908c20be417f80cb02c61464977809306ce1eb409492ff1af1024e53e86090709005e00b8007175500b617d8172802f004c02480070125004e024800b002e177c07c841b046e1fdc80088430ffa00b404f802d0bbe03e420d82370fee1fac7f990011086435c2e9939b031a0dac1b791ad02c6373c9ad80cb0a32001c0048121188e004c8e484770c0e1c4c13f811d258a3e5204fc5d30fd64d6c20d83f921ae3fcc106833f05f207248d6836707b61d9463a860718fd00b62ef80f9083608dc3fb87eb1fe6058c2e98dcf2736042c04f85d30fd64d6c0658ff302c614640048c21235a311c8e48479005a14f46ac409f8836177c07c82372002210c3fb87eb0ba61ff49cd809f151104a627e8a9b1b6d027e2e9935b08360fe417c834921ae3fcc1068129079a0d9c1ed87650a3201e46068245015e027c28d8cd2825314640048bef0a3602bc1218c90802f01240038241000e2eac00b8009000e2ee42e98129108a21243f588411fe64d6c8d681630196)) (q (ReplayFast.packedGroup 6 0x386032801501aa03643c8834b17f503661a68cca81ab005403280110cb103260b88b348163439c6e28ca481532e2c0c28cc0813b4d648d68c4880df1684316406580f2004460e878f0b661a6a024c5a30bb23a3a01fc6fd030900ee54c810514d9004600880158f1e1132008c01101aa005401bcde727dd005601d801101aa00dc334878f0b6619943c8801502b2477c3f49001067e31fc01f85af1fe224140d08cb106921d0c9a48c0c807f477c3f688290ba60d942fa8439022241ac1238cb103420df418586fd036618ba01dc5db0022035401b8669078a1e3c2d986650f22005406c84131b5e16bc96c80bb02c6106c66d862f0e7e286c32581a119620cfc63f9349029d00de3c780d500221e4400a9345007605642d7803719b6183401f816318fe361c7f940378836177c02481a1006e334c08486310d9602ec3b583df07ba1bf467e8e67196100ee00a80d500221e440e18051043e31fc1a18c0c802303ec06a878f00ca16cc332920b0cd20d9400a85db00222e242e9816923be1fa48008ccb007616bc8598059229a328c21981a10e864d24000827917f61ddc1e3825b24d63c5476583530c6606641db894f240500ee00a80d500ca19a40088b890ba6477c3f4820d0f1e16cc33285f500d601bc21c811101ce41ac1238ca303420f041858bfb0b5a00ec65b4071997200f4660406b903623542ed83fb1996319c3b284270dba0b943bf88370e460d4c1aa8ca320d6075421a80f905e60eda008c0d50f1e01942d98665241619a400a80d908264d5498e8daf0b5e4b6405d86cb02c632fc2e885a90c96328c00887090bb6332c214806b034201c2035ca1b13820f1c0ed80a90981004608e80111996319c02c86dd05ca12d408287fb196e207417981ce80cb03549a28b89002a1e3c07185af020e019401fc0c924161c4c90192d90c1a00fc09b86cb00d603bc22793010b2a46c43ac406581aa038c2d78ccb085227dc9a28b89020e176c2e98365002a1e3c65f80b102e246b40d087e90fda1fac80088d520a621cc44c8237020201942ab8601013a149c0848d6d04e6038436b85bd0a661dfc23d85108213482c2278595090602ec02183df025103861aa91ad0fda21cc3f488d502e235b413986d70a8e03843bf406580ca46b43f488d503421d942ed85d3041a1e3c2d986652416076c281850910761dfc29985350e46165424180bb07be0f740948cfd0086328c35c83550e4e0e6c1138150820f08343c785b30cca332c63380590fee1fac32491ad19460adc65f40e381aa4d145c485db002a0d943c78599020e4dbc0e1937301c6047465183dd043e0a7405d8109039e17f404e4109823a332c633828317f5035600a878f06720f7439d85c901761a143b040b19786012465f4015802a097c3c780b10b66312c03c81788163005466240378a36155a00cd177260900563c780b10896042405893450f1e056400c80150cd200dc2d985a323be035433287ed0fca04ac96c83df02ba1e443508cb1069206844d08c0c82bb1e3c084812b25b20f841ee801924061b2c389934502b2005401b866923be1fa480080d5241602c46658ca31e0201dc5e191030222010c0a985b70eb104ae9a2810902b2006400a80370cd2477c3f490010f1e16cc33280d5016204ac3c893bf196216bc0a9814f86923032095d345003200540cc810902b200dc33491df0fd240043c785b30cca17642d18e8f01aa05a42e9820d0162332c65f8ca30eca3c042988bc31076044426e8153052e2fec281825b1d31006600c812a828f15b4665805b197e328c214818a825704246f38037a7de03ea00cd34502120564058878f02561c4c00c85af007e0adc01b8791196239f4391921e806f174c6658cb7194610a42d08d35036a1ca43fb88eb0fd614bc01b930482574d1408481590162176409585af028e1e4420d8cdb009205848d681a119621fa4800823701f2478c0a78c0d069219920a3cccb197e10a49b28147194504ae09580b0813b027465b4159973e1e445c4410980f202c206ac5d3021102c63c7844d01624d143c780d50f22057c09f8c7f0b66056209fc0e5027e47f40ae81c90b661c720aec6190ba6057458993e1176505762e985b3048239bc37f413f88d205ac100885521721ce409f81850dfa456c3b5413f8ba62cd465481098b46042206ac0b101ca4d142ec878f165a322c5c48c670b46477c10685d31d1e0ff473785b30fd21fbc3f687f3021214645e18c39103221cc65182e50d7e332c9058765084e20dc06a8cbf0e26480c36581db00ee440c2b040d587fa08340b485310266154c2e086fd06d2118c26e876b05d213da058c0d50f2204fc63f815d01610586298859b0f1e4d940da93ef05b223aa0aec78f055a056619f8664816304fc06a8791268a2e7c63f8cdb016216bc85887f70fd6379c8d693ee8163336c298859b173e174c2ec856d04020d948d68171030a1fb43f586fd10e622642a9860108c6146428d8cd301624de49b0854c827f03549a2878f02ba424c39e899d243e04fc37e8161031205640e4818518e9062684983510d0a273a0acc1590e3a06162cd81d682ff15b45e5826703ae2ee20aec60701aa4d143c7815d02c205ae0bf85b302d505fe5d98c5d03924d9463a416ba0ea090485887f70fd61c748d6815882c31e3c0afc5b303f1) (q (ReplayFast.packedGroup 6 0x1e0400a4007802a04249a2839f000d042600a801101e6041a003c011000e290c19f8a4a820f02ec52840e5801a337a010c1092582041c091801504020084084836503c6050c06c801108ba00340728898829f0034008837f172e101c06480e6828710bc202904b239e2f741c540e782da039a084c107001a0d1c6654107820e4b040088107002a008407181e304020d940cc810902d21e8476f410981c604fa083c00d00420054100801101c604dc34c884501cb1fac33f40e3a68a024a067d369161102a60068cda814b183459d4021801a008459f8015040200440058005015249141cf8347014902a605480c78022017a054c0150402028c008800500160e7c006824b015102960068011159e299c037c06f2359028e3d480148043003401080e3167d008600a800d004202ec1a3934514a500861008365001a00447fc8007165e4aa433a9345250a473200ac00d002200540028021014a07245da8aed0bba028c5a091df0fd6211444c869311c62ebc9608bb08147008400680a5176a17740088015000a2bb40e49321175e0fd41e28dcb001a028a052c0210022005400280e51772033c05280c7084e008400680110146241c46c83711695033e00a8011000a03940108bb9014a031c2ee80210022005406793211785033e36e85ca814b005401080110149031e0108039801a2f52010c0c7004207242ef8011028600e42e98108807300e40108b6e8073005401080c70286033c0e485df002200349908107029e00d40a883f50d260f144248dcb10820034008850b0b5a00e42da4151a642319a0a7d321039200440068c6307ea0f142ff8dca820f0724008843718cd033e06785d118e9033e5b7842918ea177c99081c90022238c08380ce828700840088015000a2c4a063c0bd004300440108011002a001407280c70256050c0a3c00d1939050e6c391de818f031c09fc00d173d031e0088021018d041e1fa8106818f00549908011000a039400680c7026d00d60758527006904de0068cca818f04ac64e8011084a177c1fa83c5018d04ae0088005001a2cfa094c1c9001a00445b8837f1629042604b91de820f00441e840d9801a174c2e88b96802b003400880150ab6036207dc39f203e1bf46f1817e81b3005453a40099bc6002200ac0d9002a03ec083839f182a04241a681288213005400880d901f6341c63a4107820e31d40e480110212174c5b780e3162610dc094d2c118cd042621480111a86017c58941078022341a07dc0bd002b0364008814101b2003400a85d119b60d1c9608cca81b3036455140e38022038a06cc0110042024a064c6fd0f421dba05ec00d18fd024e0068ad680f300444a58bbd157206dc651405988360044795400d80f2003201dc005163100360088093000a039401d800d03923b0c38e403b801a3074008803b000a0394645403b8f2600341008c1d002200ea006c059019202f400885d3070610640f3837f00f22ecc0068c7880b301e405e80c900220dfc60e8059001a331202cc0bd0192477c3f49001183a0162064c0bd01920f1400887931e71032660e80d9171102f606c801101f6001405e83650f2601e40838ae916720ce41ee84310332032476f41078022001406c8c1d15d21e4c09f403b803600ea05ecc1d002202f407dc0790127307404940d9a68a0362073c5d100220fbc298859b1741038e831800a81c30d345d540d9983a0d5c049405980b22f0a06ac011017900ee7598517007502ee0088ff90015024e761869a80df1fac661406b8e562b32034ca51069a2c1a032c01111c632fa01ac26f09c600d202bc01100162c0c9b58ae28093131455f4035a21e11bc01880350792018a01fc01100122ddc9b48c20806f0e7c0054015874200460088065006e005407d8011802a019400892590cc9004606a834d002a019401f86690f1e004420992d901ce16a42e880d50c5a00fc070801100ca00543c7841325b2039c02480d526aa015c33485a902da174437e83fb112e226441388710aaa16fc03585f90b9a328a02bc6fd002a0194334825f0a3e187a024c065002a1e3c20980bb25b219a41b285af0c9619d465182950e820eca008c0d5069a0054032803f0cd205641b280110332239c0734011802a019466585dd007e19a40ac801101aa1c4c28f80491d1e05cc2d690f1196d00fe032801501c616bc17a801100d2038406a8065002a038c2d783fb26ee1fb43f58829113203643c885dd007e005465183550ba603543c7805701ce05c40aa8cb71b9a1bf41bc8065002a03542e9805701ce055465b878f0d6a1d848b2920b01261b2c70184c10591015e06a801500221e3c38980571b9a01bc65b409381aa00543c7920301ce05540498cb6807f0384032801501c616bc0e0843500ca00543c7920b056e050c07380770e861b2c12f803f0ed501a6034815882031a2c1d940e38f1e038c2099355263a198c07080d90f22019400a878f25b2004436580bb0d5604040a3810681b3019400a80d901a9041e260817282031aac37940e7802a019465f879119b5038e06a85df00ca00540ac93770fd21fac800889901c6055407081010f2245340738cb68203332c6698ff101cf02d41b040e381aa019400a815926ee1fa480088fb0f1e038406c87911bd645346338cbf01f2068496c920707ba0f8410482d30661) (ReplayFast.packedGroup 6 0x862058c0590f0202c203cc07900d60d340108017021630845f6800680f3016400b8021021601e42d185a9072a04f464440798042042c00b8059000e10e403581470bba078c0088079112e23540588405027a473c28f904b17ba0e5406591110b0208fc07c8139010e320c0e28bee816300840858017191501660358021016202fc00b810b082640d428f8bb900b21c4c1ca90a90a7218f205fc0b1017e03b408140bf8162005c010810b25822aa2058c06100d6004401085dd0216005c64a88e30042042c00b88972002474c5dc4079802e008408580110c9901ae00b802102162aba030c0170042042c0a34017a68a005a022c1132241005e209806101e20044022839500d61764010846b1086235443d87231092210444a896300c2001c00b8c050a3e491454a801f06922a1200bc011008a0e54010806b08d621244208895002e0782035c04500c20034922869515ad01869a28011004201e42ee804508d6212442088e300c2049c03540618022008403c85dd008a11ac424884111c60e54030889480f301e40108045002e00e4003812707ea042c0f1801101ea03340588849108216d42d4806a816300446f4803480f301141fa8021078a078c0068011072a05242ec80a90ba205b447180e70232226444d88a30dfa0f4c41387e51096105c1b981fb03fa068415f8c0d0042001c5f6814d006a1b2c3688077269100d6085800d0022115455d40178022011401083f50bbe19b46028021002e03ac0088045078a0fd48a8884311aa177c01a887b0e46372c36b841b0186001c9ae80f92242188c0d0825d0479005e008804500420f141fa9151108623542ef803510f61c8c6e586d70186106c9ae80f90c4606843368437046210fc003839500f24484118825d017e005c11e4035818600440108045078a0fd42ef8623034219b421b800d01620394658803501d61d0c8bc906101d208b2058c011004201141e283f522a2212442088432002177c31181a10cda10dc21f800d073e0e54066860501a602c455d40d3801a001c3a19349274e0c42066c00d0a3e2b5a061c0110042177c02283f50cda301401080cd01d6004402283c507ea454442188d50bbe030c43d87231b961b5c424884111c6001c20d935d01f2188c0d0843720563354310935f20c2149c27b84c302890336008804500420f141fa91511086177c061866d046210fc003913b00f1030e00880210bbe01141e283f522a2212442088e3015102b641380ac817f23548008deb229a4ccc52280f903421b5c391912104ba018c01780d2815b443c1bb90f0808b01142028065a1f6001a022c0bf008a02b403240bb835a0e52056c123017600840088641015a0e52032c045017e048c083839f072a00842a5802101c602ec61c83fb0bba019444d87e5113a147c0038439002227dc6518cbf08460eec1aa830d0ba22fc444980db034206a40d186db0db21c94838822701f2137c17380cd0185041e02280bb00420044056c9631809011605f8123015a0114081c641072903c629c863e808b02b407680be803f10cc146801f075e03c40c7804481db104c01085a3206a42a4278851f1ead02b605f81230042042c0f1800701da02b41ca80f5a0d604540ea85fb0e864e248bc854126be14fc1f68229211236ec27b86d10d96114429640ad81da02fc010800701761774008851f197e03d4056872317f64e0c00f40ed817e00840f18123000e10cc05d810b27064d04954867502c60d7c07683950e8619ea076c00713422f0c2d185dd002210a40d3867314360f1c18840e380422f0c651864b197d02fe9a28ac28177038c09b851f00221e841914021817602fc003802102462fb403440bf882602ec00390fb1659007e00f80bf2691028e5778dc11639017e36a904680bb1764006801107ea05dc6584021a68a041a00ac011000a16841ea8b30800f028c01080150402001c02e846b108a1fac8ef805f00220744421400780be00840f18007002a08040068011025231a463d8b710ba6477c1c185db0fd64f5444c81d511c61d0c96e8c76817b0fd4076405fa68a017c1cf869a80bf4d1405e80210b46001c00a820100222a8c28f81030b6900860108037000e2c4a01bc011001600141cf4021800e2c4c008805f028200dc0104141800e02ec58940bd800e02f2081c8a3109611ac633405d800e319a01bc123000e00445898037000e00541008c7500de2dba010c007002a080400880f314b601bc54e4007802200840a08006801f00441364007801e040c960800d000e00842ee8015040200440a191df0fd21fac46a889911c601720a1c5dd0022374446f884111c62e52081c015001e003408e8007004204f49908ad10dba168c7b1400f800e008400a82010022003c0818dd111c2212c2358b88821300f45c14103884e004436e91df0f76241a007d345000e008421380150402004436e890711c2212c2358ac2800f00543d480210022050400a82010042001c00781090206001c084814300420054100815111b21fac8d68b3482a300446e84143800e2ba2084c0150402004400281430015003e21383650022042457186dd1ba2174c69088d9001e14643f58b25260a0a8c0b182b50dd9050e1cf8a6500de491456641098022002c9228011000a002c1cf8a61157e01be008806e800f00840088141000e)))) (q (q (ReplayFast.packedGroup 6 0x7c00680110ada17642cd85a100b2294c0a49245019d0166007801f0ba6001c00680110016104417580390382033430288990fd60a8c98280cb02c6081c92286d507d2333c18b80ab016a09f2024c00f003e0044016800b006e166c02481b7012501260069245198100b60068011165e06dc529401f802e003400f8fdd15d6168c2d68b9b007a2e3a00fc017001a004400580370822166c2d08b97171e1c4c85486d30d9a01dc8818458801f01642e980490bba004430188990fd646b48ef889707fa08343b2802d003e003c002800700be019c211835517e220dc36b82e311820302033d2c1163d017e02c85d300921774008860311321fac9828163235a477c451884b112e235400f800f000a017c4c383cd164e1834594405f802200145904059809200b400f8011001e005c0038059129616040188599169500c600b8b98805b019c01885df041e00442e983fd013e00b4301816f02ce017c44b4031800e4c7c007801f00ce015c008801700de16d4018846b00d6210a037c89711464004425892d08d62de2035c01103e5019e00f800f0bbe0044002800d00c2174c1fe809f005a180c0b18169112e2c8c59b90011a6a029200fc011001e01242ee801f041a174c1fe8603112e22643f591ad260a05bc0b3805f23be0044002800715e6035c4f68b3880bf23548008765085237ac8a69333148a093405740598022001400b800715b2035c2cc8ae6803f017c960800f000e005c00f805913da2e6202cc05f00b2012400b803107ea11ac1e288431696019638988d50c861c8c8818007002217746e586d71ada1074219935d0c4603e40d0902b0536010c31b9384803f017c02c8011001e001c0bd80490bba005c006801f0222054c13b803107ea11ac1e28dcb109221042da8b6516ae096c2848eb4803f007c0088059002e10dc5c4405fa596005c008800f000a0124018850f011d016600780578022001402c40498022003c03085d30256201c8ef4045802e017c1974035801a004456283cd1575007e00b8b4a80270704135812c801f004c960800f006a177400980170022031c00f85d30c06226445187eb1096477c022936b248a015c1e68b00808b292c1e68a48803f00d4009800f018e007c922894b008a05cc38990f103b9011600889630bba005c0088ae1046a015a00fc01700224f1451f80bd14c1003e00992c1003e00d42ee80170022011400785d30c0622643f591df0526174c2ee80110c0622643f593050546477c42083fd041a1d945218a4b083a189c1b382f907b5003e01a801f009201140074059802e2ba2007c0170062003c451884b08d60d3456e4049802e4f140478a60808b4914009403580264b040098061006a031c2e9800d0022491402c8045069a2c2428e8c2e808b174c006801114a6147455d403580c2004c00f92cb001a00449228059006a05cc9be8045036e01e2022c00d0022294c0f38a76806b003400885d906fe294c9b58b08803f031c009c0170022007c2ee8035009200dc035804507ea017c197801310920a849e2405f878a1bd2022c017003e00d4024803703321774035805f008a101c0324045802e011202fc017000e4c7c57140498022012411a805f00de32a202fc011046a252a024c007002201242e9837f00de23bc44b889911aa1fac4c382a3193e2c7c065805f001501262ee8017001a004404e88971132235402488710416261c570840716fa1744033409d802e00440c340498022002c00b800d11aa3c441054035803e177400b8011006a00dc0358049087e10740478173278a4df468d83bc80d70e7c01b80170022174c30188990fd6477c98291ad07564dac5824049802e012496584e8809300d400f85dd0022180c02492cb0bba0044301889b0fca22643f58037002e001c0b98ae326fa04340d882490852052c1468b54809322643f580172596012201ac01f002200d4035800b013a0dfc0378700813b005c008800b011e17449e282b115c9023e20e83f5002e001c0088a1500262fc439183c50df61b5c0ff406b802e143c031c00705d610740088bf10dae40c49334035802200d4031837f00de4b2c5934063802e00d40cc92cb00c5019e0648dee80c7005c5718045821a3b5a01ac021006a01bc65f4035804200c600b8b88803f005c006801101b200c41fa8063003e00dc1cf845b00ce01143f58845079a00d45914067802e003400880671701007e1fa801701b200442ec801f082e125a031c031087e005c06c800d0022018c1cf817326fa01ac02287eb1132180c2ef93c100f30d345d6406b801a299c1a68b6680c7018403780a880c3005c09f4059802e00340088b8b158a069461d4031802e036400888070062005c0068b9f008b0e7c01b801701b200348ef809d14a500c600b80d9001a00442ec860311321fac264814f00422bac0378b3680430044003902d0015007e00b800d170201bc6554017a68a001c0108059008a005c0858079003e168c2d683950bea00c4648401f80f2016420980bb0042018400b810b00221604641806300d602c403c8059002e0084085800708264e1485486cb069e0d3403b801f17b1018e03580b100c2107403c8059002e00840858011073e16046418a6b000e36a40be808f008a018c175843900220a6428f833b0b6a1b5c48588968063443c01882bb031e) (ReplayFast.packedGroup 6 0xbc0078031800a3552017c005000e02640168009001e2f4c00290410f1e37dc6a4402d800e0d5c0054027800a0fd4820878f0bca00860bb8cae8033001464d4017800a1c1a003c0071a5a001463e80071a5a005c00383470031007e0028c0a80331ea40028ff9186d005e0038d2d001d00560028bd2801f00145694007800e28ac006c00518f9001e5158007000a0d1c56940078422003c1088007000a1014129800c8023001466c400d800a2a8453987a1257208e455b4007801a3b14003800f8f464cfc884400d99960cac3c9800520822b02005c00519c100260028cc8800f00141298ad4800b00440048007263e00542ee801f0016001c0108111087200640088005001e005c64583f9004e3254389800d193206cc838400d801e001c008800b02f63084010801f002a322c00685811906054c329402780220c52010c00f1772007c00a85dd004200642e980110016003c003817b18420ffc04b90150cf10086007801f17720064008800f03ce322a00fc00f002200ec005c00b2582002c007801f00420d346454021a48a308200fc00f155d002e007800b192a003c2d4859b006e2c62005c0190ba600542ee800f0022180c44c8871003e002c013839f0b020082013c5d3002200542ee860311321fac0078017007e2a2c7818aac8043407c96586fd02663202005c019003e009c00b800b03320082013c5d3002200542ee860311321fac007901b1929008600788e71911007e005800f1631002e01080150032174c00885dd0c06225c46a8037130e002c0078c8300c6003c6454019801e005c5bb4015828e003e003931f001e001c008801f004e00b4002817b005e107400a80310ba60e0c02080190c1a058c40983b9164100662e98011083a0e0c1fa80050eca2c1c5908b3506aa0f341dc8171032e0062018c00f003e009c016802f002a0044002801700922ba438985ad006243c45c640158022001400b85a30b3608d45708b1f0e260052017c007002200b40bd8005004e007c2ee800f002e00bc2e983fd006600d438980390c1a43c40b181db017100e62e98011000a2ca4650810f196a30d41e0852705162fe201ac011000a1522019c011000a168c07980a2805b009c00f800f002200b420e8033006a0e7c01c85d3070601a201cc02d003e009c007803307ea011442188d50c861c8c42488410022177400b803502e60e7c2fd803d0e2614e430690f10ac629bc02a91410b2a065485182cf004614b42a880f70c0a04949e24035806600442d18235164100ce008800b006e166c11a9245195100b6013801f001e00b42e980330a921c4c01a817321e20a4459640358022168c58e8a4b08461ca42334033801e00440058127248a016a016c017005a00be57185a3006500b600b8011001600dc2cd92451709009e00f85dd001e001c008802d0ba60ff401a8005004e10741c1802f0e26005402089ed0c1a058c5798097044100562e98011083a0e0c00280f315e6174c008841d0706079401c80148083174c008841d0706001459c402f804e00b4008801f083a00d4002800f002e066402b8059005e1634020800680b3174c00883831671015e2e98011083a0e0c00282c0804f004401a802d07fa174c00f85dd001e009c38980d506fe477c3f588990c0a331487881da80731fa40ad4027802200142e985dd002e001c2fd8027024227b41108097178500d601685d3003e004401a8039083a0e0c034801f005a00d401c92450ba6004420e8383001e01a4160839e807300d40038433001e005c2a4871300ae05cc3a185390072183202bc5a3165900d6016800f0022002c01a9245000e0044005800f006e166c17584110daa16cc80f8751159a06dc07d81c12692458201ac011001600dc2d08411006a42a438983e90d9a01dc8818459196d00d634f8036805b007c0078017000e00440168005006a0124389803307ea2ba42d6846b078a210c032803113da43c45a3403380662e1a024c011000a00f600b858e806b003c2d18056805b001c219801f001e005c0168037073e05cc9be8743006600d429c860d0e2600e6878856314de01548bc819520c247ba01ac017006a16a4531834d16c500d600b8011147e2b646838ae480672b8c2d485ad02122e12016c00f002e168c574800f0b42166c00b801100162e54208871321520fa43668077220611645c6401f801e0034008802d000a007c01c85d307fa00cc01e91df0b5216b43f58035108a0f141c18615035d00f601c85d3001a00445978b2316760f3442287eb260a46b40b1860d166d00e600b800d00222e045c58fdd15d60d541e683b907ea168c2d68845173602b45c7401f8022001c0bd801f006604ac2d485ad006a07bc01c89ed01c900e60088005000e003431a86510d3900d60068cc1197200f466340338022001400685a3167d00b6008804900c2174c01691df0fd6211444c845d006900b6006802d006e0e7c597803914a500b6007804900c200342cd802d00662cbc5298251248a00e61a68b088067003c2cd85d9009201841fe85d3000e004400580390066037405487130ace058c11080cd26cd00b6008802d00164914006805d19810126007800d0022007c02481e306fe16a42d6817326fa016431a803d17990166006801103ce01c2024c00d0092016401b8b3b26fa2bd202cc049001e)) (q (ReplayFast.packedGroup 6 0x1402c800b0022015c20b893f108a209c009800d002a2fb401e401584960df2009c009068e0112005c04d0031001602280050f2600b2002c01100ae002c002805b004a003c016878f130e23844258049005a1e3c00880570012005c1e68018800b0094002800d0016003c016801300a200542f58027005a1e3c0088057002e34fc02780188027003c002800d01f203f46dc8014800b0124002800b004a003c02f80170012004402b801907ea0ee4130400586360012008c04d0032004c00a804900120094007801f007200f46e287f70fd646b401892450021007e012800f0026005402480090836014c0268019026a0162009d1fd004a003c017801300760162009c025001e00b4034800b00c6179c012800f00a6002420e80130fd223543be834f00621b5c818801e8027018c0268019005e00f48d680130021018e012800f001a01241a3800880930094031800e80774df401d402f804a003c0058053009a00643c08009005e107402c893f10862354024804d00a6002c01287810012003c017801907ea01641e2841d127e210c46a88470fca104c21a934127064df40b185e7072a372c43d86d70e460bdc33d8f2f010641648de833a80a71e3c0168044809b005c022c025001d00ee0f1803d005a005c00c8169008a00ec026805300cb3b9c0f68f3280a7005c165404d80ca006201dc045011200ec016805b00de0684034803d002e00640b483fd00120f14767861700aa014c0268f2d1e1639e40688ce280df011401e8017003205a40f1806300120f147678ee70332014c0f687130ed901a621f8026808b005c00c802d008a01961e280268093374400640458076007c01e8017003205a40f1805b1d9e38e40239123032a3b9c011801d06be069c4d08015001a048c08d80ff09ce001408e8ebc807700f400b801902d2048c0f182a7078e021c0324037806e011401d80491ca9019e0fa8f2e80c331bc0828bc6809301142508e60808b00dc01d84b7093e395a01dc4bb097201f201bc09b1ade12f42538fce806b0124756403383ee3baa007c00f0f3e003c0198a8114e900ce0079095001e1e7c007803b008a2b5c0198ab915860ee42488060806700cc15b8acc806700d4532804515ae00ec8d687e9200245346f581a101f200dc54a861d00ce2a8c9a4828d00662682033c33f158500de09783e90c621d0408086f2806b00d4528803b06ca00da022c00f00ce2b44372804527bd019e561803514a2001c532800f0bde00ec3308799157239f49b28723159a1e241ee92d8806b00ec038806915860f1401a8ad1086e019c03781170f1e2b3420885a50c3a2b2c03ac7131b9901be0348ac3007610dc033878f25b22b32034c06915a200ec960806e80e3058c0b4934114c901be00787a3266a2b5c2038acd05de4ae455c40698702003a022c00f0f2a16ca01dc019091e003a013c79f0f420022010c027004234b45d54021804e01140108069160d00ce1ef813102c90086037802117be30e401382dd069e2a52010c06f1896009c01f8a950d3600846168d35036a1fec3fc87b90f6e4c2462880fd1b821ca43c7891d03b23102010c0270cc23144804806f1872312c3cf80331882123423f8021007501be84a802680d301a42478018808b312c2f2802700ea30e43d28405266a01c495c8c51160e30b40378729188e023469b804480eb312c03a8007160e009c03b8c4700ce123c02240678b3e019a03bd357004d01d60138c4b00ea184c038852b160e31040d385a508fe3bac95d8f4a80eb1e7c0134071804e312c97c800680df009c3d28405266a4ae46288275185901a6013806900d71e7c38992030c2613b4969406996ca009c0348bab02d20d940f18199188e3b5c8d6859f0b561fa46258c41200201ac6168ded26123142035c66118a245340d09179014e131c89640699a5a009a033c3c502da045a032cecf1c72458c8cd40638f4200b2030d2d115a1017e3c7802d001d01262838f4e803300643cf80490b663082024c0491916017c1a68aae80bf4be400c4005800a40fa012c00500490176002852280b7001466e4059800a2cf202bc005195d0126024844c808b00140228c9b25a2011402b8b191932069c20992d9192a167c33a8eea80af015c64c9345000d015e0028c9b0bda01143084049800a1e9464d4045800a1e7c64d40438086011402482af1dfa15d47d940499f2e15d477b40459f6a0abc7cc40439efe3bcc7be40418bda419a01fc00505ba009201ec005173900ee7b48f550aea15cc704914c807300140178ad2806f00bc0038395006b34f4007402f805e001c1ca8d3d001100be00383951a7a00c4003839508ae001c1ca8035007212ac9a090350b2a4d7c0ba80df006e00ba01cc357006b001c1ca8457000e0e54062801b000e0e54119840f074e03bc2ca935f1fea00d403a8233000e0e541d38586806f071c03d8594806b06040ba855c805f0fa4244808100ea04bc01a8165005e100a01ac12f05d6103c319906d06021d5c16f9160805f1c243b486c30085001e0c18007005e2892019c28d016a380c35a83a2805f1e7c003402188823cba003c0051936008498f8006805b00148204027800a313a010c009005a001c01780270116003c0708005001e41043c783f50bc60082013c005000e0af45e98009005e009c007402f8012) (q (ReplayFast.packedGroup 6 0x23c0464001a62a00fc0008093001e2f0c05380e0800300fc04a8001001e332c1a680a718a1000601f800f0006024c002801119f21c8c0008cbf004e487a000c03f085200046ab87f70fd600240b980071712260c0054005811e0012005c03d0042006480f91ad0dfa1fa40f281d6800b16cc004834d0041000e07e84291aae1fec3dc87f90f6e00fc000878f0062146400481730bae026c00b80250a261ddc2de85830342000a000c005000200242e1800b0d76165a005c00100c60024049808300a1001601e8063000a06648928001001201fc24992bb20b61aa40478760800b023c98e903509e200c2000c0630002001401e800b01320664892400b807e00240b9800100160eb43a9805b000a00bc00f400b807e000400481730016022c018400b807e00140008063001205cc049800b00620eb40068755224a022400a84d309ae11c4009819903363fe486e827f015a454a009c03f001600c4004817300020eb43aa8015000a1e3c031912509a6135c23880130142024c0488c65004643740ab8cf101ee028c9dc8028802700fc00a800902e602240498095065a02dc03984471ff209ec03d801b17464fc45fb400b807e0004004817300620eb43aa8044800b00fc000800902e600142e183ad00621d443aa90ef0089001600080630066002c77f803d007e018c0009125012e00ec02d888300ea4602000c0350026000401f805b0126018c00481730b86001401c8be70e3647dc3b1800f099601b40164005807e002404985c30aca077c26680608003004c0498035001200ac03180010e36448c00e4001807e00240b980930b86159c5f38589002a0014877800100da00dc03c4013812600d4004802b00c642f4009801d807e024c00481d300ce0074724804103ea141c75040418a0e3a5a00ecec11ead004e017803f0012024c0158061002648e400e403780b23d2a01ac03d012e19d2005c00b1e6500a678680870069007e027801f00aa013c3758762803f00fc0b9806f00c5006e021801b058a0ae47bd8ef11ef1006e00d808505563e942ba8f9e80373e247c285751de9004698a807c8007082404780030022024c74d4011806200bc00d80370062471400f80710006023404a920b007a00441029339008e01040ce8d1f25c243748fa83348037007c98a8037238a0eb40b94003803e023404e80370006027c00d9315040a00c40b980491bfa00a4025876325023c4c5f5404b89a23f42001c037262a05cc001804981021d82001c0b5040a0ed404f80030083013c8e387628007006c05a86870152000a00ec04900bd002e032800b008201dc04d802f0b8a0074237804b07263b9c0448577243207a4000404b805e42dc052846f0082048c059813b19de454c798805d1e5900760058077012602542eb802f0136010400e8ee71e62012c2cf81a71795012e3c7934500d2012c5cc8cc504b2249a025d3451796335c5c88cbb00d61424055401d81260e4c2cf8bcb034e3b9a005c06d00ca00fc0f180530012002c0259125008e46041f1801d088e3cbc45c804d0e05014e01f8394808b01140298056808b01147a540ad86da006202bcf6100ae3d5a055c3f91b95020646683ac803f007c018406f80da01ba02fce431ec2017c7a640618056433a024c081009201847a5404b8012012a054c23b001d017602e86a7227100168fd800480e301c400240a786060012052c2db0009028e4348004813f2a04002409d9422001204dc1d9000902669f38004812f4d5c00240958bde0012049c5f10009023e3cf8004811b1844002405b8c160012022cf49008a3d32029c05300b63d62045c751075902267998ee70aea3cba028c03300a1021602182c505563bea03dc38917ce072a028ce311dc20192019c08500ca07ac01940138026390479f80511e95004e03d801300be3cea043c5091e0d020e03f911503bd019e76980671e950206720805b1c7900b60168e4080d72f8c86b4063800a34b40028d3d000a0aa4002806300d62cd2031cb39002e2bcc2988063063a2c847a592bb063d01f607e8bc280f738f40268e3a800f001c1ca40799c7a15cc720405580aa0a1a020c041000901de833800480cb019471c4071800e4b441ca400d9eca0034776404f809e3d347b0804d1e8101be00b8f4a809f013c02d806f1e75013e7a5804f1e7d017624a805c802712cc009406f8962004a036c5a50025018e2ce801280c312a4009405f894e004a02dc4a500250166251801280af12840094053893e004a028c49d0025013e24d8012809b12640094049897a004a022c4b7002500f62478004807700742bd40398056448a01bcd3d0009000e0018ea300263aa424c84b31d4a486471540038026197c35b82a700060b5416982a51d3a3a7c7528ea10d0601b4754849f1d4e13b42778eab1cda0994400811f012a450c14480011d5a0c6c3aa800514221842001c0131c563aa42538ea500061e3c00292d10915000e71580131d52129c7528eb300061d5c0008eaf1d42497c74f86810ada4f62018c613000900be2928004805b022400940259b16004a00fc5290049005e23f8012802b136401b801380264c7c00291090a524c246ca850b023a006c0308eac802732dc002803f06064082008c06b000900362ba8f508017183c00240098bda00160248045001200c4004802d0f1e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34019 : (runProg 6 (evenMask 217) (s34019,get4 s34019 0) p34019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h80 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4551,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1527 93),Z5376,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),Z6594,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4789,Z936,Z936⟩,⟨Z1789,Z5591,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4010,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u24 Z1108 24),Z4954,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1980 39),Z6014,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7369,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z496,Z4258,Z496,Z496⟩,⟨Z1353,Z5137,Z1353,Z1353⟩,⟨Z2212,(R (R Z6309 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3242,(R Z7524 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),(R (R Z4678 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),Z6662,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z985,Z4821,Z985,Z985⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨(R Z2651 u56 56),(R (R (R Z7071 u16 16) u80 80) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4070,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1155 24),(R (R Z4998 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2048,Z6082,Z2048,Z2048⟩,⟨(R u126 Z2991 126),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z512,Z4332,Z512,Z512⟩,⟨Z1377,Z5193,Z1377,Z1377⟩,⟨Z2247,(R (R Z6343 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7604,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4735,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1624 24),(R (R Z5469 u56 56) u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2519 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1002 24),Z4854,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1847,Z5737,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7136,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4126,Z392,Z392⟩,⟨(R u24 Z1204 24),Z5059,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z544,Z4424,Z544,Z544⟩,⟨Z1421,Z5261,Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6410,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R Z7748 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,Z4757,Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6863 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3886,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4909,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5865 u56 56) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2831,Z7271,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4198,Z455,Z455⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z564,(R (R Z4498 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1486 93),Z5327,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6526 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,(R Z7802 u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4568,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2461 u16 16),Z6614,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z959,Z4799,Z959,Z959⟩,⟨Z1811,Z5601,Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z4023,Z328,Z328⟩,⟨Z1128,Z4965,Z1128,Z1128⟩,⟨(R u39 Z1987 39),Z6030,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7398 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z500,Z4288,Z500,Z500⟩,⟨(R Z1357 u92 92),(R (R Z5144 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2232,(R (R Z6315 u16 16) u80 80),Z2232,Z2232⟩,⟨(R Z3260 u125 125),(R Z7546 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4691,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1569 29),Z5447,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6729,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R u24 Z990 24),Z4827,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1828,(R (R Z5689 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u124 Z2662 124),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z357,Z4079,Z357,Z357⟩,⟨Z1186,Z5006,Z1186,Z1186⟩,⟨(R u102 Z2071 102),Z6102,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,(R (R Z7421 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z520,(R (R Z4355 u56 56) u120 120),Z520,Z520⟩,⟨Z1405,Z5215,Z1405,Z1405⟩,⟨Z2255,(R Z6358 u92 92),Z2255,Z2255⟩,⟨Z3319,(R Z7614 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4739,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5493,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6805,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3856,Z244,Z244⟩,⟨(R u24 Z1007 24),Z4862,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1854,(R (R Z5743 u56 56) u120 120),Z1854,Z1854⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7173 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4152,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1212 24),Z5066,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2150,(R (R Z6174 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3042,(R (R Z7453 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨(R Z1437 u60 60),Z5276,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R Z7753 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z920,Z4768,Z920,Z920⟩,⟨(R Z1735 u38 38),Z5541,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6882,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,⟨(R u29 Z1051 29),(R (R Z4917 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1957 102),Z5966,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7298 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4215,Z471,Z471⟩,⟨Z1316,Z5103,Z1316,Z1316⟩,⟨(R Z2187 u110 110),Z6258,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3195 126),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z569,Z4514,Z569,Z569⟩,⟨(R u93 Z1491 93),Z5334,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6546,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3451,(R Z7826 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4588,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5424,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6630 u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z165,Z3739,Z165,Z165⟩,⟨Z969,Z4803,Z969,Z969⟩,⟨Z1815,(R (R Z5613 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z7021 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,(R (R Z4034 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1143 u88 88),Z4973,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1998 39),Z6046,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z504,(R (R Z4300 u56 56) u120 120),Z504,Z504⟩,⟨Z1362,Z5172,Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R (R (R Z6323 u16 16) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3274,(R Z7550 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,(R (R Z4695 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1583 93),Z5454,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨(R u24 Z994 24),Z4837,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1832,(R (R Z5704 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u124 Z2669 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4095,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1195 u88 88),(R (R Z5017 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3025,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3025,Z3025⟩⟩,⟨⟨Z528,Z4378,Z528,Z528⟩,⟨(R Z1409 u92 92),Z5228,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2267 u60 60),(R Z6375 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3325,(R Z7696 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4747 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R (R Z5505 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6847,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1019,(R (R Z4890 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1863,(R (R Z5775 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5074,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2157,Z6194,Z2157,Z2157⟩,⟨(R u124 Z3079 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z555,(R (R Z4454 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1472 29),Z5302,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,Z4777,Z925,Z925⟩,⟨(R u102 Z1750 102),Z5550,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2576 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3990,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1082 93),Z4930,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1966 102),Z5978,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2907 49),Z7307,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z478,Z4235,Z478,Z478⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨Z2193,Z6278,Z2193,Z2193⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7484 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z579,Z4528,Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),Z5352,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2412 109),Z6562,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4659 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5431,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R Z6650 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z173,Z3759,Z173,Z173⟩,⟨Z979,Z4815,Z979,Z979⟩,⟨Z1820,(R (R Z5639 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2626,Z7039,Z2626,Z2626⟩⟩,⟨⟨(R Z348 u103 103),Z4050,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1147 u88 88),(R (R Z4987 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R u124 Z2987 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z508,Z4324,Z508,Z508⟩,⟨Z1369,(R (R Z5179 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2241,(R (R Z6338 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 Z3296 124),(R (R Z7581 u92 92) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,(R (R Z4718 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1593 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z998,(R (R Z4845 u56 56) u120 120),Z998,Z998⟩,⟨Z1836,Z5716,Z1836,Z1836⟩,⟨Z2681,(R Z7100 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4107 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1199 u88 88),(R (R Z5043 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z6138,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z539,(R (R Z4406 u56 56) u120 120),Z539,Z539⟩,⟨Z1414,(R (R Z5243 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R (R Z7714 u92 92) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z883,Z4753,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6855,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3882,Z275,Z275⟩,⟨(R (R Z1037 u88 88) u92 92),Z4904,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1869 u108 108),(R (R Z5843 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u39 Z2801 39),(R (R Z7198 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4175 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5087,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z6210,Z2161,Z2161⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z560,Z4471,Z560,Z560⟩,⟨(R u29 Z1477 29),Z5314,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6502 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3408,(R Z7781 u108 108),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z4784,Z931,Z931⟩,⟨(R u102 Z1756 102),(R (R Z5573 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2586 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,⟨(R u24 Z1098 24),Z4942,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5998,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u113 Z2939 113),(R Z7325 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z489,Z4251,Z489,Z489⟩,⟨Z1332,Z5127,Z1332,Z1332⟩,⟨Z2205,(R (R Z6295 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3232,Z7492,Z3232,Z3232⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4538 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5367,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2433 u103 103),Z6578,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4564,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2458 u16 16),(R Z6602 u108 108),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z139,Z3726,Z139,Z139⟩,⟨Z941,Z4793,Z941,Z941⟩,⟨Z1799,(R (R Z5594 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z318 39),Z4011,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u24 Z1111 24),Z4955,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1981 39),Z6018,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7376,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z497,Z4260,Z497,Z497⟩,⟨(R Z1354 u92 92),Z5138,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2215,(R (R Z6310 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3257,Z7530,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),(R (R Z4679 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z5442,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),Z6666,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z986,(R (R Z4822 u56 56) u120 120),Z986,Z986⟩,⟨Z1825,(R (R Z5659 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2652 u60 60),(R (R Z7072 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,⟨(R u24 Z1158 24),Z5001,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6086,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2999,(R (R Z7417 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z515,Z4343,Z515,Z515⟩,⟨Z1380,Z5197,Z1380,Z1380⟩,⟨Z2249,(R (R Z6346 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u126 Z3306 126),Z7611,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4736,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1629 u16 16),Z5472,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2520 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z218,Z3852,Z218,Z218⟩,⟨Z1003,(R (R Z4855 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1848,Z5738,Z1848,Z1848⟩,⟨(R Z2731 u125 125),(R Z7152 u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4130,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1206 24),Z5060,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2133,Z6158,Z2133,Z2133⟩,⟨(R u124 Z3035 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z545,Z4426,Z545,Z545⟩,⟨Z1424,(R (R Z5264 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R Z7749 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z905,Z4761,Z905,Z905⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z6864 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3974,Z284,Z284⟩,⟨Z1042,Z4910,Z1042,Z1042⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5954,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7277 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4202,Z459,Z459⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨(R (R Z2183 u108 108) u110 110),Z6242,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z565,(R (R Z4499 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1487 93),Z5329,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6534,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z7816,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4575 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6618,Z2469,Z2469⟩⟩,⟨⟨Z162,Z3735,Z162,Z162⟩,⟨Z960,Z4800,Z960,Z960⟩,⟨(R Z1812 u103 103),(R (R Z5604 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6970,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z4026,Z329,Z329⟩,⟨Z1139,Z4967,Z1139,Z1139⟩,⟨(R u39 Z1989 39),Z6034,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2976 124),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z501,Z4292,Z501,Z501⟩,⟨Z1358,Z5147,Z1358,Z1358⟩,⟨Z2233,(R (R Z6318 u16 16) u80 80),Z2233,Z2233⟩,⟨(R Z3261 u125 125),(R Z7547 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4692,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨Z991,Z4828,Z991,Z991⟩,⟨Z1829,Z5692,Z1829,Z1829⟩,⟨(R u124 Z2663 124),(R (R Z7077 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u24 Z359 24),Z4080,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨Z2074,Z6106,Z2074,Z2074⟩,⟨(R Z3020 u60 60),(R (R Z7422 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,(R (R Z4356 u56 56) u120 120),Z522,Z522⟩,⟨Z1406,(R (R Z5218 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2257,Z6362,Z2257,Z2257⟩,⟨Z3320,(R Z7615 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4740,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5495 u56 56) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6817,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3857,Z247,Z247⟩,⟨(R u24 Z1008 24),(R (R Z4864 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1856,(R (R Z5749 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7188 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4162,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2151,Z6178,Z2151,Z2151⟩,⟨Z3044,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z550,Z4443,Z550,Z550⟩,⟨(R Z1438 u60 60),(R (R Z5294 u56 56) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3366,Z7767,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3703,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z921,Z4770,Z921,Z921⟩,⟨Z1736,Z5544,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6884,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3986,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1070 93),Z4920,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1960 102),(R (R Z5970 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4227,Z472,Z472⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨(R (R Z2188 u108 108) u110 110),Z6262,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z573,Z4515,Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),Z6550,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R Z7828 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4651,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5426,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),(R Z6637 u108 108),(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z166,Z3741,Z166,Z166⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨(R Z1817 u103 103),Z5633,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z7030,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,(R (R Z4035 u56 56) u120 120),Z340,Z340⟩,⟨(R Z1144 u88 88),(R (R Z4975 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1999 39),Z6050,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z505,Z4314,Z505,Z505⟩,⟨Z1363,Z5173,Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7551 u108 108),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R (R Z4696 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5457,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6778,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨(R u24 Z995 24),Z4839,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨Z2670,(R (R Z7081 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z366,Z4096,Z366,Z366⟩,⟨(R Z1196 u88 88),Z5020,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6126 u92 92),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3026 124),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z529,Z4379,Z529,Z529⟩,⟨(R Z1410 u92 92),(R (R Z5231 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2268 u60 60),Z6378,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3327,(R Z7699 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4750,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5514,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6848,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1025,(R (R Z4894 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1865 u108 108),(R (R Z5785 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2778 126),(R (R Z7193 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z429,Z4168,Z429,Z429⟩,⟨Z1254,Z5075,Z1254,Z1254⟩,⟨Z2158,Z6198,Z2158,Z2158⟩,⟨(R u124 Z3080 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z556,(R (R Z4455 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6446,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,(R Z7776 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4779,Z926,Z926⟩,⟨(R u102 Z1751 102),Z5566,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2577 49),Z6931,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3994,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1083 93),(R (R Z4933 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R Z5986 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2921 113),(R Z7309 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,(R (R Z4238 u56 56) u120 120),Z483,Z483⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨Z2197,Z6286,Z2197,Z2197⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨Z1500,Z5353,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6566,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4660 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R Z6651 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z174,Z3760,Z174,Z174⟩,⟨Z980,Z4816,Z980,Z980⟩,⟨Z1821,(R (R Z5643 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2628,Z7067,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u103 103),Z4060,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1148,Z4990,Z1148,Z1148⟩,⟨(R u39 Z2035 39),Z6070,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),(R (R Z7410 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z509,Z4326,Z509,Z509⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨Z2243,(R (R Z6339 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 Z3297 124),(R Z7590 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,(R (R Z4719 u56 56) u120 120),Z767,Z767⟩,⟨(R u93 Z1594 93),Z5463,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z999,Z4848,Z999,Z999⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7121 u92 92) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4108 u56 56) u120 120),Z380,Z380⟩,⟨Z1200,Z5046,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R Z6142 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z541,(R (R Z4407 u56 56) u120 120),Z541,Z541⟩,⟨Z1416,Z5251,Z1416,Z1416⟩,⟨(R u45 Z2301 45),Z6390,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R Z7734 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z894,Z4754,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6856 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨(R Z1038 u88 88),Z4905,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u108 108),(R (R Z5849 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2804 39),(R (R Z7199 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4176 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7464 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z561,Z4475,Z561,Z561⟩,⟨(R u29 Z1483 29),Z5316,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6506 u92 92) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3413,Z7795,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,Z4785,Z932,Z932⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,⟨Z1101,Z4946,Z1101,Z1101⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6002 u108 108),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2942 u125 125),Z7326,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z491,Z4252,Z491,Z491⟩,⟨Z1341,Z5128,Z1341,Z1341⟩,⟨Z2209,(R (R Z6298 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3234,(R Z7494 u108 108),Z3234,Z3234⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4539 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6582,Z2435,Z2435⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4566,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1529 93),Z5397,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u16 16),Z6606,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z957,(R (R Z4795 u56 56) u120 120),Z957,Z957⟩,⟨Z1800,Z5597,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4012,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u39 Z1983 39),Z6022,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),(R Z7379 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z498,Z4265,Z498,Z498⟩,⟨(R Z1355 u92 92),Z5141,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2229,(R (R Z6311 u16 16) u80 80),Z2229,Z2229⟩,⟨(R Z3258 u125 125),Z7533,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z696,(R (R Z4680 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),Z6694,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z179,Z3773,Z179,Z179⟩,⟨Z988,Z4825,Z988,Z988⟩,⟨Z1826,Z5662,Z1826,Z1826⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7073 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z354,Z4074,Z354,Z354⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨(R u102 Z2067 102),Z6094,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3012,(R (R Z7419 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z518,Z4344,Z518,Z518⟩,⟨Z1383,Z5198,Z1383,Z1383⟩,⟨Z2251,(R (R Z6347 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u124 Z3309 124),(R Z7612 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4737,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5488,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2521 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,Z4858,Z1004,Z1004⟩,⟨Z1850,(R (R Z5739 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2734,(R Z7154 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z401 u80 80),Z4138,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u24 Z1207 24),Z5062,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z3037,(R (R Z7451 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z546,Z4427,Z546,Z546⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,(R Z7750 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z906,(R (R Z4764 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1733 u38 38),Z5537,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6865 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3975,Z285,Z285⟩,⟨(R u29 Z1044 29),Z4914,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1951 102),Z5958,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2835 u120 120),(R (R Z7293 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z460,Z4207,Z460,Z460⟩,⟨Z1307,(R (R Z5098 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6250 u92 92),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z567,(R (R Z4500 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1489 93),Z5330,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6538,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,(R Z7819 u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4576 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5414 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6622,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩⟩,⟨⟨Z163,Z3737,Z163,Z163⟩,⟨Z967,Z4801,Z967,Z967⟩,⟨(R Z1813 u103 103),Z5607,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z7017 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z4027,Z331,Z331⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨(R u39 Z1993 39),Z6038,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u126 Z2978 126),(R (R Z7402 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z502,Z4295,Z502,Z502⟩,⟨(R Z1359 u92 92),(R (R Z5153 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2235,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2235,Z2235⟩,⟨(R Z3263 u125 125),(R Z7548 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4693 u56 56) u120 120),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1581 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3797,Z183,Z183⟩,⟨Z992,Z4831,Z992,Z992⟩,⟨Z1830,(R (R Z5694 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2664,(R (R Z7078 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z360,Z4082,Z360,Z360⟩,⟨Z1192,(R (R Z5008 u56 56) u120 120),Z1192,Z1192⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6110 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3021 u60 60),(R (R (R Z7434 u16 16) u80 80) u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z524,Z4370,Z524,Z524⟩,⟨(R Z1407 u92 92),Z5221,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2260,Z6366,Z2260,Z2260⟩,⟨Z3323,(R Z7617 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4741,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5498,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2526 49),(R Z6838 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z250,Z3861,Z250,Z250⟩,⟨Z1009,(R (R Z4885 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1857,(R (R Z5770 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u126 Z2769 126),(R (R Z7189 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,⟨(R u24 Z1215 24),Z5072,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2152,Z6182,Z2152,Z2152⟩,⟨Z3045,(R (R Z7455 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z551,Z4444,Z551,Z551⟩,⟨(R Z1439 u60 60),Z5297,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7769 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,Z4773,Z922,Z922⟩,⟨(R Z1737 u38 38),Z5545,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3987,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1076 93),Z4923,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1962 102),(R (R Z5971 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2839 u103 103),(R (R Z7304 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z475,Z4231,Z475,Z475⟩,⟨Z1322,Z5108,Z1322,Z1322⟩,⟨Z2189,(R Z6266 u108 108),Z2189,Z2189⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7481 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z574,Z4516,Z574,Z574⟩,⟨(R u93 Z1494 93),Z5345,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6554,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,(R Z7829 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4652,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R (R Z5427 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6638 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z167,Z3756,Z167,Z167⟩,⟨Z971,(R (R Z4809 u56 56) u120 120),Z971,Z971⟩,⟨Z1818,(R (R Z5634 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z7035,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,(R (R Z4036 u56 56) u120 120),Z343,Z343⟩,⟨(R Z1145 u88 88),Z4978,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2001 39),(R Z6058 u92 92),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z506,Z4318,Z506,Z506⟩,⟨Z1365,(R (R Z5174 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2239 u108 108),(R (R Z6330 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3293 126),Z7561,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4707,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5458,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨(R u24 Z996 24),Z4842,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u124 Z2674 124),(R Z7088 u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4098,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1197 u88 88),(R (R Z5038 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2090 45),Z6130,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3028 124),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨(R Z1411 u92 92),Z5234,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),Z6382,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7712 u92 92) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4751,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6849 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3880,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1031,Z4897,Z1031,Z1031⟩,⟨(R Z1866 u108 108),(R (R Z5839 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7194 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4171,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5077,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z6202,Z2159,Z2159⟩,⟨(R u124 Z3083 124),(R (R Z7460 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z557,(R (R Z4456 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1475 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),(R Z6494 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3382,(R Z7777 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,(R (R Z4780 u56 56) u120 120),Z927,Z927⟩,⟨Z1753,(R (R Z5568 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3996,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1095,Z4936,Z1095,Z1095⟩,⟨(R (R u102 Z1971 102) u110 110),Z5990,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u113 Z2927 113),Z7314,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z486,(R (R Z4239 u56 56) u120 120),Z486,Z486⟩,⟨Z1329,Z5122,Z1329,Z1329⟩,⟨Z2198,Z6290,Z2198,Z2198⟩,⟨Z3211,(R (R Z7487 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z581,Z4535,Z581,Z581⟩,⟨(R u29 Z1501 29),Z5357,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6570,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,Z4671,Z671,Z671⟩,⟨(R u29 Z1557 29),Z5436,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6654,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z983,Z4819,Z983,Z983⟩,⟨Z1822,(R (R Z5649 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7068 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4062,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1152 24),Z4991,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u39 Z2037 39),(R Z6074 u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u126 Z2989 126),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z510,Z4330,Z510,Z510⟩,⟨Z1374,(R (R Z5183 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2244,(R (R Z6341 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3300,Z7596,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z768,(R (R Z4720 u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1595 93),Z5466,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3843,Z191,Z191⟩,⟨(R u24 Z1000 24),Z4849,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1838,Z5733,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z7124 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z4119,Z383,Z383⟩,⟨(R u24 Z1202 24),(R (R Z5047 u56 56) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2116 109),Z6146,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z542,(R (R Z4408 u56 56) u120 120),Z542,Z542⟩,⟨Z1418,(R (R Z5254 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z6398,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z7740,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z900,Z4755,Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3884,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1039 u92 92),Z4906,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1871,(R (R Z5853 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u39 Z2807 39),(R (R Z7200 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4187,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R Z6234 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7466 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z562,Z4488,Z562,Z562⟩,⟨(R u93 Z1484 93),Z5317,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z6510 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3422,(R Z7797 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,Z4786,Z933,Z933⟩,⟨Z1765,(R (R Z5577 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4007,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u24 Z1106 24),(R (R Z4948 u56 56) u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6006,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2946,(R Z7347 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4254,Z492,Z492⟩,⟨Z1350,Z5131,Z1350,Z1350⟩,⟨Z2210,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2210,Z2210⟩,⟨Z3235,(R Z7513 u92 92),Z3235,Z3235⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4540 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z5372,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2452,Z6586,Z2452,Z2452⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4567,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5399 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2460 u16 16),Z6610,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z158,Z3730,Z158,Z158⟩,⟨Z958,Z4798,Z958,Z958⟩,⟨Z1801,Z5598,Z1801,Z1801⟩,⟨(R u113 Z2603 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z4022,Z321,Z321⟩,⟨Z1120,(R (R Z4962 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u39 Z1984 39),Z6026,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7382 u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z499,Z4274,Z499,Z499⟩,⟨(R Z1356 u92 92),Z5142,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2230,(R (R Z6314 u16 16) u80 80),Z2230,Z2230⟩,⟨(R Z3259 u125 125),Z7538,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,Z4690,Z714,Z714⟩,⟨(R u29 Z1568 29),Z5444,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3774,Z180,Z180⟩,⟨Z989,Z4826,Z989,Z989⟩,⟨Z1827,(R (R Z5668 u56 56) u120 120),Z1827,Z1827⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7074 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4078,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1174,Z5005,Z1174,Z1174⟩,⟨(R u102 Z2069 102),Z6098,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3017,(R (R Z7420 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z519,(R (R Z4354 u56 56) u120 120),Z519,Z519⟩,⟨Z1400,(R (R Z5204 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2253,Z6350,Z2253,Z2253⟩,⟨Z3317,(R Z7613 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z776,Z4738,Z776,Z776⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5490 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1006 24),Z4861,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1851,Z5742,Z1851,Z1851⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z7157 u108 108),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4147,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1209 24),Z5063,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2139,Z6166,Z2139,Z2139⟩,⟨Z3038,(R (R Z7452 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z547,Z4431,Z547,Z547⟩,⟨Z1427,(R (R Z5273 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R Z6422 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R Z7751 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,Z4767,Z907,Z907⟩,⟨(R Z1734 u38 38),(R (R Z5538 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6868 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3976,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u29 Z1050 29),Z4915,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1956 102),Z5962,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4211,Z465,Z465⟩,⟨Z1310,Z5101,Z1310,Z1310⟩,⟨(R (R Z2185 u108 108) u110 110),Z6254,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z568,Z4511,Z568,Z568⟩,⟨(R u93 Z1490 93),Z5333,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6542 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3439,(R Z7824 u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4587,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z5420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z6626,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z164,Z3738,Z164,Z164⟩,⟨Z968,Z4802,Z968,Z968⟩,⟨(R Z1814 u103 103),Z5611,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7018 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,⟨(R Z1142 u88 88),Z4972,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 Z2979 126),(R (R Z7403 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z503,(R (R Z4298 u56 56) u120 120),Z503,Z503⟩,⟨Z1360,Z5156,Z1360,Z1360⟩,⟨(R Z2236 u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3264,(R Z7549 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨(R Z722 u110 110),(R (R Z4694 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1582 93),Z5453,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6763,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3799,Z184,Z184⟩,⟨Z993,(R (R Z4834 u56 56) u120 120),Z993,Z993⟩,⟨Z1831,(R (R Z5698 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u124 Z2668 124),(R (R Z7079 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4094,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1193,Z5011,Z1193,Z1193⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z525,Z4376,Z525,Z525⟩,⟨(R Z1408 u92 92),Z5224,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2266 u60 60),(R Z6374 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3324,(R (R Z7690 u92 92) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4744,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R Z5499 u56 56) u120 120),(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2527 49),(R Z6841 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨Z1018,Z4888,Z1018,Z1018⟩,⟨Z1860,Z5773,Z1860,Z1860⟩,⟨(R u102 Z2770 102),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1218 24),Z5073,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,(R Z6190 u92 92),Z2156,Z2156⟩,⟨Z3051,(R (R Z7457 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z554,Z4448,Z554,Z554⟩,⟨(R u29 Z1468 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6438,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3373,Z7770,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,Z4774,Z923,Z923⟩,⟨(R u102 Z1749 102),(R (R Z5547 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2575,(R Z6894 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z290,Z3988,Z290,Z290⟩,⟨(R u93 Z1077 93),Z4926,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1963 102),Z5974,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2895 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,Z4232,Z476,Z476⟩,⟨Z1323,(R (R Z5111 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7482 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z575,Z4527,Z575,Z575⟩,⟨(R u93 Z1496 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6558,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R Z7831 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4658 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5430,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z6646 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z972,Z4812,Z972,Z972⟩,⟨Z1819,Z5637,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z4047,Z347,Z347⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R u39 Z2002 39),Z6062,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2986 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z507,Z4320,Z507,Z507⟩,⟨Z1368,Z5177,Z1368,Z1368⟩,⟨(R Z2240 u108 108),(R (R Z6334 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3294 126),(R Z7579 u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R (R Z4717 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),Z5459,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z997,Z4844,Z997,Z997⟩,⟨Z1835,(R (R Z5713 u56 56) u120 120),Z1835,Z1835⟩,⟨(R Z2677 u120 120),Z7091,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4099,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1198 u88 88),Z5041,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨(R u124 Z3029 124),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z536,(R (R Z4405 u56 56) u120 120),Z536,Z536⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6383,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7713 u92 92) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4752,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6850,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4900 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1868 u108 108),Z5842,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4174 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1278,(R (R Z5084 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2160,(R Z6206 u108 108),Z2160,Z2160⟩,⟨(R u124 Z3089 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z559,Z4470,Z559,Z559⟩,⟨(R u29 Z1476 29),Z5313,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R Z6498 u92 92),Z2382,Z2382⟩,⟨Z3399,(R Z7778 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z930,Z4783,Z930,Z930⟩,⟨(R u102 Z1755 102),Z5571,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4002,Z294,Z294⟩,⟨(R u24 Z1096 24),Z4939,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5994,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u113 Z2928 113),(R Z7321 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,(R (R Z4240 u56 56) u120 120),Z488,Z488⟩,⟨Z1330,(R (R Z5123 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2199,(R (R Z6294 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3216,(R (R Z7488 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z585,(R (R Z4537 u56 56) u120 120),Z585,Z585⟩,⟨(R u29 Z1502 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6574 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4672,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5437,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z6658,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z984,Z4820,Z984,Z984⟩,⟨Z1823,Z5656,Z1823,Z1823⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7069 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z351 u103 103),Z4064,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1154 24),Z4995,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z2039 39),Z6078,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u126 Z2990 126),(R (R Z7413 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z511,Z4331,Z511,Z511⟩,⟨Z1376,(R (R Z5189 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2246,(R (R Z6342 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7599,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4733,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3845,Z194,Z194⟩,⟨(R u24 Z1001 24),Z4852,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1845,(R (R Z5734 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R Z7130 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,⟨(R u24 Z1203 24),(R (R Z5053 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z543,Z4422,Z543,Z543⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨(R u45 Z2308 45),(R Z6406 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3351,Z7747,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z901,Z4756,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6862,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R (R Z1040 u88 88) u92 92),Z4908,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2828,(R (R Z7201 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R Z6235 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7467 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z563,Z4495,Z563,Z563⟩,⟨(R u93 Z1485 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6518 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3424,(R Z7800 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z4788,Z934,Z934⟩,⟨(R u39 Z1770 39),(R (R Z5583 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4008,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u24 Z1107 24),Z4951,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1978 39),Z6010,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7361,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z495,Z4256,Z495,Z495⟩,⟨Z1352,(R (R Z5134 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2211,(R (R (R Z6307 u16 16) u80 80) u92 92),Z2211,Z2211⟩,⟨Z3237,(R (R Z7515 u92 92) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z593,Z4550,Z593,Z593⟩,⟨(R u29 Z1508 29),Z5375,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2456,Z6590,Z2456,Z2456⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34019 ok34019)
