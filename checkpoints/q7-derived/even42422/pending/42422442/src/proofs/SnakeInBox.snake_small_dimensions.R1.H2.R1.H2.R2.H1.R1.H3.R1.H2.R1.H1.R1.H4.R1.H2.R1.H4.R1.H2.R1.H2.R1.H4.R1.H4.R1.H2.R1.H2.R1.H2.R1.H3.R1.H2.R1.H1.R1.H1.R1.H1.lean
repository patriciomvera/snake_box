import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 1294366) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 140751448047696) (lf 4228309039) (lf 4228309039)) (lf 1153045214564942032)) (node (node (lf 10268844169) (lf 3260777) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 117659824472116) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 114362497499206) (lf 57729259970569) (lf 57729259970569)) (lf 16175145191)) (node (node (lf 10671480967) (lf 7379562399781945344016) (lf 10671480967) (lf 10671480967)) (node (lf 132503030849709) (lf 1114120) (lf 132503030849709) (lf 132503030849709)) (lf 1071978771065159878) (lf 70926084153393)) (node (node (lf 7822122132367603810436) (lf 7895990175650529263644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 108861583835156) (lf 135802505322663) (lf 135802505322663)) (lf 1761367) (lf 1153056760913526968))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 105564659515436) (lf 11611185285) (lf 11611185285)) (node (lf 11806492703664705568816) (lf 7305793449980110340134) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1990891)) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 1490998) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249731208) (lf 140753327095916) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726059)) (node (node (lf 10035389073414974177288) (lf 123154966773776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132504104607889) (lf 129751499767816) (lf 132504104607889) (lf 132504104607889)) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 108861718052886) (lf 101717107974297) (lf 101717107974297)) (lf 778333) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 8855256906177794457646) (lf 12282290311) (lf 12282290311)) (node (lf 112713432342661) (lf 8560181059691454447664) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933)) (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 8855355999663247949896) (lf 61026049777679) (lf 61026049777679)) (lf 100344827885064449117683724) (lf 1080994218401956012)) (node (node (lf 14161191059) (lf 7379508360984463310872) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 114358605185036) (lf 99517816152213) (lf 99517816152213)) (lf 123709085524113) (lf 1108019665060905138)) (node (node (lf 7896026205551489900678) (lf 131951865233436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 101166881374256) (lf 12953526425) (lf 12953526425)) (lf 6510321741) (lf 3522833))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637717129) (lf 117659421818926) (lf 15637717129) (lf 15637717129)) (node (lf 14430052551) (lf 7305793459875714990136) (lf 14430052551) (lf 14430052551)) (lf 15638257863)) (node (node (lf 25840603750407) (lf 94567664025616) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8707854109071898132620) (lf 16040911023)) (node (node (lf 99516071190675) (lf 1245208) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 96766553096206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12544200348022960848916) (lf 16577880279)) (node (node (lf 101165338640532) (lf 8855256897381701435422) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 108864805060676) (lf 4362575917) (lf 4362575917)) (lf 15101321431) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 1288081174635470862) (lf 95669054717996) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 1998964) (lf 12953575599) (lf 12953575599)) (lf 140752589668560)) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 1474612) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 127557308317776) (lf 110514274869385) (lf 110514274869385)) (lf 16175145189)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 8707601867903835865096) (lf 106114751783057) (lf 106114751783057)) (lf 1071978771065127054) (lf 111225898279994892218925104)) (node (node (lf 7822230220957885309060) (lf 7379508363183486566428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 129752305074196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12618104422856248672278) (lf 140753864818872))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695665) (lf 127554489745446) (lf 141300197695665) (lf 141300197695665)) (lf 7852597349)) (node (node (lf 42334217805837) (lf 3277185) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 9445804950002544263272) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 79724190736521) (lf 7084252369413516525592) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 140746616209416) (lf 12282405043) (lf 12282405043)) (lf 16174948557) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 109961632350236) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 96768029491236) (lf 12953526455) (lf 12953526455)) (lf 778315) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652230) (lf 7822284274044454305838) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377247941) (lf 127555160834096) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845)) (node (node (lf 112711552835717) (lf 6715326490739862650896) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 116561655005256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 130306155323595) (lf 62129856929839)) (node (node (lf 1220629) (lf 8855301930079440338968) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 7231916387398939181068) (lf 134702859493557) (lf 134702859493557)) (lf 1728595) (lf 13724904574675183108148)) (node (node (lf 31337759301653) (lf 7084324430306089467934) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 1441840) (lf 499755) (lf 499755)) (lf 6241755165) (lf 3473689))) (node (node (node (lf 9740205143286557491204) (lf 3408225) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 1425454) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503909063) (lf 9076680890955053170744) (lf 15503909063) (lf 15503909063)) (lf 16040911015)) (node (node (lf 96216999387275) (lf 95667175669776) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 131956428636256) (lf 62125695688749) (lf 62125695688749)) (lf 16040730827) (lf 70926084202605)) (node (node (lf 117110136283283) (lf 86871887822876) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 114358739402766) (lf 65424767508519) (lf 65424767508519)) (lf 134704470319301) (lf 16577650871)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 129755526299716) (lf 4094009373) (lf 4094009373)) (lf 14967038111) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 122058542669974) (lf 98967589650476) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 130857453863016) (lf 12819226783) (lf 12819226783)) (lf 876647)) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 135253889826896) (lf 128107132035269) (lf 128107132035269)) (lf 16175145161)) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 8560081958509419560968) (lf 11879686289) (lf 11879686289)) (lf 62127843418185) (lf 132507192074417)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 140747555733526) (lf 35737953558581) (lf 35737953558581)) (lf 135804653068487) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 117659287601196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 9445561724836340236336) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315693605)) (node (node (lf 112709673787531) (lf 7084234350616960499728) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15772246155) (lf 132507057873069)) (node (node (lf 936828446616682632) (lf 86871619387416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 6493920523659648335884) (lf 16308953267) (lf 16308953267)) (lf 14027399313) (lf 1990771)) (node (node (lf 100615985488007) (lf 8855355975473992138780) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 1343524) (lf 12953526453) (lf 12953526453)) (lf 1810643) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 15637815463) (lf 8855337970971087274030) (lf 15637815463) (lf 15637815463)) (node (lf 954875284611965060) (lf 135251742343216) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047274535)) (node (node (lf 7527046280383705464964) (lf 86871082516496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 116561923440716) (lf 131403384971407) (lf 131403384971407)) (lf 121510062301325) (lf 1648379043718676526)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 82472901722126) (lf 134702859460773) (lf 134702859460773)) (lf 14295916691) (lf 16443547829)) (node (node (lf 1261038683667218452) (lf 94568603549726) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548467) (lf 134152230699056) (lf 1548467) (lf 1548467)) (lf 14832804045) (lf 3440925))) (node (node (node (lf 10268778631) (lf 3514795) (lf 10268778631) (lf 10268778631)) (node (lf 1044936280432230536) (lf 105565196386356) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453701) (lf 9076689904751377694788) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902)) (node (node (lf 9731956871) (lf 8264952072126085890064) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 76974940848136) (lf 35737416605713) (lf 35737416605713)) (lf 14027382927) (lf 62129856913457)) (node (node (lf 99516071190661) (lf 7084324429206577840156) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 96766955749396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 121510330671253) (lf 16577896633)) (node (node (lf 10478164998020038557708) (lf 112160789856286) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058221) (lf 114362497499206) (lf 12685058221) (lf 12685058221)) (lf 12987084341976450695248) (lf 3211559)))) (node (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 1315079681447600132) (lf 100067101294636) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806208975238779568176) (lf 127554355527716) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1925349)) (node (node (lf 909820592747806859) (lf 3252619) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318390292645) (lf 8855401025763917086774) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 135255500439656) (lf 936859236700815496) (lf 936859236700815496)) (lf 1925227)) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833297) (lf 107761266884616) (lf 132503030833297) (lf 132503030833297)) (lf 62127843418129) (lf 132507057856689)) (node (node (lf 87421443301523) (lf 7527136358968959959068) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405154423445291032) (lf 9445525681745670045718) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1108007568553951382) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 1324114369164140550) (lf 1409068) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 46734412161093) (lf 8707746005082144538672) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733)) (node (node (lf 86321394720901) (lf 6641530507245635469328) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (lf 44535388872717) (lf 132507057627309)) (node (node (lf 936845489248239752) (lf 94568200896536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 90169349013516) (lf 64325255864357) (lf 64325255864357)) (lf 132505178579145) (lf 16443662515)) (node (node (lf 6715326495144419672198) (lf 116558702215196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515701) (lf 101166210285606) (lf 1515701) (lf 1515701)) (lf 1728715) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 12416589989) (lf 112161863598126) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 9445777897618454413360) (lf 1630279) (lf 1630279)) (lf 7986798663)) (node (node (lf 1171471) (lf 7084324422609508073488) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 1671244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 130305886822541) (lf 16175194343)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 114358739402766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1089988771796639890) (lf 1684411689229664310)) (node (node (lf 101715094462601) (lf 95668115193886) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 114361557975096) (lf 1466539) (lf 1466539)) (lf 1826911) (lf 3359007))) (node (node (node (lf 9731907717) (lf 3342691) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 7822338320538517733428) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 129755526299716) (lf 44535120453641) (lf 44535120453641)) (lf 13282160193960349040712)) (node (node (lf 96217938911371) (lf 7527091316375616405520) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914795126800) (lf 96766150443016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040681615) (lf 62129722695761)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 129752305074196) (lf 100617327796375) (lf 100617327796375)) (lf 990909030104334484) (lf 17248985321)) (node (node (lf 120956816359564) (lf 8855401012569777553438) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564735) (lf 1704016) (lf 1564735) (lf 1564735)) (lf 1585337444088922192) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 1288063580368977934) (lf 7084333445201925619756) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309023) (lf 1900648) (lf 4228309023) (lf 4228309023)) (lf 123709958095056)) (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 15771984011) (lf 8855446060660679245876) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 127556637229126) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404873)) (node (node (lf 11745222791) (lf 7527136352371890192400) (lf 11745222791) (lf 11745222791)) (node (lf 12953460911) (lf 127552476479496) (lf 12953460911) (lf 12953460911)) (lf 999913480043151502) (lf 62129454063665)) (node (node (lf 7822230220957885309074) (lf 8855220867485170778140) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 114359142055956) (lf 135801968320663) (lf 135801968320663)) (lf 65426780905495) (lf 140753999134904))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 7527172396562072010796) (lf 15369347237) (lf 15369347237)) (node (lf 11806492703664571351088) (lf 7674728331454972461094) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 133056612319460)) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 7527172407557188288576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 140753461313646) (lf 1663051) (lf 1663051)) (lf 16040943819)) (node (node (lf 10035389090457605750796) (lf 131951059927056) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8855301943827497320592) (lf 130851011411976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12396716465226405969936) (lf 141303419117745)) (node (node (lf 118208171548823) (lf 7527172387765978988572) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 114359276273686) (lf 12416639157) (lf 12416639157)) (lf 761939) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 100067235512366) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 114361021104176) (lf 125908377215173) (lf 125908377215173)) (lf 15906676901)) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 112163608428616) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 100344827939109294114947084) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 1146892) (lf 134702322573477) (lf 134702322573477)) (lf 132505178546321) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515673) (lf 107763951239216) (lf 1515673) (lf 1515673)) (lf 6510321693) (lf 3277077))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 123156980039726) (lf 12416589961) (lf 12416589961)) (node (lf 15503794375) (lf 7674728341350577111096) (lf 15503794375) (lf 15503794375)) (lf 15638257831)) (node (node (lf 9961376916589078724614) (lf 7084333429808762830864) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 1736788) (lf 1450033) (lf 1450033)) (lf 8707854107422429315212) (lf 1080995317913796782)) (node (node (lf 117108257235091) (lf 6346391615862070296604) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 101164599672846) (lf 1499191) (lf 1499191)) (lf 12544308438262509879316) (lf 16577880247)) (node (node (lf 828746454143238280) (lf 100066161770526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 114362363281476) (lf 4362575901) (lf 4362575901)) (lf 1843423) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 7527082324569524437036) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 2015350) (lf 12953575583) (lf 12953575583)) (lf 140752589652176)) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 129756331606096) (lf 128107132035271) (lf 128107132035271)) (lf 132506789388489)) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607919) (lf 8707610875103090622472) (lf 132504104607919) (lf 132504104607919)) (lf 1071978770662473870) (lf 132507192107241)) (node (node (lf 1237015) (lf 7527082315773431414812) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 107762206408726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804116164807) (lf 2105473))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 130853024677926) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047258181)) (node (node (lf 81000834017446539126980612) (lf 5756068777307456864272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9445804952201567518828) (lf 13758980235) (lf 13758980235)) (lf 62129722466349)) (node (node (lf 97316511015053) (lf 7379400274593406222360) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170899) (lf 9003074032256896827400) (lf 12148170899) (lf 12148170899)) (lf 14027432081) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 101166076067876) (lf 12416639129) (lf 12416639129)) (lf 680011) (lf 3482023))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 11879637157) (lf 8855301942174068244526) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 129754184122416) (lf 117111747289221) (lf 117111747289221)) (lf 9003074085041038983332)) (node (node (lf 112711552966797) (lf 7084261372214724771856) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 117661166649416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 114912724082829) (lf 62129856897071)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 107761535320076) (lf 101716973625493) (lf 101716973625493)) (lf 5839167571) (lf 16443662549)) (node (node (lf 31337759301641) (lf 7527046288075924013086) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 127555160834096) (lf 516139) (lf 516139)) (lf 15101305045) (lf 3490073))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936280432230564) (lf 100067638165556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430036103) (lf 114361557975096) (lf 14430036103) (lf 14430036103)) (lf 16577781959)) (node (node (lf 9731956875) (lf 95667175669776) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622097) (lf 1835104) (lf 35737416622097) (lf 35737416622097)) (lf 14027415695) (lf 62129856946225)) (node (node (lf 86321931657349) (lf 6420241642551826022428) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 130851414065166) (lf 65424767508503) (lf 65424767508503)) (lf 117112149942421) (lf 1112522164304265398)) (node (node (lf 1279072873654419468) (lf 105563719991326) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559221) (lf 130855037943876) (lf 12953559221) (lf 12953559221)) (lf 1826975) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 122058542669966) (lf 7527091331768779194412) (lf 122058542669966) (lf 122058542669966)) (node (lf 864796144030826654) (lf 135255768875116) (lf 864796144030826654) (lf 864796144030826654)) (lf 942183)) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455598217) (lf 140751448047696) (lf 114912455598217) (lf 114912455598217)) (lf 1974505)) (node (node (lf 44531361898505) (lf 109960827043856) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686381) (lf 101164197019656) (lf 16174686381) (lf 16174686381)) (lf 44535388905489) (lf 141303419363537)) (node (node (lf 47832447049751) (lf 7527091322972686172188) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 90170020102166) (lf 31339772813337) (lf 31339772813337)) (lf 135804116066455) (lf 17248952513))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 117659287601196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1153027620231119024) (lf 7305793455477668479024) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7852564549)) (node (node (lf 95118293049483) (lf 83572547584016) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1679437) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 86871619387416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089971177462849682) (lf 81373255860236) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16175079633) (lf 7986913395)) (node (node (lf 118208171532423) (lf 112160655638556) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 129753378816036) (lf 106115288703129) (lf 106115288703129)) (lf 1810635) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 109962840309806) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878649892996) (lf 140749300564016) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7986864231)) (node (node (lf 7527046286980976582794) (lf 86871082516496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 116561923440716) (lf 105015105872015) (lf 105015105872015)) (lf 130306155323533) (lf 1648378493627318318)) (node (node (lf 46730922074117) (lf 112160387203096) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702859460757) (lf 96766553096206) (lf 134702859460757) (lf 134702859460757)) (lf 16309215443) (lf 16443416757)) (node (node (lf 1261038683667218440) (lf 7084333437505344225310) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548459) (lf 140749300564016) (lf 1548459) (lf 1548459)) (lf 14832803997) (lf 3473693))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936280432214152) (lf 105565196386356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259987013) (lf 114362363281476) (lf 57729259987013) (lf 57729259987013)) (lf 1908841)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446957) (lf 78074452492296) (lf 62126769446957) (lf 62126769446957)) (lf 16040730767) (lf 70926084202545)) (node (node (lf 117108257235077) (lf 7895981168451274506268) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 108861583835156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 134705007206549) (lf 17249001705)) (node (node (lf 103914386137229) (lf 112160789856286) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1622086) (lf 12685058205) (lf 12685058205)) (lf 1585320401457348688) (lf 3260711)))) (node (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 7527136367765052981292) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 96718788228421268288241712) (lf 96768163708966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1990885)) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 140753058660456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939)) (node (node (lf 44533509398541) (lf 116557896908816) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460881) (lf 108860778528776) (lf 12953460881) (lf 12953460881)) (lf 62128917192777) (lf 141303419347153)) (node (node (lf 100615582834835) (lf 7822284264148849655836) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 7231952421693516349462) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1108003719927611542) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 8855247898978539700270) (lf 12282355879) (lf 12282355879)) (node (lf 11953940561512800755716) (lf 8781532981377116962864) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443580645)) (node (node (lf 95117487743109) (lf 6715317483540607893520) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 131954281152576) (lf 26941189316623) (lf 26941189316623)) (lf 59928820162573) (lf 130307497500845)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 96766418878476) (lf 64324987297813) (lf 64324987297813)) (lf 114912724066449) (lf 16577880275)) (node (node (lf 7895918115861830975622) (lf 116558702215196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 107763280150566) (lf 12416622745) (lf 12416622745)) (lf 122060556353738) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 11879620745) (lf 8855392014166615818286) (lf 11879620745) (lf 11879620745)) (node (lf 56630687899719) (lf 8781713125362212110384) (lf 56630687899719) (lf 56630687899719)) (lf 7986798631)) (node (node (lf 25839664226315) (lf 7379472327789397770256) (lf 25839664226315) (lf 25839664226315)) (node (lf 8781442908838841073806) (lf 117661971955796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1163278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1744981) (lf 1684411689229533238)) (node (node (lf 101715094446217) (lf 98966650126366) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222563498) (lf 1507384) (lf 104466222563498) (lf 104466222563498)) (lf 6510338135) (lf 3408159))) (node (node (node (lf 10268778629) (lf 3178857) (lf 10268778629) (lf 10268778629)) (node (lf 11611234443) (lf 8855355988668131672116) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 134153572876356) (lf 57729259986953) (lf 57729259986953)) (lf 1621353597059760200)) (node (node (lf 10671480971) (lf 8264961079325340647440) (lf 10671480971) (lf 10671480971)) (node (lf 11879702701) (lf 107761266884616) (lf 11879702701) (lf 11879702701)) (lf 14966907023) (lf 62129722695729)) (node (node (lf 117110136348821) (lf 6641611578635998052380) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 130851816718356) (lf 135801968418983) (lf 135801968418983)) (lf 1098999269653364884) (lf 17248985273)) (node (node (lf 120958896808084) (lf 117658348077086) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592311) (lf 127557308317776) (lf 4362592311) (lf 4362592311)) (lf 1585337444088905808) (lf 3391789))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 1288081172555022350) (lf 8855220876281263800364) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228243487) (lf 1933420) (lf 4228243487) (lf 4228243487)) (lf 140752589668572)) (node (node (lf 13490069641) (lf 3342697) (lf 13490069641) (lf 13490069641)) (node (lf 1053937981860438154) (lf 131953475846196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12101424440460528091144) (lf 129755660517446) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15638257865)) (node (node (lf 11745353871) (lf 8265006115321614434320) (lf 11745353871) (lf 11745353871)) (node (lf 11879702673) (lf 7231862342004387381256) (lf 11879702673) (lf 11879702673)) (lf 1071971074081079438) (lf 70926083956785)) (node (node (lf 7822230218758660702340) (lf 95667980976156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 8560226080294565445652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12618104422856248672326) (lf 135256306679992))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 109962706092076) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 107763280150566) (lf 141300197744817) (lf 141300197744817)) (lf 1876069)) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 8855337980866691924032) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486246156249423882) (lf 8781713156148537688168) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 16040943787)) (node (node (lf 10035389090457605750792) (lf 131951059927056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 134149546344456) (lf 3691421747) (lf 3691421747)) (lf 14027432137) (lf 9445818464107210014928)) (node (node (lf 100615582834823) (lf 7822320292945868685340) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 129752439291926) (lf 12953526455) (lf 12953526455)) (lf 761931) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3293515) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 8707800048277673082928) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845)) (node (node (lf 95118293049477) (lf 6346391609265000529936) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 112163608428616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 100344827939109294114897932) (lf 1080994217999302828)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 129751768203276) (lf 134702322573461) (lf 134702322573461)) (lf 132506252353681) (lf 1675403390463279156)) (node (node (lf 1253401) (lf 1277980) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 108863462883376) (lf 516157) (lf 516157)) (lf 6241820749) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815433) (lf 131953073193006) (lf 15637815433) (lf 15637815433)) (node (lf 13490512007) (lf 107764488110136) (lf 13490512007) (lf 13490512007)) (lf 16577847527)) (node (node (lf 9961448974183116652550) (lf 7379481334988652527632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 131955757547606) (lf 35737416622125) (lf 35737416622125)) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 99516339626131) (lf 7526983236581629083676) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 107761669537806) (lf 31339772796951) (lf 31339772796951)) (lf 12544308434414017740820) (lf 16577781975)) (node (node (lf 101165338640520) (lf 100066161770526) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 1605700) (lf 4094074925) (lf 4094074925)) (lf 15101321375) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 104464276177038) (lf 7822230229749414133804) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 2097280) (lf 12819292335) (lf 12819292335)) (lf 843877)) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 105565330604086) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 130855843250256) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481)) (node (node (lf 26939175854093) (lf 7527172381168909221904) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030849681) (lf 7231916385199915925512) (lf 132503030849681) (lf 132503030849681)) (lf 1712209) (lf 141303419363565)) (node (node (lf 30238650343447) (lf 8855247889082935050268) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 114359276273686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 118211661586583) (lf 70926084087873))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 7674674293757002055728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7047258149)) (node (node (lf 86321394720907) (lf 6641512492847125954576) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 112163071557696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1925323) (lf 13429720636300764741676)) (node (node (lf 114908697043081) (lf 85772107743256) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 78074720927756) (lf 16308936883) (lf 16308936883)) (lf 15101206729) (lf 9445818464106941382832)) (node (node (lf 118208171532435) (lf 7822338307344378200092) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515703) (lf 107763145932836) (lf 1515703) (lf 1515703)) (lf 1558297154291384394) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3539277) (lf 9597689991) (lf 9597689991)) (node (lf 11208532105) (lf 105564793733166) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 130853695766576) (lf 125908377182341) (lf 125908377182341)) (lf 7449944167)) (node (node (lf 6346382602072256233604) (lf 7379409277394614468624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524510351) (lf 131954818023496) (lf 97318524510351) (lf 97318524510351)) (lf 130306155323589) (lf 13503521126143666995246)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702591025317) (lf 114358605185036) (lf 134702591025317) (lf 134702591025317)) (lf 14430150867) (lf 16443662517)) (node (node (lf 31337759285257) (lf 8855211861385427648542) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371881738282) (lf 129754184122416) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15101305037) (lf 3375389))) (node (node (node (lf 9731907719) (lf 3473761) (lf 9731907719) (lf 9731907719)) (node (lf 1044931881714614408) (lf 100067638165556) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035945575462789254) (lf 127555697705016) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781927)) (node (node (lf 87420906365063) (lf 7084360451406527102992) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446959) (lf 1966192) (lf 62126769446959) (lf 62126769446959)) (lf 14966988999) (lf 70926084202601)) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 134149948997646) (lf 65424633159703) (lf 65424633159703)) (lf 134704470319253) (lf 17249001717)) (node (node (lf 1279072875734867988) (lf 109961766567966) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559213) (lf 134153572876356) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3326245)))) (node (node (node (node (lf 80273610948740) (lf 3211577) (lf 80273610948740) (lf 80273610948740)) (node (lf 999903581552427150) (lf 7896026213243641315372) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 7305793448880598712356) (lf 1581121) (lf 1581121)) (lf 1594336947366314084)) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 129757942218856) (lf 128106595131529) (lf 128106595131529)) (lf 16175145161)) (node (node (lf 44533509398543) (lf 8855355968876922372112) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 8707691939896383438856) (lf 106114751766673) (lf 106114751766673)) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 84023517546408279848181778) (lf 100066027552796) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737953558553) (lf 91269531746326) (lf 35737953558553) (lf 35737953558553)) (lf 1108007568553951430) (lf 17248821441))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 107763951239216) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7852564517)) (node (node (lf 112710479093899) (lf 83572547584016) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 44535388921925) (lf 132507057823949)) (node (node (lf 936845489248256140) (lf 7084324427007554584600) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 8707529812508821061644) (lf 1482805) (lf 1482805)) (lf 15101206673) (lf 16577896691)) (node (node (lf 118209782210711) (lf 112160655638556) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 134151425392676) (lf 12953526453) (lf 12953526453)) (lf 1827027) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 15637880999) (lf 8855355985369596788782) (lf 15637880999) (lf 15637880999)) (node (lf 1026937276696404100) (lf 8707908134668730171440) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927751)) (node (node (lf 7527046286980775231620) (lf 6420241635954756255760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 131955086458956) (lf 131403384938639) (lf 131403384938639)) (lf 130306960629957) (lf 16175194347)) (node (node (lf 46732801155093) (lf 112160387203096) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 101164599672846) (lf 134702322458773) (lf 134702322458773)) (lf 14430134419) (lf 1103514964915290292)) (node (node (lf 1261038683667202056) (lf 8855220868584682405918) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564851) (lf 107764488110136) (lf 1564851) (lf 1564851)) (lf 14832738461) (lf 3490077))) (node (node (node (lf 13490004103) (lf 3260771) (lf 13490004103) (lf 13490004103)) (node (lf 1400875) (lf 7822320306140008218676) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9076734940747651481668) (lf 40136939708425) (lf 40136939708425)) (lf 13282160193960349040712)) (node (node (lf 10671497359) (lf 98965710602256) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672337) (lf 7674512142180183867400) (lf 62125695672337) (lf 62125695672337)) (lf 16040681671) (lf 62129856716849)) (node (node (lf 117110136316053) (lf 8855211860285916020764) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 1212436) (lf 135802102669479) (lf 135802102669479)) (lf 134704470204565) (lf 17249001657)) (node (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 127556637229126) (lf 12684992669) (lf 12684992669)) (lf 1585337444088922204) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537668) (lf 8855301941074556616748) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705601592) (lf 9445525690541763067942) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925351)) (node (node (lf 15944059559947) (lf 3342711) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577771) (lf 131953610063926) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044945627757707400) (lf 130857722298476) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235)) (node (node (lf 44533509398537) (lf 116557896908816) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174817457) (lf 114358336749576) (lf 16174817457) (lf 16174817457)) (lf 53331750363153) (lf 141303419347121)) (node (node (lf 118207768879251) (lf 7896071240443822080028) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 101165136543766) (lf 106115288719541) (lf 106115288719541)) (lf 1108007568553853078) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 98967723868206) (lf 11745419399) (lf 11745419399)) (node (lf 117111747322053) (lf 9445615768031868780592) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477)) (node (node (lf 112709673787525) (lf 7084252365015470014480) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 131954281152576) (lf 61026184060967) (lf 61026184060967)) (lf 59928551661581) (lf 1080994218402152652)) (node (node (lf 10134659219) (lf 95667712540696) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 101164465455116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 123709085556881) (lf 16577880243)) (node (node (lf 7896026205551489900690) (lf 117658213859356) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 114360350015526) (lf 12953526425) (lf 12953526425)) (lf 1810525) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 15637815461) (lf 116559910174766) (lf 15637815461) (lf 15637815461)) (node (lf 1468229559387750471) (lf 9445795912016963928112) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 6912794663)) (node (node (lf 25839664226311) (lf 8855211853688846254096) (lf 25839664226311) (lf 25839664226311)) (node (lf 8781505959783715651726) (lf 117661971955796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8117504253868195217548) (lf 16175194287)) (node (node (lf 83418980840614172431630340) (lf 131951596797976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 90169483231246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 64327135043605) (lf 13798700558169410289718)) (node (node (lf 828746454143238280) (lf 98966650126366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 129754720993336) (lf 1548349) (lf 1548349)) (lf 6510338079) (lf 3440927))) (node (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 112162266251316) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 135253084520516) (lf 57729796874309) (lf 57729796874309)) (lf 1621357445551800392)) (node (node (lf 11745222795) (lf 100065222246416) (lf 11745222795) (lf 11745222795)) (node (lf 106114751783085) (lf 108860778528776) (lf 106114751783085) (lf 106114751783085)) (lf 16040648847) (lf 70926084186161)) (node (node (lf 117110136283269) (lf 6715398554930970476572) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 8707655917696434176020) (lf 135801968418967) (lf 135801968418967)) (lf 1098995421161226388) (lf 17248886969)) (node (node (lf 120958896808076) (lf 131951999451166) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592303) (lf 129756331606096) (lf 4362592303) (lf 4362592303)) (lf 141302345490641) (lf 3457325))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1288081174635470870) (lf 95669054717996) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575607) (lf 1949806) (lf 12953575607) (lf 12953575607)) (lf 1153045214564942032)) (node (node (lf 13490135177) (lf 3178861) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 99135754491495030974873608) (lf 140750776959046) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1908967)) (node (node (lf 6420178585566483398790) (lf 8855301925681393827856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 90169080578056) (lf 16174686383) (lf 16174686383)) (lf 1071978771065159822) (lf 111225898279995991998988336)) (node (node (lf 7822230220957683957892) (lf 95667980976156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 127553281785876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12617996332616565440534) (lf 140753999036600))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 8855355984270085161004) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171377) (lf 114360350015526) (lf 106115557171377) (lf 106115557171377)) (lf 7315726437)) (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304812916909) (lf 109964048269376) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 9445795942803289505896) (lf 1679563) (lf 1679563)) (lf 1071986469458493610)) (node (node (lf 10035389090457605734408) (lf 1179664) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691405331) (lf 135249057988616) (lf 3691405331) (lf 3691405331)) (lf 15101206733) (lf 9445818464107210014896)) (node (node (lf 118207768879239) (lf 8855337961075482624028) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 134150485868566) (lf 106115288719513) (lf 106115288719513)) (lf 778323) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 7527136368864564609070) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 9445669811227397324848) (lf 125907571875973) (lf 125907571875973)) (lf 16443547813)) (node (node (lf 112710479093893) (lf 6420178585559972954128) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 116561655005256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 114912724082885) (lf 1957999)) (node (node (lf 945853788350218387) (lf 7822284261949826400280) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447589) (lf 140746884644876) (lf 103916265447589) (lf 103916265447589)) (lf 8855446076609772716176) (lf 13724904574675183108148)) (node (node (lf 13745439023113) (lf 6420241643651337650206) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 114361021104176) (lf 499763) (lf 499763)) (lf 6241820701) (lf 3424537))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 131953073193006) (lf 15637880969) (lf 15637880969)) (node (lf 118210990497927) (lf 8707746009480191049784) (lf 118210990497927) (lf 118210990497927)) (lf 16040911047)) (node (node (lf 87420906365067) (lf 8855220860888101011472) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189365777) (lf 1753174) (lf 26941189365777) (lf 26941189365777)) (lf 14027415751) (lf 62129856946281)) (node (node (lf 117108525670547) (lf 86871887822876) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 108861181181966) (lf 31339772698647) (lf 31339772698647)) (lf 12544308438262509764628) (lf 16577781943)) (node (node (lf 101165338624136) (lf 8855301933377975222302) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074909) (lf 127556503011396) (lf 4094074909) (lf 4094074909)) (lf 1827031) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 122056462221454) (lf 98967589650476) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292319) (lf 129757942218856) (lf 12819292319) (lf 12819292319)) (lf 876645)) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 109963377180726) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 134154378182736) (lf 128106595147913) (lf 128106595147913)) (lf 1908965)) (node (node (lf 44531361898509) (lf 8855337954478412857360) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460909) (lf 7305703361494888349704) (lf 12953460909) (lf 12953460909)) (lf 53331750395977) (lf 141303419363561)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 1228822) (lf 1515577) (lf 1515577)) (lf 135804116164759) (lf 211114890494016))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 101166881374256) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637)) (node (node (lf 95117487743115) (lf 6715299469142098378768) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 8855392024062220468288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663115) (lf 132507057873101)) (node (node (lf 792713258540826760) (lf 85772107743256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 81373255860236) (lf 12282388627) (lf 12282388627)) (lf 16174948553) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 7896125283639350624284) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 114360215797796) (lf 12416639129) (lf 12416639129)) (lf 1827037) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 11879637129) (lf 105564793733166) (lf 11879637129) (lf 11879637129)) (node (lf 1026937276964864197) (lf 134152230699056) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7047274567)) (node (node (lf 7526974222789667537028) (lf 7526983229984559317008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 1638472) (lf 96218744414351) (lf 96218744414351)) (lf 130306960662733) (lf 1648379043718709294)) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 129751768203276) (lf 103915996881045) (lf 103915996881045)) (lf 16309199059) (lf 16443547861)) (node (node (lf 1261021641035644936) (lf 94568603549726) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564861) (lf 130853695766576) (lf 1564861) (lf 1564861)) (lf 15101304989) (lf 3391773))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936279761125512) (lf 7822284277342989189172) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 108864805060676) (lf 1646665) (lf 1646665)) (lf 15503777959)) (node (node (lf 96216999387271) (lf 7527082309176361648144) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695688721) (lf 76974940848136) (lf 62125695688721) (lf 62125695688721)) (lf 16040730823) (lf 62129856913489)) (node (node (lf 117108525703317) (lf 6715389547731715719196) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 135249460641806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 134705007206597) (lf 16577896681)) (node (node (lf 1279072875734867980) (lf 109961766567966) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559197) (lf 140750642741316) (lf 12953559197) (lf 12953559197)) (lf 70925010313297) (lf 3162407)))) (node (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 107763145932836) (lf 70922862534705) (lf 70922862534705)) (lf 1892581)) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 116560447045686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 130857453863016) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1908937)) (node (node (lf 26939175837705) (lf 112159850332176) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607917) (lf 7674728314962298044424) (lf 132504104607917) (lf 132504104607917)) (lf 53331750395921) (lf 141303419347177)) (node (node (lf 84023517546408279848181766) (lf 100066027552796) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 96767089967126) (lf 35737953542169) (lf 35737953542169)) (lf 999917328870719638) (lf 141303352131776))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368627269638) (lf 131952938975276) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1613893) (lf 8560172052492199690288) (lf 1613893) (lf 1613893)) (lf 6778560549)) (node (node (lf 112711552835723) (lf 5829873768000938803216) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 117660629778496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 59928820162629) (lf 132507057823917)) (node (node (lf 936845489248256136) (lf 8855211858086892765208) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 82472767504396) (lf 31339638464533) (lf 31339638464533)) (lf 16174948497) (lf 16443662547)) (node (node (lf 118209782145159) (lf 8855392004271011168284) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 96768163708966) (lf 12416622745) (lf 12416622745)) (lf 1827019) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 112161863598126) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276964839556) (lf 8781695110963702595632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449927719)) (node (node (lf 7527046286980976582788) (lf 6641602564839673528336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7010555477762724118670) (lf 131955086458956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 121509793800333) (lf 132507192090799)) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 107761669537806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16309182611) (lf 2023543)) (node (node (lf 84122774184073) (lf 95668115193886) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 108863999754296) (lf 1564843) (lf 1564843)) (lf 1008927826794610844) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3309923) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 127556503011396) (lf 57729796874311) (lf 57729796874311)) (lf 1621357445551800420)) (node (node (lf 11745239183) (lf 7084369458605781860368) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446929) (lf 81372987424776) (lf 62126769446929) (lf 62126769446929)) (lf 13624729743) (lf 70926084186217)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 127553281785876) (lf 135802102669463) (lf 135802102669463)) (lf 1098999269653364932) (lf 16577798329)) (node (node (lf 103364630315148) (lf 116558836432926) (lf 103364630315148) (lf 103364630315148)) (node (lf 864795044384964764) (lf 140750776959046) (lf 864795044384964764) (lf 864795044384964764)) (lf 12987084341976450695248) (lf 3326247)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 105564659515436) (lf 12148121765) (lf 12148121765)) (node (lf 11806492703664705601584) (lf 7231952430489609371686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1990887)) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 131953610063926) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 134156257230956) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726091)) (node (node (lf 10035244958226898321416) (lf 117657408552976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16174686353) (lf 127552476479496) (lf 16174686353) (lf 16174686353)) (lf 62127843385361) (lf 141303419314385)) (node (node (lf 87421443301511) (lf 105563585773596) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 107762206408726) (lf 12416639157) (lf 12416639157)) (lf 9076798001593970114710) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 7896026214343152943150) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 108863462883376) (lf 125907840344261) (lf 125907840344261)) (lf 16443613413)) (node (node (lf 95118293082253) (lf 7379400270195359711248) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 1572928) (lf 61026184060943) (lf 61026184060943)) (lf 100344237589254090412032012) (lf 1080994218402152620)) (node (node (lf 12013707411) (lf 7084360455804573614104) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 107761535320076) (lf 101716973740197) (lf 101716973740197)) (lf 132505178579089) (lf 16309182643)) (node (node (lf 7896026202252887867526) (lf 117658213859356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581241) (lf 1359910) (lf 1581241) (lf 1581241)) (lf 6510321749) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 116559910174766) (lf 12416491657) (lf 12416491657)) (node (lf 1468229558448218118) (lf 9445804919216218685488) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16577798375)) (node (node (lf 25840603766799) (lf 94567664025616) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 131955623329876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8707800064226900869260) (lf 16040943791)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 91268994875406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12544308438262509879364) (lf 1684411688424226870)) (node (node (lf 84122707067016) (lf 7084369466302363254814) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 130854232637496) (lf 4362575925) (lf 4362575925)) (lf 6376054815) (lf 3473695))) (node (node (node (lf 13490004101) (lf 3228009) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 116560312827956) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 140750642741316) (lf 44535120437257) (lf 44535120437257)) (lf 1621357445551784008)) (node (node (lf 96217938911367) (lf 100065222246416) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 114358336749576) (lf 97318524526737) (lf 97318524526737)) (lf 16040845455) (lf 62129722499121)) (node (node (lf 6641530511650192507012) (lf 7084333436405832597532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 107762072190996) (lf 105015642742935) (lf 105015642742935)) (lf 1098999269653250196) (lf 140753999134952)) (node (node (lf 990895282651824268) (lf 131951999451166) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592287) (lf 130855843250256) (lf 4362592287) (lf 4362592287)) (lf 141302345474257) (lf 3506477))))))
set_option maxRecDepth 524288 in
private def p28144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37e64348855914a21526fbcceb083136860a085ba8ae315c46d04df5858208da6efc6511bbd0a76350829c9be7042c0334df180b60e0c6bf460f8c1e19e26b2c0fd002922363288838910b024c2dd47b58d3a1af22c8c7b5110a19e2166c59105991fde27d85ba8fe701742c9846c8da717442bd45099136222c3f98d648473195c160869b04721fdc36945058a0a16dc28447f78fee207c4464819914e20641e64def86ce373a6f6c02d011137ae34b8088854b012c1528dce9bd31d7444e87f68aff1da41c5457d8afa16c42bf42a5854a1fda6f3c7690b3537962e981f89bc716e42db85949bc30f4c16b4ddf86ce08e26eec5031bb716e42ca4dd9894e141a305c60b1b090b362c585ba853b0b3414e8dd7812a0a126eac1a903c90dee1bd838107b5227640f889c912f228444b4d658cb635923afc7cf0fb51d6e14083da8c271d7c309875a9ba7196c1b682389b9f197411c4839857608da3fac8390fea08da152c81f1076358a14dc2a505360f6a3fac8650fe919d641c8dcf0ce9374631086e28b3b167433d4dcf90ca220a2cecd5310f5166e2cd85b50b3937362a685989b971cd432286228f6721943d94dc98cd60e36029846c87170e2c1ea838c9b8f00ac0948d809b8b0da411c8d590cf91eee44c87ba9b87003400481b89b8300240dd4dbf8a6a353a1b0c22502fa0d761b083d106b936f62f384610b2936ee2e58db98bc2180a6dbc1a30bd216626dac16f0ba615ea6d9ca71141f0f7c1f08a0e83832f6c0e68b74837b070400881bc9b630ffc2ee8d3c9b5f129c2814dad96ea2f6c0e48b8e9b5704f40bf4da98b96180a362c013016a336a360c6c50c321b023fec8930ff9025e2848501012e041a400c82d1001369e327867a9b4b09dc1644da38c9208ca6d0c56b0b75367e34e86e29b3b023c0664d9b879e36662f282129b2f03ec00a4d95881e10441244d938c9208cc0b2817b002a02d422b4d91881a0e126c7c13d0375363630b86190dc5362e3ca86089b13323464486e71915221640f88848f3719ec3cd887a9b0f04f40c24d85811e041a6c1c5e70b75360604780d099cf339c2dd4d7182ce35c26bfc66d049135ee2d78d7a9afb178c3018d7b8b6614026bcc5cb0b9a115a6bbc30f1aeb0efc219460b8bd60842304c60b0b5e1822408c89f102135ce32284570ba615d40fd4d718ba607ea6b7c2af056e09ec0674d0d882234326b6c5e50c0535ae04780ce9ad3153c3a04d6784f600523d8c0430f6135961b48238906b1024215479b8f3620d422f4d638cba117a3a4c7490fd6225644588949ac30ca41ed4d5f8cd2188a6aec04d1a95356e33c82371ab3333443d47b188be019c41a88a10f61215e44f88569aaf00c422a473b8c461cec2dd441b87fa106a6aac3e30839354e45088348fd3013c04447b98f721fa26a8c4a709b9353e2f186028e6f1cdc2dd4d4d866e18b4013821c8fdf0e643f788a11025352e13c8095020d35266a4811b021a2d626a4cb2d022a2d0206bc13d0301034e069800b01ad351e28b812299a7103c6694d3d9a7a17d26a2c5d1087a13726a1c403031a081a6a0c6910a721cba69fc5f71a7b107c262c86f10e220a2260c4c10b4a13122c4c5bf0be110d62c487a90fb9062618587268307060c0068188886710d41e784329a7700ec228479f8aaa13c42cb479d800e1e7c3ce44cb8126132c0684cf985fa33e23e3c89f0f8d34e631e844e8adf0e242cc83290a9a061a2b4c5690ade16ea167c095059e041a69bc33107b534d62e884e09a671d4c3c24d318cc211b2697c329070d34b601d81849a571f9c40a48179116205a26ac64109aa115a694c5d10b75228e451867a9a4f21ec444c8a11111349627384ed0b1a16ea451c7e710f91fb6324803d08a51f9e45187e68f4f1e9c3f64d198b9a129c29384dc8fc7088400a47af8fc617dc3d788728fb334643ec4d23828606e2690c13d0371347e2e78cb69a3b041416e4d1b87ea108a68cc8a710cd345e0bc8167002934560b181730029108e2e984229a2717442bc4d1182d60052687cbc716a613c45e24d0d8bd604141094d0b8cde0922684c3ef086120c641887b991321ee23e1c88b0f85341e2e684dc901b1ebc406485b914e216a42fc7cf10d11fee45287fa8f531ea442f4d058baa340e1f781fc9a031a5c2504cb98baa32e2417c82f114621f267fc2f705da239267ec30319ed33ee13c82d8912305f4225857e8f571eac4484cf987da10aa67bc3bd085533d61d98cbc99e70f641704cf1818e07f2677c279056533661fd8cd899db1eac3df812299d7208c3e7c8a50f9d33a610f83f10559339e0a2821099cb152c2c44ce385ee107a670c32919bf09e41f883da99bb0fcc0b681fa99b707f40fc83f303093366192837299af0eac0f24cd582ea079a669c1a1042133463228454999f1f94666c8a10fdd20ae3d7882a99970eac03881a503c9201644988049007229c4014cc9827a0052663c54d0af53316112826e99872084660c8a70fb11f8643887e0997f0ec465ec3eb085532ee1f882ae9973032c65bc3f503f91f561fe83e305ca107c050882903de1eb63d687d4996b02840f787bd82461f3c45287bc884705bc0fd442188460f142104cb38b860f8c0f64cb18bba0ffc10345fb810e079a2fcc5fb0b4217e2657c39507f61082656c4ad0a01) (q (ReplayFast.packedGroup 6 0x15540a34899863a226267ec40919f93c662358dae9e2f10241f783c11e2d3c0e1e08f029e2f1e542174f15895e0262789c409061210aa788c16d03ed33d62048cf49ba3187c6e84f0f8b9e36fa3fcc2770ff139ae39e8e6a9e1b1024785c3b5085d39fe1e3836e900f0efc73f47e18fc2201a784c7931d313c1e2e585c49e0b130c2d485f09e070fbc2174f01863a10ca77fc0c11a093bf618184309df71024185843099eb0c2467a4ef984ee0ba414b4ef79056213277ac4a709b53bce29b81369a2314dc77940e981020f0c0f2812f03ce04f402a80e91a213bce36e80f70a0d3bc61e1869304e53bbe0408eed876e079a76dc4af1db53bae1228d909dd31adc35886229dcf1e4429986089c73101c71c4ee587822282771c3a5085538460c58e109dc314f42e686029dbb02ec76e4edf843e0d5a76ec0af00293b6e07580989db30c4410f82689daf0ca41ad4ed58b6e1382769c64108a93b460c381e69d9f09041c245458f221512766c1750af53b2e2e78d1f03f600cc059815f00293b2640887dc9d8f19142294ec58bc614cc3014ebf87ea3afa761c551028d3b063eb88588a8b15143044ebf8b9e39ea75ec5cf1d413aee1de8eb980e2079275bc21f06b13a261f682fd1d113ad62a685969d6711a43114eb1817e07da757c3171d5b1e4c755c3c108653aa629a86089d4f05d41ad4ea58ab207d2739c61b1ce53a8e2e787951d43178c3024e9f8f2610c274ec3b508653a6e2f28cd29d33101c1d4842e9d0b10447424e97829e07b274ac35f1d270f641574e918a9a15da747c3d7055d3a360bd81fa9d170c24744c40908613a1e3ca8e828b8b178430241f187ca1714054815b03e13a160798d989d07172c3024e81877a39fe18d84329cfb03cc16e4e7b817e07f273cc2ad1cef09f435e4e75807632d2739c6210d7932f6203839d197939c611d82d69cdf173c0fe4e6d880e0e9c2174d47814a037c17382091a8e381e3df87de891f123c7034cc98d9e0ce469541f58066061c0fa85ba8cbb015466442378cba08da735c13f06650b5602b82d49cd317a4108467b8f66220c328867a8ff320643fc82968ddf19243774e678bd2084a39cc7390665398e01b84509c4318b472b46a58c9200f422b40698d4a0a1200fc01f00d137ce0a08558807f006401f8df28ddf00f422a45918032193408c86ef00cf164403347f780763882368c4f70fed1b3e19c8e628c231b3c30886d09ccb18dc21d4e638c6a0872730c4a90d4d397e19483889a5734ac1cc4e5780460a2c10d4e45805211cc72b821c90fb391443e4e5d865210341c44e5b8b5e166272cc19d028d395e3f3887d1b4d39562a68d829bff15346ff4e538ba2380a728c5b50c05354e6a987e49a9b0cdc6a68d2b0735393e01782b09c9b0fb42158e4b87ae0aca451cd4d0c5a228a724c5e71bb1391e2f385949c8b1f9c10e4e4382da22361f985d503f51396328888c89bf137c2d984e48feb197402582bd0fe9390635c87289c7f354425385af0a010b5616a86698cd2092271ec0150356041a71dc40f071138e61d3842a8c5f1a84317481d8bea20744344e3786520d5a71ac2810c4522262da85b90a0d213e31c87b48aeb15d422b48318c3a1af2307c64d0c1d18be04882848c1f213c428888910fe183a012c62f011a009414780ab106210ea719c7cf196538c61e981fc9bbf01246ef4cf18b9615e2446c88d0e0633c2717c5ed0f2d354e6a98d629c5b173426d46cd82d2051a307c60f0d9903963d080e49c5700c431e84529c530fbc0fd4e27881e0832049c093019d1eee19581468f431eec3d04e258af216e426e467f8b6e180a33ec3af0715183633f860d0cf9388e2f2820e9c4315d46684e0780a634c26f7c4ab013137162f5820e9ab7013c4494cf19ab219e2446c047111919e6315867899b3199c23647358f121cd43c347f58fea358a65ac64108a522a62da85b90a05229e2578014914b02b400a48a18f2a10ca44fc5cf03f1226e6a785e31c2922663c984328f87178c6d740078f86001a449c1bb037e103c2f58212912319bc236488b9a9e178c7034239808e08e243cc6511b8921de1f48cb490eb19446ad4871809637ba437c5d1112121962ea8cf0905b0e4466c47d7905a1f5a3e0c82d0f81212e438886e903f21c442547cb90e21f2a3d2c81f0f49206e432881a9093224c4244841912621023dfc8930f7d20fe44f883e9017227c405481d914a20723d1c8a50f45211e45288468b5b229c2d6480f914e203a431c88b11512186445889a90a3226442844a5914212923ccc8a10f31185643c8614908b21dc30a484390ea18522d6c8610b59207643185ac894b210c252481b908a12921e6c81d07991e8e40d83cc800f1e8c00347a18f42001a3ccc799000d1e963d280069c3f173c6b64dcf8096373a6b1c04b1ac533e62048cf8859f015c16747f38cd61fca685c05f1a1538761ec83d7070d1676327859d08b9386e2a685949c33066400a4e17868a0f6a15bc4af0b750ac615883d3056d38562d985069c271b743944e1182920782707c7690b31383607b81349c1700c424b4e098b5e381e2d9850299c310346704e058b621652701c4a709c1356e15e86f11ab5227634e8cac8f8b22743e2479b8c56193c3cd4e018b72167a6ffc5e70b3137f62f58dfb894e1402362c5d50d89) (ReplayFast.packedGroup 6 0x42668298fa0a12f08941ab509581461ef2849c3d7056942461f18fa0a11f013402a81dea11b08ec1c3508b8d2e1e22844c4610a09421e03d81e688cf069c233859aa10b144c21c84c0a1071b74294872ca0fb17ac36e907ca1031f3c178907f9046107a83ec1051e8941ee1238cfaa0f3068c7cc507783160e2276ac5af1da941d61ea8356a0e716f466e507184fa0f6a837c3f1045a1d441ac506d8bce3d1270cc19f1c3140de0659036a0bf026c82f4ced99da1f7a835c6930e4941a60cc8ec29b2f04046cb50678d260c4c10f826aa0cb15346da5063880a0822830c7510c45417e1f9816d206d35960818d6499bf0cac66f504381fe410a7a6c1771e99402606f840520113c9e793905d8ffa1f4a82dcd85001236026accd591bbd416615a871d0559415e1f886b7045a0ad282ac16502ee00527f5c6951fd5414e675841ea0a306847cc504f8ba2404a826ccc3083d403634a83072019412e21e84dea093330c10450479be20792817c3d907a640ba822c3d907a60d62821c0f9002941060b08014a07f0cb43a047cb8f9620a281ec4ad0d4d40ee1958014a073330410450378baa07fa81ac23d01fe0b6a819c165002940c62dc8500a05707ec81581fca05f38d41ed502d806a3672815c03301a140a60fe81fb00663602813cceb084135266a48b3b178e043c5a9502582322cea811c32d07b540867f9835ea03f0f6c13e8622a03b08b4158501b91b2350a80cccc30831405e00981bea02b0c8c5e95013887a136a808c22b05610cfe19f83daa01f05ec0ff4fcb8ba63f2a806c23b010e09c2805c27d1cc140262ef8208a00f14946a2500587ea032c1594e8d87e63a32801c1930bbe081a800c3f102f6032c0ff4fff82ea15f27fec05d00293fee0bd8ff69ff3089c1394fad86263eb27fbc43d0af93fd63118ff1048e0e1a7f9c3d905693fc63b187670c453fbe164880310413fb636a86d90c4538ee1948e3a9fd70c4c7f24fe987e607ea7f3c52f0e593f960438fe3843e09ca7f0c5e70a0d3f7e1f88301045a09e41574d4788c2166a36bc6d70db6188a2d2c4051a8d16462418590896b169425a4e458c6e3912272c47d09c91e6e239879a8d8b002c3624d938076364a7c6c7531f193f762ed8ce491ab0bac46a48dd80862372795c5551e553f6e2a68f22804b04340124e9787ce3a5a75bc3f11d6d20e602388389f770fa47bc4e658bc63eea710c0291cc908de3328e208097012c11b4e7b87ea39ea746c5d31d193f662058d989faf0fbc2114f998bd63f02715c6431f3104fe1a2813e8aeb19142ba4891892a38aa02fc05f1121368e01e8da29fab102c7ae4fd38b8214542fb4f798b923de27e8c5c91bee3de27e7c5e50c093f362e4841d19d63de27e5c1fb03fa023c68b4fc982f207fa7c6c32902f63e326c8c23b1b213f1e3b187671eed3f161f082f108313f0e2e38f429f4317247d04fc18822041410a4ecb87ea3b2a7dfc0c11e513ef62ed85c30be9389e0da8e269f7717342938600886b10d41034fb98412381c0924fb78bbe063c1034fb581ea04c27d9c5eb1f6303d41094e71881a39c2766c7531d993ebe1ec83d1043e0aba749c3f11d253eb61f883b9043e3a4e7498eb69f5714640914fa980ae35fa7cfcf9f0a0d3e9e01d85711da53e962ea81fc9f4714a47014fa1814607ba7cfcd8500b214027cec6930e4d3e6e0b28d669f3300d415582329f2f3654108413f827e1ce22bac03b0ae93e562e884a71ca93e4e027813d03ae06fa12cc25906b5288e2928dae9347268c0508a229f2300d41394f8f805218dc10d48ab915622b40a888b89157056c0aa88aa9f0f00d400a443b8c5610ea710c69d0e1a1b8a483c3a3077606f2473c1a903c1238e1b38cc891af235c05488ee91bb11d422f48d999861072404c7fd104d0be6710880905f1124e320803109263e1a45fc90d117e02a446d46f58dea148a3dcc7b911aa2364174890691ab0b9417688dc8f73235447382f311c502ae3dc80aa9f1b0e8c1ad4f6980723da26d5c03b1b553e2e34e8d5e9f1314c409c4f87899a114a7c2c61d0d853e0e37386769f030edc1ab4f7f811a0434055406780861bec313847b0c9e019a012c4bd004920263f388089efb17747a44f7b87fe10727bcc0a903dd3dde35786b50c453dd6320863f0aed3dce2f48769036a16627b8c3fb06de10747b7c81110491a8e35185ba9edb170c74b4f6b835a06cc00a4f6986aa3cb27b3c27f05b93d9620785e9036a08427b1c5c31e853d8620781a104193d7e2f481a3041d3d762f481a304213d6e20781b104193d3e2538f4f09b53d662e18f431eaf217c2fa4f558b863d0c7a9c85f0bed3d462fc81230f831f044394f4f8c8a1fdc22a8f4d818e07fa7a5c5b90b6e16627a4c2091e8f1f642fa4f3f860e3cfa700c5e71c02142a7a2c5291bb13d0e1f480a103dd3d062ee89ea89c7129c2714f3f84760b6a79ec0f108d6141279dc09b01b204d279cc54b0ac53bc6040831f1de13cde0b6835c9e6b16bc2d98d109e4f0f841728f269e67020418f81389e6318fc35f8f2f8c421d52796c647046512d62d584b50ac10b7e2f3846b0a150b6e16f83d705b53cae2f3819d0b313ca60b78de49e230fcc7884f2784ee0a5a792c23b07153c8e0b785789e43069c0f24f1f8b9e337278ec0c103f122661de88989e37))) (q (q (ReplayFast.packedGroup 6 0x4c0088106a44313f42798496a43f08cc01c81e68287050c39ec73d06653b2619284031d91487608182daa4370f0c0f250d7877a435a90cc13d0419485e06c8f60983b0d9c60e520d8baa05ac90652158ea63a9a909c1a7009a079281bc3f5206d3f262e983f5018a3f22908c0df1f71483e1f68e98a22b036488a473982861ce2906c0c703f147ee19791faa41706d47cc5209a40e1d528ffc76123fd481e3b085530b2948163b087651dd1480e2e98e54a403464c87851ff8eca3dda896cd97225a005239dc66b0e754326289812690231f7440890c88f4709dc1f287a2a00b1ae480250c9864a0e4c86451fd8c2e190c70351fb875a364288ac5e7222a3f820e6c1cd1e7147e639b8754a3ef0fbc2058f6f877e10ba1b8c32507f646ac7b78370a3eb0e4480c51f389e6380a8f8c223056120b61c8882ca3df1bb45e551ed844609aa8f5c3c30d2609c22d0c5a103d90dce1c9837290170f9c0a7880b1d2d1cfe39f8555066547a63c58e88a3cf0cc41c351e58dba1c9a70ac5af1c29478e17d823b081a33ea8f0c48d0111155e2ab87409ee30c947b84deb84d637ac1344f7187223dc28efc013001a033a84cc013019d3eae17d8279020a39c2771c2ef1f55065e2038ee2832b0f8c84c4005832e00140ca51dd88c2127a8edc72f09e61c9a8ecc41f19d646b28ebc39722663a5a8eac4f30419474e3b48786a3a3088406482b0a39f00ac06751cd8c2e1b8a67bc40b19ed472e05b8f6aa3930cbc1c451c7831e07428e2c6950e5d46d613591b504e1470e13281e69dfb102477e505d880e10b61d2842c9ef33be482e8f78a383330c80151bf863a46f63c58d74a3771a5c13851b99ce20f646c84f3f8dba3cfa8b1d1630fa13cb603d8f2c85a30fec7e2406985a201a28dbc3a5086546d60178f2c86f30de416b42cb86621d2c6b442c785960f2c163504b8a72412a8d9cd130b7235128d8c1a91bfd20b68d8882ca21b1b7488651b19ede10628d7c74f0f1146b61f385c702b607b28d5c3fb0839400e2019002a353197c3b551a78f9e07b2405c7d110160cf2764c1930bbe0dcc7648206a34b0c2c204842ca3471d3c31151a18b6e13728cfc03500660d5a8cecbf91602044c5ad519b8ebe3eea8ccc11315f10a561f0829484b309641af51158a1611842a3502f87c20a5a68ec69f0a1508fe18384111a3a445411f902ea32f00240c0519586b600e41ac5193801e002406851918d06118c24d518f9b861fa28c6c6dd1e89462e13f80b51bdd46261fd8418a30f03440ff51838136460a8c2c4612183179c8605115820a44528c1c14903fd344e21e8d12a30318fc35f423182ee08c41ae517f84fe3c528bec4ad1ca945ee11f82daa2f30ca43a8874d1fe945de36f86e10c4545d68b78d9c836306c40d58014a2e71b0435351718ba2331a8b7c033006a0d728b6c5b3095e40aa034c09500d13d362ea83f31e9945ae3e78f42a2d315542dd509787e605dc84b50b58bd642d28b3c3e1083d45963ee91638f8e07428b0ce8d07e61754721903390ca1b148198fe8a2bf1d0c0a48f389d67141c28284ad1d65432e20790caa2a71d4c2e991529f3f1c547cf515d86ae191c1ad515b8d822f3285bc5eb216d456602e81bea2af3c5400a5135894e14a428386d522693b3e2078ecea2ab1d0c3ab8780a2a705ec6634e0784d609cc0288248823f381c08f5151a0ba0a5a729c5291ca5453e02a81b8a29b05a41ad514b8d221e22835c52920d545262058212a28f174426d51458a3e049a8a1c7510e9a3fb28a0c5eb1e8944fe2f58cd2a27b1a4c397513ba0ba0a4a89cc52f215144de31f863b0e4944d629485070db2188c7bb864509b544ce675841c886b152c2ef8434a26309e417d82aea24f171c893512f9b0a00246b5512d833e3712895c0d9024544a62e383e3224f05440f65125834a3baa891c1511e71448622b86a5006e0ab288fc3f10456433286fc3f10456437a88ec40b085d446e05181eaa23316dc88bc0b30131445636e82daa227365c6e2511188c61412887c6810f0d4436294872aa217154c3b091098e9a40fa883cee9207a188a882c3290709440e2f591018422015410950ff87e205dc06281f6a1fb0b045e7460b8c16083287dc5af0b66142a87cc04f0371352e6a58d85056543de23090f58bce1402879c3d9055943c60158088a063179c81850018ba640023e4c7bf0f9143be0058106a1db15642dd50eb980a301c3738c0286830d041ed50e9901e1f32873c27d207943962f58211214e084a871c69704dd438602781bea1bf00ac15650dd845a3a4a86dc40b08554366204830f197d435e1878432a1ab313462486e71895434e139826b00a235fa334c0510cd14346016835c9d9f06c476750cf860209e468e4fdf8d6e3f7a68ec4111a39433606282aca1971da40da8388a19306341b950c783160842855c0cb2155403e2e9900ea18b032c861c5d51c0543064548596a17f00b41ab50bd837e42ee195813d06ad42e61ec835e85c30b8412582dc9a3b1b7468e50b787aa0cac85acd97042541d61269074a167068c0f050b18bce017a857c75302ea0d72856c09b21553fce1f88ff306ad42ae10f8313056142a6348849ea14f06646cb50a58ea2089c1ae50a38d720ac2850c21f06b9427e3a68784a13b0a0481e5031a062165a84dc4610931) (ReplayFast.packedGroup 6 0x2d0600c83b90cab1a4c7f1438187c607ba167c0670caa00dc067401987022d041dd82cf0e3a1c843918019094e38fc79b83bb03ce07940b88d9d09be3e8c3fb8d7b0fe61e1279bc3f30baa3d3c79b50a582da079a816c78506aa09ca687c6930e512d061c08019094e14a4167871d0e420ee46878307168138fe37792ad205a137a5a0d223251a2d0402b8d85020e137c3628455030242925a0c26f25762d02687c4a70bd60414080850122c22d046858f6500bd2d06662826f1b3a21f637784de8b230cd45fc8b011806120c43e822504961642167c381003214a45a083b90d261ca435a86af04e209cc02b82cf044a1bbc37a8d7b1c7e36146ce82d307e60d047f446f58cde017c88586228c1f2fe45808c0718060474241860f0de92d0600c8529094e17ac28083b90d2609c4139866f044a4ad200cc69307720064391871b09e209cc1128d8100cd23369308abe80330e041dc88750d2649543c980d90f161b945a0871d060e343c82d8019250e2332687c3b90bd6343c1dc887522df19e400c4d0f81a636041f9916d212e331428083291a152d061c083b910ea1a4c13982251b0240945a08bfb15fe2f8c489c48112252d0648c850f1225233648c850f119a3d24480479b95f22f0c5e58d0f00861e6a417d16f1b0119e69459288887709c43948f85049100665ff8aff16822f8c5fd8bfd003212f4240864d0cf220bc21d4e598aaa3962943c51d250d4aee37792ac90eb1fb42278d3b0c8a0d72314cbf917922c046038bbf1812300c02084830c5221d234ac63d08a90e0634a838106264ace10f83b904e50e0634a852f0702127a853c5bf15613bb61f089ce99a7330c8b348cb93422ab4051890a87034acc183871d0d2a14bc1c044fb87fa29a21c0c3b908c2118c02c84fb09420e0477681e502e2232c853927e91970ee40f28cd311960b3c6f8903d0f0a427e3a6906087030ee402c84fb09ee0e046858cc504de1a94685805922c216466ce859087030ee419488cb04960e043c2874d0ea2188c35383d3012a0f5c1678357071200ec0d8438186521db46f8838106b20d7410883f30076488c0c0487d98062c046028bb10c1a189c43e48cb877233141378227119640f43118ff1213d232e1eb809511954ae6685826ea56f034c5a1487d803a21f2959c6950a5e127c34a83b904e6089c112852f0e5213dc27d846325654ad627d8057020a365c7cb81ab1a154ace25084d50d4a1abc7bb873b213d408647088eb05ca242a01ec03d204149ce4698f49121540969399024a5631dec1af52af87e640ec82a835aa55b175426d52ab863e04da954cdf10b294a9e1fc818b12c94a962028964a5470fec69e529fa53e2312950c66d1be23e5a94fc8b71f76233a4b1c0a312c54a7617288e4a537034c5e58b3b178e2be42418119117d467e8cf80d4817b02f400a46cd86561b3294cc5d11aa21b442258551002939661958e589f0b185c7c2529787fe107a947c03108a50d363f6928e86970d2c1a6529596a6044408a8afea527170c2e089b2a523170448b528f8af20d542bb528d80160024083528b8a1e147448b4aa38a2e2a8a944c911250f145c561528587e2407a941c8550abd4a060ce81e0a4ff079c0f28161038549f62e185bf137113965e48bf9177e300c5ad84e517c941060199040a4f71f3c7dd52638d2a498c250849f1a161a941cf8272a4f33204644847b16393a561f88e948c9f300c3278bf295df190422748dd82220434577465597e62c046028c0718062f9432a847b11ba189c33a527787c646661f089769e8f1f64103487996b62efc023887896a72d4c8cc8bc692cb17747a3820691c702940508964868f2ec45df8b4318122f6c5c7802311c50cfe1a3833ea4eb05c40b08d96a0430fc401b803b204116465a18c0317f2301c5df8c051602189c02085909197092c71e9104918f231c4655273a4e62d0408b8afea4e7046c08e8aeea04b2f1c8128af8a4e311b430f8558a17335bc15882af006642e2937c4970c821b0a4b8c0a312e149b62a68e5509ce165a1a6c7ed069a15f2935c5c1155521e65fc8be5177e2f6c6018c0b08fa21e2934c3f313a740ec1ed48cb9392274c17388caa4cf0fcc1398271044a342c28585b3099607fa615c2bf057630aa862c6b90a524312932c055009a078a7d2c0c11f49498e34a826d0d4a12824e3c5171451231e46389c705d62312463c2e505e2231a930c5dd07fe497e2fb87d90411019e5f98b0117922d0c6028c030032045c033525d87e618846eb9022a4b723641045259880a3df292bc3fd22ce273a92ac5c10b7e2b42929c537017e04e27a4c5dd07fe3d22928c5b90a15493e1f088dea49b019428e8484a497176c2c25017801e405a85dc21f217549262e98e7aa48f46b43af9002a48b03d47af51a38e96468a921c4a7018614ac69a52419f7633ac8b3523f881e3eca7bcc0a90d563de291ecd1503cd3ec62f5840b1f6148ee31f8f2f9e5e1af291cc3250f4510b61f7842ca46f05bc0ff523589f21cdc3114811880620427edc5d31fb548ce2e981fca1df013487780889c3b0eb411d8e1d1ce148c602a81baa45f190c119522d80b60922915cda30466190c26d514fa446453a914c3b92149433611090cca44f03141bec16b03ed050e1be8142905b0fec416522596762be40858b52a447)) (q (ReplayFast.packedGroup 6 0x64372879300ce1c3438787130dba1c540be8e8d007d05f608e817d16022fe46018bc90906236c94e890082fb1284931843f0509019e1dc801902fa1d4c349834d0a5214bc391871b1d1a034c1a580670fda13b4273857106b90d360be86931d1a0064372803e82fb0ee400c817d0a5214bc391871f10ea0d2a08bd22511ba2bcc08b8b2c86972c045ad8c0317922f94088891282fb0064372817d0d2600fe5808bf91806120c8ce8b0116b62fe4601860d10fe220c42887b30a4600fc25992b682fb006428283b906961a4c0be84a71fc2017c8ce8b0116b62fe46038c03177e120c1608271060e23920bec3b9003214141f9869306961b9443a817d0cde19ac43c434b9c2a0fcc0fe8fe9006614148888691094211842328d932066115c2ba861b0f0a0d64194876a850700dc229417d9c2a07f4282916d23263f84236411d96a64a54579811d16b105ee14186a6807b427c38a817d0e1a1c4c38785eb003200f41bd875302f634cc74990351b5e3824454834c82f71d4c38a870d0e2617ac3ba817b10de36bc27a914708923fb485b8d6882f713fc1a5817a86f705f484f87150e1e3f8c00c817d213e00f438686d50db21c4c38785eb0ef61dd41bd8daf11522c4481f8b0f0c450dee3bd801902fa427c01e871507e21c3438985eb06f63cdc1098dc507ae017415991cb19b10dee00c909f07761dd41d1877b02fa00f4386870f0bd62c445878fed065a442c2ab9159041d00f638a83f10e1a1b54389870f0bd644e4250846108ca13d48a1803d0c1e1e14749822d1fda1cec196835b0ae20dec26b82b307ae48646b3460f8e2a1c348a187750776349c1bd84430c1e3fb2693c03d087e3fb46e290b70aae224a1bdc03d07e21a941bd82af1f363a52620cd270ced30de61b84751881427e0be8313077205f400c85eb213e3f8a587c751161d427e38f86810d121dcc3bc85070b72376e81f8b0c82f705ec74a4b11807a1142587c22d0c952c36311827d220d1e6e1f18d3e847f2c445868473161d05f63cd823f0bd600643a9817d0e1e1c4c1dc8d33206a36bc70488a91bb540d62f5903482fb08fc3a9879b0bd600647a2817d0e3e0ee469990350a1616e42d98ddb869a376a7fec61708d905f62f587530a0e141425788cd02fa05a47fe8dc48f3708fc2f580190a5e1d4c34884a1093e110c23084650f362334283870d0e2a0ee4142c28504e123362dc85b30af51e6e0ba81691126371211fc019047e1e6c38685eb0e36141c2568f450a0a1c5c1dc86c30ea2190c3c28d9d0fe608323cdc70d0bd61c6c28384ad1e8a1c5c3618641094108fe00c85eb047e1c547a283b90e421c8c46688750dca427c68685eb0a0e12bc2d985050f36034c8b7509f8bd614143c290358fe6083a6afc3e903d923362f58507095a444425086a5213e17ac6ed479b87e623341378cc506aa461a11fc23f07721a4c7fc827100320a143cd852901a6343446680668f370ee434982710bd600643948e13228645d43c242858a5e127c3948e1322861b546af879b1a1508fe34983b91ff209cc85c86ef047e129c29492ac847f0ee434982731ff242e41f982710bd6006411f87130dba23348b68502847f0ee434982731ff242e400c8729206a1d341aa823f07e609cc11282710bd60a142079266a06b17ac139822504e21e1481a91759be2083a8a6c2e71441282617582f1141140d681a84111ece4aba85cc5eb0a5e128424f87290d4a13d436a91430baa1cec3c24f9787aa084a71fc4af0a05376e1098d9d87aa0f3c1ac4285841a016c2f588cd0a1612b4257828513a523366858e2700bd231e6ed850a804b2f945a18b5b18062f245808c0509020092417c5f9098a1082314c013001a0342307c32d1ad113fe1a5837a859f05040c0401980321c54167870f25650dee1f890b8859f006438a84fd0dba1c4c387870d06f63a3416787931d1a034c812849f09f3408494d437b8772006438a86d50db213e436e87130e1e1c34307862909fe17b41bd85d704e23fe416a92350c461e6e3b1878486f7416c03483f303ee09c413982d506aa0dec3c246298c5238fc139462989fa1c4c387849e8c1f040407d83b9003213fc38a86d90e1e09c4139822505aa06c47cb459185aa09c2167c4f90ba2451c2258d9d23e5006616783b900321c5c38e8fe2803300643a98fad059f45341dc801901b21e2c37285910a1a14a429787230e361c7c27887930ea620bc8079293119a183c07e82ce8c1f036446382730fda1e6a2c8c591060e0ee400c87530b223a348ba8629094e1744270871709660ae4372860f179118a600c83b9229a49ca2c8c0190dca18a438e87211d1a1642314c3b900321d4c8a68e8d22ea49cc25385d109c21c5c3a98d331f8e3ea431452738f261d4c7469175204a03643c5929324e520d61f58834a513170c4d4514d877200643a9928907e245341ac835d02fa42da8a6c3f1020203ec1158d9720764532944c019020204142f583b925121c8c38f8271254234ca944c0190ea60ee47469175020203ec2f59289094e4a64280528980321d4c1dc928906c2365c0b4835d0fda15f2944c01907723a343728691093e1284231844525121c742c85289a56a09c2807c3f3201d1b362a886cc9f9b01940e94f4f890231ca5a0c3e91f99006600c831316813cde064803d09bd) (ReplayFast.packedGroup 6 0x5b476f503990ce036481c52d3874239722c1c58317e54b4617891669cfb09e473e52cf85ee1c22417c52105ee20ba966c5210bf138ce7198868a59709e417f82dca5930f7c1cb841c9cfb104473e52c78ed248d2962c3ed061e33da95bc407256d4b0e1ce8d2e99fb0fb467e52c1817e0ab2955c54325554afe3e085f2a57b05240f652bb87d2449a95bc39d1cbd4ad61819262a2d745ac43452b38f261a443c352af86063aaa956c0f705b54aae348872c9c731a4c39646bf87de38e22d6c6bf0d7912d62a58151096a16b294ec79316b10e9e1d38cf8a5371e2c4035299a03213b294ad1870ca94a2e1198272a13f03cc84f527f87fe30ca939c3fd083d49a60418136a4cf052404d81ea9ef30fa47bc526387de10aa671c3ff07c6338a92cc5c3239949462768cc31ef548d61d68f249fa30f8c7e852258b860f8c7c6490f8806064c21a490d921e14544865219909221b2908c7d909d91316262841ca3e749ec43451cd8be6217c32a47d98fb217ca8e5c14f03a1469620292109fff1d4c7ff4135817e04d2760d1ad1d82158a8cfc5d5018207fa8cbc3eb232d3c762ea8f1c960711d4581519d8106079a7d7cfaf1d6d33ae67581eca32f0ca41ce835a9e17102c78550a1877242828c3c85f0bf145fe06c8204a14b020c8525175831632c28b7c5cd0a4e353a8b6c6ab16891afe65c86bea2b31d543c44efb9df630fa8abc40b1ccd446e1d98834a22310ac1eb82ac9d5b0c847564bc397aa105c5e151098bca441e2e786048cef1bec33b50fd8b5e07ea86ec797181942e6601847317c93e0e3268f828e8b0074367863506721fac44a8744a16f0c1407b8e1c8fdf0da43f750af97ca2fcc23a8b00822b17742018114a13f10441094ccf999e1b3a806c3eb20194276188821f056141a634b80870939419e3e888570ac110c61f584309df731442c18b9696b30fbc77d411197922c040888b5a847f2d6411f4ec78af23b1c2bd50338c6240ca6e5c3af03c1360634e91cd0d790a8e3358dca825712dc56a4035806a0a8c0958d80803f120400f4f838c4e3e0a831c7650b2940d66678f8ea0670a3410d502d8c8a3552806c793076a46927fdc9230d56245a6d3c62b08e6369a7f4c3ef03ed0de61ec83789fa305448b191269f3702049554f9187fa0bb420f83c905913e361ff85dd1a7d3db62f2840b04213cde0c68d4307264592694c4a71a513c8e3b98c0c8fdf1fbc6e74ef38a6e04d2438cccf10e13ace02680889d4f00a43674e958ed22a2a72cd053196538f619c88f29bf316e42d985769583178475a490f9582243c28789149583147428b8ac0921b146c290890c9bb700448cb4d9390be17ca6c7c5bf0bb63ce46fc85f29ae7063420189649aab172c6634d2787821e4c8a54d0f9d2e1d7c7db4c378a5a353a619c2f322cd30ae19483a11d4d2dae26285f896c30f9c0f64b59986e120423d8c3296a7172488d4b2d8786422a579c3b920cd244e2e98f2291cb0eac80648a78ea63fea441c3e3114d21e61f7911c8e2f058c83446f587e63e3236fc5cb1f9d19561f38f6c8c5f03f48bf45b58dbe42722abc01d175d10ee02a8e3c86ff0fa47e8437b87c621e200cc3b900310b562018a448033006416a83190ca90d0e31d90dc85ab0d0c38a870f04e23fe4139822506f60b5400c80eb01e20ca436a91431fe23fb42ab801486f7220c1a1c019063e0d0a1a8c3fd07f629121a1c0190a6e04dc07580f101ee04e41a1835107e602e406092af20761de46b98729094218bc7c288e508da00542aa814704e210ec1bf926886a3006429b813701d604e41a18d0f0e2e3e4406a86af0d6a136425086f504e10d0e00c85370272141407580f101ee03d43c989130e2e18bc57984a70a0216d4139827106861e14336837b1afd0d0e1a1835107b6104c121837a95e735ec5798af9a0aa3fa2579cf9101a9244e00c85371a1d239682a919e91bb2c6423e8b1e857b23745af8b6b057a2d8246ecc2b21fa306a46dc3e903dd220e38a8882914f0fa450f48839de6006243fc3bb215d21e689981ee90df058472c48518bba1ece2ed89fa8e1b191422b460f916a350c47f460d81be4962291c5dd11a513fe57c8481178513e67fc86c289db0ffc7db44db80b6363a1a6c3ff1aa9033602f8504804b037c8314019804a0c4c1dc802500321c3c7f140198772009400c8fe30e3e024444486610d121dcc3bc8dda81231c7c3878504807f179c2cb403d8aea4112012c03f0772079c0b6803d0a52034c66a852f10ea1c7c38d87230032009201ec79301221c5436e870d069a00fc1dc81e702da05c40f28cd50032047401e80cd1c1213e425384db1ff21152066c7f322861e1201ec03f0772079c01e80910e2a1b5436e834d19aa127c250846108ca498c93f843f1fe240b2048c0190a0a0d3401f83b903ce079401e80910fe61e143a6875106aa033426bc5e71d65033602f826e81230794282805d111238540f3816d02c205c466a91110942118493f84d70e3a024435280d30aea41148ab4091894e10fc27080cd012240f43118ff12211135e394864108ae0dee7bb8fc722110d3600c870f0a0a198401f83b903ca01740f3816102e21a4423688a71fc10d2e2da9250850b0174236417d801e002406641159e8e17da033c5dd0f9a1f3c6608869041204542fb403f8772)))) (q (q (q (ReplayFast.packedGroup 6 0x12f44774573916222bc1b888ac85a71b7418380fd0bce463434980cf0eca1d842a68ee905a614dc38d8789235e468c71a9323095a16ec204850b0ba615cc2c980d31b5a07846068b4317b62d6c5e48417021a22c2169c54d1c2a3dd426b40fd860e1a4c06787650ec21b742a685e701fa476c3c4872d1dd2468c3a984f109d646d42dd8eb505a6174c0a1875b08660fda140cad91f42271207ec10301fa0c1c34980cf0eca1d843b68619050213ac2568df91c26190431146198ba6345c6634281819e1db408180fd060e1a4c3b487650ec234342f382811c2616d429784f10c463ad430c8dc30cbb01ec91e4619820603f407b8d650cba06742be80890c9209ca140c0cf0eda1e4c08180fd01ee0c1c34987690eca1d8436e85e71dd247fc38d90f70a02164c30c86230d620fdc14082d304d64d8c11946b186c21b346b246198c82190c2be82731a2a37b2140c2810eb618641b089d28c331cf4735800d196a15f2067c3070d26343436e854d0bce37342ca8dbd08d6033c30c85b50d621abc25682811a2216ec2e988cd0f0e1e1469987930e3646d41fb850704760b4c39c83da919b174c06983b907860efc1d683f71b86348c1ed8089046609b41698523822e249a067cd0d0bce37342a6859508d611a434991a3019e1e146b483c3075a348a067c54d0bce1654234846b1b9a062c6de83070d2634348d186230f0a1dfc1dc83c3077e0eb43c587911b8634840dc8cc70afa1b4c46680130b7a174c32086491a22033c70982b101121434278826d022e08d447885230bee219c4348cc10f9e4a7c6588115151923c648288fb1ee223c28fdc72d0d3a1cba07fc7910b8903e607f80f9002a06c48fd53638d260c1c138802f04d54d8609d80450f310396022808d01c943f687e8210a6bf13c416d535d8a9e34a28d7c68f235d4d6e1808ceea5db083c10685af25d906fe0068009037d4d6632a935790be3ef29aac0d903164302971c3e31a790dc61ef8370a2f30e8c8bc50138ba2404a95ac5d525c5494620492b49f4f0f7c7d3448d891a49420f5c5c703d53c2e1f58f0a86f30f541bc45a58bba1692960c31925814ca61d793289fb317a47ec52c3880e4b0a748c5cb1d21402e359900a9feb10347fa40e9860a03a21b8c39106e145e6206917896232bbc5884b0d9fda2c32416c3df10593dc61ef8f70a3fb18e48fe43438c720d0a216c407085948561dd92149d3f0c7474f51d3875e474a9a9c4a70a563f829a8c3310e814d3e2a692fea69b179c8c652d187fe4b42802c279200933b61738cec898b13142fa52c18186428a8fac3cf1f65086e1fa92c08157008c055821a9adb15046b6504987fe47d4801410f87c60ffc2ee9225083e043c824534b814633b272cc3e31cb14d261758ceca68f0f9c7d0462b88c218aa84ac519212a4242676d30301be33b29a2c3e30b9207b2863d0c703a134be1cf8d2e967303d4449c53511350a3e07a889285170a2c5a2828f16720a3459d53438bba350a9a0c2e5083144ce1f1913322514cfe3c98806a02714e4809533d8a8236a299dc5f510be236a99cc52d1b15422e1df908aa66f173c61b53358f163af2463cd25118d4cce2f18e829d830f0c76053318bc23b82997c3ad0d2e1e12300c5cb0c014cb62ef818f25e54cae03281d4a65306a42bf51d787ce475a871c4890b292ece04390e285170a3c5d9828b17990a3e148828f17510e161e7838486e70c941b94ec987223b22697c23b1a5d4c9e05280a312f14c9602a805d1c113fee7fd88dea6470b747c582d6a643410c16e4e1d8ed23872511c5e708c2288a46cc8d9040d3ffe7ff87ed10fd4c7e2ee9258a63b0ca41d0835aa6373a1c3aa45ab8b9205440f584390fa61f444248857097e16ac2b0531987fa0b94920504d87fe0bac8268024a62f10446cc4e038a56380a98ac51d0bf14c4e2e085171f194c460c78964a61f03d46e2530d882203cc106530b8f2e2f4a20dc2e5083532fe2048303197d3db61f785cf1cde3db40fd53098bd64c1e10991011f954c162ed92e6a56b0efc95a4fd98aaa06b42cc4f6d9eda4bc47ec53038bba0092980c0a122a23d8a840c3e30142420446d52ff88c200fa5a7c27905ae33bc5a782aca5fb09e405980fd1e294bee1dd81e09b5715ec6d58576a5f307543e5841ca5ef330465852f58a5a1822979c3ff22cb45941034b51a1de2d42760c08103cd225e2e3815b1d8110d60c78434853f0a7c15483da8cf71b3c39987e5112e1d72039c07d00e60052315c8a91b7901063b481a90b35007e31580410cf6007a978c08f00661972977c21325db0f3c0fe52eb8c3a0e8c194861f0c2e3fd2813c2f1204e3d0a974c69d0cce188a973c5bf0be94b963c88e38a5c7110406384dca5c3152c2ed8586a5bf178470d46078b9a14f430352dd833606940584f478bba3d1c2f952db874634ba96cc03108a14b5e1c891aaa4a3014c1e1907e8f471e8c411507f825a43c2673c02d009e075c04441418282339c1e781fa80cf0ffc1f185c303de1f3c033907e9f4f0e5c92841eb82a207aa270c4e11f4e3542700c2f70a4234fa3f1c2b3055e023c3f14dc188d2380217cc3d907a60d5a05ec28b05f102c605880bc914b02e44524b4f8c863e2a5a5c00d1b8112de5a792d7169a12dc5a552d7897612f46394b4f99162d3c25c8c78a5ab) (ReplayFast.packedGroup 6 0x21344158801052d4e6e1f0886910e61fec4158297852e0f2c6194297814a1aac14b51ff828a156272ec3a31cb919b634983c30e6a1e243368786a23308f403891eaa1fb104413c83f5244e43f48ff90431c32446410950fd8332057c87e53998f263c0a9cbc3e703dd4d2e28b934aa72b173c91383f51d9607ec0078fa0a44f0fd49135393a1ca1494220807d09414e1e05985b1225a38640a3511b85fa446a8f6c31323d934ce2f5920d0baa05046e2938725dd1d7e1f883290342103c7b0907124ea34ca150c75f1ec50a6614c82a107b54e460b580c51fd12b6e95d8adaa2db1aa477a489581a61b048b6484387f62a6a3a3c747112a210a9c7c3ff13f54e2e9c58454a70309ec0d8510d8d7244327dcc0651f714c861f693808b57028c28985aaa1930194864514580ca4512984c30f074945867318d3b113d447e21b855ea14710f459e502387ea4c22802c301200929861fe8a6099bf0c0413c83f508223f7c811911f0dae337c99040cb8196428a88bc4af222d3fbe17583fd04ee3fbc7e25103a20645829c6c793271919b68da866d04761daa9c6c3170861406e1ca901a969f0ee43c4410f80ce043c086811b24c10a7e67782ad169e0cc414f52c3831a3d1a95bc6b91a81136e3ab92b709b64b0a68ecee91a391ce687f8cdd1e2205b42d880b31c321ce41ea814722590e9620383a524c520464088d42a71700342ac53898f223f3a9c3c0b51c314e1636b82dca707274c3924d1382ce344a8f9d1f31fa54e0618b8e258f2641721bec8a506f9112e2e880b1089638929bfc21f1de140fe81f8622a6fb1914227468b8d161cba9bdc753232d4d463c0868926a2188a165d1a30f021a241658622a6f31a4c9bbc7530f114dd63b287610c45380e04d86a91c054dce13f81b0a6e31da495b5007894e401a81fc553207d374e1fe8dd2a60f1184253852521e934fe2ea853b094e179c51192b50b7603ac07885550029221620585e9260e455a0bcc1f302f222149788fcb00b234fa9b7c5e91ed608529b6c525209d4dae23580c6a6d33d2c7f040c7816a031c00a536788d600fa6fcc43d0a7637e426e51f5a3ea108a489c53912254d962318f76a11f023c0ef908f005600529adc16d10de3c4445281a700d6077a442c5e90a9a174c10792ef110a3daa991d207092e10fe21f8fec9d630fd47585307a5e2084297cd0ff1b2d04d618c8134a59b068c0b692fa8f7715540d681650f754a7e5b592c8a5031e3496641a5834a49b604081dc834b066c0d288a4a4674bb4910c0ed01ce005290ec40b21c947fe2089043041946be7ad840f0ba6083410981ab0b6e22944c491909eb703b47ad51919a2e379284cc0ed213144161f7840b260d43de3c98f0aa1d30e8c72f4d09864234226e5c1491b95432e3ca9106a187019497c509981ce345c78e50678b9a36fa711cf6b1c453bde77b84c09c230e3c708505397ca4b645804ffd88a2113c0048ffca09300c402980889f43057c8964df787c60e5c6fb8e969f0f173c1fa8d1f25e207ea7bac5c702a2419c8944f718652432a7b3c461007e40c486085530aaa1c3c9108fed088e365a793c5b1007d39ae0a4809b236538c62578497093e00c47b54dfb905649fa6e9c2eb0329367604181309ad7020c0f14d698956345269fc5e91d69159e1f58d608acb15942d185669a670ca41d1915d1fe2397a3e4c7c9024d347613c83d1065e0abc7c3935a99e7217c9a34cc78626087c8694cc3a2161d4c7748fac86e73a5c874837285a703f42e982d297bb03f42f385d30a9a1654169c46b1caa12b425782d28f87149c3e14913887a17440b78913115a38942a8854f1eee02d40399190967b1a4429c84a094eb2f6c1b58b8e93a7016469849a59b3a44124c4c8a51c6202620c0c033213206024a7c2fb1ce10d0e343821f19760d0c749827d0e9a188a4a0d05303dd05062f584a70baa365c0a085ba92570bac69f49058b9221da47dc01502fe0614059923291e30f5467948ef8bc6149c6fd48cd8a423d52457c8af119a24ac0ad894e919b053c0aa89a4915f26244a0815114e91a7634e8d1c825b04b4015804d1ad63b2c83f474986761d2410e40498092374a456d0130b72344a405c1f703f20f3c39cc5af04211ac62e78d4e8c930fcc7d246199a86330c657457787be41222b9c0a91e4e3eea291c0c10baa17ac07a92ee89ff14ac06090c2897b17ac6ec4371844644c2169d1a30c3103f62a685e708d2418a067c5cb1d8902f636e8307017a08f490e40bd860e1a4c36e80cf01fa1dd439687710ed2343425e83070d261b7406780fd0eea1c9c3b087651dd20f0c3968d0d0a6e1da429487710a5e1b942a685e701a602f43118e35095a16ec466859709e20b6c1298522817b034c2a685e705721904321857d1a42165c27882db04a6045c5d88b43117e300c05e84fe81fb1b7418380fd05b608f434980cf0ed21d9468682d31c2616d48d18371097b15342f385d31b6a331c690926c86e30c1c34986dd05a61c9c3c9878b019e1d942da91a30ec2188c70985370a5e03f416d823d0bce46341b88649089a09cc04484bd0c5e3d9c06983cf226112f668a928100290dc611a87690eae15342bb864b0b7a43ec10b824d044e088c2c981e501a6045c2b9837111da22f447b83250726202a1b8c8fd072a0dc45ea8b3d17ba)) (q (ReplayFast.packedGroup 6 0x4374408800504723e541b5c0bd06d6242c94989eb155a293c309c5170f5d0dae49380bd2526271408789f31ba6276211cc0051f2a437400286130a9a3dcc07e80bd0bce204430881a306d636dc75a87750ec2342c11c46118a9a3dcc308864d11da24044588903117a143c94a464da5260d4445a88c323ae23d2308c54d1ee61844551894d14e64a544d0461388c214bc3488e3f088a125a308c351250e250c5b5841d00fb0f8c4e24005a1ba0014493807d087f14a42f384610d224c8c983422f93da043c4d4407d8a522b3c28e8bf8800b2044002843f21ba01f4493822f157d01f62f384610a5e1a4489c849700fa024c1808715273908be372928717f21c8c38d871f0e262f246028c03180e0bac31386110c9a3102002c92721ba10fc002822e89ef1474563400583463d9c567851d09ee14a41e1800489ef14a435c85e71b5e37f401f810101f61c542aa91d1002900161b581a3275e433c23580050b62396c7b987611afe08e68f68b0c845f437421f836b034620442f685d7124e08e4391871b0e264f2c9d78f670bce481c2cd803f161a1db41a586d1045e0ac4731864a86d7068c9d787730d1236dc2a98b0c8473204486e85ed0bae10fc0d18f67275e179c5679287000a481c2cd90c120623ba4586877301f61b4438a9279045e473c158400583462e8c8678201078607142c08c6b000a08e4648400586d6184c3e28004847311ac9028769059a35fc64584f509ee309c9e08c8d04722da257fcbf117f611cc23d8be300622bfa21fd0dd0bce20449e784610a5e1a449039139092e00c471f8313012610fc98340938d4a115c35b8e13056244bc0494e3f8a5e11842f38f671ed603ec71f53cf902243749e393cf0a524bda9e7c81121ba4f1c9ddc18316ea4bdc45787230e3e2f24601905317e611ac278810d96b60444086907f1685414e239847b20a54bde0c18b7517f214744574b03806232d257ec5ed277523de2ee85f7022a219c97b88f695f72bec57e847316052bf65fa848115f92bee5f08be708f62bea9e6c02f0c954f2e2788f5e89c7396c2cc84e30aa64eca9e4c0310076077a9e2d3c517f143762f690dca78f060c9e34def9bde02dc00a40938126140a9e3cb75115722ac48d53c58a3a148456653c394a64bfa7f5c3b71fd54f06613836718d54efe13e82b2a77b0fd400a884d02d607fa649c547121a324a160c2c1177d4eee2a3890d17f14ec61fa81faa4bf177492f468da40e1a3419993b0a5e70634979539d8a5e11849ce53b98a42145c56a53b7836e06bc00a4cbb843e0c4c65d48119022249a9dac43917c93dc61d18f709cb716c472d50578a9a00fa116c22d208a415a9d9c6bb0d66188a6f7cdef00294ec68388684a75316fc48d44ab8956345a96bc35f0ee20d5a958d0710d7936063718d8125ad41663cb905907b24ac417c4d2d8f2e1e224a2c0b32751250e9d689450722250a368cd970aaa1b4401f468d9a5a00b424e46858d0a1a3431153af88d21d942cd53ad872a0e5c53647c18bf21f040934def9ace37ba9d4c0c51ed52a8e28e8aa2a74716cc04c52d784fa0ad2969c5530e8143361fa90cca49b118489c506983524b4a821c46120d124ae1ef892a9fb30f7c96b42d38a9a0b4c01f4a53834e4e8a426c0b3109920467ec8cb920862afc5298e8d12c220446f3c5c115b120462a685dd0bce2f7492687570ed217dc28b8a7d10222a4a529cfd920862afc9d685dd197249544b093a910ce21b4660884119624c0c6a18a531bcd37068858b0f0eca1b646e04b0f9dd22c343448b0e9bcf29646708a9294a7062c5298de71541294e22c846114a54eb665c8cb70bba49544b085e7249a4ea697385f70a2e2b4a926c3ff0bba219c4398cc1105632c46a192c90316383c5364a5394a6338454a924d151d294e52e924d14a532de1fa85b10aaa32dc0fd80c50309478602991e0a49b10e492650439fb22afc1ff939b244e0fd421185dd197249545448ad907be4c4c8268e0105c629a457692fd078644649d080149fb33f645008abf20864ea487f8a88a753444c54450439eca32e41fa93ad04f2410c06281f700724ea29d6c35112c24b24414884b0bf24eae28b8ad8a7530bec15653a7872e131297cc27906020ab2889c5e90f764b5488992f907ae44046b350438bd210441098211035a410a7eccfd914013aee0d38eba9d9b15342e88ecc9e4311ac2cd4467802a119c3ba8f20a74b014c2cd45898a1e16229d1c19d00294e860ce815f03c14e6e87f939aa73f359c1ed4f21802a01cc790539d812e069c818539b82da21bc78880b3002a069c97d4e77855a0ac431c8e7682f30fd42e98cb702f207ea97cd1171ed54b563dd92f89fb3489c78d4059a44e3d7c0d1859b1fb236dc02c85b1002a023c65b4f1b9eba0f547af81a301f644b47d08f1a8f4f0fd496a46158f4e18529a4cf5d07aa068c38b9112a433068c1e181e500f61a4c1898f5f034617a407d912d0aaa3cac3cf8597240a13f43944f678a5e3d9a3d7c5dd0f5e4c0a74ec30f1d3944d600880090309047e98180df023d412e36b872a8f970f7c1cb815508321f2c9954d69894e1cdc89a4d1381464d22456c5c1087217cc90c84c082fb412c80988ad02fa35a24a0c3e312812136062801490031544689429787c214842e080a50d564e6c7e985a90986) (ReplayFast.packedGroup 6 0x453c6b84e79a15e2b3a088c005061e0442720ce790561377634f8fe09aff087c6bad04519d12bf6002879315f935c66858d7f0b3524ce49987af127935462f386910a5e1184396872f240e1b6477440c5818a00143c983171bba10ca3ecc5dd0fb24c0a681c73522b132de27485ba94ab3b4c6a842af88c2179c15748fb8c8e4dd2062c0c50f161f2a351cb83163a071c5d1468d8c860acc34e86bc855f18ac47d850511521d9435186e2818b1a3400282af076a10cc65c85ed000a0abc3468a55076a0fb421583d507ae065c86c90ff22264e6c10f8eb7018a1db44eb4a5587da0ed421583d719d1275e6c280551e4123ee2d8846125fe36f47048769229d190e159864305590abe15787cb8d1a35d4002468d861e0012157ccb9055d16b66e886e327664efa157c00507da1a34157827905fa102467c81970aff1dd41e085e70f960f6a0dbc245036e15fa169c73f07b50abe00282af07da35c42e98d03109a0b4c5ee805b009e1dcc3ba830f04e1119e00a884d0131109613d9116855f00141f682af061e065a157c5e7000a0fb415783c127224e8457e846108ce481c059827b222e0ccc0fe8fe90b624bfc6de83db03ae1dcc7d4842504e10abe47d8a550d1a49544eb8cb71bba17742fb88671982179c00283ed0bda0c3c21583d707f2433492f820701b2062c2cb846b08c2151c044811c818b179c06282af1a1647f434e85ac9bbb0efc0024dc18f0a191c47b4d818aa61cfc80f4a558a42145c52a4d23a6ea1cf48384d138112013c9d248fba7721a3492a87af140123de90487848f971cfc2ca859908d6348a331cd0b0ee6198c916859a818b09ac13487730d2e1a1c2a390ef018a02242358ddc818b03146e18d8126d11a36002840b0bd208444a28fe907da44047ea81ad11f644141098f650bda0c3c01683ed204a151c278868c800b0014493417987ce267a002cabf1f3e05e435c800505bb1e2c72041799f3e05e450082dd15120ffc56c85170f96454c05e89c51a2629a23e5c3f10bba2b642e085171e8e17cc0c588671982082498180d914d2370413c8fdf0602448216ec1791402177456c85c10a2e0f7c16e8d9305010b76002817914023e7c1ff8ad90b82145c3c585e70f960b745718dcd03163d1a3e5c3df0ed248143b2876115422c341c88689105a29a418091e485bb0ffc2ee88f715421f2c534827906021b7420682dd207217ca3e5c3ff0f160bac3e588bd12c123de1ef83ff072220b453492fd1e8e062c0c689611e56166c72d846b277920b61ff9018888f05542f9833d101a21ca0bcc00515b23e7c3c590cf14d20bac1fe81791512111c4e283e321221f3c4118419071e23da223d11322a6442c1f880c502ee07fc393844708d24b5487d4447961e111c58647278db23fb45878447888e2c420bcd0cf14d20ff41758ad90a2e0f7c0bc89c50502028c3e987cf0f7e208c091841901b20e447138aa082f3433c53482eb0f160fd40bc87570ed248143b2876115422c34416868903160c4c11682230e4e3a3c8ea4179a19e29a41fe82eb00b225843e5817915c51f2e1ef8397083220943e381550f96075482ccacf00c6493280cc2eb203140ee7498abe9f3f3e7c55f5019a0324c0a7cfc0051d271e345764e5f835a0cca720c5290459331e2908aba90231b1c88a45d7892e00c424f409786024432049c72d0e561a047744005981a024c717800510223f7c88586d7060209e42f685e7017a006404b8b0d0bae437c3b284691bc6142c8b48d64868b0ca43b4840d074641a472f835b232a035a04bc5e7161a3fb423488b08127024c00285ed1c820eec1a2809711ef33448858cc711ed33463a886890f1108b6189913c812f17b400280931c820d1490c90590d723b341dd85e7087e14a425380970dde1154668822d1f3e3a4a1a2d0870f2e0eec1a2841323a64ca40d4825703c90d1610f83bb22160fc41a2876521824ecc13e9071056a02dc0648a531d7240ea1a2c3bb0f061e1c3a8868727664a141a183452385421e0d18f5f24ea4bea720c093000a4374720908700323032843c43f0d7243bc7d6914320d939062948f65181a006457983130d2619a47204e4582e2421a663c765161923de3c187870ea21a045864097a2160fc42f38b0f275e1b6423490630346069c04b834b0e361c8c6a5424391ee234a049cc0d01261dd43b98769198e0012049c005012615347178dbd2216179c00c8fe51b9a339c9144093a25e00148858811048638bc34885e708c214bc6f1862b092e140494687150125090e57e83b915e6391443a8243161d44be606912f1eca00143b98775198f331c717512f981a44bc0028e2f0d22118400c8e0b8a5e382c71f512f800a30347b285e90bda44bc2a685951a162bcc3cb512f9eca2bf4722c3350772087c579869310ea2ec46858c0317ca39145f9505987e208ac064817120b143061dd879726ea1d4434787889623113c3228b10a0ef11848184fe581fa2c32661c0fd19853dce1fd89e49ecf4ecc80e4e13886e137a646c6971fc9310617b82eb14cd2a8e1948769081a0e8c83b4a73843e44c24f5c5210a2e26c2481c2eb24e5043e2e1810e9203170c4cf48ed95122b8c8d689c4917b1a4c8e948b1894e14a428047c585d634f2326d3bb181908be93e851d045e2a9a002c005181908e63e78280800b))) (q (q (ReplayFast.packedGroup 6 0x1a61178069012a118471786910a5e125c03a8889269e4ebc3528e0680eb118447d852f0d22442c8a780752112089c7f6409580d2179c04a810d1c5e00648c790ef022d0256034822f002616040868721020238bc04a866304923e1407e8bf31806414c12141178b2e22a4389834a820f363497440958d260ee438e4069845e004c39180691c5e1a4489c852f11f6125c6d1803100ea453c02688891ae237aa03ac5e70a0618ac41890d280d31c8c11785e70026045c717811d20b6488c946914f0826165c44485b10b72153439f8cdb07ee0f6c03480950a02041c38f8074823b08bc39181171c5e04041b5871f023a22246b8871c82f349dc0bc8db2823b045c1b584eb0f1604749018610823b045c07d8f6b045e1c8c08b8e2f06d61c7c08085e7023a1c747d482490c2e23da08ec5e70e46481c11781171c5e0dac38f871b0e2604043c580130b021dd43bd85950b6208a481483d3207a047412982490c2e113c857824397e630142ce8c02823b19c408e862284531934493411d8452192c018826c822f1c8c11785e70f16004c3908715023a1434389850b069612bc2cb818b231e370c06881172522090a08ec7230e4208bc2f388a90b2e463c08e89268e2b1c84391822f0bce004c2f68547121a1c54454811d231e165a390c723045e179c2f68dc50f2e06cc04887210e26142c1a588310fea1c72390cdc50366179c10985ed0f2e1c8c11785030a0a20c436c8d950e4123ee3488e0b227122263ba859a90631dd46f1472388c2043608684f106d50436418846109de11ac1178d0b057a23a40868bc88e431a4c38e401f8902007a38ec26b04e200bc04447158d821ee47fd8c44845f004c191822f0e421c8c38a871d0bce160444485010b7212bc2cb914f1ed624cc33c88fa926701fc89c48fb97f62ff45f88aff0b39222600983230e4620c6230836b924e4a1c5fc422f845e0f3c1ea801306461c54391850508d642241b580190772096c85f808886d708bc009832308260f3c2f387150e46141c2578e1521121e2c815861125ee4f1a117c01306461c54391850508d211ac2f38507095a4224117910b0032188c044802d245108be00983230bce1c543918507095e14142358d0b1c2a2224844878b0e421c7411783f704260dac418867917f62ef45fe8bff17b22e346ac8f8290631dd42cc436b9b86348406881f8845f004c1918e6720560dac493822f17f1091e13c82468feb179c371cd0b0dc600fa3f1c02f005a0be486f47cb8062115a3a0c73d273d1b8e68592a88027004c49346718eca19c2267c461099d1aee49286278a2a24622cec6270b390b563ec82d51e8d1ace6b382ac86630ef41384247848a0f6c19882471a390cfe19f82ac8d1b2f245df8bf30fea301a01ec6a50079199610f857f85f233a2271c54d09fa138c044457b95b24d1c544409984f6026227ec031005a15e2271c04f00a63ad2268c4611c11133e2f385050a06378c25686650dc513363b6857a8993179c10881ad1b2d0cce2a6872d0666199c83143338e5e47ec90282cfa3461dfa009c0130f9507060e0878884fb18fc72042378b6216bc83141c1892e031424f41b98f0e23ec3c440c580621c3203ac057009a09c2009c005002601d420490d904f20fb467c83a90afd01d6009810500e902de0e08b0080eb455c0024013816e031400283bf061e1a5c009808704e201d402b84fd08c203f4020824880eb0c3c34b83bf010e1332009c005061e02dc06283ed0026065c00281b900fe01d41f6830f077e13241878697077e35c41358223043e03643c583ed0bce11846a392ff275e3ad49ba85b10aaa0b3c6c0927d04fa1b443f183f9046e36b483b8931055f143492f41b987da0c3c1df84c90d2e09c402b81971ae1004e05b8005018a133c03f83ed061e065c34b83bf0f26288c0098e071ade05fe30b88308027001406280b714464a4c23085e7240e133c03f807507da0c3c0cb83bf0f261e2c10f8333055e10ac28683d70d1a473c009817f037236b4499433387da102c10681ad06664e7a267c697077e0c3c266c27104e6179c2308a23093a1a942a68eb51be236f2264c42b032e102c8a7411196ea30242ae8be4819342e45f940b7800a0efc67c8005061e0efc3c983ed15fa02dc064804d02223f546ae8d4b1b0a179c7ca864319d20ab4359826126ea370427893c482230c3c1df83ed21b643ba064c0b715fa032403d80711bde04443b98f2a8223032405b807b15fa01c46f7819d0026001418783bf07da04440cb81e11ae2345413586ef0bce129c8b484d109c9044605b80c900f62bf40388def0aaa001418783bf1a92393426784c91b05032605b8afd000a0c3c1f681110ef21dcc3438261099a032468944cd85620ab49d983d925a5044605b8afd000a0c3c1df878b018a044406480890022014c028804f22ae09ac10f817f1b5a179c6d78f950a1a49f44994111861e0efc0888d491c9a1acc35d84cd0bce4ebc9ba84e282230c3c1df83ed009e02241109110816f2bf4002830f077e031408880b71faa488c9468f9509fa1de43b989d71afe3b4227ecfd5251a488c18783bf1fc63b4205bc30f077e0fb474787790ee61a3c34387410c464ecc13e900b23a20acc27e80b713ae3dac2cd47418aa61d041ea842a9d1f0c3c1df83ed04e2015c21581970816) (ReplayFast.packedGroup 6 0x2ffc5674091880a301c1c482870bba0c8429b8b8d1522143c2f988671982024410443898bba0c8420387690752389468483d10712062c1038b110fb61f3c7dd8bbd1355301e202832114724c84550818d162235445674093a21614dc7f2809297ff150c5c64b118a1e3d1a221c44316212f6695f90c896231184348852f077e0702587c3a91e01024e6a8910b1622024c36c8b0e9407280c56c40698a5e01a25dec76917792dae6688fec9407280c5b58517124d2ef61d492b2971b1184348824323f649ba5b5ca69140600144938229014a0b9c2e087af1ea203648ab8a0095ff102c74f4963814a258a15fc531230902465e382bf01212bf671587289407280c5344a6f8636065a501ca031497001450ecfb11401280e5018a058b8225ea501cf651402001418d8005080e1da41d485c1254a062c1c483d1032d25f635b901c92f725844a7cd731541250e4cb8d73125d024606c8091178d0b06036813685772d6c1608c0681230aec048427d843e3b7484e827d1afd24164828930926f1aac4e749339ae62a72482c969252a277247dc9971f762862341c6830e5923de4e88fbb12d1236606c914891ab4c9c46180a911c1231e17382ef146d22a65228d7313b107260e48e32800b001456c44679ace119a417c78d105d21662e88df886fb00341be412d825a371a429c2f112090d0e0b58fa082f70ee41a140058966001203ac17b021201d2083cdd1020d0d3e18992b686830d3c1a047a7876e1e9a420c3c30bf520ee18391188acf101c2b34835a0762baa406c3ff1ee51fd60098ae68faf122482447a584f2253a3a3c40d1a5d1cfe17e88348e4f1034975433f99f209e420482fd07da0cfa391c5e7118d1c861ff88d88e3f0fa498047138bbe4842237c5c30be51176562851b15ad0016002850f159e001428a850f0a1a1604230845d207611bc00286758a1e2b3a334c5150baf143c566446f8b820014237850d08c2175c2cf8a011e924d544b246118a2a2bb22ebc50d00d2145c28684cf01ea1aea2cfc3fd07fe27622afc3fd11d515261f189b2890b170c1f184c487ef0e541fb446f95560014237850f154d11be230846f000a14342c084850dca117634891390886125c3e5862517e6193c601867508b9121655e8515155901a623086912272110c03488fb0382125c13187cb0c82476a223c7a5107501a62f484610d22140c7189184800b29a400280690abe2b6450089610bce17742e0903b07fa3d1c3ec85f303160634493886710d221b45508537198221544208769041203642238dcd15c5111e0c587691a8e2b3c2f3878b087212143a184470daa1b642eb85491511159681d878b1f76424451c8565124d157e0028069129649ac7a08aab0abe27a2221c54d0bce118429786911b7a481c24b844326ea3fb4656456586324aaa2afc4051e8e1f642f9818b031a249c433886910da330442a8841041203642f3855f1d2a37322afd03b0a6e179c0c5878b15162ac43b48d47154e10e42428743088e1b5436c85d714e215260aa85610a920eb49a844858316157c2b28549038e167c22c84848baf1da488583a31fda1a243c044478ed24da2002ca691bce2afc1fe896100d2111c50085dd24c217dc06c886710d221cc66087cf1056081c258833d138a28e40028319017e3bca2d3c7691a45111e1fe8a010bba17dc433886910e633043e7882b1a86081c258833d138a28e49648a8907e6001405f8aed05da1084550838f0652087c188906f1c810cf61f18cb303923dea199cd43151505de2989088812304dc5ff8669177901a603480f51c4e2afc1a8896115422b6453483950b82024451c83e105ca184420c89c5104605dc91c8a888123175c55f8ad90b82258407a8e2715420e545348351207614dc3c583190122111c6a88a890b4e0ccc56783df064a2b8c0aa84390ac2214c42c88190fae203413a88ed067a085c10d43338a9a1fd46218b690576309a048c3190a6e17a488580911fca1a2419945d78bae01a603489268baf29a44b085d7157e0ff43898a390e372b6438ad31913891c4e0bb87148baf25842eb8abf07fa1c4c38d9249138a475c6618a888e370ff40488715a53e2a22389c961157e03d47138aed05da2a845b58cae812314dc07a910b0122141484484690e25024688583190a6e1b643938fed161e3ba4344845101221cba389cb11161d01a67b280688c9b054472c462b85ca24da308c37f1bee0e542ce444792c240ec2f48005063217cc43587c70c2227141fa80bf249205dc0fb8ae31eca2a240a4894315420f7c19281d1088e062c10b821107ae086a308c5f3239a2a2443487cf070244a404d8ae30ea60ee46bf45d7a526492492a459d95123dc455044b187fa0b948b3441b92fa3f644bd43f787c646aa1b5c7330e8d0d2e0a88a6e8487150c8e2422f87c2106a0bbc5e90f7605dc05c80ad24423dac10741778bd21eec0bb92331ed6488408b417787e605dc0fb409188c214dc07a8e3f0122175a034cabf00d2004c1a88ad91472258455082f107c202941ca8419104e1efc09390c920b108a60098a3880d3004c034822902f60c8c81d8bd2845340ec009806900ea40520bdc17b14960bd4501417b85de0b9c50e411da29a293a08bc21307ae4e8c977410d8ef646d2080d10b20c10256258817a80eb0bdc46a82f11409)) (q (ReplayFast.packedGroup 6 0x22de10f8d7f24ce0d7240fc8690f9e3a5c40f89dc915325ec500439d953e400c4ff430986120cfe7d88abe861322dc36d8915157e21441848a010b8217d443487cf26221cfc4a188fb103e0f14454833f03dd0c262e088510bea21a43e7830913fe23dc28a8315197a2412184c5c10bea21a43e7873f061227142e091f31d2e2a24534839d14710c2653389c306123a5c65e8a86922b21442e08ae5156e26fc4fd8fd323e6219c4348a3319821f3c18a8d431d2e2a6c65e8a80832f0c240cb48c59d1a2ac245dc20f1f2604ba0fcc40f042608342d78f5b235e06ac4528cdb025e00b40fc406f9f9207fc0b3806f1a2e359c76d406f81e201bc09948b7a67e2afa408ca690e7f1014988423187f62a4a0dbc51b0bf106be3b4840d07e60e8c3938329221639740db875b0c4606bc8bc915d046200541ac827f068107261f185c30bba0ffc2fa84c503922592383c3ff07c2406a36dc00515b11aee48a8f43144d1a0e8b585f88947164c3bf4379860e3e72033c6ab05e60de2002c0051a1a019a19ec30d06790de61f0924107962a4207ec0fd2345019e033896084530efc931409385e20f8498940679402019c2f684a3106a024c2518379000a08a418380a50a2e17742e08abf05e22f645e3852f159d130e18386db22f5128e0338005060646f21d4c303236d0de6049892680cf2804033809306f2145c35d43798bba019c04980130b8200142fb886710e63304415892706f21a0c2ee8d4314322c3c5104379800a249c2e085dd0bee21b43d587bf10d2211c2f68379014a128c5764379802617042ee85f70812219c6608d4314321da41d4830306f1128e35582f50986048c38384a310211b0e51c86ab15d90de611d8f25070e062c8bf837880cf28042e085dd0bea019c0498013000a21cc415929d124e28e4341d2d1157d15962068d6080cf024c03385650bf2145c4684643916e02a4462456580ce024c0098cc280cf17042ee80670be905de45d80a512dd019e0028093002605dc46a8927157e019c4e241778bba219c6608d430b820c2c80687930e7e10cc1d48994812705dc53685ed106a024c0bb8a01000a1e2c2ee830d0b8217cc2878c45159d0cf636e8e3886671b6c341409382ee29b42f6883502ee024c5368a0110ce330400285dd1a860ccc1ff820901b22a841868e1c8667219c66085dd1a860014545878b0c860c342f386dd0a6e3444396872b095a1a243614177800a0ccc19e8a6b0bf2143c0bb433d867a15941998093000a21cc415880d259233bc439882b17fd33be17f821b043e276a10dc27904352ffe4f183951dda46aa535c9ff0a2a17e2321c30d081a0fd413c80bf19de190c69b8ee90dae41ea19ecbff066717042ee85f50aca0cf42ee8093000a219c4398cc11056350c54e833307fe49fc9648a170bba219c6608d43017e0bfc13c8ce914d50cce2b28a6d0bba219c6608332961f2c3c658429f881a0fd413c80bf05fe0a7c9654c43875a0c1411d8085237515960028769216d0cf65368005157e177419e856525ce02f457145658bba219c6608d4315410cf62ee85c10ed217d44338cc11962062c91a4093867a29b4500903b000a024c2b289c50bba28e47dd87cd1982350c6588aa1161f062c9634565933e001404985dd143e310c7dd40938bba001404989c50aca1f346608d43161e2a822b2c5c11d2e44a41c08cb315122b8c04d814922163f7c1f8875325f215f436b85650fd9024e002899f012629c42ee86551887310c3e64093861a1e2c7ef8092998721a43e788f6995b49fc4b74c458dba4aaa621ccc11a862c3c545433d867a28025ffca6d13d10cf653680050bba17042fa833d0ed22ffa603c3e312cd0cf62ee886710d221cc66087cf1056350c5458cb1067a26525ffc40d10ce21a44398cc10f9e20ac55f83ff19624b240c5833d21d226425c6c96d24fe2632587c0f71e7d29b60029251000a29b45878a01138a0c24204878b08622bb45448515263d2c3e500800514da1e2c4e285dd08120c242188a890caa1f346608d4315421da41d48e2507a24232536c00514da28044e285dd0b822bb48f98fd3147221a486c87cf1d2e2a22536ca01000a271480685c1149717745448f570ca91cfe434927b0e7d23ee433886919821f3c6a188fa82ef27bc07b86dd02ed280e74b8fbb1421207e433886919821f3c6a187ff9d2e29b239fc8690f9e3a5c508439d873a1cfa19fc09b067d110e355851508861ffc77c44438b82212c40f8f04800b29a46f3800481231aac4e0400595b202440098a030f16001422189270c1e280451c8a4b23ee2712525cf7915d9183e2d28a3888872584002860f08860fbc57f8a00888727140028a0301221e2c00981e911aa28743e987bf1496249c17390c908862b3a525c0910451183e04880130c1e24ec2d288b48c1f280c3c580910026292c00284050c1e4b0c47f85a51431292e00284430cf1183e00985dd0c1e292c1f78f08949725e42d288c28c1f28743e68cc1004a2c3c3074a1d9f7628e21c4c5dd071214545438a9f029e3cda1c4c5dd1e8e49640c68a6c81232b640028a1d000a280c04883890d820c6c5254a919f7602a48a84a4b95da28e417486ab17990e2620289610f160fb418a905d15da2a8428a92c28123292c0028a030f1625842028321180e0a1c048818d1622) (ReplayFast.packedGroup 6 0x44a45719377120e2e3a021c0f31192010c81d439d8f9a12d43e84043808603cc1ce878b23ed0e7602180f30f161b6c57385db073a271492c8f0b15110e7628b83899f62249a16ac3ef1d15010e4648042829b053c8b1404381e617b441a878b0086145c4038926808703cc2f6883500860fbc50086db15ce063c3c585c11e8e101477e8a68808703cc50086db15ce2144021814d05aa14544e0839d233628da16ac5c111f617ca0a6c5ed106a1e2c0a683eb1d31053630885c10be62414434404381e6280436d8ae7031e17b441a88510f161704907814d21b218442f6883507da28043c5804305aa0c54493414d9402063c2f688350f16170440f85151d1227042e08389080a299a021cf4707f24174218881e803707440e9801b029a010c223845e836306440c789de81cf3d6c8d780e71f96464468b83d1017222940d88ec282a7054c3d844b590ae12d2482c7cf14062712469c5171b25232607988bba37e2afa454c78b169d210e0a490a090230fc420783a306523b5c8ca835920e241bc1a08ff11021207e2f98f47103e100c4cb47ff8962285a3dcc2ed05d6248a361c5db0be910861f083c78a2a0bcc7c6407580ea1ee21b7c2ed12e90be61fe92c8853f06f45c742978322063c46441978e7e27a2079c19701e6145c2fc887310560be414b884308420bc451c4297832e03cc36d8ae70a2e1704389836f053e0a5c1f98a010d8609fc2b24297853e0be40cb80f30db62b9c28b85f910e620ac2e08713078e1ffc1cb8a1101f20bc414b8a868fff065c07986db15ce170428b87130bf221cc41582f9078e0a7c417842105e203e451b43c793a20f1c4ee429f85f2065c0798517053e17e21e3c39705e2108217cc19701e61b6c57385170b821c4c1b783c705f21ffc500884319be20bc57647ff8a2e17e4439882b0b821c4c9d6882f0ffe2a247ec90cf15391ffe40692c913b90be628b85f910e620ac42182f8878f065c07986db15ce145c2e08713078e33847d587fe901f0e5c41747ff93ba0e5c8f1882f0dba27fa1e3c36f07ea03cc36d8ae70a2e17e443488550b820f1c3d2ce8d073e2b8a1e3c197078e10761cb8a88878f065c07985170bf221cc41582f98842086e1758a688357167c96440f386de065c2e086db035603cc57385db0bea219c4398cc1105613b410d8d0d17fd086e2ed85f510e620ac1a882d7072a086a16bca19048312c4522421b8bb613140fcc3e1147103ce2e080f3124e0fd405f88a921fe39ec0fb85af02ca488418888ba81e703cc9d681f881e70fe41fd8351101a23fc13c82ff01e602fc16b821b049a04ba0fcc5c115ce176c26283df151106ae1b781970b821b6c12081f905f20f1c2ed85f510ce33042768927035628021e3c329123e28cc3d281ab078e20a442586f525ce2b720d5c0f3213e3d6c98685af0b6e06ac4c48af8878f0f842e0938f13f610741c78d911886062c5888aca85f309042e08ae70bb617d414fc873105629a42588a3883f31b6c0cb836f0482170457385db0bea219c4398cc1105613b417c81f911d6234c47a88e1072e108417980f9124907e614f8a0101e60c140fc429fa47e0a7a17cc3fd09624b24508429f93a212c44ec42418b820fd417c85db0bea21a442a829f04823a3448e839f86520e7c10f835722be3ada14fc2f90b82176c2fa8867198213b41e38927053e03cc50043c785f217042ed85f510ce3304276887310560f1c47a855f25910f1e1e384fb25910f1e91f89dc85f3247c3d287ff078e2a04120c0bf06220e7c10f8ce905f209ec82a806d04823b623ffca61271e03cc14f47a5a47e21421e3c3df072e1704262436f832e0dbc28b85f910d21f3c84889c486df27140cb86db128617043d287ff15ce176c2fa886710e63304407882b09da0dbc1e388c312d2261c4cb8279082203cc17f839507f6064416b91ab046a39fa1e3c3e3078e0fec55043c78bea21cc415890486df176c2fa88731056219c40783fd12f60f1c1f18997072a0644657836f05da08d457989c292f717d4439882b07fa241620e8843872a2a823ffd3ad1086176c2fa88690f9e24141fd87ff132d24162fa887310564b2426283e31321210e421897a8f4b1e9457385c10bb624146708a68920b0ca41fe89c50bea21a43e783f107c632cc2628149071e3b7a3d2ca050b822b9c2ed85f510d21f3c50e8a3d05fe219c66084ed120a39f43d28515144d24164b48e9713b91e9650285c10bb617d443487cf143a219c66084ed120a03cc3d24a3d91ea19544614a278dba2a1c32a89c2943b28f432a8986940b17041fe897b0bb617d4439882b25922a224bdca8123ae26fa4b7c3d907a60d6a408d3811c7501be2e980bf07ea0c640374197832e2afa361c329073e425c0d88d9081f30eb4183823b26c603e47389373237115ee22c92e08453103c8114197832e08a42bd86c10d8630122bdc57b07de2bfc36d857b15ce0fbc2e08a01102235cc1858e25154108a62bd896f08160c3c114496fa6122814500457b8db615ec4e2894395ce3ef443487cf143924563c98b468af7249c28b85c10fea176c2f988690f9e15ec4e28b5302a20ed4571830f0ea622da2bdc8690f9e15ec4e248f788164e32184c2271fe1065e1848abf1f621b6c0cb8a010b82253a0cbc3ef032e2b9c408c5c1102228021d2c31b0749))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c51a443b8b864b8a03fc3630bde1674544800315ce01fc43487cf0e762b8c89489c51e9a0ca41d1878b0a521a4c767843b159e0224032851d163910ee1d1840f0f76450c3c4407f8bb60ca41d1878b0006103c29487ff15c616fc2f9851d159e1a4403f83f30f76450c36a878106120d6203fc54b0bd6103c4e2821104260f8c8938f75031603ec21d87cd086e216c2c3807f08b2126a3ffc4a70a5217ac74686b5138a2b3c28e846e8f9308540e747bba18a129c29485eb0a024504392846324ba3dda39dce8d0ea627144088f63147117be54480031ee22b9c5348a1310e620ac48184b107c628e44e281138d7242aa065c5bf073d01be4938aed14d2032c54483fd0006044c43588730f8e20ac037878b15420e540c88fc51f9a28e41a78ace80df1fd451c806f1541044e00182eb07fa1eec1758aa1072a064408985c30bde16fc4e28ae3140a403c0328fcd01361f22089c191072a176c3c585f30a1a14742f584a7159e1ad4571854b022628e48628fd11389044e2868191072a006c410882510b61f1c2c381d308b2044c6fe86c71fdd1ad634887530ba210f4827877f092e1abc35a873a8f772b9c3fa910b0bd228e455083e1072a106441187cf1ec627143dd8f4d0a52365c4ee8f451b5e1ad497440cb80062a2417587ff142621cc4158caf120612c41f18a17043e0c4c065899494274c1498a8fbd140b2b3c57188a71389280e4ca8a8f114e2a523ffc2eb15ce1fd45018873105632bc3ff4a03a62a27ee21f8ace93bb17542f484a71b2e3e8c9b585028f83019428e87c093b314fc35c8904935b0ffc94c4331877a0cc4134868f243d0cf629b833c931314fc1d68693120a3f1c3c0497b8a8612824a4cf690f09251e2a1849e865f4b7419780b09287490c9ae93b29283066c8e444a9887a12a46a2481f8a563b6c40f813090b30ebc0f144a98952137c8c08858852b175414a48dd91ba2c7249fc03b08a524d66d18d0092530c4418f86c08b6f16dc10847a181764042071c0470f42038a107c0831f11051e18c87a481db38642d885af0422083c1ea80ed244241040a3492580ee386248fc5371f35241e18686dd2559241618f913c870b0f441c2432f865e058c76148fb80c604e247cc08119ad1fe61d78dd489c30ba43fc42c18a5604e416080b0852b13848cf4159852a380c14940e58276056407247e18fc23692270c5e70182129c2958d3f09c12326257936e8ac70f842b147a58f6201dc3d248a9842e3bc2430c31f010247aa421c14924511cc61828730906f0c44097827b103f03c400a48098a6249a23d8cfb3261e0f5c0cc819f1c323b7476d47a5a61e03d40cc819f1dba04ba3d1c5c91281088e347822304e51d66794816f034905ee1dd8311010205ec7f1474982c205c400a47458a623672398c3ab237115fe188821f076e15fa13dc27b1db51b868e0927e8cdf14b423086599af636e207fc5cf01fd18ae98780f5264a385466c8e088ac7158c77c457b8af618ac4a4457b85da0ba449a4563901208ba160c0f1058114be4e985068477103411d83ad1fe2479a27cc3d304fe40aa25ac0a922763eea22fc3fd07220c943d1801a888f111c37991ee888f2f3c3808c10882f0b942bb439d8dc219bc9af43939252251c0ad893e86e71a241dc8227063e434a0a6c393029a3a5a163c6350e9108a6114898b02aa26b2114c14f02a229e2001c00315b103ce8a18724808723e40508a12800703cc02180031d2507361ca92f282a70e5c1ef8418826b0b946fb406f872a006e1f083fd2681000e1b980f300861b6c5738003140201bc286850f0a2e2b3c49385eb213e03d491f8fb314d204d410a8351079e28e400d83e105ca1064410882510b61f1c0e8814903f6174c704857b15c501be079804306e61b6c5738003140201bc070cd0d14d101be02180f30db60dcc5738003140201bc51c83e10b82176c2f98873105621b43df886910aa1fec433885b07fa0b9413b8419072e0e545448aa1247e3a344938ae3014a049c14981cb039a3f74399874480df2b9c2e085db0be621cc415886b0f8e21a442a806f219e29a41fe80e1154206440e881491d62249c1758fcd08322b3c1ef83130a5e2a241dc8c2c81c30ff4434885500de0fd4439882b247e08a44938ae305d610641ef839f151101be1fa8397072a2a243d28aa080071e2c2e083ff09da1c4c660850d0a1e145c4108acf124e000c51c83e10036106417182e525561b74534401b8d221e2c1c7839715120c7c04291fb09f2090a001c927159e13b43ee87a90f8e1f7c402818f0f1601bc18c8ae32556090c9708fdd0d8e1b6436e8ee90cb229a43988003106e21843ac8395265a054c0e9400388be358c00180e10036105c163437381e6010c36d878b0b822b9c4e285db088e0dcc51c8fbb0f9a1f443e7885b0f8e215c43485f30a1e145c56789270d2217ac07a8215073a2a241dc937715c6152c0a8856322aa3f721cec397239508560c58191042a103c5504373938a176c2e0837315c644a43e78869073a17ca1b9c78b0b8212d4286850f0a2e2b3c4938691219e0c64396872f23f629a436c86b723460b3c1fe8ff10eae2a840c8837311522a2225ac5db0b8217cc92c886915121f3c3a988432689111e57389c50f16170450083ff09da063c5888d0f0fb62b3c54487cf0d22) (q (ReplayFast.packedGroup 6 0x16161d98e4524390276941885c806b01bc04e803483fb16fc4624035957e0fac1da86ad125a07f42c2840b24c60fac2f591490422440407d90551fd200d471b90bc8d5b000c205910313891616205910283fb1b6c2ea8e29110a07f225ec7cf15c6067e95d8a38813b0274037833e821714fc2f5836f033d0276037809d02160e7a03ec2e700f90f1628e85f28217249c4b0810b0fea2b9c1e28a391ec6028417387d30f7e10fc8df8aa9094b019428e8126878b231c51c83171ec61f4c3df80a10b8621dc09380d900ca288c567410b89661e2c2e185810bb6042c37283c514720fa413b8f6301420b9c38f87d30fa21f3c35487fd10ae21a414985f30a3a129425e90f7156112f60a8854b0ac238843c788631065129629484a70bd60dbc35a9141270637f21e2c10b11ee2afa085c5db0b86042c51c8f630f9e21a42f983178a422bb2085d03b0f163a7204ec06f013a000c36d88b512aa25344ad85170816176c7aa893b271a000c45a89550db6256c2ed85c30a2e17dc43687bf014617ac4af88d91dc502760378317097a17ac259873b15ce249c38d8aed12c20bbc2908fbd10d61f1c43687ab10d221543e7886710b6200c2ed85c315c6152c0a881eb224e363c2b0809d07920f1440e84a50592036408587c8894b18cc2a586cb0d92129440d888710f6211435687330e12369c2c2473b897a2b9c2e18fbd10d21f3c38d8a39157e1d4c1da830f116d1ce629091871ec512f600981e9124e2bb416e8521230d0c5e03784bd0e722b9c29485eb0b86258451c8abf1f7a1ae418b88690f9e215439d8ae30a9605440f585610136384a39dc529094e0dbc8098f451162274c394473995ce1c6e2ed8f59124d12f60098a39124e25844fd82e701421f021bec51d1ea9067e07a84bc833303d42f58fb3261e0f3c0cc819f114a0df408b912c8d9b3ecc1eb930f1f6a3b6c49246318a7e030c799406f80de2a22224c0c30d7221f496041f9810642a20b4c3f103f105163668169028a1b4a1b7c6d9094e4d747f68f770892451a037c06f14d101e603c8138858b1e344ae422b85ca0dba0a5c3e3083e208c3e7843b0bb628c456d895881c70b940a5406f80de1054071822b0f1640ec162937f073d0b1618c80c30d7214fc6a0897d0f421cbc76a84df0d02250c22a422b81c601bc16283f11f661ec41ea817104563e02162c0e3058a0e7c65c89c4858b0e7c07183fd05890e567b38622858b0f8c2e18961058a2b8c3a9881115420e5426285db0b3b3e5457342c5a25244cc3e7839510d216747de8ae6842b491407a85eb261e06640cf82c481c701bc20a80e3147240ec10a80f5123d17be3c583950a0f2624550421580de105481d8961000614fc172878b01ea17ac8a08daf0db2450c2838ae7042a0ee43c487110d220a145cb450781ea450436c853f0f16442c25acf771209038e03780e3096a03b666e8f11017202b407644b580de038c51c80f50bd649149878199033e0b1438d43cda6322b62162c52b1b5e02c46ec874519b1038e03780e307e63e941cf40e380de271493b82c501c60e7e001896081c717ac07a83fd02120804253852b0a0e1b1c071839f02970bb451b40e38b860ff417282770962396441088231006052c3e78da50702023401080e2858b042407a82c514710e7e20f8e591052212c49d8fbd02a228bc7ca8a32858b170c1fe820105ca09dc98c84b11cb2208441188030f9e0e04010809f0296038c36391410006254a071c2c501c60b220a5c14b12c10c9e856838081b71d0c88f407d84ee1c7a037c06f01b62a2419387f500260fc43af87390bb61b9420a85ed0f2e0d440fc927d124e1e3403e8e00864f1b9420a807506461e342f6930a85bb271451c8f63124d036e53480db151107e61dd8753242a30ac3c48783065a46a206dc92700de036c0fc8aed0e721fd42ed89c50b860f8c16e8ad911a60a0216ec6b905b908e61dd8753242a30ac3c18789065a1a043b541f980de036c39c87f505d6176c1fe839e81b7249c06d8a8881e749dc93e8d3c81b701bc17584150bda036c81d80dd86464c2a06dc3bb05d607e411c8a3904ee03cc56c85c10a2e029406d816d259a0fcc5738cdd0bb616bc2f9886910da1fec3df82930246085c06c8f9706ad036e51c8ad9014a145c13b81f905d60ff44e28281096a1c7c42987d30f5a18c406c80db01ba1efc7b081271542007410e87e50f320c9c1e640f384ee1e2c1dd8e43138a02847b1871f0fa61f3c35485290f7e21a42f78ae70bb611bc28e8acf0d2203cc8a545ef8a520eec88589fb19a214747f6912b09ad08e60fc82eb07fa17bc11c92cd07e62b9c21192550bb634f211cd277120608e441145ef9c8649dc4818829109617bc5738fbd138917be93b89031052212c766927d0bde1f5451c45ef887e4c544d5406f80de258224dc3e1127101be544806f124d032e3a9917080df01bc53485210f1a000c24d83f30bde1fd480085f9105e21a41ca885515c6032c55045ef8bda1b9420a879707fa0bdc290878d0646311c51c852518662b3c414884b2629126e2f686e5082a1e5c1fe82f70f1a2f4c19187f50bb60e7e21d89c480df01bc4b0407f8d723eb2037c92700de10542f6807f106a01bc03f8a8514ca3dc41fe82eb15ce176c21d89c10dea0fcc56f85bf25ce34f443483e110aa) (ReplayFast.packedGroup 6 0x3a0213ecad9002617747218927004a28e43ed87cf1ec627120eec1dd03d6226400c41dd803207ac1648ad910de09f205cc8690f9e219c66083e90d6a07b2056c86f02da3c4405680b9114a294c03581dc859307ac2248a6905920c8494980131232177401287af0f1e1f6c4f587cf0d750c86534844903d60b247ca927d15da1e3c49342c999ba390c2de8ad70f1e24620f5c4490a921b6c00c81eb0a7e0c841da910b0f2633447f682de833f2b8c0cf89c483d71b6c5348f9515c61b6c77f84bd080a49f488583b512c21e2c2ee89c503d61b1c16485ad0fb61f3c1e445ad840e350c0c5937115390f2695d8a35072b0c5421942c9880a0b2406c8a23159e146c7a382c103164dc455042c9880a177410487db0fbe33043e7880510ce449c2f983c90e0a0b220f5ceff138a14ac25385dd26a64c1c87a80d9159e11a410487db19821f3c43392bb03d617cc04d851b146a0c548058394897b0fac36d8f950db614ac2f38eff0bba183c06c93531b5e49f423485f510d227144b084bd062a030c2d6460f880a49f47be45918bba49f42fa88690f9e35cc54a8a17257626522a4ca6900261b6c20285dd12c2249c01280df14721f7c13b82e7100a0b2436385488ae716fc5714549a60e2b3c28e8fb884fb0c6c13e45038d021c4438c8e610c4513de97881e4896b27f446889cf0e72259a16fc72b0e5a1a047bb401980322b9a078d3191379006600c80f114d200d436d8ad9157e0b7c50084b526b6271427b937f147113de3c585730d5214dc48242df957e2b6450082df09ee1c5451c44f78b82184c36d935b124d0b7e16f8012896b004c256c60f124d0b7e9bf86da80332b9c22480f114d200643c584f7221612b4294843f1f2a27ec4e2927d05be2b8c05a83e31472249c17284b501b241b47f683b919a112d613b84050bba08243ed87df0f9e201489382c312c208d443044ad89ee2404294843f133e3e5455882df087e2a9c05a89270f1614a488584ad01b241b436c84b4895b1e2c441910b080a177410487db0f9e449c4a583bb19a23fb425644ff8b221cb227bcf4d22a614a421f89fb15c60a542df80b5124d0dce7bb8724858316fc96142958baa13fc0608a54816b14743ec401981e229a422482c1003214a421f8f9505be02d2079c939039225da05ad2771f2a49f488584050bba03cc7a485f505ca0364434897920da1f3c0f688431fd900660788a690892101401a91530baa179c294843f094e45a42dd80190bce17541f980b480330a5429485e70baa1b1457c846b1b5e03648778f7d003216fc9d484f718010b060788a6908920b04480843f1f2a140c1dd910b080a3df430680d920da1c6c8a18fed0e1e1e14485876906e5140e29485dd05be17d443487cf156628844d092bb12990b06534840507e6454c2ea90a70bce14a425385bb22d2140c05ac3bb02da02d40ff858b0581140e2f385d51efa1b1457c80d91e3112b62f383bb10de14fc7a28f3d01d61d2428181e6889300d450042df88921fd2160c0c724ca36ba13ec081058105ee2e1896681e340ec0788ae680af0fc41dd886f221602040bd870904fa088c35e8f8b00ae12b416f450380ee0052078c0f115d906de2df8ade81e329a401a8abf05da06dc36d8a010c4e4a4c3c787c101e2140c7ff40f18f5a1b6c1dd80f110ea1f943dd85150a911eb694987ad0a2a2b623f2d29305da3e343e4c5150a362b0a3e0c01306463fec8ad47bb85da48944dd89ab276a26d23d6c2ed244a46647c6462794021b6c176935b22a6004c92a878f249e189c7c6475f8776193643784a70bce0fcc2ea816d016a16ec0ff858f018e07be03881e2836f06dc2ee875f1f2a07bc3fa852b0bda1e5c60084418a362b3a0f7c3fd05da06dc2ee875f088207bc93e92771f1a146c56344418ab603cc0f7c5ed052a1e5c3d641b785da0ff4326886f03de4d6c22081b7180e107a0dbc829109606dc4f741ef8bda1e5c25385e71d9a0eec43782ed00260c8c0f78c3107e617540b680b50b7607fc3b4858f018e078c5cc8051183a27920f7c7990026133c41187cf24ee259c0f789cf0142234205ac86f07e617547a6816d03fe02d40638a531e41193617683fd0bda1e5c3d682951f2a19344fb47ad80264052326c9310c9a259a3ccc5bf13e9133e25889ce81e3179c1dd886f2216118429884cf01061e6424f80f1213615d43428edd0d4a22747f947a18d1e1e123ccc4610a62133c041849901e203ac352874906b911062958440852b0fcc14a478f8a421eba3afc40514464c1c06c86c704121f7c660880510423e42281c54d0bce11842988083093211149e184af01d6140a220c4610106288c24c80f101d61102174c2e905da0b944e642e993ce0ba44e4474583263d1a39dc18b02920e3c93646b582921ad238dc5290776442c5b58e488e13020476c45fb82ea0eec76685fb1ffd06960b681a51e2103962e183ff0bba219c4348cc10f9e0392220c44100290396658820901ca32ca365c691128d039607283808d93143c45646b58766081c0c5926c81bb01d406e420d92d60bcc4c14035806a29a20b3c85f1ec5039e073909902ce083487081308d17028c0508a0a8c17361c89a860a806b00d454441418bd60fbc432814122911616434930480df14e43454035806a161403746ad8a362442037c06f157d))) (q (q (ReplayFast.packedGroup 6 0x52e1a98e1682270c1c9c240438146010a03fc8fd00fe3d5450b40f392c201b6001806d066a015c13c811301e640ec079878b00da0cd4744805681e7000c036833500ae09e407981138d7232ea079c06d066a015c67085ed066a015c03690d90f2e03cc19981130b02063c0de8b90822701b43fa833500ae01b413c82ff0006030c674406d80da0e7a065c6d706520e8c3938ff51eee38d4730406d92c2032c0a5878b01e60cd402b806d1d1a22340a48a010226067c1ff8ae302f62b9a0cfc33500ae403455f41138bba442c0d78113039a2a82089c5dd201a1e2c5588a8b080606349a1823d22ca1f74286838f0f8e073c183869300c60b7c39782711ff23e2a036c0cb066a015c0a5833300da1d4c7ca89c50226170c1ff8ae71f6e063c38987db0fba14343e787c705ba0e0418685ef013623ec0e9411381960cd402b900d02961e2c19985dd00da3e543a980f3138a28e408983a302ca2b3c0cf8989124d067e28e816682cb1a449bb4113956a063c14f406d8666032c0a5833500ae01b40898ae709da1f6c3e7819e82270cd402b80cb02960ccc036900d02ca063c93e85dd0f16271451c8ab102a24aec3e687d110b61f1c42b811319c9059619a8057201a2ad2036ca3900da067c3e68cc1268632c45518aa080db1e2c80689c5221649f42ee8ab125761f343e78cc110d24d0c2f9850d15160e8c393806d0ed23ddc1a2878107a61a24281904a82970ccc0a581c9066a015c4e28e8d111a15cc0e489c507fe35cc7a4896501b2062c8c5905515420ca41d18eea82972afc0658335201a015a065c39f029640ec0a580cb0f160fcc19a8f0d00ad052e4b0814b019607a444681651d1a0ccc7a683f304fe09d417a893284ff0cd402b840d06520e8c3ad91790aca0d6413f8015048a0c2496d42f584ea35cc5458327152909d62ee85bf214e28b43838a9483d3258457680cb02962b9c77f833303d209d42ad900f0dea229c04d83210bf2219c4368cc10f7e4d0c5018a1711fa0bd48a243218a421ab213ac573031e0cd402b840907e603cc3618d7310ce216c55083290eb62b8c8bc8fdd09b6465a0a5c0cb06660cd402b9153035e15cc4a740cb866a015c065878b032e40ea065c14b12ba052c06582751382072455d427581e627f20a5c0cb01e609d41908931129624b449c83ff05e6489472c814b0a3605243a98ff712a10c8613a80cb01e60cd402b8931129624b449c810f05e622cc91283210a36254213ac33304ea07244e24275957e032e4b08a3901960ccc1ad89c515ce170c3618d7310d22a843e7827526f50d6e4e28ae726ae067a13ac14904e9032e51c8333066a015c06587690e8d032e2ee8591019627140a485c31eae09d2199c0f314010c9e1ff85dd0b7e4b9c98888731bf62852190c0f714450b06253936c847b100c160416782ce11ba036c7270ea21d348bc8e351eee1b5c730406180da08f403042e9a34e21a2164c47919050b163ad9178854b0f641e9919484fb0894868406f8a720ccc7bb806f209509d61f485c303d907f686a81fd0dd61bc464a41fd993a1bec64b41dd826e134c097419787d63c32079c3351a1a015a056c61b0c2e1daa02bc961006a015c5348005015a46fc00183b5140210147db87db0f9e065c77f89c501e61d4c2e183b50f160fac18d88b708620f541ad814903da0fa451c40f38b863edc3ed88550f162b8c21a91230eae03ca0cbca01124e10147db87db0f9e063c001878b1d3a28e41738f63138a065c571900f114e026c5678065023d065e2df83171e8d02b60028a6908921cfc2df85c315c63a344e2407f953a148447e405792c2015c0028a69006a000c0568abf032e1d4c03f803514d2001402b80ad157e065c0018e8d0ea60ff45008fb70fb633043e7882114720b742f7801a832f0ff45008fb70fb61f3c0cb89c522522b8a0cbc3fd1402000c3c5888d02922b8c0bdc5bf1f6e1f743e387db10aa10d4089c757238e3ce41c780f38e861e0a056c0030bb602b41fe817b031e1cfc7db81c90b461f7c3ee8cc1100a1ea441088670b0e12c40898e8d01e61ae410f8cbb258209d446082eb262a037c30c82a50585044e39f81dd022649f20bdc0ad000607f4746817b0d8621a443987cf1056065c35c832712cd07f605680030f321b0c43488730f9e20ac0cb8cb913ea44a44b34197899e02b64f4873f03fa240202bc00514d200d402b80ad12c1038e34b8272815b40ec00180e3015a065c39f81c909da49f466089c110ce17e4940850d0a3623042539289018635120cbc5db13fa0ff4176843b12cd038e0568901032d02b665c800280af0014534803512c202b481d80570b8605ec480897701c6101466984ec80af1cfc02b40ad815a09f4746903b03b909f613e82c5129509f62bd80ad080a252c13e8e8d12ad09f62ed85bf093634f20eec4051f6e330443388210e7e4c1485384b1145902b605680571d1a1e62056c9fd0f1a27a202bc2e90d8621cc415925713d100663e792bd24d90016573801903ba015c25988990009015e00c81dd096600141d98a690892015c3c580ad1d0212b2056c3950025015e5348449003207742598005015a004c18a8056815b12cc00283b304fa02b457689c51ef228e213ec4b30d8217043098ffb180907ae56c8e43138907760f58449003229a40ee827d0f16) (ReplayFast.packedGroup 6 0x1fc4c841f987fe17741ef8db10bea2594262887303160e44415817c83d3020418f813282fb07a43988cad153903c66d0818681bb03c406e8ae70a9a068c9b38f5f01f634540ef807b269103860b785d31b6a15e43a7828281bb0374078817d01c23ca48c9842307a21c5c1e790b5001600ac0fc417d9a660376070817d04fe0b7c14485c304fe03840be80d301ba0afc05085170462245455642318faa420452c905104610afe070817d0512037403f891911ea22644858fbb26321f3c475882320a23f6447f428984fe03840be88c30a2e26d213fc28904fe05f42ed80e10b8601fc4708a2b14220a8667985f6851309fc4bb417d947205f444c80dc84eb17ac253935d06de4d94280417d81ba09d413f851d0a1a03840788289157e170c07080f121020bc41e5871f0d5205f45674289935617ac253935d06de14049b2817c84ff09d42ed8f55138909d60708926845f235448c422b810e1a5c1378d0b0939037607880e10bd6343406e840b07824874880800b0cb903762f680dc83f30f0c91e41a18a1a04da070c0e103422a82070ca3901e2038410a81f904563ab41e68abe84570ae401a83e5064a100410a845f1f622ab455e80a90d5613820fcd1f5138906661e080810636411c19840f181e22b8a091cf5f03463c6c006816b211e202a078c123045606640788d0d124e00d455f8a6914722b64205939907ca02942218aec824708ac0cc80f100fe283c0fc8ae71ebe068c7ae907901b20f3c1fc90290b62249c504841f104e1efc11781231472029456c422fa5fe19e20fcc1990bb616fc89f81f8845734cc07841f980fe283c51c892715420bc49514199833203c60fc822f0b8608ac7ea8d0d01e209fc559422b845e07e413a80f11566102c56e8a2f0bb63d54466851d0a2e2b84564822b15a509d611785c303f209d4078827f945e1f5452f4275845e07e407885c3145e42041fd9051152d03c60fc80f1123908be4dd81f981e22714117807f03f21f3c434930515ce3f5455f422f938a03c46868035235a1f3c411815b07c608bc4818a68845f10542af90211cb107e68d688f51f862842078d23f045e34340788fb1006a08540fc8ab2845f03c44dd41f9945e2a5c56983fb07222d02078cd0d006a03c48d687cf104621a419f9305006a08bc0d081f8845f3d9401a8fd905ad07e67ec8a3f09622852078cfb11a1a16fc10a9245247e07e44ce898112e603c44d741f981724c3c0c585db136a25e44cb89a1130e0e4411788211052216c42592e10be2162422c850d0a2a26ac0fc89c284571a449c9420d9eca2b9a0d0c1a111f107a6115820c822727f428a89f08173343401a409f8776429203fc07f066a027c224407f81e601fc8398a3901720cd4079807f013e29a400285db0b0218342fa8873105612c448481a5022502e619a80f300fe05b404f8a69077600140f380b902f710144b28193154102e60b683f30d7e096c71b407f80fe170c4e2407f94720cd404f8a69000a01fc2ed85f510e620ac2588abe80ff027c03f83eb14d21834537892680ff0cd404f8a69080a0014079860d12ca064c03f8ead11f901fe19a809f000a176c2fa8a69080a25940c98a3901e601fc05c899482eb41cc93e414585424022065c0d30c5d027e079809f10fe089c3a983bb02ea34342fd817b107621040f08fff028a1b4c0e1854f019505ee2f680f3013e21fc3a983bb02f633541308d2c82f703cc43f8227077605d43a9896f06c20fac2049215065a0cac0bd407f80fe26520e0c5b50c4505ee8bb8d6505c1027e686809f1401044e0bd8ab4813f03cc04f811303823cd466e4113813e03cc839809f038203cc44c829f02262b9c0f4817b04fe0f846d882f111fd05ee545840304e9044e07981c1013e41cc079910b11320a7c1dd816d07e648a40bd80d909860b1471a81e3254e044a0f4c09f01e607a4573829f057e0a220f4c09f038207a488580f311320b6c51042df938e237a16dc3ff01e60eec0b683f31e92259406c818b03c60b161839229098638d436b811320ea0b6a13fc3ff04eb064c4b241c181e6027c14f81c104fe2b9c16282750b7e06dc3708a9484eb0f841ff89651b62064c13a42c5813e03cc13f829f03822b9c15fc1e907fe25940c98a16853f05b41f98329081a0b1498e41c184fe10542f680f3013e0eec9ad910b0f2e0a7c326925507c207047c682f105e6248a14fc27f082a17b404f879703d20a7a0e0c50d0d82243423085b50d0a070214fc0f326b60eec0b6864d07fe17b44b2818b03c6021c6494289997e288213fccbf157d07be52981ee834b0e840d2427585e62a720f4c5bf1459019e03389fe83a7230c4df82bf1355029e0418274813f28e40e989c524fa17742fa88690f9e357c46d809f014e0fa44338cc1066a03cc0e281e904fe0ffc6d88f49090a32c4144804502760a7c1cc879d10290a7e4338cc119620ffc1b2881884ff03cc67a8abe83d349f42ee85f504fe07a415c891b201a0394484427fa4fa07a449385dd0bea03cc67a887310562afc93f8aec84eb11848544271810e07920f4ca39138a074c0f4900d0bba08f618b8f5483d349f47a187cf0bba3d5443485170a3a043c7de8ae7198e2ab421f8aa883a7343450041cd8ed241a20e4c5c312ed06be4b188e31395067e0c9872082f73df47a484031515)) (q (ReplayFast.packedGroup 6 0x16e3c68e00804f009c163401d9472001e003805b01620074693874b0f2605cc14185dd02c63d8c7aa87cd0a2e33049818a6900de2b620b1c00701623ab449340b1850605cc05885dd047a249a058c28302e6001c1e0801d00b61774041919d03ca058c0588ad923e62bb2037c30b00dd02c629d843d0952126402e80b080b72b3c14185dd02e60df402d892681bb03dc16b405b800e0a0c2ee801d01ba01fc18d808100b60f740fc8ec1031605240b985c303da1f343e78cc110d208142fb80d9034105ce00e80071fae2712089cda303ce3cb42be405b82263a0418d83bd010229bc19881f91d82016c0b98163038609243318617251501de28b8f52803b28e45718077003a001c03f83c11a4e1e4c3488d030c8a191c0bb83ef16b239b41154177803a01dc0038d270f2601fc1e086911a06191c322863f02ee2b9c5de81f10dba06220f8c007078208aa03bc233050601dc5768927000e16fc3c781f084670a0c11985dd047a2712119c077124d007603b801d0506001c2df89270c1a07c69288a68803b007444c800682ef4c1443487cf00ee0b7200fc1771325007603b80dd003a0f944e285bf02b602a425a401d80ee07c40038415078201fc00f801c846331e45c4855d193d00760e28bc917b60e6c40a88170fce22041188bb1051a0074602807b1e623b4c6048ea717c908c6118807b049a0984119922f177e300c3128c050ca219da118c1e703ca00e40ce8186803f0f0420a81c517b60e6c40a88130fce333400f8bb1003a093c1328bbf1806377c6a68b8f03ae2dd200ec1e703ca2c040ce801d030e087401d863717c9007e6d1824b04b609745f28bbf1602007c60141f180fe2b9c2ed898f1eb223ca0ccc08309ee4672054c5dd05d217d203bc00700ee07c4054807f07820e94740831b01020cc476081990cc6252413940778152001c03f807707823a0418d8081066207e4760819d030e00cc01c812f04e603dc331407787821fe40d487692652010420388e7010601dc4a090b10add05ee1e081e48153001c756828304fe02a4573800703e217041d2817b14d107c61f7811387823c4a054c07f04fe037405482310f66259c2e084b3022607c44fa40a993b6263c2ee85c101524cea0f8cf5303e109fe13f80071dfe2b6213fc28304620c22120c7cf11d908c62ee927d138a17d443487cf235a2b8a0e4c13d038505f63559084800f001c55f40e98106029e348897a812705bc760400794720a0c003817d0126249a003c17d0392001c03f8283014e17741f08081078607e49d08dd50316069c6588721114a33041c880e910420902053c5c107c20f1c2ee8a85014e17dc4338cc122ea07e2053c50d0a1e029c53b41f98102486a0e9c16f0a9a03846f2417d82fa2b620e4c1d300fe0374003817d10a22b9c0e48a0125a220846608cb1031620a4425931507c20bc4989816f03f22b1404388588393074c57382f101ba0f840be8a0125a24c4c414884b0391074e49381d315ce0a0c06e8007036e214403f83e1033f2a240cf8aa083f32a4c0cf8a7c83a70374428817d050649541ff83e100fe2a247a48db1098a259406c82e50722062c5348731154107269828ad2836f0ebc3ac417d957e28e40e48ae71f2a072457382830bba0ffc0be92d11042330410480d907c241340db934d14d106de0e48ae7050617741ff817d25a22084660820901b220a44258a2303a606dc1e28acc83a70a0c0be92d11052212c94041c9850605f496888291096072400392810bf214745768913159d0726141817d25a220a4425930515c505f6493800700e73e941e98f1d02be48340608fbf0a563b6c40f80730529001e0038abe82bb101452741598b82184a003c159000e0a0c06c85c31e91056600380d902b209fc2ee83ff04123304410897925a2230a0acc00704fe177406c83ff0412330441080f712ee12c44c241578a2e0a82003cabf138a001c08780dd02ae27442e190810b3e3cfc4064157821e03744e8810f0b8602847a182f12102409c3e983fb071e1efc4fe88cd0a42176c0938ae700c607940d489e2800f001c493413b90ce21a44398cc10f9e20ac6588cb31c220d32003c91f000d019e4548158800f001c55f4019834e4d9a003c0072526019c00c82de800f0a2414180070276170c4e0413b800e072400385c304620ffc1798c3302fa20842fc8cc10a1a146c658818b0212074c4d58577010610f480389970932119419740078bba12cc2ad85f5000e04ec00c81f8827701fc16d898c800f17742fa8873105621a43e783ff12ca3d240e2927f000e0f7c0fc8db119660e040ab808d008b3dfc9b087b6800f011403f8b8d19660e04010813b02ba023400341e9857e07a2144cabf05060a241848ae30b860b82184c07f151100661f185c307fe177424289650bea0e3c0c5801910d1067e1c8819e851325dc93e85dd0bea219c6608cb1031608c41ff88731056459c7ec828885eb020449a8ef085c317747ab91ac85bf07e403f898d131610844b642db87c6170c433886910e633043e7882b196207b439d8f7a82fb0ffc4338873198220ac6588fd922ce062c0be406784fe03744e7806713e10b5e29f830d231a241c36e85e70a0a017c348808312f61ca426c8132857f3bc43498afc8513265c4bc873105ca2612141c0dd140109fe06e89688463) (ReplayFast.packedGroup 6 0x28e40bc89c504ee170c7a180a100fa1f343e986a919821efc3fe93030526280410b812715b22afc1fe837f0722145c42992171541049e1e186930b8603743c585290e4a1b54093851d159e452c043849f0f0e0a8c59e41278bd6030c09380d900c63d8495c8dae8217217c07440ed94722b3c17380a1094903a62ed83c481cf1abc7e3910f0595037600d892681b7174c91b40cda606037c20287e081871ef49cb40c18bb64962021c30f0859007e021801e81630f7c1cb882c814f0c0467d40938a520dca033c3df2311006e94d903b00361e2c19e401b94d2006c0028a89014e2afc3c5809300ce1b6c4ec809d87fa258451c809d1389029e55f83fd003600143c5809300ce1b6c4ec8a890baa258451c839705ca054c410882519821f1c0538a010bba4d0c1048aa101b2179c6b48988814f17a478e8fa502920f3c86340678f16024c45e85370f160c7c1e186930102019a04ec5c30269024e573801b8f16201c00d903a80e7100c3a2401ba536006a037c393013e0d2a033c4ff1f35006e03380f31512006c0338961000601bc04290a280df01cc4e2806712c2006c001853f0b86160408580a7140202c4687401b8f1601cc03389610006271407989d9147205e457191270f9a1f443e78cc110ae208c0b9874300de13b42f78a01003641f4534406f80e62714033896115c6170c079878b000627640bc91270fa2215c0b9874314e2024c4c48a8a80cf1e2c03383bb26f2019c9bf8ae300ce0eec55f8073138a170c2c0878b147201bc56c853f013a2b3c18f80a714d20b9404088611de21a4c02f86ef047d029e36e890701ee0332037c067077601cc4e280c11f75019e55f878b1512030c033831913b2051c56c8a0100de2b3c2a1869101064aac121849f23f6199c77482cf0eae1d8c7648aa080df0ffc03989c50b86176c28785f31e8e21a40c581930f9e2a846e58cb280cf030c55f8a8900e627141f185c31472029c56c85d101ba129c53482e504ee01bc3e987fd00cd030e5448073138a170c3c58ae311da152c0ad87d110ae158421b80c313b22b6421c80e9159d030e5718073138a2a242a588970e86029c56c80c3042a2802061c78b248e141a04ec54b0d22020c8a5849f0f0e12843a184590eae10dc04e924a80df1e2c4ec853f16c2236c0a4809b00de34d49178ef081831f3c43487d110ae01cc4e285c30bb61e2c2a585f30a1a143c56786910106452c06d84a0814f01cc4e285c30bb628e47dd87cf10d217cc286850f05ea2b3a04fc14f02aa266a049c191029901ce2f6807301263bfc41a4093873e01cc3c58e81207501ce06185810f1601cc02b80930182175429f89d912c228e404f8a89141e29a41cb82e5003626b44118825140221543e380a71f4a3c7457183cf029216fc2a5856103a210dc0c585b709b9027e0498eff157d024e1cf807380e6030c0498a6901ce027c2a1869101062a24250822b1a3647d40db8a391402105c55040e78126379c56c80c314d20ff4567850f01ce03b40d28a010e8a2a82073c0c3012629a40978a3905ca2a2407391f5036e047650085771541039e29b8ad9159e2b8c21c850f01cd024e03980930a861a4404184a1045605bc420409381260472097c0810632494a08ecead15562b3c57184390a1e14dc073cf331cc62f8a072c0e11e51030e3c582d5067a40ea046c021011a01b60368a88814f3e941e78f1d0182039a046c06101863bfc01080a7011a030e01080bfa6b22712053cabf1f4e2802046c52300c3000c010c961000f020405f8205003a001c18a83ed078210ac1eb802101860acc1fc85c303ba04e406c82ae8043007400383151d5a008408e8081040a177405f85c3000e007418a85f710d21f3c1f683c108560fe492f80d903ce499c097404599ee2802010c3c1101206641074007957e081400e80070042068400e82ff008a020c298808c808b007417f81e90572177405f85c302122b8c08e80e50bed008600e8007040a068400e82ff01ee02bc05f85c30042020c29881330466026c1c087cd198232c40c58d6b1a2a11940304021803a0bfc0f480210f9204ea010c13b0bae2b52003c205017e001c1f185c314d20bb46d84007800e007405386310186081405f83e30b86007402280a8800f00740538631018612cc1029007000e11045764007817e001c01040a795b2081409d86110276143400e83190466029c11d80830445029e09d850d003a0c6411980af0476020c05386cb088a118c2328d15002a35ac0cd824910c108ee09d867515b102361198222808b052456f815b0afe2a12010c5dd0b86498491285f710ce21a466087cf19620e04659808d00420112111c22301c63404110845684670ffc05f83e30bba170c1c7925b1e760dea09dc5dd017e170c09d85f6840b0074188820483d303dc29b86dd03d108ae3528ef0840b00743d28a0083f3293c2008a8c83e31ec405d86cc83d33bc410f81e8817f02fc4e241a1818614ac0d040bf803a489c05f83f503ee057c04088370039068617f8e0c8087042402141898b7e0f120bbc3ff083101a621f8068823b19a422e40ef94120472037c00900dd0186077806082e7171c89141638c3608ea0aec2f7212902c61ff815c800f0a1c003406d838a01b202bc33500ad001619a8004815f02bc13d4003838a000a037c00d0895)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae4160409394d202e404b80050126007449393031982219c98a80b5018e2b3a049ccb90126249a05cc0b9124d030600293a6817329a49818cc110ce2b8c2ee800525cd02d6002800312aa24f40ac88b4812f28045768a69124e4c0c66088670a4200142fc405b87be016a049c00502b22b6203ecd1b003901ce05e801c80cf001465c801c80871f3c2c24013800a1b6c009801c8037001477f8060800b001402180b91401001603e903b000a037428b806701e60eec28e878b159e2b64348843f02ca452c3c38ae715c61cd48a1875701261d9c4878aa0800b010c544809700360374079807315ce07345508403000a2b643fa8a39221617041dd85dd02ce17cc7a389c510ce062c1f9816d1982078c10480d9058901ce04b800515b217040218a890bba01cc2f98a3910ce330467080c2812f001456c85c101ba1f64534400581ba1e2c00280b5012e28e205ac0dd000a01cc5738043151203cc2ee81670ebe2712039c58101ba010c54480f30bba1e2c0b389c507e60a7c11c8aa102ea01ca002c5dd14d24c0c6608867000a28e465c846f138900160218a89000a29a4079814519da417c4e2407d80ce1e2c03e8f0b140101f603383b50036249c3c580f300fa004c86c816914d205d405a8acf061e323203ec0670f1628e40cb801b00ce249c079800514d205142d281ea80cf2a24021c067207603043c58961000601f41df8879140217740668a39206e010c0a48f371541033603e878b077e21e4500801b124e0fbc77e8a6926061f743e387df100a101406f80c112c2000c2ea8335050e09dc17380cd05861b1c11a80db0a1a147456784a7260e1a5c95a8ae72456063c1378063023e460c0e740db80fa1e2c1df887914020fbc77e8a69080a006c49382e726061f7c40280df04ee0b0c11a82870bba03044b080030baa4694676806300ca026c56781ff0d2e0384137407d818225843c589c501b6280403e8a6906063bf41e985c31f3204140c58e71029a2a82070cf69211501f6033801b124e27143c580c112c235dc51c80a10caa1f4c3df814f00060cd403e82e70d5212945678697058214940c18aed0a421bdc5c240db818225844e286550f9a330400d89270f164c0c9a18a6907522a82060c01b0f16249c1e080c11fae3c0c755887915c60fe42048a0114d2177498180df0fbe3304402886703122b3c06d90d71471036e17183c1050e09dc1618841211608d47b48bb281831e2c957878b1d560b8c4e283e70b86006c49383c114d203042058fd5223a2b9c1f68a3904ee02847b187cd0fa61f3c89f85eb10061ff44348aa104260a4c074840101b2085c56782c3046a2eca060ca010bba170c00d892714d200943ed8cc10f9e219c9a38f63272e46b456c8a3901362b8c3fa80e9200e2b3a05ec0c102be0d0c05e800f1099030691390e507aa0fd40fb938703f502f62f5816b02be0d0c6cb8116816325c450d409d8bb6256a033c09d0f1602f4033809d066a1e2c0588691060e0f0c0438b2d0182340a058c06715c6006c493809d0f162b3c05886930dba3434841837914022b6435485dd0d9206240528867147233043fa91e30187400c55040c18c8e038a033c09d0f16019c05ec96100060c1c349908280cf019c2e9809d017a0c041fa900501b602cc06080e10aa220ec9de40c18f16030205ec067013a0cd43c580b1017a2b9c7ed90651b4619143a586d70d260f0c139837909261cb205ec0b1013a0cd43c585810cd902c6183809c80cf027406183df00ce006c3fa8301138a170c493878b01de04641404067818627142e1801b124e0f7c51c82dd05e21f3c411886900ce2a8405e8961072e05dc058820d140102f600d892705ba1f3c43489c50b8602740738acf01d202f2073c0c30036249c51c82f105ba1f3c41180671542239404e40c38186039c4e289010036249c3fa809d06021e2c0858aab268e04663e7886901d20304567410b813a03be180878b2219039e8f4809c8163006c05889268187027405e91bf138a006c4938a391ec61f3c4348901016302743c580e9159e1a4418380b0817b02f457340c18d2202c636e8fe6813b29a4058809d12c2000c06090c51389030604e80030d72006c3fa878b0182143411640b181ba22ec175801b013a1fd42ed80b11a362b8c2df8cb915b2145c3ec85f3140221cc4158067227e2a82058c0dd1176006c04e87f5066a1e2c4e285c3018602c447687cf069e21a40748ace818727142e182eb07be2b64140851701464d2c3e780c31402208c06c80671ec22a82058c5c3013a1ae400d87f501ba394c160809b159e042c9cb409d813a29a2033c39100cd027651c809d01ce22ec1fe827701ba0b9c4b0839f072e054c05885d51046209c412882914021fec42a87bf0f8e212c0778ae30b7e055499581d5159e14a40348ae70bb6152c2f98561023210dc8b6902e81df25840638acf0a3a01947e684a5024a062c04d80d925d9031e3488539214610f4400849700a6031c6a284ab2365039e45d83fd04ee0f9406e80e715b21694500913f15420c941c882d110322082073c09d01de22ec06e82e707ca0cd43c585dd260603344168cc10d8e0e3c1c8886715421a4c0738ae30b7e06243ec8acf0a1a452c89b8d0281cf1e2c073906a81df34cc500409d81de46fc04e8abe81df03748df80ef066a) (ReplayFast.packedGroup 6 0x10c5534059800a4cdc0038ae722de074c8b081230bc2173c3028791003a016436089f113ea27f44f689370085016600e8a39000e2b9c00285e10b9e18143c592d10f2245bc99b8823108e2b645768acf15c602940be4057a2fa03f2022c8dd008a322423f8c76808b120c7a7401d800e2b9c00883c127423abc9c88cb91fae435c1878ebb0f2a011442686a5208600742a38bc917f2046c5a1404587ea359c42682ac8023001c5739227002200142f085cf1d9618140d380450eea3ae2022d2fd1e56294c7908014802302f40038ae7008a1da42098011240a1d843b2922719720fd42118b0d00ae488c39e8059034e484c02d845100c10166911874080af0f0c913800715ce109452980450ed207840f2807100ad00460038ae7008a0fd400285cf1d9600442d38d8d034e179c302846b26ce1dd42dc92130a150116001800715ce016402289d71a3e2baa022c00715ce489c1fa842514a6166c7a58e5b03f611ac02240618d1e1dd43b891db0532192a02dd2ff08c244e46ae82d280af0fd40b5815f0e8101160b5815f08cd00863dc88e8800f001c78f8004800f2a2400280071e2e00142e78ec5000a45bc1e18020808710e45f44021800e34340218021157e249c51c82f10239010e0028ecb00e2001476581e500ba346c02191611cf1010e99b8004804300140108ebc806b2aec50f86ab15550086002878b075e001c74d85cf266e353c8b7850d0042026c01a816f1a36108c07286c107a2153c2da8ff502261a3c3a7864b086e2bb45008abf124e28e456c92d10d563bda01ac007000a0ebc010916f0b9e353c2f18581006a1b042da80428043227c737862f02d6057c0104043800a173c00384f9075e10342c086290086079c0b581f3099634dc75240438056132c0b190ec806b178c20685cf07ea09e47658d3707b6004412281030ab232dc4784021802a0f448924007800a3c7c5448a69124e001c0028e9b1eda173c7e793890f162afc9ca8d3315da28e45508ad9014a0e443558562803b000c490400794d22804493800707be00142ef93352099004e0018ab8800f000c55f8ea315d5001657580038026343401a8005000603cc003807f0026446c4938a01021e2afa001c0031511006e2a68dab1bfd000e00180050036004c01a85c3003a19543e788690bea176484f8a00803b025c00d4003800a006c0038003138a170c1f380a9029e258200dc021003600d42e18013000a2584550814d1ae6062c7cc8a00803700d4002801b1f7a219c660801d0026010c17e83ed1542400c0224043806a001400d8fbd10e620ac0028abf1fb22a82010c021006a004c1f385c3000a25849ac814f15ce02a402b4021804200d40098005124e010c55f810f01f2280202bd20b140100d600189c48043001400983a70039000e001806d0041000e0098021000600d483e8057140100d601a84150085015e02b8005004200d47d3859d0005015e00280210bba00d41cb83df016a3dea021c00521b900d655f9251002500864b080210026001400e90fd1401008603380211bce004c002801d0036042402b8043006a2a840c981150a2e19e47f58a7c806b004c002801d006a015c021801b0bb60cd41ef819e80870fd402140578036001402b8aa103260c5c08a4057806a004c002801d00ae3384544405787fe006c2ed805b15d9010e97e86dd0602103412380a6806b004c55f800519fa0072010c0050042249a00dc005003a001c3fa401394d2006c009804300ae01840018035000a27149ac859c80c3050400140578086015c08480130006071400d8035066a01cc03087f500ee27144768ae70fa61efc03480ec80ef015c084801b006a004c0218335038a000c03980610fea49f400289c515da28e4290868280e7102c2ea83ef1a0a38a4432860a80c3001405f404380c2004c00180430ba2015c00d8035000a2afc17c882910964c542fc8acf0a1a10f413a8ef48087015c009801b006a00140308abf15c6010c1fe83df072e05542ed90c315ce01a4567406180ae004c00d8035157e203c576405780360e24009801b006a001402b89c50caa1f3c41182f9157d015e00980030036148c4934043957e2b8c1fe85bf0119004e02b801312c2006c01a8005003a001c3fa85db00c20ff41ef8043124e240c175882310521f3c4259315138a2b3c2e1879b1cb24e5c2868e6a80870f7c3fa8335000a010c48182411045018603e8abe8027015c00d8035000a01849498013003a1fd42ed807701264eac0394093800a01844934043800a24744618043235901de00d803500ae01dc009d293000a0184009892f12aa22d404e815680ef0014030801d0fea176c00d8035124e01dc03ec01b000a4b1400e4077800a01844d088cb155a170c03b939680af015c03e896080e700141fe892a80af015c00d8d3312c1015e002806100262b9c2ed9255003600d402b83df00e60ff400287c51169015e2f58005157e102c8a4821101f6258470c92270039006e500801b0126170c002800700ae292c4b0401b80362712046c3df0181006e049800500c202342ce8093000a001c02b801b012e2a2400285dd035602d6414884b25ce2b8a04bc0050041006e00d8abe8127024c500407d800a01f2049ca69124e024c05c8097260633044338005262a4c0c3ed87cf000a056416e8ad9159e)) (q (ReplayFast.packedGroup 6 0x13ac673800921e2227c01889610bd201dc2ff85bb0b1e01bc1dc810e80df03640a1878504ca25845ba8229115602fc03c898f02ba01ba03cc09f05ee0e5c6174077800600144778d0d0cde14cc673800921e2227c018896101e61e2403c8263077202fc223807681e72584132826704fa2dd445580f3179103f600480050bd219bc7d98105000623bc4b0810b01f2442407e8777016e00e4081818281fb258457d803b01fa113a085c00312c2042c3bd8779016e00ec57d410b9eca002468680a70492001402b85e90422366427585330cde3ecc08283d307a223bc00185ff0b76481c2c7810b0c46113c3538afb0d82036c154877d04d1042e4b087a10efa2bec8b0803b01fb2c049148132814f00142f482111b3213ac299866f1f663d94686800911de029c11b85bb0216163c3c5879502fe044c00288ef0d0e19c407e87848227045c7c3807506462f345668ac30d562892053c237020a001433788ef0c2e113c02b85e91b3213ac2998fb31eca3434004800b07a6000c4b0810b0f1647e457c80a702960d240878116820b00140938d9909d636ea07fce910076355202bc00500ae366205fca85029e02fa03cc079170103ee99388be80f303fc5c34057800a0494299852d0a6a39a40d981ad036a015c1ec88ef000617a407d81051b2e13ac03c8127022603e47d4812f027605044b080b70eee2bec3f692d7026904ee08280031ede3ea44b08117159a04ec0a0c183077233143b782a482770f6405b87710eee111c14e8259180a22bc3748b7a825f339c878802f25ae3dbc09d802f0232099473b812380ea2f2208cc0310191044e00284eb024e23bc29a80fb00f206b46cb81050a6614b40d981b500061e2c3ca81130492198c30b861d02fe113c6eb811715f6093c08c411792222b0c0918aa719fe0d440ca89a8822714b429a83d911de04bc299852d0a6a23bc67390f1005e050401780310f2a25840a1810f16ea03245f282290872099473b86c100ea044c08b8b3a8287099c06441418282098c346414186ae04ee4578b74825f0f645678961025e02dc3bd877d15f61fb41af8135960204ce03288ab16e611ec5c3412f8076060c57d87790efa4652093c5cb1ca9049632c80048247269c5528dd314a1047e136827306ea3ea208ec2ef05ee2922079cc4101e6267c1778ad50b562aba08cd0f11c9d045e9938ad0822b4c9c59841139ff622ac5be4057800a17a4108805707b6044c6bd85ff085e03e41d881428227001402b8795021700142f4860480f3173c7c3902a80af001432c80051b3217a403c84c90cde44047d98f651a1a0f6c00188ef12c214cc08992df0b2a03e4169887500ae042c08740018cb60002087c0b704fa1de4064405792c2015c05b802f04fa1de40874057a5be21d41a0813f0f0a198c02b4113800a17a41088d9909d614cc03c84c90cde44047d98d0d07b6000c47781430b1e4a842dd85cb10ea0894081805706ba1dbc087cbdb17622dd4601864f1145015e6f6826906460a1c5f98b0117622f9402b8bbe820721d4081810b9bda42ba081c35d0ede032207fc47316fd01e603c83da81fb00147d4824904aa094c96f8617089e2bea03cc5e90422481c1dc807881f3381430240f392fe29242d58a4680f306d472f405b9a76114401881e280070f0c922907903463f542f48f651ebe3d7409181e503c203ec1fc814924ea00b489686d10b7a1e7c002916f0c1201b43c889270f16271400180f300b601e45558519169903ce1f180f28007293452183e303da1f3c411841f1fb20bdc00140f399d6240a077c477163d03b624182c881d316c472840e78e661852072c3cf2125038e0718bb50c662eb2071c6370c6a2fb2070cb751602071c5c740dd95a24d144dc40db854e4ac2066c5b30cfd031e72d8d4e818717348d08ee081833c7c4b040bf950a05544db40bd8a9a15540c2405b80b61e5455d40b3800a14d492280b281533ec474280a914be179405ac5351b5102a60548961157e3a147878ea9130a44a43e78823016a1e2c1fb40b98f16171205ace85247e290a054c6e50a6a491405480b38c5636fa054c5350d9a03d47428d6d010638546c68ec11a0200cc6bc40a78f2a3c2a030c30300c202cc054831b061e0c74181916f1d46029c44a8a5681670c3c1818a0681530c741818a64814f23a44c280a1140d029651c8aed0d562b6204ec93713e102464ba80911361025e0c7819113c1024e7b68004811f089c81f408d89ce16ea03fc3d121e501f624a8d5680030da4399867b0eba0004284400380062a0c686916f1476374c53d4079933e028c5554077993631fc2398c8680e71adc8f8406d811e04a48e740138b9e3374009406b862201e2034c4af0ae1007e084801e80cf0f3c72540618006298a02dc00315d1007600e8007076e1e9c0b68ae706563c4491380b303de213202cc0b703ce258202bc4751aa63e3a01ac035138a015c2a2916f05e60a1c56c86c10d563de45e6830514d100d651c89c500ae00d402c8a8907c6167c2f185351d5236a43c58a6915c60bb48ec405985fe14d46df80f71c12226c404813700d6336202bc54515d9010e2c18c0a806b14d40f84013806a45bc02c8012806b001c57380350ba6015c832403580b2001c573803501fe004a01ac003003a0164575933722c21b045558ab1006a) (ReplayFast.packedGroup 6 0x1b04143812397ca2f6c5d88d2b1f1d004600881228367093c99441af89e613c401941ad806e04e20d5c1c7166d06962998004832715b46f940db856a18fc06d4175898e00ec2b8869482d718240024157806a04e20a9c15302ae2b520b2cd2505090526132825707a60f3c16c84f3032505063758ca281eb0da460540498cb60122075cc73163a050464040c198722d2461d82910dd228d204ec5ff0b7502465d48265160900d6048803515cd02460028545062202443608c0501ea024699880048107171400240559e0e001201ac31f00aa0c4401a86c11809015607a803586362afc00280830c92015401a831105c613b493b8cc110424a5c3c585e30c0d020e171803500aa0c4418d8abf141e10744d640558106280201ac00522de015401a80050182258404083ab19aa05d400288f903163bbc0a48ccb0e9202041d58cd50ff20c7c075892901660274304878b012100d64b0805502d6020400287f91e1e00d2098cdbf000903ce3be804480ab25841e180f312c2020402a808303ca016402e81c880ab03cc4b08081000a020c0f28059027a070c02a80b3111503ce0798960813b34ec098409181060c44171816b013a024493b83ff083e20844118cc10f9e168410340f3816603ca098cb2118f2050464240f386220c7c00286c1010201642f08581060a36ec30480e90dc605d469d80f304ba1dcc3bc81311826322c0b281a516162c240008b2a834b053463c4165962a05346334131863e03d618880a481e7016469d804481ab2ebc2ab8029162d020e002854501062bb2054d16f0009020e059800501524cdc04140a9816600142f28da90dca45bc07a80a902d6343418882e30d82182470f88930f1636342278ad907fa27143d1809b096d020e002916f247e03d4987808502ca04c406a86970105035618880f3202e0352048c09112ee1aac4d9414f9372053c0a8ca7f02a2263a076c0ed12ed068e2d785b11c1d068673192d9027102c609480b0833f02e45f24169981a17fc0b48c02833306640cf8be701862fd20cfc14b02862f820cdc1a911f106665f88be302762fea0cbcc49186a04ec61f4193879e37820c4c065030b02e458c4007800e2b9a0becc99027631f20bcc341030d05de6aa8004816714d4002404980920db46f44083800a1794059933d0786020a0bac697010505ce2f085cb0c0a15346aa85790c8a1dec3b6805921c6114c3fb84fd00b105be2e780070b8a2b9a0b6c52d08c2125a0b5c31b157d028606980a082cf059c601416997ca052c5fc416797e604ec5f24165986e14b426841638bc2165c44485b10c09057e2e58ec681d73364075889282070c44081415d80862b9a0adc487159d05662408ace82af144c56741538a3e2b3a0a6c47f159d052e23e8ace828f11ec567414588f22b3a0a1c477159d050623a8ace827711cc56740c388e22b3a05dc45b159d01ae29e80c280af02ec0354047808e015a09acea900090426385884e80e70c4c03940138212004a099c35103f101f631e807c815302a4002412f8076114c22a856b1a5104ae7328004824b173c44f802d19b5046631e893e822f15f444881e68227087c36040ef81de0012087d3330009042e29380048107150404181e5233a01dc25086a5007615d422b87850b2602b41c18bb28087010c5c740f98bc203e2032c065159d028636080a1168a027604e89fc81634bc405b40a7814e02c2082c56926f9027e0ef809e82073b743594045808a128456740ff8a222b3a07ec4b715aa03f45e68bfd0e06303a07ec0fd0df21bec5e340fd97ce2f2c5fd80fb8dfe04aa079c009001a0a3c0dd40998b72155404c801481df014c273812708d903b60a78151141901de24f8077159d009e399802681932bec56740b988722b3a058c8b9264e262a053c68b11ad02860d78643119d027e070896080233afc78f80108127114c8168450811f173c44f81fb21e201346cd40798202023c1ac4077a4f203b40778b1a80af195c6fa4033800a00cc28285330a5a14d487d85e90a1601dc0058057081e102c20883cf07aa000c47789611b8a01e42e288311bc602e43b6877301fe465408b8183023202da03cce6f128a40aa019c033000a015c1058003007e16c47508961111236b2019c00500ae19bc10580f500ee103c2058411079e23bc016803b006639bc818859b007e16c4750878b00f23c8c57d4079800a14cc01f85b11d421e2c08b407780ee00142f4850b095e388a03bc0570416365c2aa803e80af015c26480570bd22324285406fa64e02c4050899880af001432c8f651a1a001402b85e904223664299866f1f66041400188ef00de01dc03c85cf1f0e02e4360811280f3001402b85330cde3ecc7b28d0d07a223bc0018117159a01e41f88183115e2dec37686e90de62ddc5bc8b710d1e036a03cc07506461b045e686e9179d01de04983eb07da060c45786c101a601dc59780fb134501de0698ffb117e2cd2037cf65001234340538249000a015c2f485330cde04141e9800311de2584037809307d60fb40c186c1207a01dc3f68d39006202dc213826c80ef14cc3608077240e188c34793cd15f501de9038079263501be053800500ae17a41088d9909d614cc7d9810511de03f4018920700de01dc3aa80798c76032203bc3d302020fc48b9406f80060014477866f0a66))) (q (q (ReplayFast.packedGroup 6 0x3c419a821f181629d4091404980420122020c06f01e6008400f804701320f0c043804103ba1e1c0b384ef09e2164c03c8095181a2d6c5008ad9088e037c05c82fb14b9025656a80b915bd01e603c8c0d17162d5c5ea8a0101be2aec5e1824f05f62eec1b38a4080f330345f386ed17d5011e043807b008e0272038c1f714a6163c15b406f8102249a00fc0810132007c0098926803f1b04040808701320f0c02080d3003e12bc317832300ea065c27784f108d2342c04a8f151c0e0f641e981b903ba0b343c280790219007e0408087008201c403d801510de034c5a18bdb014e249c0378391003d02660fb8081047622640f48213061e018404181d10092034c2788b5b01422d0c06f822e8093021c0b34047810e07dc2a6825d03ae373433580ee807f166c01f87730b62020a010c04904ca084c349825704ce0984079808100422f5c5e08bb9175613bc27881c100ea2f7c0238b548043095c13280f3004207045f9402184ca084c349825704c2160404c87730ef2302c04d80810041026e5d48bb700022f4204cc08303a20154024826504261a4c04380810132249c05580b915b1026604d80f304ca2f1427880988137020c0e885b100aa012413282130d261a3c079808703ee020427787b50b2a165c5e28bf70ede075c06389268133095c13282bd14d10126132825704ce03cc043804100921dbc3bc80f909de13c40e08bd501aa0af4522404997da09941098267009202645f78bc3157d02660fb82650d5203cc04380710ee6072c002807b0f16018c339850d02b620fc447883d108e084c349808101521b0404884c1013602642788be08123143448b8ad5259e2afa024c68f0d0e095c133826101e6021c038807b0b0202440ee877301fe31a46308c1f0e6601240b28b9a81230994109869304ce098434780f30102018c0b780830f0607449ba85b50206025487391cf00ea30f40608090820713bc5f040ff83ee16040ee8773039645a400a80050aa6188c04a84ef182a30840008c7081e705ac04380cd0072092c04080f317f103d63c5816881e707bc0da40e383d21e1a06ac0f51775032e0da8d8915a900860108abe818f02ac05c8ad50dfa08c2055c11d14b60bac134406985f6032a023c047050e40d200cc177044e15340fb801900d23452045c54d04b9016e6358c65029a2c4a01cc1ff011608141378039008a075c0ed816b0f1607fc1388168807307fc0e8816b03de1b04111808b040a03a412286390ee61af40638db70d4206740d4805b00720aac0bc80ab14a5016e0b58773018e067404581d701d207dc0ff8db7040a033412280d503ea061c0ab816b03de074431c86bd0c420424360816b0ef21df40f7869709ae4a3417d9025122e016c5d78c8f1c7a31aa06ac16b0ee6031c0d4819d0116075c07481f70b2a01740f781ff03a218e435e862102121df4360828702fe081413781c5066a05c41f8810301c6245c84d805b09ae359406a8baf049208643f58817022602e448d40e3840a09bc0e8816b03de426c0a98bf8811705ac0458779040a03cc0ff81d101fe038a089cc6318ea308c1b4839881c705ac3c581ff02da05a2055c62f0825022e04583c303fe07440b5835d03de044a045c0f3078607840ff81d1040a03fc0b5824503de1b04143923b04e618e408482610d7a188426b807b04ca01b4529808b01c62d0c5f28bf917922ec408d84b9015509ce10281ff03a205ac07980ff0f1605a40b581ef01e60f0c0f081ff03a2081407f84970b261e140e48f2e81e707fc0e8820501e62bbc8ee81e70efa05aa079c1e701e605aa137c03b09a909b66268c4b0dd2314a134caaf01722b5204ed0570a9a075c0af4005813a00120b4c169000905ce0b9800482df05bc002416382c600120afc15f00090976678800484b34bd40024255a6720012092c125000909366838004849738b400240f981f20012123cd7d0009024e0498004848b1ac40024127824e0012047c08f0009031e063800484871804002406b80d60012074c0e90009033606680048483224c002423f9dc20012009c013000908f68b080048477432c0024239a20e0012096c12d000908de3e18004819f033c002423396720012116d2e5000908ae96f800484534c5c00242279d220012112ce870009088e6c58004842f1b7c00242159d060012109cee50009083e75f8004841b2284002420b913e0012104c88b000908166dd800483ff353c00241fb9b5200120fccd19000907de2f0800483e7178c00241f18b9600120f7c791000907b62f2800483d714b400241e98f2a00120f1c6050009077e301800483bb17fc00241d58bfa00120e9c5cf000907462e68004839f419c00241cd8a8a001205ac0b5000903f626f80fc8397139c6f141c98c7218fc3c241c78b2603220b6c16d00090706277935e83773b9c00241b786e207020dac15300b6245a064c49d019106ce61b800481cf18d407386ce835b00d409b41a384da342c03b419b806a00c40d6400b80160024015919082032f6c0e58b8e81ff19043e540219882008202dc0ff02a6248a020c005035200448d88ac11b76172c27382cc802300141d588e70ff201ec0d4916f00b6066c2f381c506c6010499487691e563b9c0d185c503664ebc91a824d04ae3d2c06387950f0a13bc00881870ade0cd408083d70d4e) (ReplayFast.packedGroup 6 0x37240378ae700c20eac043807117b607841b1807b02de0714347876f04c2095c6048bb1134a07cc054812f199208540148023030e477c59f406195ce0f0c03080718f0e123c021406181520182037c1670fee1e22030c03d0786021c6e48bdb03760784056893f02ce197c3b7826504c21dac6048bc917623744739807506723ebc0388a84807b00f4111405983a2077a01ec1eb007a02a402c403d8426099401e4059807a01841de805902ce3724071405983e600f411292d8807b084c0308035000e0164054806f036607ac12c81f1008a01dc214846503ce079409e803b243a061c0e1803d0acd01be054805903d20f04071878903ce07942ba87f301910166037805904aa39e202cc22309220f04054805880df01bc245822280df1984030828502f5018604c8223042601bc27784f104a20aec030406f8132084c1328255018a0f040378e78818b07dc1124099818e07a47ea8223015203441de8789018a0262068c01908b207dc0f8854d00aa386c82b81d70999031e1e081e503ce02a4063825501c634ec0e340c783ca069c0fb81f10a9a0adc91e40c183e206cc0548ffe816b07a4219830f09660004069932715e102c60598926811f023c0168ce71d663712057c1d30b75029e04a92d8814307440f1409b966606ac578404980922fca020d3b101a2082a004c4e7001a00249388040812f025c54c818d13f102464b0818f140101fe0a8833502aa053a02cc11900b101f60ba811880f3042c27387f3024e01ae69d809e80c707cc273857080b7042c22840499806050c5fc400183e60004059803503f608fc0d04001816600d403c816b01d20004024813702ae01f40fb87730efa1664978805880030004094806b016605ac00884b700f200d4130828b056228a2000c0b302d601e4031805b00fa09843bc858116ba095c3b9877d16da2d7c5b7800116c501e6059816b01ea04c2031c0b300f208d4031803501b21392031c06300f200d41308091091e160409a87790ee61df403f8c51189e2ea40008c2e80ff073403f80d901360904054810901f6301204dc0b300c60244247858104c201e460b816b0ef21dcc3be8c7b18fa0004632409181b202cc104406381b2018a03cc07900ff02cc5fc407997ca052c60180d900c6095c5df4063816606b202dcb6516ce030c5b4405780c6015c02d407184da01c465086f3193901c637e814080c7018c02b8c5480c7015c65386f31949016e02d8cab0de2317202dc7010dda316a02bc05700b61b9c37d8c5e80b7015c65486eb18b1015e37486fd0dee315a023c44f127e114c04f805902e60eb40df4041800a078a01fd1e120fe0034092401183de0042017cb4b0fd1007e03a8323032d004602b8b0300b600440b380178ee600fc0ae40158b361dcc0b3401180b6005402b817f009e00440ec8089075a00340df90f91a1a367c019401180ae013c00a8ce700b6005c0ea8b031ce6004400f8089001a356c27580050ab215f43bc8166803f004400a805719ce005c0ea8e73003e18e43bc81170d7a1a7c8ff8004803f015c02d8b0302cd004600a805700b6005c0ee81d503d21e2c0178ce702e600440ce8b03003e1b0400e90b3038a013c0c5806302fe01ec6b3807103921af434e80d9025a3594124807904ca096c023804080f304cc2098e4702e606d436086a90cca48ec169878507ba19cc08889f504061f7c66087bf0f562084048891b0242028c5588903083500be02b805b160600bc12b8166805f005c02b804f20fe0054044802f0d822c0c02d807900fe003438e8e770ee604241e78033070e43e203cc26502cd016e00b81dd002a015c581817f08b213c41c6801f012a059401cc0531bda25842778dad0ef6098c129811103820af452e401780ae2c0c3c581ff002e1dcc0b4401780ae07fc581878b02d200540da805700b6014c0bf838d007202240178baf002e18e43be877904ae1af434c809b18d5016e02b8b030141015e00a81b50d82015c02c8e75014e011431c87730ef2042435e869900b239d4024807900b6033402281f303fe14bc0e980391cb6060406b8183002e08846ba8baf04a2026a053c05700b239d40bf81dd1cf205940f2896102022c0202bc77d00ae029a055cb23164a2c9c5838af70ca618b419d836a814f011403c8aee80af1df40bf81dd00ba015c73a809d9602300c0ac8be480bb300c580814717e5015e0b2809e802b02cc055801503e6029c3c5813102d203a43b9859900f900560f4817f0156029c3c58285026205a43be8639002a03dc04e401582fe00d409881071c2a0364360820f014e07cc05a828500722584060805d031602bc0588139002a48ec0c18057276e04cc08889f504061f6c3e78abf029e0372060cd0d020e08ca055c0a7014302840cc40a7833632d2050c109048d00561f887e32176005204ec6bd0f6a377204dcc91191e309c32d80e6812b07dc0f884e2809303ac0248b1901862c6a03ec035091e274c09b407983e207fa037c69500fa00ec0f3404981d605140a68c6e8083098c132804118d9011e0be804916fe30940238c16809304ec60c8b871852011e19b87ee808304ec632402190e2087200cc01f010e01ec054809308a215d400c401f800602a407981a501e6011c01083c300f607dc04081c5003e0a1c00e80410092139c69282cd03c2)) (q (ReplayFast.packedGroup 6 0x77c015801b23c202240278014805700240d98029802625840328b00804700a40d980090002004c4b08ae700ca009c01189f4805307cc004800103762b9c00981b30152077c4b0823d00ca009c01489f3030a006c8f0802080530004004801312c201940114027801200040328201031e2c040178b8e8047023c580401f80fe258200ec0351bfd006e0058028802700f4009400d801a0954002400d83e607a410a825503e6000401581e9047200f4006801d03e607a411c812b15b2002403280b4801b07a4006802b016e0994219400d83d200340038167000207cc07181e9047200f4006801b003a1fcc6d6802a803707a4003809c801b07cc0f480a080130004493400380060792003c0051a724df43c44005805a00240248009005a0174000802d001200141e18007004e00c4044804f02c62b9c02187750099001e1148001000d00160008009005a006c00283c3000f3acc0188166800b042c016800900360f0c00f81ed019213ac0038009005a032400d83c3003e07b42758105000a0034228855102bd00160168009003606941e1801f035e13ac0f680c90066113c30d8559000a1dfc0118377013d00ce0648d97089a011a00fc00101924a3491181f3021613ac22881f11caa15c4918809e8037007c00d40239b1a00cc056401f80460024016826304a6042c15e81a51b1a007a013c009005a059a011c02d0012006c131802302ce069424981fd14cd008e0d28009005a363411b801fa51e059a00dc009005a0172004c02d00460274004878b003600b40f983b9071a372430f86170efe08543aa4009805a008c04e8c0d00020f0c0298ded003e478400d802303e61dec0ee857d0011008e00f810b00020f0c00d801f034a00b44b084ef004e008c0328923181a0044875402783e63ff43c582148047000400d8ffd03e2156c1e1801f09de139c0f987ed0fae00b45948b1f1646016c03187750022301434d80aa803f0f0c0548001005a007c022801b1ffa25843f681f30ab6090c06787750ef600440da8c91191e2ebc58e802700ca2e0c491857109ea362200fc001003600b41e187d700a60e348788cd904c607e4116817f096e032a00dc001005a0f0c00d8039003e098c3eb8053000243c4126816b000243c40f7801101f9007e01c801b07720f0c0fb802d008a007c01d80bd0b76074c0f88182803f007c00d802d007207dc02c80450126049c01b844f00e6017a00fc001003600b4022803907720f0c00f8961024e4df47318d3b15de301401181b503de128c0258ad8804701146d181f7175e2d3435182910b1a02bc011401f8036007a01cc01b0199008e00088df01da019457a401b80020f0c0858023014e01e400d40238002006c2c587710786042c4b084e708d60ee40fb8227007e37b4057807f16e9006e00d81f70472008c016801b0efe11a408583b9078600e402b8645008d015e0858961011600fe000892715b206245714039830607c48be91a2804700b400d877f0786042c277846b07720efc131825f091a094c0e080011bda02540d2803f24760ac402b807515aa248c01181148037000427784f107720f0c01687750ef6077400d80610fae1c8c01c401b97ba006a030c10b08d202740b28dff00d5012e25d809a805b0f0c016403583e23494115402d805a1a3c133877d03e604ac4b0821515b20194227818515c500b63be80b102d500060e68001016600b46808085000100b605981cf000207cc0fd819b08ae00b42448209048e03dc6c6402d8166066c0e7800103e607ec22b863d0e1a1a9401a813701ee047c99781a2805700f44b04029801a00ac09240218042059c1338265041900864b08001005e059c12b826104ce2b9c010809106c60e2c5d08b9f173a2e4c5ca876f0052373c6678ba680430004573816704ae09841338265037a00845d08b9f172e2e4c5ca80c3017600a431b8ba3005a1fc43f390331cae3e3c5d28b37050e134c900402d8002012c41c82b916a100860008ae7036200b45d48c2f187e30d460d8637072e00a4010405f800206d45fc405b8e6e19142dd8569271501360b3810f12c2016c018803b16960382016c18f0322277c04b82f7052d008e05f895c803f07440fb81de803b376c6f6401983e608e200bc78b02d5001e2b88d3a8007021c0408003002e11640298019000e017c1c68d311b92187c30b81f3015219f41e1878503c200b40c9801d0eaa07c404681fa803b04fc01e81bb02c20d541a9874904d601a419184131ace0a6c06d40178046005c01180a9002207cc0dd816700924f2422887ed08a603043228c0917620f0c0f08bdb0ae20ce427490eb1509000e98780a91b8a07b410883cf0006074c00e9028800737140368087004606ec01e81ed1f820844008800315ce007c191825b01c9007e0118011078607846e2804d03da3f04108913f007a06ec0338075003e342c9508efa803f06ec01e80750b02007c3b9848f1df5007e1e1803d037609ac3f68f69003e37243c2402382d607ac0b5810b02d60184011806f03e6085496c8167071a37241ce82630f0d01be0b581bb026a07cc0f18061091e2b9c0b78023038a010c3b7868f0eee098412b814900de43ec3da913101a60d1a037c13504c2095c0b781c500da0d1a011c1350046018600c808308b23c9a011c06107560784573808700e2) (ReplayFast.packedGroup 4 0x21e2c087800100061e2c095800b15b22b8c00b80070172005463c40038006003455f400380021e2c00d80190f16043c00b878b0256004c00e8009000a280456c89c515c60ffc2e4800f002202e43e687d31982212425f85a90006081a00ec183003e2dd2009c00914022b644e28ae30b92003c00880b90f9a1f4c6608849098212fc2d480130d520fc45398a688037006c000401783d6005a00dc78b02562b6410b8259000e067c57140098376054c004401583760292009c025001100468488008801f028c004400b83761b02000c00d000206ec5764001801600040e88ad8801700040e98abf00120bdc005801107fe2802005cd0d00250006005800d0002003c55f801304360022009c4fb002300240ca89c4801f003455f8d0d138a280400490910f9e208c00481bb19c62bb2001c18b0005002e0548ad8800307cc00a81b30002042c0fd4001801207cc00081bb0026258400a801b15ce00740058eb30112023c007805300a2013c0208c0d002207ec0028021004e01f494785710aea186c30b84e90f0a02b41c2902b036e0aec87589d4803b00a4004401b800200240098055040a049c04a801d09ce1dcc02e401583e600040048013004606cc054823d03c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28144 : (runProg 6 (evenMask 217) (s28144,get4 s28144 0) p28144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s28144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z7467 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2482 u108 108)⟩,⟨⟨(R u84 Z184 84),Z3797,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R (R Z7769 u44 44) u108 108),Z1834,Z1834⟩,(R u124 Z2659 124)⟩,⟨⟨(R u103 Z344 103),Z4849,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1231,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1231,Z1231⟩,(R u103 Z2024 103),Z2858⟩,⟨⟨Z507,Z5109,Z507,Z507⟩,⟨Z1404,(R (R Z7258 u44 44) u108 108),Z1404,Z1404⟩,Z2189,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z921 84),(R (R Z5463 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1631 u16 16),Z7588,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2515 113)⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z1132,(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),Z1132,Z1132⟩,⟨(R Z1870 u108 108),(R (R Z7826 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z4896 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1247,(R (R Z6864 u44 44) u108 108),Z1247,Z1247⟩,Z2050,Z2884⟩,⟨⟨Z544,(R (R Z5147 u63 63) u127 127),Z544,Z544⟩,⟨Z1442,(R (R Z7363 u44 44) u108 108),Z1442,Z1442⟩,(R u45 Z2297 45),Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),Z5528,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1751,Z7654,Z1751,Z1751⟩,(R u113 Z2554 113)⟩,⟨⟨Z288,(R (R Z4766 u62 62) u126 126),Z288,Z288⟩,⟨Z1167,Z5757,Z1167,Z1167⟩,Z1947,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4981,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z6938 u16 16) u80 80),Z1341,Z1341⟩,Z2074,(R Z2942 u125 125)⟩,⟨⟨Z563,(R (R Z5188 u62 62) u126 126),Z563,Z563⟩,⟨(R u124 Z1458 124),(R (R Z7423 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2331 45),Z3399⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨(R u84 Z1031 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1796 103),Z7688,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2604 113)⟩,⟨⟨Z317,(R (R Z4812 u63 63) u127 127),Z317,Z317⟩,⟨Z1200,(R (R Z5849 u63 63) u127 127),Z1200,Z1200⟩,Z1974,(R u103 Z2832 103)⟩,⟨⟨Z488,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z488,Z488⟩,⟨Z1359,(R (R Z7111 u44 44) u108 108),Z1359,Z1359⟩,(R Z2158 u44 44),(R u124 Z3028 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5254,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2409 109),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5430 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2486 u80 80) u108 108)⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨Z1098,(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),Z1098,Z1098⟩,⟨Z1848,(R (R Z7797 u44 44) u108 108),Z1848,Z1848⟩,(R u124 Z2665 124)⟩,⟨⟨Z353,(R (R Z4857 u62 62) u126 126),Z353,Z353⟩,⟨Z1235,Z6801,Z1235,Z1235⟩,(R u103 Z2028 103),Z2866⟩,⟨⟨Z511,Z5117,Z511,Z511⟩,⟨Z1409,(R (R Z7273 u44 44) u108 108),Z1409,Z1409⟩,(R Z2212 u44 44),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z925 84),(R (R Z5479 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1650,(R (R Z7612 u44 44) u108 108),Z1650,Z1650⟩,(R u49 Z2524 49)⟩,⟨⟨Z267,Z3890,Z267,Z267⟩,⟨Z1139,(R (R Z5716 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z7839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734⟩,⟨⟨Z380,Z4910,Z380,Z380⟩,⟨(R u93 Z1281 93),(R (R Z6868 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u103 Z2059 103),Z2889⟩,⟨⟨Z548,(R (R Z5155 u62 62) u126 126),Z548,Z548⟩,⟨(R u124 Z1446 124),(R (R Z7399 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2303 45),Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),Z5535,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1755,(R (R Z7667 u44 44) u108 108),Z1755,Z1755⟩,(R u113 Z2558 113)⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨Z1172,(R (R Z5773 u63 63) u127 127),Z1172,Z1172⟩,Z1953,Z2791⟩,⟨⟨Z459,Z5008,Z459,Z459⟩,⟨Z1346,Z6972,Z1346,Z1346⟩,Z2083,(R Z2971 u62 62)⟩,⟨⟨Z568,Z5211,Z568,Z568⟩,⟨(R u29 Z1470 29),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2338 45),Z3436⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3759,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1036 84),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z1808 103),Z7695,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2614 113)⟩,⟨⟨Z329,(R (R Z4824 u62 62) u126 126),Z329,Z329⟩,⟨Z1205,(R (R Z5864 u62 62) u126 126),Z1205,Z1205⟩,(R u103 Z2006 103),Z2842⟩,⟨⟨Z495,(R (R Z5072 u63 63) u127 127),Z495,Z495⟩,⟨Z1369,(R (R Z7145 u44 44) u108 108),Z1369,Z1369⟩,Z2170,(R u124 Z3035 124)⟩,⟨⟨Z671,(R (R Z5266 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2421 109),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z5442 u63 63) u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2495 49)⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5671 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1856,(R (R Z7801 u44 44) u108 108),Z1856,Z1856⟩,(R u124 Z2671 124)⟩,⟨⟨Z359,(R (R Z4866 u62 62) u126 126),Z359,Z359⟩,⟨(R u84 Z1239 84),Z6823,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2042,Z2873⟩,⟨⟨Z522,(R (R Z5126 u63 63) u127 127),Z522,Z522⟩,⟨Z1414,(R (R Z7306 u16 16) u80 80),Z1414,Z1414⟩,Z2232,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,(R (R Z5497 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1656 u80 80),Z7642,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2529 49)⟩,⟨⟨Z277,Z4740,Z277,Z277⟩,⟨Z1144,(R (R Z5736 u62 62) u126 126),Z1144,Z1144⟩,(R u109 Z1917 109),Z2764⟩,⟨⟨(R Z401 u80 80),(R (R Z4935 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z6905,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u103 Z2063 103),Z2893⟩,⟨⟨Z555,Z5161,Z555,Z555⟩,⟨(R u84 Z1450 84),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2314 109),Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1022 84),Z5547,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1760 u97 97),(R (R Z7671 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2579 49)⟩,⟨⟨Z296,(R (R Z4782 u62 62) u126 126),Z296,Z296⟩,⟨Z1190,(R (R Z5800 u62 62) u126 126),Z1190,Z1190⟩,Z1965,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z472,(R (R Z5019 u62 62) u126 126),Z472,Z472⟩,⟨Z1351,(R (R Z7061 u44 44) u108 108),Z1351,Z1351⟩,(R u109 Z2116 109),(R u124 Z2987 124)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5221 u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z7431 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2360 109),Z3454⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3763,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1040 84),(R (R Z5606 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1819,Z7739,Z1819,Z1819⟩,Z2626⟩,⟨⟨(R u103 Z333 103),Z4833,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1215,(R (R Z6724 u44 44) u108 108),Z1215,Z1215⟩,(R u103 Z2010 103),Z2847⟩,⟨⟨Z499,Z5091,Z499,Z499⟩,⟨Z1382,(R (R Z7190 u16 16) u80 80),Z1382,Z1382⟩,Z2180,(R u124 Z3082 124)⟩,⟨⟨(R Z696 u13 13),(R (R Z5283 u62 62) u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1531 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2456 u44 44),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5453 u63 63) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z7546 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z244 u77 77),Z3854,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1122,Z5694,Z1122,Z1122⟩,⟨(R Z1866 u108 108),(R (R Z7821 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2681⟩,⟨⟨Z366,(R (R Z4875 u63 63) u127 127),Z366,Z366⟩,⟨Z1243,(R (R Z6841 u44 44) u108 108),Z1243,Z1243⟩,Z2046,Z2879⟩,⟨⟨Z539,Z5139,Z539,Z539⟩,⟨(R (R Z1437 u20 20) u60 60),Z7342,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R Z2238 u108 108),Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1723,Z7647,Z1723,Z1723⟩,(R u113 Z2549 113)⟩,⟨⟨Z284,Z4755,Z284,Z284⟩,⟨Z1148,(R (R Z5745 u62 62) u126 126),Z1148,Z1148⟩,Z1937,Z2776⟩,⟨⟨(R Z405 u80 80),(R (R Z4964 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,(R (R Z6932 u16 16) u80 80),Z1322,Z1322⟩,Z2068,(R u113 Z2928 113)⟩,⟨⟨Z559,(R (R Z5176 u62 62) u126 126),Z559,Z559⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u109 Z2322 109),Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1026 84),(R (R Z5558 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1765,Z7677,Z1765,Z1765⟩,(R u49 Z2589 49)⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨Z1196,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z1196,Z1196⟩,Z1969,(R u103 Z2819 103)⟩,⟨⟨Z477,(R (R Z5045 u62 62) u126 126),Z477,Z477⟩,⟨Z1355,(R (R Z7074 u16 16) u80 80),Z1355,Z1355⟩,(R Z2133 u97 97),(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z599,(R (R Z5234 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1493 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2382,Z3460⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3774,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),Z5618,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R (R Z7749 u44 44) u108 108),Z1825,Z1825⟩,(R Z2651 u20 20)⟩,⟨⟨Z340,Z4840,Z340,Z340⟩,⟨(R Z1224 u20 20),(R (R Z6781 u16 16) u80 80),(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u103 Z2019 103),Z2852⟩,⟨⟨Z503,(R (R Z5101 u63 63) u127 127),Z503,Z503⟩,⟨Z1400,(R (R Z7197 u16 16) u80 80),Z1400,Z1400⟩,(R Z2184 u108 108),(R u124 Z3089 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5299,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1553,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1553,Z1553⟩,(R (R Z2460 u16 16) u44 44),Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z5420,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2483 u80 80) u108 108)⟩,⟨⟨Z185,Z3799,Z185,Z185⟩,⟨(R u93 Z1088 93),Z5643,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,(R (R Z7776 u44 44) u108 108),Z1837,Z1837⟩,Z2660⟩,⟨⟨(R u103 Z345 103),Z4850,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1232 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u103 Z2025 103),Z2859⟩,⟨⟨Z508,Z5111,Z508,Z508⟩,⟨Z1406,(R (R Z7265 u44 44) u108 108),Z1406,Z1406⟩,Z2209,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z922 84),Z5464,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1632 u16 16),Z7589,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1133,Z5708,Z1133,Z1133⟩,⟨Z1871,(R (R Z7829 u44 44) u108 108),Z1871,Z1871⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z377 u16 16),(R (R Z4899 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1251,(R (R Z6865 u44 44) u108 108),Z1251,Z1251⟩,(R Z2053 u39 39),Z2886⟩,⟨⟨Z545,Z5148,Z545,Z545⟩,⟨(R u124 Z1443 124),(R (R Z7370 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2298 45),Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z971 84),(R (R Z5530 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1752,(R (R Z7660 u44 44) u108 108),Z1752,Z1752⟩,(R u113 Z2555 113)⟩,⟨⟨Z289,(R (R Z4767 u63 63) u127 127),Z289,Z289⟩,⟨Z1169,(R (R Z5759 u62 62) u126 126),Z1169,Z1169⟩,Z1948,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4990 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1342,Z1342⟩,Z2075,Z2946⟩,⟨⟨Z564,(R (R Z5189 u63 63) u127 127),Z564,Z564⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u45 Z2333 45),Z3417⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u84 Z1032 84),(R (R Z5579 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1797 103),Z7689,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z322 u39 39),Z4815,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1201,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z1201,Z1201⟩,Z1975,(R Z2835 u127 127)⟩,⟨⟨Z489,Z5058,Z489,Z489⟩,⟨Z1360,(R (R Z7121 u44 44) u108 108),Z1360,Z1360⟩,(R Z2159 u44 44),(R u124 Z3029 124)⟩,⟨⟨(R Z615 u108 108),(R (R Z5256 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,Z5434,Z767,Z767⟩,⟨(R u93 Z1582 93),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2487 u80 80) u108 108)⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1107,(R (R Z5661 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1850,(R (R Z7798 u44 44) u108 108),Z1850,Z1850⟩,Z2666⟩,⟨⟨Z354,(R (R Z4858 u63 63) u127 127),Z354,Z354⟩,⟨Z1236,Z6813,Z1236,Z1236⟩,(R u103 Z2029 103),Z2867⟩,⟨⟨Z512,Z5118,Z512,Z512⟩,⟨Z1410,(R (R Z7297 u16 16) u80 80),Z1410,Z1410⟩,Z2229,Z3264⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z5480 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1653 u80 80),(R (R Z7614 u44 44) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2525 49)⟩,⟨⟨Z270,Z4733,Z270,Z270⟩,⟨Z1140,(R (R Z5723 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z7845,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2750⟩,⟨⟨Z382,Z4911,Z382,Z382⟩,⟨(R u93 Z1286 93),Z6875,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u103 Z2060 103),Z2890⟩,⟨⟨Z550,(R (R Z5156 u63 63) u127 127),Z550,Z550⟩,⟨(R u84 Z1447 84),(R (R Z7400 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2306 45),Z3335⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1016 84),Z5538,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1756,(R (R Z7668 u44 44) u108 108),Z1756,Z1756⟩,Z2574⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨Z1173,(R (R Z5778 u63 63) u127 127),Z1173,Z1173⟩,Z1954,Z2794⟩,⟨⟨Z460,(R (R Z5010 u62 62) u126 126),Z460,Z460⟩,⟨Z1347,(R (R Z6994 u44 44) u108 108),Z1347,Z1347⟩,(R u45 Z2084 45),(R u124 Z2975 124)⟩,⟨⟨Z573,Z5213,Z573,Z573⟩,⟨(R u29 Z1474 29),(R (R Z7428 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2356 109),Z3437⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,⟨(R u84 Z1037 84),(R (R Z5596 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1809 103),(R (R Z7705 u44 44) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u103 Z330 103),(R (R Z4825 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1209,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z1209,Z1209⟩,(R u103 Z2007 103),Z2844⟩,⟨⟨Z496,Z5088,Z496,Z496⟩,⟨Z1370,(R (R Z7154 u44 44) u108 108),Z1370,Z1370⟩,Z2171,(R Z3051 u127 127)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5267 u63 63) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5445,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z7481 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,(R (R Z5679 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1857,(R (R Z7802 u44 44) u108 108),Z1857,Z1857⟩,(R u124 (R u84 Z2672 84) 124)⟩,⟨⟨Z360,(R (R Z4867 u63 63) u127 127),Z360,Z360⟩,⟨(R u84 Z1240 84),(R (R Z6832 u44 44) u108 108),(R u84 Z1240 84),(R u84 Z1240 84)⟩,Z2043,Z2874⟩,⟨⟨Z531,Z5129,Z531,Z531⟩,⟨Z1416,(R (R Z7313 u44 44) u108 108),Z1416,Z1416⟩,Z2235,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R (R Z5498 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1657 u80 80),Z7643,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2530 49)⟩,⟨⟨Z281,(R (R Z4749 u62 62) u126 126),Z281,Z281⟩,⟨Z1145,(R (R Z5737 u63 63) u127 127),Z1145,Z1145⟩,Z1924,Z2770⟩,⟨⟨Z402,(R (R Z4936 u63 63) u127 127),Z402,Z402⟩,⟨(R Z1304 u81 81),(R (R Z6910 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u103 Z2064 103),(R u49 Z2895 49)⟩,⟨⟨Z556,(R (R Z5163 u62 62) u126 126),Z556,Z556⟩,⟨Z1451,(R (R Z7406 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2315 109),Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1023 84),(R (R Z5549 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1761 u97 97),(R (R Z7672 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2586 49)⟩,⟨⟨Z297,(R (R Z4783 u63 63) u127 127),Z297,Z297⟩,⟨Z1191,(R (R Z5801 u63 63) u127 127),Z1191,Z1191⟩,Z1966,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z474,(R (R Z5027 u62 62) u126 126),Z474,Z474⟩,⟨Z1352,(R (R Z7070 u16 16) u80 80),Z1352,Z1352⟩,(R u109 Z2121 109),(R u124 Z2988 124)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5224,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R Z7433 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2362 109),Z3455⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,⟨(R u84 Z1041 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1821,(R (R Z7741 u44 44) u108 108),Z1821,Z1821⟩,Z2628⟩,⟨⟨Z334,(R (R Z4836 u62 62) u126 126),Z334,Z334⟩,⟨Z1216,(R (R Z6733 u16 16) u80 80),Z1216,Z1216⟩,(R u103 Z2013 103),Z2849⟩,⟨⟨Z500,Z5096,Z500,Z500⟩,⟨Z1383,(R (R Z7193 u16 16) u80 80),Z1383,Z1383⟩,Z2181,(R u124 Z3083 124)⟩,⟨⟨Z714,(R (R Z5284 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2457 u16 16) u44 44),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5455,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1628,(R (R Z7571 u44 44) u108 108),Z1628,Z1628⟩,(R u113 Z2508 113)⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1124,(R (R Z5697 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1867,(R (R Z7822 u44 44) u108 108),Z1867,Z1867⟩,(R u49 Z2682 49)⟩,⟨⟨Z369,(R (R Z4887 u62 62) u126 126),Z369,Z369⟩,⟨(R u84 Z1244 84),(R (R Z6849 u44 44) u108 108),(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2047,Z2880⟩,⟨⟨Z541,Z5141,Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z7343,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R Z2239 u108 108),Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),Z5517,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1735 u33 33),Z7648,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2550 113)⟩,⟨⟨Z285,Z4756,Z285,Z285⟩,⟨Z1154,(R (R Z5748 u62 62) u126 126),Z1154,Z1154⟩,Z1940,Z2779⟩,⟨⟨(R u1 Z408 1),(R (R Z4965 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z6934 u16 16) u80 80),Z1327,Z1327⟩,Z2069,(R u113 Z2933 113)⟩,⟨⟨Z560,(R (R Z5177 u63 63) u127 127),Z560,Z560⟩,⟨(R u124 Z1455 124),(R (R Z7413 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1027 84),Z5568,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1773,Z7678,Z1773,Z1773⟩,(R u49 Z2590 49)⟩,⟨⟨Z303,Z4803,Z303,Z303⟩,⟨Z1197,(R (R Z5841 u62 62) u126 126),Z1197,Z1197⟩,Z1971,Z2820⟩,⟨⟨Z478,(R (R Z5046 u63 63) u127 127),Z478,Z478⟩,⟨Z1356,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1356,Z1356⟩,Z2136,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z605,(R (R Z5245 u62 62) u126 126),Z605,Z605⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u45 Z2383 45),Z3462⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3793,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1076 93),Z5621,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R (R Z7751 u44 44) u108 108),Z1828,Z1828⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u103 Z341 103),Z4844,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1228 84),(R (R Z6783 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u103 Z2021 103),Z2853⟩,⟨⟨Z504,Z5102,Z504,Z504⟩,⟨Z1401,(R (R Z7198 u16 16) u80 80),Z1401,Z1401⟩,(R Z2185 u108 108),(R u124 Z3091 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5302 u63 63) u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2461 u16 16) u44 44),Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z5427,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2484 u80 80) u108 108)⟩,⟨⟨(R u84 Z186 84),Z3800,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1091 u81 81),(R (R Z5648 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1840 u44 44),(R (R Z7777 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u124 Z2662 124)⟩,⟨⟨(R u103 Z346 103),Z4854,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1233 84),Z6796,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u103 Z2026 103),Z2860⟩,⟨⟨Z509,(R (R Z5113 u62 62) u126 126),Z509,Z509⟩,⟨Z1407,Z7266,Z1407,Z1407⟩,(R Z2210 u44 44),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z923 84),(R (R Z5471 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1641,(R (R Z7590 u44 44) u108 108),Z1641,Z1641⟩,Z2522⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨Z1135,Z5713,Z1135,Z1135⟩,⟨(R (R Z1894 u33 33) u39 39),Z7833,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z378 u16 16),(R (R Z4900 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),(R (R Z6866 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u103 Z2057 103),Z2887⟩,⟨⟨Z546,Z5150,Z546,Z546⟩,⟨(R u84 Z1444 84),(R (R Z7378 u44 44) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2299 45),Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R (R Z5531 u63 63) u127 127),Z979,Z979⟩,⟨Z1753,Z7662,Z1753,Z1753⟩,(R u113 Z2556 113)⟩,⟨⟨Z290,Z4769,Z290,Z290⟩,⟨Z1170,(R (R Z5760 u63 63) u127 127),Z1170,Z1170⟩,Z1950,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z5001 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z6941 u16 16) u80 80),Z1343,Z1343⟩,Z2076,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z565,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z7425 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2334 45),Z3430⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R u84 Z1034 84),(R (R Z5582 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1798 103),(R (R Z7690 u44 44) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z323 u39 39),Z4816,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1203,(R (R Z5859 u63 63) u127 127),Z1203,Z1203⟩,Z1976,Z2840⟩,⟨⟨Z491,Z5064,Z491,Z491⟩,⟨Z1363,(R (R Z7130 u44 44) u108 108),Z1363,Z1363⟩,(R Z2160 u44 44),(R u124 Z3033 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5257 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2412 109),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5436,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2490 49)⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R Z5662 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1851,(R (R Z7799 u44 44) u108 108),Z1851,Z1851⟩,(R u124 Z2668 124)⟩,⟨⟨Z356,Z4859,Z356,Z356⟩,⟨Z1237,Z6819,Z1237,Z1237⟩,Z2030,Z2868⟩,⟨⟨Z518,Z5123,Z518,Z518⟩,⟨Z1411,(R (R Z7299 u16 16) u80 80),Z1411,Z1411⟩,Z2230,Z3284⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R (R Z5492 u62 62) u126 126),Z927,Z927⟩,⟨Z1654,Z7635,Z1654,Z1654⟩,(R u49 Z2526 49)⟩,⟨⟨Z275,Z4738,Z275,Z275⟩,⟨Z1142,(R (R Z5724 u63 63) u127 127),Z1142,Z1142⟩,(R u109 (R u103 Z1911 103) 109),(R Z2759 u62 62)⟩,⟨⟨Z392,(R (R Z4919 u62 62) u126 126),Z392,Z392⟩,⟨(R u93 Z1287 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u103 Z2061 103),Z2891⟩,⟨⟨Z551,Z5158,Z551,Z551⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),(R (R Z5540 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1758,(R (R Z7669 u44 44) u108 108),Z1758,Z1758⟩,(R u49 Z2576 49)⟩,⟨⟨Z294,Z4774,Z294,Z294⟩,⟨Z1177,(R (R Z5784 u62 62) u126 126),Z1177,Z1177⟩,Z1962,(R Z2810 u39 39)⟩,⟨⟨Z463,(R (R Z5011 u63 63) u127 127),Z463,Z463⟩,⟨Z1348,(R (R Z7009 u44 44) u108 108),Z1348,Z1348⟩,(R u109 Z2110 109),(R u124 Z2976 124)⟩,⟨⟨Z579,Z5218,Z579,Z579⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7429 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u109 Z2357 109),Z3451⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3761,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1038 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1815 u97 97),(R (R Z7712 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2616 113)⟩,⟨⟨Z331,Z4827,Z331,Z331⟩,⟨Z1210,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1210,Z1210⟩,(R u103 Z2008 103),Z2845⟩,⟨⟨Z497,Z5089,Z497,Z497⟩,⟨Z1380,(R (R Z7155 u44 44) u108 108),Z1380,Z1380⟩,Z2172,(R u124 Z3079 124)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5275 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2435,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3582,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z776 u77 77),Z5448,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1606,Z7522,Z1606,Z1606⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,(R (R Z5691 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1860,(R (R Z7818 u44 44) u108 108),Z1860,Z1860⟩,(R u84 Z2673 84)⟩,⟨⟨Z363,Z4872,Z363,Z363⟩,⟨Z1241,Z6834,Z1241,Z1241⟩,Z2044,Z2875⟩,⟨⟨Z535,(R (R Z5136 u62 62) u126 126),Z535,Z535⟩,⟨Z1419,(R (R Z7325 u44 44) u108 108),Z1419,Z1419⟩,(R Z2236 u108 108),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z5504 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1658 u80 80),(R (R Z7645 u44 44) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2531 49)⟩,⟨⟨Z282,(R (R Z4750 u63 63) u127 127),Z282,Z282⟩,⟨Z1146,(R (R Z5741 u62 62) u126 126),Z1146,Z1146⟩,Z1925,Z2772⟩,⟨⟨(R Z403 u80 80),Z4955,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z6912,Z1307,Z1307⟩,(R u103 Z2065 103),(R u113 Z2921 113)⟩,⟨⟨Z557,(R (R Z5164 u63 63) u127 127),Z557,Z557⟩,⟨(R u124 Z1452 124),(R (R Z7408 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2318 109),Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1024 84),Z5555,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1762 u97 97),Z7673,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2587 49)⟩,⟨⟨Z298,Z4799,Z298,Z298⟩,⟨Z1193,(R (R Z5812 u62 62) u126 126),Z1193,Z1193⟩,Z1967,(R u103 Z2816 103)⟩,⟨⟨Z475,(R (R Z5028 u63 63) u127 127),Z475,Z475⟩,⟨Z1353,(R (R Z7071 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2122 109),(R Z2997 u126 126)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5231,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2364 109),Z3456⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3771,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1042,Z5610,Z1042,Z1042⟩,⟨Z1822,Z7746,Z1822,Z1822⟩,(R Z2649 u60 60)⟩,⟨⟨(R u103 Z335 103),(R (R Z4837 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1217,Z6756,Z1217,Z1217⟩,(R u103 Z2015 103),Z2850⟩,⟨⟨Z501,Z5098,Z501,Z501⟩,⟨Z1395,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1395,Z1395⟩,Z2182,(R u124 Z3085 124)⟩,⟨⟨Z715,(R (R Z5296 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2458 u16 16) u44 44),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5460,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1629 u16 16),Z7577,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2511 113)⟩,⟨⟨Z249,Z3857,Z249,Z249⟩,⟨Z1125,(R (R Z5703 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z1868 u108 108),(R (R Z7823 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2708 113)⟩,⟨⟨Z372,(R (R Z4888 u63 63) u127 127),Z372,Z372⟩,⟨(R u84 Z1245 84),(R (R Z6856 u44 44) u108 108),(R u84 Z1245 84),(R u84 Z1245 84)⟩,Z2048,Z2881⟩,⟨⟨Z542,Z5142,Z542,Z542⟩,⟨Z1440,(R (R Z7346 u44 44) u108 108),Z1440,Z1440⟩,(R Z2240 u108 108),Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z968 84),(R (R Z5520 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1749,Z7651,Z1749,Z1749⟩,(R u113 Z2551 113)⟩,⟨⟨Z286,Z4757,Z286,Z286⟩,⟨Z1155,(R (R Z5749 u63 63) u127 127),Z1155,Z1155⟩,Z1943,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4978 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R (R Z6935 u16 16) u80 80),Z1328,Z1328⟩,Z2071,(R u113 Z2934 113)⟩,⟨⟨Z561,(R (R Z5181 u62 62) u126 126),Z561,Z561⟩,⟨(R u84 Z1456 84),(R (R Z7415 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2329,Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1028 84),(R (R Z5570 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7681,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u49 Z2591 49)⟩,⟨⟨Z306,Z4809,Z306,Z306⟩,⟨Z1198,(R (R Z5842 u63 63) u127 127),Z1198,Z1198⟩,Z1972,(R u103 Z2823 103)⟩,⟨⟨Z483,(R (R Z5052 u62 62) u126 126),Z483,Z483⟩,⟨Z1357,(R (R Z7088 u44 44) u108 108),Z1357,Z1357⟩,Z2156,(R Z3023 u60 60)⟩,⟨⟨(R Z612 u80 80),(R (R Z5246 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R (R Z7439 u16 16) u80 80),Z1500,Z1500⟩,(R u45 Z2386 45),Z3463⟩⟩,⟨⟨⟨Z182,Z3794,Z182,Z182⟩,⟨(R u93 Z1077 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R Z7752 u44 44) u108 108),Z1830,Z1830⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4847 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1229,(R (R Z6784 u16 16) u80 80),Z1229,Z1229⟩,(R u103 Z2022 103),Z2855⟩,⟨⟨Z505,Z5103,Z505,Z505⟩,⟨Z1402,Z7233,Z1402,Z1402⟩,(R Z2186 u108 108),(R u124 Z3096 124)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5308 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z7463 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2469,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3542,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5429 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2485 u80 80)⟩,⟨⟨(R u84 Z187 84),Z3810,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,(R (R Z5649 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1841,(R (R Z7781 u44 44) u108 108),Z1841,Z1841⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z347,Z4855,Z347,Z347⟩,⟨(R u84 Z1234 84),(R (R Z6799 u44 44) u108 108),(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u103 Z2027 103),Z2864⟩,⟨⟨Z510,(R (R Z5114 u63 63) u127 127),Z510,Z510⟩,⟨Z1408,(R (R Z7272 u44 44) u108 108),Z1408,Z1408⟩,(R Z2211 u44 44),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z924 84),Z5477,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1643,(R (R Z7605 u44 44) u108 108),Z1643,Z1643⟩,(R u49 Z2523 49)⟩,⟨⟨Z264,Z3881,Z264,Z264⟩,⟨Z1136,(R (R Z5715 u62 62) u126 126),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7836,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1266 29),(R (R Z6867 u44 44) u108 108),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u103 Z2058 103),Z2888⟩,⟨⟨Z547,Z5153,Z547,Z547⟩,⟨Z1445,(R (R Z7380 u44 44) u108 108),Z1445,Z1445⟩,(R u45 Z2302 45),Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z5533,Z980,Z980⟩,⟨Z1754,Z7666,Z1754,Z1754⟩,(R u113 Z2557 113)⟩,⟨⟨Z291,Z4770,Z291,Z291⟩,⟨Z1171,(R (R Z5772 u62 62) u126 126),Z1171,Z1171⟩,Z1951,Z2787⟩,⟨⟨(R Z455 u77 77),Z5005,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1344,(R (R Z6945 u16 16) u80 80),Z1344,Z1344⟩,Z2082,(R Z2970 u60 60)⟩,⟨⟨Z567,Z5208,Z567,Z567⟩,⟨(R u29 Z1469 29),(R (R Z7426 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2336 45),Z3434⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1800,Z7692,Z1800,Z1800⟩,(R u113 Z2613 113)⟩,⟨⟨Z328,Z4822,Z328,Z328⟩,⟨Z1204,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z1204,Z1204⟩,(R u103 Z2004 103),Z2841⟩,⟨⟨Z492,(R (R Z5071 u62 62) u126 126),Z492,Z492⟩,⟨Z1368,(R (R Z7138 u44 44) u108 108),Z1368,Z1368⟩,(R Z2162 u44 44),(R u124 Z3034 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5264,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z5441 u62 62) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2491 49)⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R (R Z5670 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1854,(R (R Z7800 u44 44) u108 108),Z1854,Z1854⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z357,Z4864,Z357,Z357⟩,⟨(R u84 Z1238 84),Z6820,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2041,Z2871⟩,⟨⟨Z519,(R (R Z5125 u62 62) u126 126),Z519,Z519⟩,⟨Z1413,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1413,Z1413⟩,Z2231,(R (R (R Z3286 u60 60) u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R (R Z5493 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1655 u80 80),(R (R Z7636 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49)⟩,⟨⟨Z276,Z4739,Z276,Z276⟩,⟨Z1143,Z5734,Z1143,Z1143⟩,(R u109 (R u103 Z1912 103) 109),Z2763⟩,⟨⟨(R Z400 u80 80),(R (R Z4920 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u103 Z2062 103),Z2892⟩,⟨⟨Z554,Z5159,Z554,Z554⟩,⟨(R u124 Z1449 124),(R (R Z7403 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2313 109),Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1759 u97 97),(R (R Z7670 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2578 49)⟩,⟨⟨Z295,Z4775,Z295,Z295⟩,⟨Z1186,(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),Z1186,Z1186⟩,Z1964,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z471,Z5014,Z471,Z471⟩,⟨Z1350,(R (R Z7017 u44 44) u108 108),Z1350,Z1350⟩,(R u109 Z2115 109),(R u124 Z2986 124)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5220 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z7430 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2359 109),Z3452⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,⟨(R u84 Z1039 84),Z5601,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,(R (R Z7734 u44 44) u108 108),Z1818,Z1818⟩,(R u113 Z2617 113)⟩,⟨⟨Z332,Z4829,Z332,Z332⟩,⟨Z1211,(R (R Z6716 u16 16) u80 80),Z1211,Z1211⟩,(R u103 Z2009 103),Z2846⟩,⟨⟨Z498,Z5090,Z498,Z498⟩,⟨Z1381,(R (R Z7156 u44 44) u108 108),Z1381,Z1381⟩,Z2179,(R u124 Z3080 124)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5276 u63 63) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z7452 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2449,Z3498⟩⟩⟩,⟨⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z883,(R (R Z5452 u62 62) u126 126),Z883,Z883⟩,⟨Z1624,(R (R Z7524 u44 44) u108 108),Z1624,Z1624⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,(R (R Z5692 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z1865 u108 108),(R (R Z7819 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z365,(R (R Z4874 u62 62) u126 126),Z365,Z365⟩,⟨Z1242,Z6840,Z1242,Z1242⟩,Z2045,Z2877⟩,⟨⟨Z537,(R (R Z5137 u63 63) u127 127),Z537,Z537⟩,⟨Z1425,(R (R Z7336 u44 44) u108 108),Z1425,Z1425⟩,(R Z2237 u108 108),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5505 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1712,Z7646,Z1712,Z1712⟩,(R u49 Z2532 49)⟩,⟨⟨Z283,Z4751,Z283,Z283⟩,⟨Z1147,(R (R Z5742 u63 63) u127 127),Z1147,Z1147⟩,Z1936,Z2773⟩,⟨⟨(R Z404 u80 80),Z4962,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,(R (R Z6925 u44 44) u108 108),Z1321,Z1321⟩,(R u103 Z2066 103),(R u113 Z2927 113)⟩,⟨⟨Z558,Z5174,Z558,Z558⟩,⟨(R u84 Z1453 84),(R (R Z7411 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2319 109),Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R (R Z5557 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1763 u97 97),Z7674,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2588 49)⟩,⟨⟨Z299,Z4800,Z299,Z299⟩,⟨Z1195,(R (R Z5813 u63 63) u127 127),Z1195,Z1195⟩,Z1968,Z2817⟩,⟨⟨Z476,(R (R Z5040 u62 62) u126 126),Z476,Z476⟩,⟨Z1354,(R (R Z7072 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2128 109),Z2999⟩,⟨⟨Z593,(R (R Z5233 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1490 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2381 u126 126),Z3458⟩⟩,⟨⟨⟨Z178,Z3773,Z178,Z178⟩,⟨(R u29 Z1044 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z7748 u44 44) u108 108),Z1824,Z1824⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R u103 Z336 103),Z4838,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1221,(R (R Z6757 u44 44) u108 108),Z1221,Z1221⟩,(R u103 Z2016 103),Z2851⟩,⟨⟨Z502,(R (R Z5100 u62 62) u126 126),Z502,Z502⟩,⟨Z1396,(R (R Z7196 u16 16) u80 80),Z1396,Z1396⟩,(R Z2183 u108 108),(R u124 Z3087 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5297 u63 63) u127 127),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z7460 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R Z2459 u16 16),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),(R (R Z5462 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1630 u16 16),Z7578,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2512 113)⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1128,(R (R Z5704 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z1869 u108 108),(R (R Z7824 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z374 u16 16),(R (R Z4892 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1246 84),(R (R Z6863 u44 44) u108 108),(R u84 Z1246 84),(R u84 Z1246 84)⟩,Z2049,Z2883⟩,⟨⟨Z543,(R (R Z5146 u62 62) u126 126),Z543,Z543⟩,⟨(R u84 Z1441 84),(R (R Z7355 u44 44) u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2241,Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z969 84),Z5526,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1750,(R (R Z7653 u44 44) u108 108),Z1750,Z1750⟩,(R u113 Z2553 113)⟩,⟨⟨Z287,Z4758,Z287,Z287⟩,⟨Z1158,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z1158,Z1158⟩,Z1946,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R (R Z6936 u16 16) u80 80),Z1335,Z1335⟩,Z2072,(R u113 Z2939 113)⟩,⟨⟨Z562,(R (R Z5182 u63 63) u127 127),Z562,Z562⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2330 45),Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7684,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2603 113)⟩,⟨⟨Z308,(R (R Z4811 u62 62) u126 126),Z308,Z308⟩,⟨Z1199,(R (R Z5848 u62 62) u126 126),Z1199,Z1199⟩,Z1973,(R u103 Z2829 103)⟩,⟨⟨Z486,(R (R Z5053 u63 63) u127 127),Z486,Z486⟩,⟨Z1358,(R (R Z7100 u44 44) u108 108),Z1358,Z1358⟩,(R Z2157 u44 44),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5247,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2395 45),Z3464⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3795,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z7753 u44 44) u108 108),Z1831,Z1831⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z343,(R (R Z4848 u63 63) u127 127),Z343,Z343⟩,⟨Z1230,(R (R Z6785 u16 16) u80 80),Z1230,Z1230⟩,(R u103 Z2023 103),Z2856⟩,⟨⟨Z506,Z5104,Z506,Z506⟩,⟨Z1403,(R (R Z7250 u44 44) u108 108),Z1403,Z1403⟩,(R Z2188 u108 108),(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z722 u77 77),(R (R Z5309 u63 63) u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1556 29),(R (R Z7464 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2475,Z3533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28144 ok28144)
