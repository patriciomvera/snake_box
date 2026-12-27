import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s40202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186097745982) (lf 891820488761327684) (lf 57349)) (node (lf 972878684850667656) (lf 954870334661230632) (lf 9445777908613570691140) (lf 972878684850667656)) (node (lf 106115288719513) (lf 783709903146827800) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 11543756844) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9740061028098481635332) (lf 3162407) (lf 7305793433487435923464) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 900827140072210486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 94568469331996) (lf 680003) (lf 680003)) (node (lf 17248821465) (lf 7896071254737473241142) (lf 17248821465) (lf 17248821465))) (node (node (lf 1215997190170861574) (lf 3277145) (lf 134150351650836) (lf 1215997190170861574)) (node (lf 3020251149) (lf 756688309945958424) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906121) (lf 7084333437505344225310) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 8855446078252865290324) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957683957892) (lf 1179683) (lf 127556637229126) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 95667176325166) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 8264961092519480180776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 738675560972320788) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1044953871208480856) (lf 1335443)) (node (lf 990878240020267148) (lf 864785690750451747) (lf 9445804941206451241048) (lf 990878240020267148)) (node (lf 516123) (lf 7822284261949826400280) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 8265006131814288850990) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111941) (lf 3375413) (lf 9445777875628221857800) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 107215269642304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954873085387358340) (lf 819740899189112860) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925351) (lf 123157516910646) (lf 1925351) (lf 1925351))) (node (node (lf 11745353871) (lf 3195235) (lf 101165136543766) (lf 11745353871)) (node (lf 3154468879) (lf 864776900026302492) (lf 3154468879) (lf 3154468879)) (node (lf 1958091) (lf 8855256897381701435422) (lf 1958091) (lf 1958091)) (node (lf 132506789159081) (lf 698134917183275016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118207768879251) (lf 10939990040) (lf 135255768875116) (lf 118207768879251)) (node (lf 1098979476296319124) (lf 12886081600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426915254343) (lf 1008898683964227624) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 891797948437413910) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 8707529810309797806088) (lf 11074084997)) (node (lf 303139) (lf 819750800632234030) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 117657945423896) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 8265105211006091182126) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3522881) (lf 8707754992490189996044) (lf 11476770955)) (node (lf 57728185999397) (lf 8456339523) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 1080949679992700956) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 116561118134336) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3244399) (lf 101166076067876) (lf 1220629)) (node (lf 1071961176664260750) (lf 86871083302942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974497) (lf 86869874933790) (lf 1974497) (lf 1974497)) (node (lf 1941613) (lf 1153006725885853704) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 954870333855924252) (lf 9445624768634053771300) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 131951060041840) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 810742499382820908) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 15570526312) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 135249057988616) (lf 4764852231)) (node (lf 99517413531813) (lf 11678277678) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 86871887822876) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 7896107282434980642868) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3440973) (lf 8707836058382994440206) (lf 95118293049483)) (node (lf 828755251310133384) (lf 1080987068958376032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 6346436652957855711262) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 123158724870216) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3383707) (lf 107764488110136) (lf 117108525670547)) (node (lf 1369155863667114024) (lf 900814493138354220) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8929188018558074372242) (lf 774711499985092648) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 1153006726154289164) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 86866519416862) (lf 9445804913718660546598) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 8264852997332330070040) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 8855337969871575646252) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805928259798) (lf 1107975678689460260) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1106053) (lf 70927023743041) (lf 1062957274601717828) (lf 1106053)) (node (lf 253979) (lf 1080971124227833896) (lf 8781623065464292442182) (lf 253979)) (node (lf 101716973658265) (lf 783709906502271000) (lf 101716973658265) (lf 101716973658265)) (node (lf 977398781112287384) (lf 8855247898978539700270) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9740205152083657170950) (lf 3309863) (lf 9445615746041636225032) (lf 9740205152083657170950)) (node (lf 96218610196615) (lf 12214362166) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 7895990175650529263644) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 864791192469504054) (lf 827459) (lf 827459))) (node (node (lf 87420906365063) (lf 3440987) (lf 7969732111551181389844) (lf 87420906365063)) (node (lf 59926403915789) (lf 819738704729260056) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 7895990176750040891422) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1080980467258097748) (lf 1908841) (lf 1908841))) (node (node (lf 17044108140551) (lf 10939924606) (lf 140750776959046) (lf 17044108140551)) (node (lf 93091568025198314593222676) (lf 12080775220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 864783495888109608) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211049) (lf 891797948303196180) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1071984265065775208) (lf 872488965)) (node (lf 1302559) (lf 94568939356204) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 105563317338136) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7896107279136445759534) (lf 1827019) (lf 1827019))) (node (node (lf 110512261243017) (lf 3424567) (lf 81373255860236) (lf 110512261243017)) (node (lf 22542605918217) (lf 13423108168) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 12214845494) (lf 1990891) (lf 1990891))) (node (node (lf 9731956873) (lf 3178857) (lf 127553416003606) (lf 9731956873)) (node (lf 7449468943) (lf 10470162460) (lf 7449468943) (lf 7449468943)) (node (lf 1630351) (lf 7896071241543333707806) (lf 1630351) (lf 1630351)) (node (lf 1049465172316979368) (lf 10402988040) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834823) (lf 107212585287704) (lf 135256305746036) (lf 100615582834823)) (node (lf 65424767508531) (lf 13422952520) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 7084333445201925619756) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 1098963531296833558) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 7305586267904576503816) (lf 13221601413)) (node (lf 1351843) (lf 900827139535339566) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1080947481909264408) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 123156980039726) (lf 1810645) (lf 1810645))) (node (node (lf 13624500363) (lf 3227973) (lf 82472901722126) (lf 13624500363)) (node (lf 7046766601) (lf 1008922871206674499) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 8265096193911231774748) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304034852) (lf 117660629778496) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 29139004497941) (lf 3482023) (lf 127554355527716) (lf 29139004497941)) (node (lf 4362461229) (lf 864783497096069160) (lf 4362461229) (lf 4362461229)) (node (lf 16174882961) (lf 8855401012569777553438) (lf 16174882961) (lf 16174882961)) (node (lf 13429734148749317144620) (lf 10403020812) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1253401) (lf 10469531676) (lf 9445705833427346587684) (lf 1253401)) (node (lf 135802102669479) (lf 6420169582758764707864) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 7896026213243641315372) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547861) (lf 17180917787) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 7969732104954111623176) (lf 9597689991)) (node (lf 99517413499013) (lf 107214061682734) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575993) (lf 7084306414808068325404) (lf 8657575993) (lf 8657575993)) (node (lf 1843297) (lf 98964502839348) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3375445) (lf 8781695092272004923406) (lf 95118293049477)) (node (lf 1044936279962452104) (lf 15033983072) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906183) (lf 92369580261406) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 963886874261880908) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525703317) (lf 3539327) (lf 129754720993336) (lf 117108525703317)) (node (lf 92487031301390908245950482) (lf 1080958478233501740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 6715398561528040243240) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 738675560569667598) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119307280507029) (lf 10603749406) (lf 8560262128882793775160) (lf 119307280507029)) (node (lf 35737953558553) (lf 7379454317788934766616) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 963864884029259820) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805122822326) (lf 891803996086911014) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 1153029267149291588) (lf 1597573)) (node (lf 1269899) (lf 107213659029544) (lf 9076843028238220197958) (lf 1269899)) (node (lf 833265998702641304) (lf 810731504266543128) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 7822239238048180518958) (lf 761939) (lf 761939))) (node (node (lf 110510650499207) (lf 3244331) (lf 9445624753240890982408) (lf 110510650499207)) (node (lf 127004935774343) (lf 900827140743299136) (lf 127004935774343) (lf 127004935774343)) (node (lf 55531042086981) (lf 6715425576528734748700) (lf 55531042086981) (lf 55531042086981)) (node (lf 876611) (lf 100064014467126) (lf 876611) (lf 876611))) (node (node (lf 10671497359) (lf 3375457) (lf 7969822183543728963604) (lf 10671497359)) (node (lf 130303739125901) (lf 10201727000) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 810734799445983262) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1008923972731666518) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 30238650327059) (lf 783709901133471768) (lf 134154915053656) (lf 30238650327059)) (node (lf 134702322573477) (lf 954863186225037366) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 11274911784) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657969257) (lf 1071941933398343700) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1099008061853302892) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 1080958479508570156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 963853888912982040) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 954858784151928878) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 127552744914956) (lf 7379454317793297612932)) (node (lf 7046766631) (lf 116553870311491) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 7896071240443822080028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 963875879145537600) (lf 1990819) (lf 1990819))) (node (node (lf 5570224147) (lf 3309929) (lf 135249997512726) (lf 5570224147)) (node (lf 96218744414351) (lf 783713206245113886) (lf 96218744414351) (lf 96218744414351)) (node (lf 13624729743) (lf 864777998329970718) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 882790748243132424) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 7969741127546529169444) (lf 118208171532435)) (node (lf 65424633258007) (lf 1179724) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 8855220876281263800364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 12349300792) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 91268592222216) (lf 7231862348606289805445)) (node (lf 1351717) (lf 107214061273134) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 6420178592157042720796) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 11677974574) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932939) (lf 3162439) (lf 127552879132686) (lf 42333143932939)) (node (lf 128104447402149) (lf 14228676692) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 117658213859356) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 131954281152576) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509573) (lf 3309941) (lf 101166210285606) (lf 46731190509573)) (node (lf 7583834159) (lf 963862688898400296) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 1008893186406088734) (lf 5839167571) (lf 5839167571)) (node (lf 16175177963) (lf 882790748511567884) (lf 16175177963) (lf 16175177963))) (node (node (lf 31337759301641) (lf 107212853723164) (lf 8560118003799113007142) (lf 31337759301641)) (node (lf 135801968320663) (lf 7895909108658213191704) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 864785691555921964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 828752501791981604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 6789149491433807593480) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 107214463926324) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 756690507761254428) (lf 140750441922744) (lf 140750441922744)) (node (lf 12987084341976450695256) (lf 117659824472116) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 774704907479523466) (lf 3539285) (lf 91269397528596) (lf 774704907479523466)) (node (lf 11745468587) (lf 16107044931) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 6715389548831227346974) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 14362001484) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626117) (lf 107212853870620) (lf 108864805060676) (lf 99516339626117)) (node (lf 12282388627) (lf 819750799357165614) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 8855220874082240544808) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503521126143666995246) (lf 891797947900542990) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094446217) (lf 774711505823563816) (lf 7969885260326791331908) (lf 101715094446217)) (node (lf 31339638497305) (lf 6641602569237720039448) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792317210438467608) (lf 7896161321232462676012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248919773) (lf 1071947981182058534) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1071965573368102982) (lf 1597575)) (node (lf 10478164998020038606860) (lf 878297596391964716) (lf 9076843038133824847960) (lf 10478164998020038606860)) (node (lf 499763) (lf 8855256894083166552088) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 819750798149206062) (lf 1007711) (lf 1007711))) (node (node (lf 84122371432581) (lf 3211569) (lf 9076770936559321677832) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 12886237248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 8264952078723155656732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8265105215404137693238) (lf 1925349) (lf 1925349))) (node (node (lf 11745222795) (lf 3490145) (lf 8707836061681529323540) (lf 11745222795)) (node (lf 129753983303820) (lf 774704907478728732) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124504285601153036) (lf 7084369466302363254814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789404841) (lf 131956428636256) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84023517438318590189256710) (lf 89620398833688) (lf 130857453863016) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 900825488254632000) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 8855401018067335692328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 10067337238) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 6124958618387998687240) (lf 4630683653)) (node (lf 999886538786652302) (lf 11543273516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 7896161310237346398232) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8265096203806836424750) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3350935) (lf 7305649320498383061004) (lf 1006739467)) (node (lf 3825541157) (lf 123158389325900) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 864776898818342940) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 105561572606016) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3244397) (lf 9445624760937472376854) (lf 12013723795)) (node (lf 131403384938639) (lf 86871082893342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 900806795349000222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906726091) (lf 1062934733338279944) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 819740898585133084) (lf 7969822192339821985828) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 116557897252948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 810742496027377708) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 13288128539) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 118756383326216) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 1080959575597105187) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 7822131141761518780444) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 7896071253637961613364) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887652997285959254020) (lf 3293511) (lf 8560036925811680657422) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 14362001475) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 1008892086894460956) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 13422395464) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3187075) (lf 127554489745446) (lf 86321931657363)) (node (lf 7583834153) (lf 783720902826508332) (lf 7583834153) (lf 7583834153)) (node (lf 14295916691) (lf 6420241649148895789096) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 1062934733606715404) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945329673) (lf 864780749256523806) (lf 8781623047872106397734) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 6346391613663047041048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 105564659515436) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 1044925283906158628) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 8707610875103090622472) (lf 13355901063)) (node (lf 1368103) (lf 13087703092) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7084324429206577840156) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 1080962875072053300) (lf 15101321433) (lf 15101321433))) (node (node (lf 25840603750411) (lf 3490135) (lf 118757188632596) (lf 25840603750411)) (node (lf 15772016811) (lf 1032259) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 94568603549726) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 16107044940) (lf 15638257863) (lf 15638257863))) (node (node (lf 6641530511650192507012) (lf 107213927612460) (lf 134153572876356) (lf 6641530511650192507012)) (node (lf 31339638579221) (lf 954858788178526254) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 98967321215016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192058031) (lf 1071941932995690510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 819747494782369827) (lf 8781623064364780814404) (lf 828746454143238280)) (node (lf 106115288719541) (lf 7895981166252251250712) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 117659287601196) (lf 123709622509721) (lf 123709622509721)) (node (lf 17181802716) (lf 891813891691561016) (lf 17181802716) (lf 17181802716)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 972885277557686299) (lf 90117)) (node (lf 972878684850651272) (lf 1008898686447255592) (lf 9076870048736472842308) (lf 972878684850651272)) (node (lf 101717107875993) (lf 7895990173451506008088) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627905638600) (lf 810743595539005486) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9740205143286557491204) (lf 3211559) (lf 7969876220142187741192) (lf 9740205143286557491204)) (node (lf 88859811120682653817520134) (lf 954863182198366262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 6715398554930970476572) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 8265006136212335362102) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 87420906365067) (lf 3342681) (lf 135249863294996) (lf 87420906365067)) (node (lf 3020201997) (lf 774702708455473176) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 7379481342685233922078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 123159530176596) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309060) (lf 1335440) (lf 129755660517446) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 819754097892048948) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 100066832859176) (lf 134704470319253) (lf 134704470319253)) (node (lf 1974385) (lf 747682760227078164) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1071975468972752984) (lf 1597587)) (node (lf 120956816408724) (lf 878307491996762156) (lf 8781713156148537688168) (lf 120956816408724)) (node (lf 1007679) (lf 7896071238244798824472) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 8855301942174068244526) (lf 1810635) (lf 1810635))) (node (node (lf 92919001391241) (lf 3391797) (lf 8781713103371979554824) (lf 92919001391241)) (node (lf 1384489) (lf 954873085252239432) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 7822239228152575868956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 1008906380545622070) (lf 1990887) (lf 1990887))) (node (node (lf 6420178585566483398790) (lf 3228003) (lf 107762206408726) (lf 6420178585566483398790)) (node (lf 7449468971) (lf 900805697045331996) (lf 7449468971) (lf 7449468971)) (node (lf 1663119) (lf 100066161770526) (lf 1663119) (lf 1663119)) (node (lf 1080992019110461640) (lf 698136016694919176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87421443301511) (lf 10201096216) (lf 140753327095916) (lf 87421443301511)) (node (lf 1098977826827436180) (lf 105562780975168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 131952670539816) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952557) (lf 972862741730230294) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 9445399573259522048008) (lf 13221568645)) (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 963853891597418520) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8855401021365870575662) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3547567) (lf 8707836057283482812428) (lf 13624254603)) (node (lf 57727112224777) (lf 13087260748) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 10469605404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 954868682575216704) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496403) (lf 3285391) (lf 107763145932836) (lf 15944596496403)) (node (lf 1071961176664227982) (lf 774711504548495400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843345) (lf 8265096195010743402526) (lf 1843345) (lf 1843345)) (node (lf 62129722662989) (lf 698136016963354636) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7896026202252887867526) (lf 1008892084880957468) (lf 8560262117887677497380) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 1179774) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 7084369473998944649260) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724904574675183108148) (lf 15838961772) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 140746616209416) (lf 2617434119)) (node (lf 95119098552453) (lf 13087653934) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 711654511487467548) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 109963242962996) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720901) (lf 3457357) (lf 8781623034677966864398) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 15033172003) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564270279) (lf 6715371534432717832222) (lf 14564270279) (lf 14564270279)) (node (lf 7986815079) (lf 131954818023496) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 3408255) (lf 108863999754296) (lf 117110136283283)) (node (lf 1466419) (lf 94567664287788) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7895981175048344272936) (lf 1744981) (lf 1744981)) (node (lf 69826572574827) (lf 698139315632504846) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832560971784) (lf 954849988058832926) (lf 7969876246530466807864) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 8855148807692109463576) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106505241) (lf 109962706092076) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259766) (lf 1153011674963247140) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1138821) (lf 70927023611969) (lf 1071964473856475204) (lf 1138821)) (node (lf 1286299) (lf 11275624488) (lf 9076770970644182138950) (lf 1286299)) (node (lf 106115288604825) (lf 6715425574329711493144) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905540248) (lf 98967723868206) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205152083657170948) (lf 3326247) (lf 7969885227341442498568) (lf 9740205152083657170948)) (node (lf 127005338443943) (lf 13087719478) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 8855220867485170778140) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 109963377180726) (lf 942183) (lf 942183))) (node (node (lf 96216999387271) (lf 3473755) (lf 8560027921910960783380) (lf 96216999387271)) (node (lf 90673421238057828838834188) (lf 864774701003046936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 8855220868584682405918) (lf 1663115) (lf 1663115)) (node (lf 62129453998121) (lf 14228111444) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238650343447) (lf 13087408254) (lf 127557845188696) (lf 30238650343447)) (node (lf 101716973740197) (lf 98965711208500) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 7822320299542938452008) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657969263) (lf 972862741596012564) (lf 8657969263) (lf 8657969263)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1099005862830047336) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 107213927055404) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 864774699795087384) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 8855337970971087274030) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 3178809) (lf 90169349013516) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 13422362691) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 819740902544556060) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 8855337980866691924032) (lf 1925315) (lf 1925315))) (node (node (lf 9731940489) (lf 3211625) (lf 129752439291926) (lf 9731940489)) (node (lf 25841409253391) (lf 85771571675164) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958111) (lf 8265006123018195828766) (lf 1958111) (lf 1958111)) (node (lf 1080992019110232232) (lf 738675560167014408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118207768879239) (lf 711654507528044572) (lf 140753863966836) (lf 118207768879239)) (node (lf 31339772698647) (lf 109960827486280) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 783720898263105580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 11007123492) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 8707538817509052563464) (lf 11074183301)) (node (lf 1368227) (lf 95662612267043) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 10201579544) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 1008901982499110958) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 107761669537806) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 116558702215196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 963875881829974080) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190542357) (lf 3195253) (lf 129753378816036) (lf 46731190542357)) (node (lf 7583686701) (lf 900812294115098664) (lf 7583686701) (lf 7583686701)) (node (lf 16175079569) (lf 117658348077086) (lf 16175079569) (lf 16175079569)) (node (lf 110016382146554406048989228) (lf 738675560435449868) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13745439023113) (lf 13087506460) (lf 8707908128071660404772) (lf 13745439023113)) (node (lf 135802102669463) (lf 6715317487938654404632) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 8855256905078282829868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 17181139072) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 8560027915313891016712) (lf 10134560903)) (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601592) (lf 7895963154052764991516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010313305) (lf 8265096207105371308084) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 9445804900524521013262) (lf 6346382602072256233604)) (node (lf 1400875) (lf 123153758814275) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 756691607272882206) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 14227767372) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 107214463729699) (lf 130854232637496) (lf 99516071190661)) (node (lf 12282405043) (lf 11543904300) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 7379481348182792060968) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 747682759824424974) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715094462601) (lf 13087522846) (lf 8707836081472738623544) (lf 101715094462601)) (node (lf 31339772715033) (lf 8264898033328603856920) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287234073) (lf 1080958476085723180) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040507) (lf 972868789379727398) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 972886381565771846) (lf 1138823)) (node (lf 1286173) (lf 783720896249823267) (lf 9445777909713082318918) (lf 1286173)) (node (lf 864792845495894168) (lf 819738700165857304) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 7896026214343152943150) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3391789) (lf 8560262102494514708488) (lf 92919001325703)) (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 810733699934355484) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 8265096208204882935862) (lf 942147) (lf 942147))) (node (node (lf 11745239183) (lf 3408225) (lf 8560117993903508357140) (lf 11745239183)) (node (lf 130303739076749) (lf 83572548419608) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 8855247890182446678046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282128667113555558440) (lf 131955757547606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836371475) (lf 783715955561054232) (lf 135254426697816) (lf 47830836371475)) (node (lf 134702322573461) (lf 1080963975791640630) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 92367433072680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1098963531162615828) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 1099009161364930670) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 1080971124496269356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 1080947480969445400) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 1080959575597350958) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7379454317793767399558) (lf 3391803) (lf 129751768203276) (lf 7379454317793767399558)) (node (lf 31338833174537) (lf 116561319460940) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 8265006121918684200988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 1008911876090331200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3342697) (lf 140747555733526) (lf 10134659219)) (node (lf 131403384971431) (lf 819742003264143390) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681615) (lf 900806791993557022) (lf 16040681615) (lf 16040681615)) (node (lf 7449960523) (lf 891797947497889800) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782145171) (lf 878297595318222876) (lf 8560036937906308562980) (lf 118209782145171)) (node (lf 65424633159703) (lf 9664708684) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 95669054717996) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 13153894427) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 3277079) (lf 101164197019656) (lf 1105927)) (node (lf 29140078370853) (lf 963865983540641827) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 6715326497336932417564) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 100067638165556) (lf 8523620447) (lf 8523620447))) (node (node (lf 24740957888517) (lf 3211591) (lf 135249460641806) (lf 24740957888517)) (node (lf 101716168335497) (lf 116561319805012) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745221) (lf 963856090620674076) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 1080969472141819968) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3252619) (lf 107763280150566) (lf 46732801187861)) (node (lf 4362444841) (lf 1080956279210246184) (lf 4362444841) (lf 4362444841)) (node (lf 102158438002440724053245970) (lf 131951999451166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873069) (lf 891797947766325260) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346057) (lf 774708756708950046) (lf 7969885243834116915238) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 8855139800492854706200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 7822284272944942678060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 882795697320525860) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 7305658325498614562824) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 954862082686738484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 6420241642551826022428) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585337444088922204) (lf 963869284760207412) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 774704907278172292) (lf 3359063) (lf 101165002326036) (lf 774704907278172292)) (node (lf 11611234443) (lf 16107724912) (lf 11611234443) (lf 11611234443)) (node (lf 13490495625) (lf 7084324430306089467934) (lf 13490495625) (lf 13490495625)) (node (lf 6912794663) (lf 117656200593484) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670533) (lf 107212988088350) (lf 118760409858116) (lf 117108525670533)) (node (lf 16308953267) (lf 864786795630952494) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 95668786282536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194347) (lf 972862741193359374) (lf 16175194347) (lf 16175194347))) (node (node (lf 119307280490633) (lf 878296496611885096) (lf 8560181070686570725444) (lf 119307280490633)) (node (lf 35737953443865) (lf 6715389545532692463640) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509781) (lf 8855392013067104190508) (lf 123709622509781) (lf 123709622509781)) (node (lf 140753864851676) (lf 1098969578946330662) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1098987171132375110) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 810742494416699427) (lf 8781713147352444665944) (lf 85837127663780156267462668)) (node (lf 499739) (lf 100065759117336) (lf 499739) (lf 499739)) (node (lf 680011) (lf 864786791067549742) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3244337) (lf 9445705818034183798792) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 12885450816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 8855247889082935050268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 8855401025763917086774) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911367) (lf 3514795) (lf 8707908119275567382548) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 783712106733486108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 819741998700740638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 15033417824) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84023517546404981246148614) (lf 83567984533528) (lf 134155988795496) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 105562780565568) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 117659019165736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 738675561106538518) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 8559928836122088685576) (lf 4630814725)) (node (lf 999903581552459926) (lf 13087637548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 116558433779736) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8855392014166615818286) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885804043) (lf 3375425) (lf 7969732107153134878732) (lf 2885804043)) (node (lf 2751766537) (lf 1335372) (lf 2751766537) (lf 2751766537)) (node (lf 118210990497927) (lf 8855337961075482624028) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 7896161332227578953792) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3309933) (lf 9076770944255903072278) (lf 14161207443)) (node (lf 855780147877691534) (lf 954849992085504030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843401) (lf 954849988058906654) (lf 1843401) (lf 1843401)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 864776894858919964) (lf 8560118002699601379364) (lf 118209782145159)) (node (lf 101717107957927) (lf 14362476630) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 7822230229749414133804) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019665060905138) (lf 13288824902) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 127552476479496) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 1080959575597277230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 7895918118056491204636) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 8265006135112823734324) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 9445480641351349747726) (lf 9887797121270128132100)) (node (lf 128105521160357) (lf 14362894422) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512069) (lf 131951865233436) (lf 13490512069) (lf 13490512069)) (node (lf 16443547813) (lf 7896161336625625464904) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3219847) (lf 130853024677926) (lf 99516071190675)) (node (lf 1369129474180087848) (lf 810742500590780460) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309215443) (lf 6641602578033813061672) (lf 16309215443) (lf 16309215443)) (node (lf 16175177901) (lf 1071941932861472780) (lf 16175177901) (lf 16175177901))) (node (node (lf 48932092846101) (lf 878307491057238046) (lf 9445705834526858215462) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 6420178589958019465240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 864785694911365164) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798700558169410289718) (lf 1062939682415673380) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 9445480638052814864392) (lf 13356032135)) (node (lf 30239724216359) (lf 98966986276916) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 774704902915325980) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 12080627764) (lf 17248821471) (lf 17248821471))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 127553281785876) (lf 9961448981879698046982)) (node (lf 15771984011) (lf 1597566) (lf 15771984011) (lf 15771984011)) (node (lf 15638143177) (lf 774706005782396958) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 131949851967564) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822122132367603810436) (lf 95667175669795) (lf 135253084520516) (lf 7822122132367603810436)) (node (lf 64325255864371) (lf 963865987433283630) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530437) (lf 810740300359565352) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 1098963530759962638) (lf 16175194287) (lf 16175194287))) (node (node (lf 972861642219094152) (lf 819747502097350696) (lf 9445705851019532632132) (lf 972861642219094152)) (node (lf 101717107974313) (lf 94568200896536) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441666201) (lf 123156845821996) (lf 119311441666201) (lf 119311441666201)) (node (lf 16376496348) (lf 1044936279022436408) (lf 16376496348) (lf 16376496348)))))) (node (node (node (node (node (lf 90119) (lf 2105473) (lf 972885282054144068) (lf 90119)) (node (lf 1269787) (lf 1008913530189774888) (lf 8560262136579375169606) (lf 1269787)) (node (lf 106115288703145) (lf 8855220865286147522584) (lf 106115288703145) (lf 106115288703145)) (node (lf 8265118743802991411352) (lf 7822230230848925761582) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9740205152082650513412) (lf 3227943) (lf 8560172030501967134728) (lf 9740205152082650513412)) (node (lf 88859811120685952352403462) (lf 12214255651) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 783712102170083356) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 8855301946572114755638) (lf 843877) (lf 843877))) (node (node (lf 96216999387275) (lf 3359067) (lf 140747421515796) (lf 96216999387275)) (node (lf 7315234853) (lf 783709907710230552) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 783713201681711134) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1008922873220038740) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 1179715) (lf 134153707094086) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 864790094165835828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 8265006128515753967656) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 828747553519894548) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 1153040262265569368) (lf 7158066364012550996100)) (node (lf 120956816408716) (lf 900827139401121836) (lf 9003074085033454960744) (lf 120956816408716)) (node (lf 417835) (lf 8265006119719660945432) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 105564793733166) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3424565) (lf 9003074032256896827400) (lf 110511187435657)) (node (lf 2751782949) (lf 963880284506996808) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 7896026204447548293148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 131953610063926) (lf 1892547) (lf 1892547))) (node (node (lf 79724190736521) (lf 3309923) (lf 108861718052886) (lf 79724190736521)) (node (lf 3154436111) (lf 954848892573876252) (lf 3154436111) (lf 3154436111)) (node (lf 1827015) (lf 819742002056183838) (lf 1827015) (lf 1827015)) (node (lf 1080992019110461608) (lf 698139315229851656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 100615985504407) (lf 13087473688) (lf 135255903092846) (lf 100615985504407)) (node (lf 1098979476296204436) (lf 954873081829687368) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426915254295) (lf 11275321384) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952553) (lf 1044920335768289302) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 82472499068936) (lf 10000375941)) (node (lf 352291) (lf 878307492130979886) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 123155503644696) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 117659421818926) (lf 1843421) (lf 1843421))) (node (node (lf 11476787339) (lf 3178821) (lf 9445705820233207054348) (lf 11476787339)) (node (lf 3825541129) (lf 963886874261880899) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 85770363306012) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8265105220901695832128) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465171) (lf 3309935) (lf 108862657576996) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 783718703803252776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974417) (lf 116558836432926) (lf 1974417) (lf 1974417)) (node (lf 62129722466349) (lf 698139315498287116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900678) (lf 1080953531236483100) (lf 8707836070477622345764) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 5829873772398985314328) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 819749695282135084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 15973179502) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 6125057697579801018376) (lf 4764917767)) (node (lf 99517145063557) (lf 95665967710243) (lf 99517145063557) (lf 99517145063557)) (node (lf 864796144030826654) (lf 6346436651858344083484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038111) (lf 1080962874132234292) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743109) (lf 3490125) (lf 9445705821332718682126) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 15033720928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012103) (lf 7379454321087469649950) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 1080973870188331080) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 3441023) (lf 118759604551736) (lf 86321931657349)) (node (lf 3691421747) (lf 954857688666898476) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 8855211866882985787432) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574823) (lf 698140415144149006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84122774184073) (lf 954870333990141982) (lf 7969885253729721565240) (lf 84122774184073)) (node (lf 31339772813337) (lf 86871619387416) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 900814491930394668) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928128694) (lf 828753601303609382) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 1098986071620747332) (lf 1204357)) (node (lf 1302683) (lf 13087604776) (lf 9445705852119044259910) (lf 1302683)) (node (lf 864792845495992488) (lf 7896017195049270280216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627771322520) (lf 810743598894448686) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 84122371432583) (lf 3162411) (lf 8560181037701221892104) (lf 84122371432583)) (node (lf 100616656707719) (lf 100066497904694) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 95667980976156) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1008906378532192310) (lf 843843) (lf 843843))) (node (node (lf 9731956871) (lf 3539291) (lf 7231952420594004721684) (lf 9731956871)) (node (lf 95119232770189) (lf 900803498022076440) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 95668115193886) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 8855446079352376918102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47830836387863) (lf 878294296514854936) (lf 129756868477016) (lf 47830836387863)) (node (lf 101716973740181) (lf 864791193677463606) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 7896107275837910876200) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 1044920335634071572) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1108013062084804712) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 954857684640038947) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 109961363914776) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 109962840309806) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3211577) (lf 107761535320076) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 13423370312) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 864776895462899740) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 109964048269376) (lf 1925283) (lf 1925283))) (node (node (lf 79724123619464) (lf 3228009) (lf 130851950936086) (lf 79724123619464)) (node (lf 61026049810447) (lf 756691608480841758) (lf 61026049810447) (lf 61026049810447)) (node (lf 1958031) (lf 8855301933377975222302) (lf 1958031) (lf 1958031)) (node (lf 1080992018976014504) (lf 747682759421771784) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118209782161559) (lf 878288799225069596) (lf 140753998184566) (lf 118209782161559)) (node (lf 65424767508519) (lf 116557896908876) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 7822203208151649861676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896979) (lf 11141341222) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 9445408580458776805384) (lf 13221666949)) (node (lf 1400995) (lf 95668450983982) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 6198817663272125448220) (lf 4228309039) (lf 4228309039)) (node (lf 1810589) (lf 131953073193006) (lf 1810589) (lf 1810589))) (node (node (lf 1155085) (lf 3293509) (lf 108861181181966) (lf 1155085)) (node (lf 101716168335525) (lf 14228414548) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 954848891365916700) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 8855446067257749012544) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801155093) (lf 3228021) (lf 135250937036836) (lf 46732801155093)) (node (lf 4362461225) (lf 92368641032232) (lf 4362461225) (lf 4362461225)) (node (lf 131956429357200) (lf 963857190132301854) (lf 131956429357200) (lf 131956429357200)) (node (lf 13429734148749316948012) (lf 747682759690207244) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 31337759301653) (lf 89620667678748) (lf 9445777891021384646692) (lf 31337759301653)) (node (lf 135801968418983) (lf 7084252369413516525592) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 100067101294636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443416757) (lf 17180917883) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 8707601867903835865096) (lf 11208302727)) (node (lf 125905692565637) (lf 98966985867316) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744825) (lf 8855193845887406506012) (lf 141300197744825) (lf 141300197744825)) (node (lf 12987084341976450695256) (lf 116560312827956) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 702640716170477700) (lf 3424597) (lf 82473304375316) (lf 702640716170477700)) (node (lf 3154485291) (lf 16107044899) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 6420241643651337650206) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 116556688949324) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 1597475) (lf 135252279214136) (lf 117108257235077)) (node (lf 12148170899) (lf 94567664697388) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 7822203205952626606120) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584177088541573222) (lf 828747553117241358) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 119307280507017) (lf 89620801896478) (lf 8781623057767711047736) (lf 119307280507017)) (node (lf 35737953542185) (lf 92369177608216) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565912) (lf 11543347244) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248985325) (lf 1044926383417786406) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1044943975603830854) (lf 1204359)) (node (lf 10478164980977407000588) (lf 783720904101576748) (lf 9076870049835984470086) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 7896026202248525037592) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778323) (lf 8855256906177794457646) (lf 778323) (lf 778323))) (node (node (lf 110511187370119) (lf 3457325) (lf 8707836055084459556872) (lf 110511187370119)) (node (lf 127005875364007) (lf 963875879145439267) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505150469) (lf 7822230220953321111580) (lf 55530505150469) (lf 55530505150469)) (node (lf 106994141370981130044981282) (lf 116560447045686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3440993) (lf 7969885233938512265236) (lf 96217938911371)) (node (lf 95119165653132) (lf 711654512695427100) (lf 95119165653132) (lf 95119165653132)) (node (lf 12249052438445024641036) (lf 98966650126366) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960348811304) (lf 1080981566769725526) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47830836371463) (lf 878297595049787416) (lf 140751984918616) (lf 47830836371463)) (node (lf 101716973625493) (lf 12214992950) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 7896161319033439420456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1107970730417373204) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 1153052356893474926) (lf 4630618117)) (node (lf 105014031999119) (lf 11543085091) (lf 105014031999119) (lf 105014031999119)) (node (lf 104465551409306) (lf 10201169944) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810525) (lf 11677564974) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 135249326424076) (lf 7379454317793767399556)) (node (lf 57728185999399) (lf 123156241842252) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430052551) (lf 8855301932278463594524) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 1080969471202000960) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3178861) (lf 7305658333195195957270) (lf 12013707411)) (node (lf 105015105872015) (lf 864777999537930270) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 8855337962174994251806) (lf 14966907023) (lf 14966907023)) (node (lf 7449960491) (lf 972862740790706184) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615985488007) (lf 810733699330375708) (lf 8707610890496253411364) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 1080980468466057300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 783720901618548780) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 13154607172) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 3326231) (lf 107761266884616) (lf 1006706695)) (node (lf 55528894275589) (lf 963877534318641198) (lf 55528894275589) (lf 55528894275589)) (node (lf 8523341871) (lf 7084261378811794538524) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 819754096684089396) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143932933) (lf 3227975) (lf 140747018862606) (lf 42333143932933)) (node (lf 128105521160359) (lf 1008923977362178134) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 8855446047466539712540) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 12885934144) (lf 15906676933) (lf 15906676933))) (node (node (lf 83417800140907063963435012) (lf 3277175) (lf 108862791794726) (lf 83417800140907063963435012)) (node (lf 7583670313) (lf 11275468840) (lf 7583670313) (lf 7583670313)) (node (lf 14430150867) (lf 1080950780444147742) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 972862741059141644) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 783715955963707422) (lf 8560262118987189125158) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 85772107743256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 7896071249239915102252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 891802896575283236) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 7969741112153366380552) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 12080930868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17181450430) (lf 6641602571436743295004) (lf 17181450430) (lf 17181450430)) (node (lf 1585337444088922200) (lf 123157382692916) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 774704907479523460) (lf 3408215) (lf 107762072190996) (lf 774704907479523460)) (node (lf 15772000427) (lf 131954482593904) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 7895981169550786134046) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 15033172044) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136348821) (lf 107213659177000) (lf 127556503011396) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 900815592649981998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 7379508369780556333096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192090799) (lf 1044920335231418382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007061) (lf 783718705078321192) (lf 9445624786226239815748) (lf 119309428007061)) (node (lf 94298575369917379513745432) (lf 7084324427007554584600) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441764553) (lf 116559775957036) (lf 119311441764553) (lf 119311441764553)) (node (lf 17181868268) (lf 1153012774474874918) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 1107994370387132486) (lf 1335435)) (node (lf 121506572181645) (lf 810742495423397932) (lf 9003074076237361938520) (lf 121506572181645)) (node (lf 1007677) (lf 819738703521300504) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 7822284274044454305838) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 3309873) (lf 8707908112678497615880) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 13087801408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377182341) (lf 98966515908636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 117659958689846) (lf 1876163) (lf 1876163))) (node (node (lf 10671480967) (lf 3539297) (lf 90170020102166) (lf 10671480967)) (node (lf 129753983254668) (lf 810733704497758236) (lf 129753983254668) (lf 129753983254668)) (node (lf 12249124504285601103884) (lf 7896026205547059920926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789388457) (lf 16107159664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87421443301523) (lf 107212584878104) (lf 135255500439656) (lf 87421443301523)) (node (lf 828761849185206420) (lf 954868683783176256) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834291348) (lf 963862687690440744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952559) (lf 747682760361295894) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 8707502788712033533960) (lf 9463472261)) (node (lf 999903581552459918) (lf 94568939765804) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 8265105198911463276568) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 116559910174766) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033287691) (lf 3408193) (lf 9445471633052583362572) (lf 5033287691)) (node (lf 7046766629) (lf 622659) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 109961632350236) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 8265096213702441074752) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161436819) (lf 3342701) (lf 9445705825730765193238) (lf 14161436819)) (node (lf 1071961176664260774) (lf 1080950781652107294) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1974473) (lf 1080950779504328734) (lf 1974473) (lf 1974473)) (node (lf 16040943787) (lf 1098963530357309448) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 89620667269148) (lf 7969885242734605287460) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 15033565280) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 8855247897879028072492) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 14496235547) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 129751499767816) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 1080971124630487086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 8264852999531353325596) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 8855301945472603127860) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720907) (lf 3375437) (lf 7969822180245194080270) (lf 86321394720907)) (node (lf 128104447385737) (lf 117660831432790) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 1080949680932519964) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 116561655005256) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3416479) (lf 135251071254566) (lf 117108257235091)) (node (lf 1369155862459154472) (lf 819749699845537836) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430134419) (lf 7084324435803647606824) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 1098963530625744908) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846089) (lf 900827138461597726) (lf 8707908129171172032550) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 711652309108768792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 900814488574951468) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805995245751) (lf 1071946881670430756) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7969822176946659196936) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 107214464335924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 7895981168451274506268) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 864791189114060854) (lf 15101305049) (lf 15101305049))) (node (node (lf 1215997189164187654) (lf 3178841) (lf 129752305074196) (lf 1215997189164187654)) (node (lf 8633859947400709554314) (lf 702645114417414168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 6641611579735509680158) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 1032268) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309074) (lf 105564056191040) (lf 140750642741316) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 1080959577745129518) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 819747496258879528) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 698140415546802196) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850667668) (lf 900827139132686376) (lf 8707908145663846449220) (lf 972878684850667668)) (node (lf 101717107974297) (lf 774702707247513624) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 131952938975276) (lf 123709622493337) (lf 123709622493337)) (node (lf 70927023792239) (lf 1071957876786708536) (lf 70927023792239) (lf 70927023792239)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 70927023743073) (lf 1044942876092203076) (lf 77978150488493595035746308)) (node (lf 237595) (lf 1080956280485314600) (lf 8707836089169320017990) (lf 237595)) (node (lf 106115288703129) (lf 95667712540696) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638552) (lf 7896017207143898185774) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 79791760605869319544422404) (lf 3260711) (lf 8707745983091911983112) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 12215148598) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 7822203199355556839452) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 105565330604086) (lf 876645) (lf 876645))) (node (node (lf 9731956875) (lf 3391835) (lf 7231862348601457147924) (lf 9731956875)) (node (lf 7315234829) (lf 810731505474502680) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 7822203200455068467230) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 131955623329876) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044108140563) (lf 1597584) (lf 135253218738246) (lf 17044108140563)) (node (lf 93091568025198314593337364) (lf 954862086713409588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 105564391079976) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 882790749048438804) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1062977065811017832) (lf 1089541)) (node (lf 990878240020267148) (lf 94563100622883) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 8855301930079440338968) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 864786794422992942) (lf 1827027) (lf 1827027))) (node (node (lf 110512261177481) (lf 3359031) (lf 9076870015751124008968) (lf 110512261177481)) (node (lf 31338833174565) (lf 1080973874818842696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276495052932) (lf 8264961085922410414108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1080963974583681078) (lf 1892515) (lf 1892515))) (node (node (lf 9731956877) (lf 3457381) (lf 118757322850326) (lf 9731956877)) (node (lf 7449468967) (lf 1080949682140479516) (lf 7449468967) (lf 7449468967)) (node (lf 1958087) (lf 864777994974527518) (lf 1958087) (lf 1958087)) (node (lf 8855486620552901755048) (lf 698140414741495816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171548823) (lf 89620399243288) (lf 140753461313646) (lf 118208171548823)) (node (lf 1499191) (lf 963880281084444744) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 6641611587432091074604) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837160) (lf 1071941933532561430) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 6124994647185017716744) (lf 11074117765)) (node (lf 417827) (lf 900815593925050414) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 131951596797976) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 963865986225324078) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3195205) (lf 81373390077966) (lf 13624270987)) (node (lf 7046897705) (lf 963886881576763476) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964805) (lf 7896161312436369653788) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 8855401031261475225664) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509587) (lf 3342703) (lf 118758262374436) (lf 46731190509587)) (node (lf 3154485289) (lf 819747500822282280) (lf 3154485289) (lf 3154485289)) (node (lf 15101141137) (lf 8265105202209998159902) (lf 15101141137) (lf 15101141137)) (node (lf 13429734148749317144652) (lf 698140415009931276) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7896026205551422750854) (lf 10940022812) (lf 8781623046772594769956) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 6346382606463792283672) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 7822239236948668891180) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662517) (lf 16510050422) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 6789140484234552836104) (lf 4765048839)) (node (lf 125906229469349) (lf 95668451393582) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 6715371533333206204444) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 12080218164) (lf 1826975) (lf 1826975))) (node (node (lf 95118293082253) (lf 3342675) (lf 8707908115977032499214) (lf 95118293082253)) (node (lf 1044936279962468488) (lf 15033172035) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512009) (lf 756691603917439006) (lf 13490512009) (lf 13490512009)) (node (lf 7047274535) (lf 13422805064) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 3506559) (lf 127555697705016) (lf 99516339658901)) (node (lf 7717969971) (lf 963864887921655852) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 94569274638376) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 10403037198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094462613) (lf 10940039198) (lf 8560181064089500958776) (lf 101715094462613)) (node (lf 35737953558569) (lf 711652312464211992) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332377) (lf 954857684640301100) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 882796796832153638) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 1107993270875504708) (lf 1335429)) (node (lf 1269907) (lf 92369916510248) (lf 8707908146763358076998) (lf 1269907)) (node (lf 864792845495992472) (lf 98966247473176) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 7084369475098456277038) (lf 778333) (lf 778333))) (node (node (lf 92918464454791) (lf 3195179) (lf 8707754990291166740488) (lf 92918464454791)) (node (lf 127005875314855) (lf 107214598553654) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336097181701) (lf 783712105525526556) (lf 42336097181701) (lf 42336097181701)) (node (lf 843811) (lf 12214435894) (lf 843811) (lf 843811))) (node (node (lf 96217938927759) (lf 3318163) (lf 7305739396888977145876) (lf 96217938927759)) (node (lf 130303739125925) (lf 954846693550620696) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 783713205037154334) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 123159664394326) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832447000599) (lf 878296495538143256) (lf 130856380121176) (lf 47832447000599)) (node (lf 99517816152213) (lf 100065222426678) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 109962437656616) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657969261) (lf 1062934734143586324) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1071986464089030764) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 954846689524023320) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 900815591442022446) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 118756651761676) (lf 7379454313395251101828)) (node (lf 2751782921) (lf 109964250038344) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 7822284264148849655836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 954868679756578880) (lf 1990851) (lf 1990851))) (node (node (lf 1543675923) (lf 3260777) (lf 134150485868566) (lf 1543675923)) (node (lf 61026049777679) (lf 774706006990356510) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 105563719991326) (lf 16040681671) (lf 16040681671)) (node (lf 1925227) (lf 828747552714588168) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488019) (lf 756694358065217564) (lf 6789149506826970382372) (lf 100615985488019)) (node (lf 65424767508503) (lf 131951059927116) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 7895990184446622285868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 11141079078) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 90169080578056) (lf 13221798021)) (node (lf 1466531) (lf 95662612439086) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 6346391615862070296604) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1080959576537169966) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888523) (lf 3342661) (lf 118756785979406) (lf 24740957888523)) (node (lf 92919941079177) (lf 14227767363) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 8855401011470265925660) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 123158187999296) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465157) (lf 3277173) (lf 140748495257636) (lf 29139004465157)) (node (lf 7583686697) (lf 954855489643642920) (lf 7583686697) (lf 7583686697)) (node (lf 1728595) (lf 123155906297886) (lf 1728595) (lf 1728595)) (node (lf 13429734148748914294828) (lf 828747552983023628) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 48929945346069) (lf 85770363232284) (lf 7969822193439333613606) (lf 48929945346069)) (node (lf 135801968418967) (lf 702645109854011416) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 819749698637578284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 747687708499165220) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 9445471630853560107016) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 98961147322420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953567416) (lf 92369446043676) (lf 12953567416) (lf 12953567416)) (node (lf 1585320401457348696) (lf 8855401024664405458996) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774698310208405636) (lf 3473749) (lf 90169885884436) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 16107462768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 6641602572536254922782) (lf 14564270277) (lf 14564270277)) (node (lf 7986798663) (lf 1080981565829988428) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136316053) (lf 107212585435160) (lf 140749837434936) (lf 117110136316053)) (node (lf 16308936883) (lf 810743600102408238) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 8264925063722461151272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332567834670) (lf 882790748645785614) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 119309428007063) (lf 107212987940894) (lf 9445705844422462865464) (lf 119309428007063)) (node (lf 35737953542169) (lf 756688308737998872) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691760790363645214744) (lf 94566456328236) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985309) (lf 1062940781927301158) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1335431) (lf 141303352131776) (lf 1062958374113345606) (lf 1335431)) (node (lf 10478164998020038606868) (lf 783720897659125804) (lf 8707908156658962727000) (lf 10478164998020038606868)) (node (lf 516157) (lf 8264961083723387158552) (lf 516157) (lf 516157)) (node (lf 778315) (lf 100067235512366) (lf 778315) (lf 778315))) (node (node (lf 110512261111943) (lf 3178801) (lf 8781623031379431981064) (lf 110512261111943)) (node (lf 127005875298439) (lf 1080971125838446656) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 7896017197248293535772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 954863185017077814) (lf 1892581) (lf 1892581))) (node (node (lf 10671480971) (lf 3473761) (lf 9445624759837960749076) (lf 10671480971)) (node (lf 129753983303844) (lf 756690508969213980) (lf 129753983303844) (lf 129753983303844)) (node (lf 12249124496039062568972) (lf 810734802801426462) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960214593576) (lf 14362329174) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 47832447049751) (lf 819738698689306648) (lf 129757942218856) (lf 47832447049751)) (node (lf 134702591025317) (lf 100065222836278) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 116559507521576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 10403102742) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 1153056754939986038) (lf 2483200005)) (node (lf 855771350710796430) (lf 11544059948) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 83571340050456) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 7896161322331974303790) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3522875) (lf 140746884644876) (lf 1138699)) (node (lf 57727112241161) (lf 123151745384515) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 105563585773596) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 12885524544) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3195245) (lf 9445480645749396258838) (lf 14161191059)) (node (lf 131404458746023) (lf 900806796556959774) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040648847) (lf 109961766567966) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1044920334828765192) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 878300893853155356) (lf 9445480653445977653284) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 14228258900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 7084360466799689891884) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 13154345028) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 108860778528776) (lf 1543577607)) (node (lf 88253503491431971867082756) (lf 1008901984982138926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 711654508132024348) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 864790089602433076) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3260743) (lf 7969741115451901263886) (lf 42334217805837)) (node (lf 128104447402121) (lf 14362632278) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 123155772080156) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1080973869248512072) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 118758396592166) (lf 83418980840614172431630340)) (node (lf 7583834157) (lf 92368641441832) (lf 7583834157) (lf 7583834157)) (node (lf 16309199059) (lf 10604232734) (lf 16309199059) (lf 16309199059)) (node (lf 16175177957) (lf 1044920335097200652) (lf 16175177957) (lf 16175177957))) (node (node (lf 31337759285257) (lf 878297595452440606) (lf 8707836071577133973542) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 702645113209454616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8855301941074556616748) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 972867689868099620) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8560036922513145774088) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 12080144436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17181450424) (lf 6715389547731715719196) (lf 17181450424) (lf 17181450424)) (node (lf 1585337444088905816) (lf 131953475846196) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 1171471) (lf 3424599) (lf 108861583835156) (lf 1171471)) (node (lf 11745452171) (lf 1335422) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 8855211861385427648542) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 123153758814284) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 94568939913260) (lf 129755526299716) (lf 117110136283269)) (node (lf 1482805) (lf 95667175915566) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 8855247895680004816936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 1062934733740933134) (lf 16175194343) (lf 16175194343))) (node (node (lf 119309428007049) (lf 878297596123529256) (lf 8560262135479863541828) (lf 119309428007049)) (node (lf 11511025036863824265240) (lf 774702703892070424) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764505) (lf 954857687458938924) (lf 119311441764505) (lf 119311441764505)) (node (lf 17181868252) (lf 882806692436803640) (lf 17181868252) (lf 17181868252))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1153030366660919366) (lf 1597579)) (node (lf 86321998758028) (lf 878300894926897196) (lf 9445795934007196483672) (lf 86321998758028)) (node (lf 516139) (lf 864774696439644184) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 7896071250339426730030) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3277107) (lf 9076842994153359736840) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 105564056043584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276696404162) (lf 810733703289798684) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876131) (lf 963870384271835190) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3162467) (lf 91269531746326) (lf 11745222791)) (node (lf 1433647) (lf 819740903752515612) (lf 1433647) (lf 1433647)) (node (lf 1663175) (lf 8264961087021922041886) (lf 1663175) (lf 1663175)) (node (lf 128108474212521) (lf 85221278965768) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615582834835) (lf 1080971123154092056) (lf 140753058660456) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 1080969473349779520) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 123156577386536) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 882790749182656534) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 81372987424776) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 810743601377476654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 8855401009271242670104) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 954858786970566702) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3506497) (lf 9445561705045130936332) (lf 9597722763)) (node (lf 31338833158153) (lf 1597516) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430036103) (lf 954848888547278876) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 8855392024062220468288) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 91270471270436) (lf 7748434236364146507923)) (node (lf 1071952929991475342) (lf 10604380190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1646737) (lf 10603823134) (lf 1646737) (lf 1646737)) (node (lf 1071986469458493610) (lf 1107970729612066824) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7895918115861830975622) (lf 107212853313564) (lf 8707755005684329529380) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 16107307120) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 98967589650476) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403390463279156) (lf 14496784472) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 130851011411976) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 11677319203) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 8855148809891132719132) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 105565196386356) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3391821) (lf 9445561706144642564110) (lf 95117487743115)) (node (lf 128105521160329) (lf 1080987066810892384) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 10470015004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 117661166649416) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3359103) (lf 140748629475366) (lf 99516339626131)) (node (lf 1369155863667130408) (lf 864785696119324716) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16309182611) (lf 7379472340983537303592) (lf 16309182611) (lf 16309182611)) (node (lf 1080994218402152620) (lf 1107970729880502284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573011789929414664) (lf 89620801486878) (lf 9445777892120896274470) (lf 10330573011789929414664)) (node (lf 1515577) (lf 7895918115857467949080) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 7896107278036934131756) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 1098968479434702884) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3326245) (lf 8560117987306438590472) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 864791188308672547) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 8855211860285916020764) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 7822284278442500816950) (lf 17248821469) (lf 17248821469))) (node (node (lf 1215997190170861578) (lf 3211609) (lf 130851816718356) (lf 1215997190170861578)) (node (lf 1417261) (lf 711652313672171544) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 6715398556030482104350) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 117661971955796) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230218758660702340) (lf 107215269789760) (lf 118760544075846) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 11678122030) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 7896026211044618059816) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040911023) (lf 10403086356) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822186296669536392) (lf 92369916100648) (lf 9076843027138708570180) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7084333434206809341976) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311307448473) (lf 1080958477025542188) (lf 119311307448473) (lf 119311307448473)) (node (lf 115457138711704186634616894) (lf 891820483057057819) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))))
set_option maxRecDepth 524288 in
private def p40202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eae41d93a99172236c98f53a7808a03d29d2c47d0dde168425849339266222a979d2f311154e8e4878888a7431bf493685bb8d521e022dbc5bb0b6e18ca9cfc713273b4b9c494539b864e0a029ccc47b0d86159c24c52f39172236c25745d3890a138497945d18ba2189c2e953978bee4e562aa85cea7271ebc36c86b2a72315a424c538f8c1a12d43035245890649129bac3b326e924ce45c89330e1d4e3637785a909614e2e9ac805b12624e260438839921e20e29c3c1ed00d602c21edc70300de130a1ecc3d908520f6a9c2c03d024a1fa29c1c6cd0e514b7612092dca6eb090c9ba538183860704006811101594dfe442884792a6211a9bec6af0d464dee2df84c2a6f3003400481bca6ef00240df53758dce018c14153739286214a9b8c2df0a0202ca9b7c26502ee0e929b6c2090fd6194c22b87ff246a08ba9b5c663096a172a93cc07b24f14da60d386650b9d4d9e27886cf0e4507160e290f303b245920e2c1d703ba43e20e0c1c5002a07029b2c3ed26bd4d8e9b1936522920afc8b3536585860b2c8a05363a0b6414c160904ea6c30924023826ea6bf303c1f98e5ea6bb04cc0bc535b89fa1a0a44ac94911294d663728712a6af1b7413b53558b0218ca9a9c7370f010f1608b8024877f0f141df84348543118423182a0a6a3117c1e9534f8d2e4d3634c8780a69722e449953498dce019c389881b903624a212dc24100660c2412d5347826605fa9a2c17507414d0e05f8122a683198c31947e9817e03ba3f2c7e50d461fa2999c16126654cfe125933d8e0a0a8299dc45b25054ce62158474916f25a421388c3116d4cde1db933592ca22a64ab88a8894f120c36c84a70c96164491653338c9648b2998c317063a0bcc076423d88c608f2997c0bf01d94cb6108820b01d9252e4ad894aa65709341798024a6531bbc02d84af25f2022297ec05b25f94c9e1d68282a64b116c23753239062206e40d88d1095d4c8600b86b2a63f1bcc257c47d095d4c7623e806709614c6e362825f0f871f0c43d894f9286253a98cc36b08694c5e2198314a62b092c38086b2a6270a0c988d24110614c3e09d85b70ac14c36169870100da0a72985c06901894c26042887790ee4c1e4ad8832a60b24b444dc95311354c0e388930185024bfe9208928912f256444b52fd88fa12bc97dc08525f323444ac8830a5ef0bc419d48ed92ae23b297ac48309ee4bce02184a4a5e31ee431952ef89ea1c8a976c6f50e494bae21d846a892f11ec24b44ab88fa12aa974c87525cf256446852e5a5ca45641529148a5cb0af4158913ea5c7090412d52e18dea1c8a96fc7b10c654b761be86bd006e097296dc6bb09a61c4a062c2f1018a048a96cc7cd0fed03d6099817a81e303c400580f4a48f118492352d78412113c0c5822e8c271f243e286b28a3b246448d88be8477083411d45178a2e184c28e52d58c6e179433652d38b5e20ac43641838fee1fe43d786d30d6505f60be800d030502d612480410db60e5c16c8274816702d400480b2a5a30134250481f8aba14a42e6481d800e207c40e52cf818603ba966c67310024b2e4af8910a593078c48a885992ae2162963c6cf093d4b1612583c705aa0a7a961c7890dc21c52960c6bd04b54a8624292a0a57f162c30352bd87ae173c1b58555030116362de84c28aff15fc2c68632866303141988122a5770dcc21a52b986d60f52456d2a311594ade4ac8928a56b04cc0e148af928622ba959c483094d4ac62418249009e0092957c5630bdd25469548712927f256449f4827904e2542956c51f0a4a171431952ab9ef218ca954d2a312554a9e36e804f09454a9648788cca547256c43b52a18b7e138c261529f826a10d243fc04b073605fa414c82910fd032e10880ca9203250c480529d84c60092946c5290a4e0d02417c8730ce620bc48e4869a51a21a294dc76106814a664888672a52f1b5c3af529584960a82949c13903794a4609981bc844b191c112528f82420d02946c96112214a2e0b9816100494a260ae816d00494a1e1318314a50b0484941c2f10681088e3258222a5030f7c238423d8cce0834090823ca4ff092c38382a09193232441fc953107d49f61058224909b250c426493992a624e293dc95b118d49e6383829e91e7258447948f990be244a449c95d112523de48d88f8905720ac47b5275841649d293bc8cd121e21f247fc5ef118e256c47f52758c9a0892939c8c712b624aa938c2f1067949be37b87228e5b1a5c3f1472b8e561a5c396526d8dfa1f8a935c40b08dd49a6203846ea4cf0f74932c42f0689498e126824f086949861788318a4bf06b40fd524d888a493292ec8bd10bf257442f488d90362234177525b84c20c52451c95d1145496624384890c65495e2a885aea4ab0e2c928525386d649461788434a49f059c916524d86ca0eda925c403040149260b78202a48f08340d2823aa48b1b64252524390ea49064ac8880918320bc460491f9036247c34a523f8266009291ec20d047948ee2aa8596a47322ec91bc96110d148d64b38871923621c24afc96112bd48ce4af8961117520b64168864a4632dac06b8bb0a45f1aa434c864d245a088c3fd81670f9d088e1058169044548b61058222a457081c31d843b042d48a61048655089208ba33bc0a9040519d633b860f0ce9489e39f84330c65) (ReplayFast.packedGroup 6 0x4d960df81c308c24c6e333923ca6271b2c39153038e0e130a977c6f909854b0621a873d0f014ade0e793e4a49b4964a124855839e21524b0c4e1287912ce02f84b292bb01c49c0495b89a24e2a4acc2b32625255e120931a92ab1b9c95b49538d6e501a4a4c6fd2841250e266940a924f0154a0849258f0e4f62491c0592759246e24193929233019c9d1490f88fa4e32486c46726c9242e12092c092131b3c9774217840e085a115c209045508c6104823084b3090412c425f8482097a12bc24104ad0976120825c8433081c10c421b840e086a10ac2070429126e23d849a920f0f849264233841208ca117c209045d08b6104822c850b090c142427d848609f2258c47d09610a06121828084ff090c13f48038fd6200a3ffc7eb0ffd20063f588009187134c9814873918621ca433c8c310cd216e461885a91cb246c48c48b992362392424c8b9109120ee45c883a904b243c41248d9921e2362420c90f10811b264a486c891c7252447148a592ae2292448c95d1121223e4ae888e91bf257446f489f92c2227a453c961114d0da64a18368920b250c4aa42ef92a60bba411c95b104520f64ad883c9033256440c46c9924e1b2234ac9250d29239e49186948c3b243430e48b592121872459c90b0c39227e482861c9123241c30e455391ce154a213c8b5084d223e459842686d3227c1b442ef91220bba411c88f05dd001e41180069043208400348199032001a412c825000d08861058220a79301849e4537d80f24df29b8c1f726e10f6e24283da8543092c150535784924d5a986c24b2619096e360825aa61f1224987531f80ce4c7a96ec2c125b94b4624192d0a58f120c96352a180f24a82198c073066108961058224827f083c09f42fd849a0bf214ec24b05390a6e125829a843f082c10f42278416089a13bc24904ed09d6124827484e309241384273849209ca14cc24b0531128624184a0898712142614375849e0dd22b0c4890ac109be124826e8473083411c423f841a08fa11bc20d046d128e24184a2893f120c24f52cd8e064b32962c077258949fe03d927ea54f120c9535443885e10ac1ea5441804a1a9414e543f8aaa172aa18c19d004950be269943085071b9c121942f050550f602184850db2128a9c8c4d3272150ee05c80fca60700e49c852b785624c0a929c4eb090a16f41ed48818dca220495b935890cb1b549ef433788be494a199c865084e246c45a429f85a601b4125930d0e020ccc19b829ea8730ddc0bf543780da0b4c9df488b9172222aa03c2c7280d4f8e15a93e291a318842e54881848611f444088d1050612c41d3859f03850a7e14f9435877610d2980c24325860c9c98054338dfa1f82981c243064e1e24981481b8dca206aa18c03925b649cc9c8542fa5fe1c4a9ced39d0e2150b631685d4a857092c1e4870505354efe12593bea85315bca13c91311d72574475539188f61aec9c8541388fa504aa12d2df0c6604ec2b05423826e18caa10c5bb0fc14d562c79354a83f090c1978280893311ec24c541d8d721c4aa0dc24305054f8e12186e727c54cf603b824b07a24cf2a0cc6e5095d49e61259278a82f00ac0ec8086a82b046401254138b4612c29cdc243273549e61e39278a8231b9c9d6540f818618caa06c6bb0dc21e24388540b8d724d62993c7af0db24c9a9dfc705277d4d2e41d934b0e2150269a5883aa80f1e343885405918e021a9ffc1f127fd4f3698880808b8f171c9e6537b80f24dea2bec57d0c6514d629a8632a59b121403c85c90985250632992cc910b179461d44b3864a1bcc121847d280a25044a3895311722354442884909660a140cb8100a80b1cc43c38770926f256c49b484392b2210a9ecc3070d7e14449ec5403912e0d729fec6f300ce090c19393fc86bf090c1af540183e64ffe01f80b0a7fb1cc414093fb8ee2222c45c8946a75f1b3c2c493ae91632584458842690a7214c4a18836a75b090c15793aca7f31ebc3f053f7a7da4f229fac6cb0e6e1e4c3af44ad88fa12b29dac1f3007e02b247ec8d112b223f42f7490380ce240c9da53f3849649e29d4c1e5016116762c5860c8b331664310859c92074ea44454855825e15a40cd85ef10aa22e448153f18f324bb2252c48309494fbe25793ed81fa211c46a42218c9608829f5c6f70e494fa631686290b954f9e39286b305f21dd41a0435f85020d7c44bc89711014bce379806725e54f0637d82d709f24f029f2c0390ad204bc24c819b118a213e4ac884ea7c70eac14153e18c5a172a9efc4830092128a9eec3990b161f3a9edc38d08694eae9d580868117090c04553d98e621d2a9ebc39902f94f563db87e2a7a704bc0cd537b8df21214274937aa7a31a943538024a79f0ef421a53a388fa0ecc9c693b5274623629e6c5c30c65163624286f709d216329e5c6eb0ee14f2637584aea78f016c25753c58f6610d29e1c3c3086924864ad89210d292336125829e904f209c46653c18d9e1ca2993c59107321f3a045c6f1264d022639b875e80030224000808aa77f0f2414f52b583ce4ad29d7c483275d4ef637992fca777217c435530785f210d2463d307118d4ee60179398a76f090c37883b305054ebe02693aea76b090c3798282a58b1bec96253b3922619ba9d8c46906bd4ebe27a84a4a627090c0e883ab262602229d6c3250501)) (q (ReplayFast.packedGroup 6 0xa6aaebc95f100157562ac813eaba7203cadb55d1862a1b5c13a55cf8816024c10055cd84c25724ae5c7ed062d5726130839eab8f15542e655c581ce49d2ae1c65d0bf21a0aae0c16f074156fe0398024ab7b024c17455bb8bf212fc0d585d0ab73197c34155b78eb61fe2ac8c2d92b2156d6089933aab67198492355b1a5be1f3aad7c7d91e2556b60a48216ab5710bc18b55a988560c5aad3c175245956961cf92a70b25568e71d848d1c55568622d8474ab3f191c916559d8fb21ffaacac65d2b29566e21e863d01ae56660a9821aab2f102c23b55958be61a0aac9c10f0681564602080b091ef23dc4b3558f8db609c2ac6c0e724f9215e42f8856ab17165c2c99589809a5042ac3c45907f211baac2c04b04dd560e0c287d107ad44d6143833aa0e71b44138504988b210042395047a26a41240338065208d412689a907300c6412289ac05700b2016c89a52f980b2133c379808725f212c2ac0c6c729b155d615c9574aaff0104139544b89da512aabed4f906fe22b2abdc055010155e60eb94d72aef21dc0005499826607a40229498aaeb00eca7c927727310876022818104160874319523f80e248faab9c6f3050155c698c87ceaadf4c24a6c556d826a0dd2ab5c073291555a601693092a6d559e0ee8000aacb1bd436895638f361c9aa02c02f03ba50149cc55618da21c92aafc02b282e231c9c84ce58ada33922c2c0730b09228645888a1070d55763738712aab71b9c96d5559808a060493193e4aaaf1aa43e7555590624904493555380561354a5b5551808e09caaa7c37d04ad545636e9514aa9b1e6c9b3554b85761b141c1808110ee0972a80c04b2a0150e63639438aa93199491e5547801209d2aa2c6cd05aa4bb2aa1c2d104e9550626287228f671ecc1ba553f80ee0f1c466553d80961b6c1cd8274aa7723d42d5553980921282a9bc6bd29b154d636e804f256554ce22c9268aa630dd434d8274aa5f223c45e846aaa5b1b94268802d2a571af4a89552980524bf2a93c2fd086954960178086aa4704dc2b055218d521a643e7551f8d7a1b843c494bb29b15476014951b80aa0212a8cc2cd24f1545e2df84dd2605545602784a4aa274d2c04255118a3e16e62dc85b30c65526ea4d825caa1f0cbca4b550d89b64f7aa85c58925a1542636784f127bd541e02794aca89b0134a265505805e4bf2459c51911c622caa81c6c529b152b616894aca9d31b3ca7445358a6214d29cdc6ed2735540616d86d129ff0e5413a54fd8dda248aa7cc37f29f153ee3668722a9f31b1412e4d7586fa35d2a7bc36b07ad22b645683f6a937526c0ab54af8ad252baa7ac133047553ce3768280910f213444354f18d9e13d439454ef8da21ca2a76c4fb0e5513a637c84e90e5153ae37d8728a9d3137c25154e78e0e0a72a72c02929c30154a7054e3898a1ca2a70d3c925f2020aa6fc06d016153769ce84aea9b7017ca6954d980660c0c97154d780720df412e53878a02010416e9386a9ab018c1d5941aa9a702e49c948b591da22d2a68c6db04e9533e1b5845f07ad4c161ae93050e29533630f85cea9971a5c13954c98da213b437c8728a98f05bc91d54c5834204faa61c2b1064a35aaa60c06b03d602c2a5fc2dd008201b4a5654bd8da209caa5dd2a312561c429a0c555268152e601d86c7296e0df4467882904b952de2b48498a96b0af426994aea967017c19286e706bd52c63c187228f331bd43cc54af8d8e4b8c93b8498a95b1bec3688ba7919a0a7413a833704e52cde36e8274961b2e9c586818d166d52ae23794a988560c62a53c04309e602baa52c6dd04e5528ea0985a311f9528603581eb0155527e020826e92a34b7435e8950a93b198c2e5549b909a21ea6bfc3df07b20eac6bf54998b1605faa31c6e728c550e601d849904ba158ca1c54978dce0adc14054958cd2205aa49c059056e505aa48c6f300ce0c9c445548f97762ef4a46c5d9176d522e19c93818e024a522c2c339270115f62c2857ca8270194a095477880211ba188c3110e7651daa44c45908e1521e33888911225521603093c906524fb2a41c36b07395206382829ca8ff17845dd410185f21aca07fc101000a03faa3ec3290ee151ee2c892b2a8f30fb45c4547781820bf2a3ac45d08e9232635f80b9006a0c1c06d88c9092d51ce62385e11e2551c637a86cb0f261c92a37c6cb0e4951b632287f2a8d7217c91553e380c64f8aa34c3990b25519e4949465a5ce4c7a9cfc6e5095e1aec9cf54638d761c4a48dc737123551860b1813e99cb1b0c24c4be997d236340c68ce4a8bf1aec4aa545d864a0a0238bc71701f9516e02194598d9e128a9c9c3252725515e37b8728a8ab118411b54538756240aa28c36d027d1e663cc8722a7170b5c03680ae90434e2c8dd82b1235d1c5e42388208e2b1c5c3428714a89f198411c511da28a451c2d1911ca89b1644922544b80de4bbaa24cfd50c65499e22f9266a88f199c11c5445a84a1aec01c892b24f61262a1ec05f064a1b9c14054258d761c4237fc6ff09854dfe02f832505024dfc080542180c24f62445c88b263d504636a84a2a81704cc9b254078a1600929f2c0dd00494f6698f86f3064a222a40ac81508ed4eb6330923ca747191c113539381fa4dfc140488b91b6222c140538d8f321caa9c5c2c7055a46ca9c0c7010539) (q (ReplayFast.packedGroup 6 0x83c216821129763ddc296833b2d565abc12492b12d52009424296b11e9a3d0c7a88f5300be4f6426484cb1eae0b7479056b1860e5acc50a56af885a10cc18c94bb0a5a0cec7bb820f04225ac418396af142a009424196b3945214447f383251edd5ac67a68f431e960c941828a14ad5f10cc18c8f772d5e0c1c34f8a290a2225dc29f8545094628c43c69006ad5f0c1c353869f0f3625dcb56c53f0e455aaea5d820f04220a8cb558307142a0d3cb548f8f2d5a00943cd8a30ad5b1e6c51956a9841e0844b5456ab85463d3415282b11e9652f47ab56a984e6092434e8024945711242354a29841e08445148a2b00495a96b5282a505763cb2b52cfcf055e3caa7c7cf8f057a0ac47e74f8f9fb20a947f64f7788660c64a5d820f04223fbc7c7802504923f6c1528f772012149c80b86f31eb209247ed830313e200cc34f84a3098a25dc97e80a71e713dde7f782491fb60a947ac958110ea49047bb8527202d3dde37980671eed3e3e219831929763fbc7ac8483090a402480b80350de6019c7c78fdb06061b1c15292e310ea49047bbd45d0a5a3dda7c7cfef090a405c3798483201200d434e827304ee0a8c7c7902705ba3ce426592fc9f1f0a8c7f78485202e019c3798483201213247c796a511b212bab52c0670de608441068889287a0a047bb831f206304a40914f8f89064024242901709921c241518fef00ce00d479c82e7072a0e5c0428f8f206220cc93d8ce4a977083c108824b004a120c242869d29763d648049017006a5a947ed827305460b3c1688f39204e135cb53c6e525f95a962419009006a1a7438083032a8a409c3cd89f305460aec39384ff1e7127ce24190090d8e0c0c01a8485202e27cc16b8f3909965a9aaa2c979090a405c241900909920af44858a2513e621f405388391e72016c04254bb89061214b5083050d8228acb528f511ea600ecaa28f570f1a1b9426482bd2976242aaa2c62509060c1451596a51ea200ec2428f530d821a74380879b14661e3c7b087fb2a8a4fc4a7d8f4f05460b5c26284fb25c63c847aa887d00b607749c456a5860a1b0434e848509061c0431280330a224004b5290070f3628cc3c790110ff64fc4a7d82a305ae131479896a780b655bab52c305090a120c80086c10f1a1b9415e890b2d474a8c495870ead431a7424284832d420c1c51585111fa640044bc8273059e0b44798900709a21e34512854914655a86107820b1ea23d4c7a586bf04e60a8c16682cf05a23d3c7908f57005e135c02d878d0dca1c44495893124f620e424c80870ac607240eb817b1e8928667ad8f590d6e10cc18c820f085a08447a6833d064e28541828f4b04924ac40128f51090a3d4c03384c912a92856107821114322854012569f860a3d2ab4ec24b041e0844b4e82a305923c8402080250d3a09cab4ec211041e4ac47a886e10496511401284850d3a3d4c13984c9059e4f1c79054458422083c9588f51004e01040258f211e8a135ca2287110ada24c47ae88390db65a6c0eb8f4f059a09c2b4dc0872af6016c7a196998a523d4a116c18d04594b6632492d8a74b168447e93a484e30e5c138569781ae0862b4ac28708060b9ab49c5e517515a465bc85e516e95a3e24484850b995a36126824b06755a2e32580c70c655a2631d95acad0f49d40229650ad0b06c40db8024ad07194c3f582070c762242b40c5d10baa1554306567f8aaa17d42ca567d87365932b3dc2f7068159e63ab87510d6559de3e387cb0d6559d62308665037208eab39c6510ca63b2ab38c6a30d2e1f3ab37c461034a08dab36c665034e08e2b35c665034e08eab34c461036a08dab33c8f90ce1599647c8672acc718b431485ceacc308c4b2fc8690ce159764af923708ae58a4118876101ee14e2a16c663285a14e2b2dc5550cc612d42fa936b0b9a4db63e8818526d9596632986551a6102263cb8088acaf1a8c35286a70f9e4ccc01256558aa217742b956538c9a1fe2b28c64d2459593e14382e0a36b41b48e582b72369593636d8276ac971934927564985120b82b23c4032c8b0a3417043438cc612fc29c433f868610ac19f422182d20882b21c7410ff1590696f8560ac7f05a42ca563d850e58eea21833cac7306ac10056378c8e493a437c8e310dd5876322961cac6b1c1414d56338aba04fa935c45b24d558c601f80aeac2b196c22b87d92c2958be0398298ac5b4b3498183d4ac571d9cb14c4570cb62002989c6fb2625589e2009324ac4b142c065562382ce087ab10c45b24d1587e3699557aaae1d7ab0ec8130ff1586e2dc85388b771a8c2dd561985120a4c20847b58f6a1582b0bc3c700ee4a4299ac7b72ad9200e99a8802ac2b065c40192350465584e1b288b6a53703dc94d561188320ed2b07c0770531583636b8270ab2b190caca560b8a32185c3365609902211dab03c2712c0b1b6c36b87faac0705042b856018ec22002083c50b020d57fe1499350abfb209434a47538eb21d4c35955fb88961ffaa3bc45928ed57e6089833aabef23dc2d755f587fe11baaf7c0e52bdd57ce37d8722abe31d9c40055ef81be0092083c107019557b613082e0abd70dac1d055e98daa1292af3c28d07a5579632287f6abc74cd43ff55e18c8e56e2aefc647044a48b402280e102b20092aeec8a910d9574e32295d2abb71b6425155d98e02) (ReplayFast.packedGroup 6 0x16a46f44909801e0044218862f009e3f645b38fd08e9722741518433085a163419e86250c5618c4317922713e6003c00884310e9628a42458909057a0ae479b8f2f16cf1bec36793bf0d661eec278938294531d2c790858d1f8a1e1c398831f1e62249449a893f279640ba3a5c433085a16341a0811313e60104a5d804308660c64216858d067a22747e2862b0c5e1d2c48482bd0572401c7fb9437258a4dc48078f9f200a173c2d28b668e9710cc216858d13e60104a5d86250c6200fc3c38731113a0cf418f8027063218ac317874b1e96249449a893f0ee21bac94694488e971e1c1518625086218bc15e82b90e9614447ab8f451e9e13fc37d938326e23d742cb83a3127b15b41c18dba8e971afc398820b18f61d2c49a893b127a24fc95288290ee2126c12f86df0dd2054c4668f8507923e5244ec58d13e6009c44e8a2912120c1436092e310ea24fc9e98f3b0086402a9e9c31f086610b439887870ee21bac8178043251a4002817c433085a4a347994a2988660c6418f842d068228a481787310f0e40c47908925126a4a3449f93cb1e6540c60208faaa05f3cec0208fdc94531afc013820b060a4b8c43a887910fa24fc49c92a5205e3d6c79d8511007e31ec6b08a29093540be39887870ee2249437596989fb74a8c44c49099212013c0218f2a92133cc40208fd2913b10cc216858d067a0d0418f89f3004e2274a5d8fdb0d824b8c43c889b06ba1e0c3c6878720523d6c37d85292032016cab784cf0996408c484900a913b10cc216858d067a0d044f983191139251646c8944913b012c108820f25620c7c013820d205e40c43c393d327f60c1c1ae8899113a24dc41c892501023e1c0e481cb03ae3e7c7fb9445878e4de29fdcf5109965a629e9c7870422083c9588085106620c441a927b25ce226c1ae83071ea23d1435f955319ca3d547ae969d1eae0b4437d84fb270540c618f8f5b20160c1c2888d6105a240a43c684d7260940be108820f2562016cb4c902f0a524062817c787060e0d7444c8937124a409e29490009fb7009c318862b0c4a18bca5d8f4b1fba1e1c1ae8899113a24dc41c89251fa601347c090171fb6020280bc20f041a07240eb81cb1fa23e6c4a9c3c7037916364a9858d1f55402632a96609fb7016c29494489463075c0ee81d11f023f5c7cd804d26f63f4c2658fd4943b5024042458d9462254c2c682a32d4a0aec15e829d0df63cda2c6c58d12a63f1439894bb0f0e1b0412d876b90f224e43a4458d946210cc18c89f312a63f143c394bb0c4a18ac318862f244e009c7a58f210d820aec971887524823f6c2c68f4d00b24e6a2c6c7310f0e3d2c360802705764b8c951892b10fa20e443a884f0482003c008843120123d5c37d82d51e9e1dac7a8847b0b1a247c3d486b30d9a1c747ae839f06fe36f22c6c6e90dd63d7c7a9858d0a523d547a181dd2af51dae7a78f4b0482003c0088431009a1b3c7a2839d0d660df43d48a1d1b4e247c3b58dc0a0131b8438884c509ae134426c8f511ea63d540269517260649fc7a28f470b3e0e9c02b8fef83964f4a7edc433063208441068d591aca0ca47a18545024528c65188f489eb308441069030946327cc02184330632254c7e28787297608441068a311eb2096c43c8939113624947bb90311edd3dde194835c9eb3010c108820d1fa614446d58d610652026c0918f689463010c3c38a311eb23f4a518c2a300860af41528a310a22401c50c8fe694631e1c5184bf78a223582514c09d1f22052c5fb495392a63f1250cc6fb0539254e108820f256227cc020843306321cc43c3895314523d4479086bf14323d3414e86df0df63d5c164944494330abc50c4a298f0e0c1c5148f598a2228c66f5854516c528a618387871e6228a47f3829d0e0e1bec800900709a20b246af8d650a922d0a514c327055e35624a9c78700960104108820f2562009c151826514520c1c5188f311f0e254c7f383270dda01641ae88970501254e1518211041e4ac416682d11fee401c0eb86e11e72254ca0480009e7310b421884c509a21364800900524fe4c0c38392a114bb16f41eb4a31860e082c28886bf124a36ac63d8db912760c9c95284970936054c7c18f2505a2135c7c64a2985461e1c39880410422083c9588f511e421afc50c8f4d05a23d5c370944494330c9c376805927f60a024f9c4330632083c21682111eee27cc124825125625aa40128485145228c418396a11eb63d447a98f4d14320cf43c383271eae297416e87211e42132c5244a31890a10cc105842d1eb240bc804901714620cf47f7832714a2035c4d94a318dd600d415182cf05a23ce481384cb00b602143c49409284928a67e184330632084410789f3049200941288f77085a5a8419e8a292d3d27ce7bb84330632083c2168211297627cc19e824b147600924f9d4bb041e084450a969f145240bc7ed832700663fbc12580250d4a551414e9027054627ca514ca15145214445188631041e18ac10893d904960094519c4850a7128c61078211041a048c2a2853f1466009434f8a3109465aaa519c48314665aae3c3900aad3f28541078211041a3d647ad8787064e0ca47a68f430496048c0128545146552eea5d969f1eb152ee18183071fb54f669ec8329064a3fc29ecc6310c5618943178f6b064e4aaa7bbc4330632)))) (q (q (ReplayFast.packedGroup 6 0xaf4a9b43c9841e08441e489531e423cc49588f2b057a54dca8f92a31e7624ac108820f25623cac15e86bd26b2407a4a9c9531f693fd629390009f53175c0e481dd03b23fdc7c3804b244d254e16480050866083c105821125620c544a98f4b0d7a00b47d4892b12624a8c41c825d2d360ddc0e481d303b23d1c7a28ff3809a4d727d4c211041e4ac47a586bd25864d647ad85271ea5254e36a8fa90422083c95886d50592254c41c8931258602247ee49538052083c1068001010a07240ee81d300b23f447cd89531f9d3ea616495372ad2547c43e92a300b620e449587150f061d7c93c873720310f261e48004918b016c25843c9918a0b241e48833107249ec49887151fea4b6a1e4c8c5059240dc35d8fa924f624aca0692db204e4d643738ff324f23d4c80c901d1fd254741e4956b1ee149e629385291eb654747bc4ff39ffa149c7fc4fa9859200bc35d848b118612649cc85631f62000404281c91f5201641058ff327ae3e0a7d4c08500b600040e981c9041e08441259279059a3ea47c4805127953ea6105820d1f5149e6105820d000202140e481d300b649e47d4d61702fa0e647d452799f1249e47be5305841e082c025817a918b40dc35d8f211e5e00d498282a3057a0ac47958f2d118a230c9cc8f252a7a3cf2462d3bf1e7e1b8c462927b25ce24ac38687891e761c04a9f8f272826407a982d3d30dbe1b8c3738f3f1e5a0f249df9295059a0c7c79583032a6e4c1443e92a51fe94f4e01a86bb041e082c389942f12563c9493d92a309324e64ac085631e7a3cac1cc804b030140de35d820f04160b1c81b8713285e24ac498927b254620e4ab38f211e4a00d4ac0849927323cac2b18f3d00960e6c0c05037858e1b8437293d3106640dcab3901ea7a71b9c37282c7041e084493d92a311863fd438a89311072559c7908f331e5a3c94ac0824b1e56012c9e5c485004940deab38f3a9feb1b9c37286e30dc21c243c893cb1fea3cec80fc5271e653fd69dc901f1fea149c8194ff59fea1fb481b4ff58da61ebc3f690351fea4f4639b9314a03f407c3f6901aa797175c556934b890612142815227841e082c312862f02f651a40bc502f841e08342df81bea04f1b8c389500f84d20c527cac6d51edb13bc2514deb80b60afc6f54f37856637ae0ee80869bd3083c10893d09bbb1e84a764dd78f421caa5fbc6cb0f4213ec3914a318d961e4c39149f38d9e13d4a75493d8f0a1c3a3a5c8770101096eabb825a8b1b0b24b534005800a3f0a06dc05703960202045c0b901b50016219831913e616340028f290116010c7da83070e95050e7dd84c91f81022e0138f210086010401f8f5129763d2c0458f5702861bd427f879b29f5050e7a28f4b1ea21894218862f1eba0e8c2cd893c81171afc3c682bd12164a8c49585271ea613243728710800b3d242c689f3004e10cc18c80050116050c41f852d1ee920fe02d878d0d6e0b2426886e52a25050e02d847d060e009c05c8a3117ee401c027804d1fb23e3412082bb04b621d443c887d103220fc41c80d9028602025fbc4cb119128c63c686b705921344372934b2a39022e0138527060e40543c682c9011620cc441889906ba0c7c518804d1f1214b47b8943d2af63fa40e581d70e024a547d08b67878e3fe2518d0010a22135c5b18deb0a923772045c6b70c62083c31586250c5e084493d92a304b6512495890010a22135c24b4005811616344f9800512111d2e2888dec800b0aec36094d910f220fc37a8307004e1b343a580db000a55bc262879b0e451d2e013874b144f1bd4aa6474b8a221b3436086f50f361d2c391489d88d2375a3a5c2bb098a1394ab7805b2001022e2c686f5060e27cc01384330632083c312862f04221d2c44e82a3144e4ac402586d104ca0b6c4848ded0a223fdc7f38f870f36075c02c808110624904045900f0f5e1f3c39184fb0b29289e1838433063237b437a85112a9a3f4a44ec74b060e01fc2c6843306322274b5289090d9a4fc47f1878f144d242631287fa913b16342198319041e189410892b10da2227448482710ff5289e3cd8d6492130c1c7f28ff7055e2fda44ec307085a0f7c1628d6127e21444238901108d235723a5c43306321d2c44e82c5060e359a44ec74b0b1a1bd418389f3004e0b442968f6901721e6c44e8833107a036c28893671fa5227602a82c5004e0214518957a8e971d2c16882d51fa11d2e2c686f5060e27cc007801108660c642168585053a2274368874b0d524f9a464c5111191227621983190c5618bc7e892c5277e3e6c7f0879b29da3f5c2e785a51bf11d2e2c286f50022083c10892b10da24c543a58f6d1fee1444a7188c88e9710c431793bf16cd16364f9800f002210cc18c86310c5610b431284310c5e489c2c6833d113a0a8c3a582bb05920b146f489091fba40a45138ffc9bd310c43178f4b1eae3d3c513c6d10df64efc6f449098c4a18c44f9862b0c5e489c219842d0b1a0cf444e82a30e960aec16482c512120d04013800f00220c645138f370a22409a79bc30702262d8a513ca27200e1afc4928511099628a649d92a5092d289e375847d060e1cc437d8a291fa23fdc36886bf124a14443598935144e1ea448f4a298df610c431792c5277e28a43688de98d662d9e13887ba945318ac254862f0baa3f4c7cd8fe10a22) (q (ReplayFast.packedGroup 6 0x3d6c7b0878b276135c641a889b10664a8c1818d7106ba402c3c590109b6335b47a78ff91fee3f4402d86c72add35b615d82c51fa132ee16a872494b70844106853f0245227644684e50c56292c3188538911b00143d0872f8d961d7c350872287031e84365875f0d424d9a102ca4b1e4208140024271a4864e6a102cf311e761e843658433085a1894317820506ce3cb419e832707020b6c13895011e7a3c942cd856d1b5a38ec1aa8d6c87031b2c3d083671e5a0c9c39787ed07011cbe797842d1e8211c43c584691c450e0679782491e6218943178f3d0b1a1cbc02582651e4a166c2b683811c091cbe3d086cb041e084401286ab0ebd163621890732d52012c1d043678df61632102cf3b0f421b2c7958e2b19761d7c397820514b61e847958e2b060622341b38f2f085a3d04238878b11392236315862f05aa4efca9f94ed1e7e3c9c2e78f350b4a358a1b3cf2f1e5610c43f68f3d073e0dfc6df42059e561b1c181824108f63cec78f8433040a082c216820d1e5a0cf4b5283270dda56046768d5918e636c443a887905c203443c59241123e226c1ef835b111a09fc1b38449087654ba715cf2b0dbe1bec37c8f2d2d4a3ccc19380672b02490c1404cbb9976296cac04cbb8d8e00d443e92a52a82125a525c00514964fd465d4e039c06133c26590049c07400426a90129b4f00b40148f4a9ae30aecac04cbb87923f025b3c04b2cf9292e1e48a4b1f8123162cf88c494b70a8c3924a1d886610b450e4a4b8dea001439b879708660c5436b842d0e4a0b4450ec52d142f0cec3c0458d85a21c921e4c0050866083c10883c90b1a1ad495883151dad1ad629386b509ae13447fa46b59e661324798458d8792131400284330d6a0c5450e84d909ae13442c68f551e963d447a9802d0daa562424f85291e8a161c7a18f5d00aa552c0e481cb24f1163652c8fc50a520b243c48a4b0b1a3f5c50b8f7294971e247e98a171edd16363c48529059210c436a8f95009a127c2c383a30b1a3e047b18a17860654dc7ed8f768b1b1e24219842d0a520d0401482c90416285c1818f69017201541948a4f01ae380c52581490b19293e58d85451915292e06b81451496293c40e4a178f1200a41648a5b107a4a8c4a98f690172015419480d91426285c6d381451039296e01488331132036c7bb835d1eca545c9ec4a59859218c431586250c5e512480c86bd2a6e1e2437096a2943b1ad47908f3b1e561e2437086bd057a5a8ca9b46b5879210cc107842d04224ac435a8f211e763cc43c484c91e6614a479183410652287415182b129ce3cb250ec211041e09242428025041628746b88c8b04c636c406b8e32943b08441078249090a00941058545168a2c6c5bb826312d7035c5ac46b58422083c9588249086610b416484d709a23d4480590010f121b8424280250a520d047b786b501720154194854527262d147f382cd1e711ad60258f870052402c219820b085a0d047b780b900aa0ca452d8d71191629641328e09028a052440e858d906602021e4c3c91e520b2435a858d005225ac50e96a716cd28764b58f2907921ad42c68211041e4ac41248a1d090a009402582c9086610b4294928d197620c441c9241109e24c481184e31c563de402a89271fe21c1c98192a10b3e4f2a715c789281a38ac1948f6ea7973de47c88fa7124e04bc0e58ff103360e9c94a5023a0465034802530580aa015c7b992a11ec932ee01480012a3a02140e48f7300ae40bc7b24b678052084410792b10592083480c9001281a1aec495893124f620e424c8001010a158c0e4805900ae4c147f48fa11f1206f40eb8b6692d73ca41e486b50b1a00a4108820f2562001436b8249143a0b24105873719763fd423d86bb0a5a149c7b880b900aa5474419883124f620f492088430932249c07e85631fd20c7c3af8701053a0bfc131826101b200940c08f89028e054c4b5881c99773ca41e486b527a61636108820f25623d547a88cbb0b1a3d6a65dc211041e4ac47a8802f0d760b243c486e1281a4f2c4948f5325ce4f1a2c6c02f0b191ad679486b50f1232ec7a58f5b005a1636293858d1ea54f5e7a88ed78daa022265dc6b50f123ca4164802927e2149c7e246b5943a3ca416483c9281200a435a93ef19764f5c7eb4cbb88660c5410584e31976378406b8ed68d6b1b9402d92c3010a3f5c41c89310e22509435a86b91fa63f7ca1bc4ef0b0e127aa04c2c91eaa3d2c35e802d27963d4c372805b29b94f2e16485271eb61b84388940927954fee8178f9ea7e35a9c9f7c2c90e1218c431586250c5e5124ab4951f00b2015402b90191fd23dc47d0858529160f1c17453e7a0024b0c7e953d7859255a4a8f8055204614dc7b953cbad3602140e4805724f340bc7a34a1d9e5249e400287970f060b24318862b0c4a18bc50e93cb27a65124a8f9018a7a700a42c653cb9e963d4c961c05b2a59287600287970592083c10892b125863d447ad8f53005e503402d8a1ca587084410792b10f060b249e5900b20321b9496153cb8052084410792b10f060b2437092c325fa4002961c029284a24c441c808500b63eea93ccf2905920f247df80050f2e151429484e3086610b4218834116962dd49ec8707252a4c0c95085bd07ae0b341ff831517320d245b0503780ce2552813c0b92909407e03093ee92a7) (ReplayFast.packedGroup 6 0x225e23782048d3300142198051112e010418a8699011225d40a182a3085a3d247e289f106820cf429482d7140228524f8c0411f560c0c7ac8f6706523cca34cc00500a225d40a1889700820a8c36586990f2e27c450acfc11e923eaca8f8fc493e3001434c879700a2225c02086cb08660c544ba8143054610b45008529251a3d247d58fc51ece0c0c1948f408d33001436986cb0d321a5c2198051112e010418a89750286026c312854d0fee1a04409809b007e01041518433085a08149468a2313e22872502ca15140a13242699012944700fc02082a3086610b419e89f185a627c250ad001200e13348024a05a06640524f8cfc11f563eec7bf8fb51f7e3ec426494b8912f083c1088897131b1a7434f8024912f00140288975028610cc1078211131a009435588970f420b7479348979e920844107898d004a1aac242800500a225d40a1842d112e02243af87a313e20b4c1678471140a3cb479f83031fb23f447f184c908d22a42502cf73144527c6219820b085a0cf47ac93d91366285406b8a50912f3d24108820f131a0094242800500a225d40a182a30c6210cc315842d05fe0c5416782d913e2225c8008fe70dca019c7fa89751fce14b4a698f6e93e312147f690150de6019c4f8852d29a63dd24f8c4850c6210cc315842d1fe9225e2428433085a27c419e8f5927b229242648fe91ee24064a1e8789112e3dda4f8c485086610b43cb852d067627c42648fe91ee21b9ca6d49ff80be4e4a4f8c42d154e29241a8846f15212636002805112ea10cc105842d0492092c35683150ebe02243d087a3067a3d649ec8a15148e299c4d88a4d1e5a035c7ab8f5b1ec2132426987fd1ea63d549298f5e92eb1b5402184f30945050e7fd8051086610b40a1824904960c547c789f112ea0c0c4c68f590a5a0cf24c6c24b1e9a10b4b468f43064a27d24bac20b135e09247a580d713fd050e4c6843300a225d40208315007e009c8088ffb20623d247da8f7f0606254c43c887d11364a949c88fbf09fa357c0a185270a523f147b387891eed263602889750082404415e8faa92eb4044028820f042200944ba82c7057a0ac450280ab0d3a2632502d0110422083c0128975058e1a7402880050866281427e9073062a09d47da8fb10c4a18bc05a83950b263e2c7df856915a13e2e7c58f930ace2b42502c2b1057a0b1c058898d9bd23eac7d68fb104ea0ff44664975890a40447fd8051000a25d44c689fd1403050c7da498d8c4a18bc27e85490a8e02945048a05131a1e447e58fbf0fda179c2c98a00a0e71aac34e85490ebd40ce2639020a0233f047fdc051000a18c4219862b085a1b2c3d084ff0e4e1bd437d86f91feb0cf47ac85389f5349dc24b4f8580825aa27a8cf5706063f62796cf2d1ea13dee3cf87249ee73f2c2348fb09ec73eac15c8fb09e5f3cbc7a44f419e66285279fc6310c5618943178f530606512279ecf75064a3fb279dcfcf064a3da279ccfcf1f1e50f47ec4f3396b2026c6ac4f31841e0844241804300493cbe1818faa9e5b0c0c7e94f2b886610b4108820d024614dc19e4f27862a1d7a3a5c74b2a9d3c9615793bc9e4710241704f218d961e4c9704f1f8df61c9271dcfdd1ffa54047c84e3385aa51c2715cf8b03ba3e12702d4570b9d35c604293112735296e02c93cd2735292e0968b44913b083c105804b072a07d40bc43c9858a3fea028c3c91f82292c0028433041e10b410886cb0f42014418a8249113a3c8479d8e051ae23ccc392826305a20094796833d064e55048138a4914b63c8a702cf3b0422083c9588433085a1bec37c86f71bd23cb419e826300960c9ca768f251e7e3ccc798862b0c4a18bc79a85cb0b2a15a42d08e36913b227452586310c56381437c85389c0b22742198a4b00a20c5400287a10d9635c41b34db19e9a3fc47f490271ed535c6124820f04221214272802504c61c9a44ec43300a20c5400287a10d962274262872b04c635b66f48722997700a40178f50913b14a4108820f0866014418a92b1000a1e843658a4b1f6a3eec017805b113a236c41d8085055e0b147d68fb1173f1bec65d489d9f8a14a47dd86eb278d22362b493a48b1b3ed42658fba870310b423743678c6218ac29c4205840a0d9c5af834b173d0d9e1a4835116d108165ac820516f9014600287a10d96292c31884330c5610b43af86a100a21c9439182d509ca0cf452d8538840b0d5c5b94051913a00141c0820500a20a8c2c68d6c80a300143d0889d0422083c365875f0d561ab401280270d420e041028a4b086610b4028836700960cf439184c509f6139452d8d711b6220cc418927b25ce38144468fa92009381680d903327923dea6d8c0851c0a016c7fc4d71800220cc93d8d711ea222347ae4d719ae22234805900129ca3dba6b8d01b206653947bd488d99ca4ee47c54051800a1e84312889d0422083c365875f0d561ab401280270702081410584310c5e01441cf888d09f6164c0be81c9098a13ec6b88fd31fae3f7c00088c7277135c627d84e51b62381441992a329f24034ac08f5c913b084410780050f421b2c3af86ab0d5a009401386a1070208145258433085a1fb444684c509f6139444e8a5b063e0cf41b38cbb1ada36c47158d711c0938ae7ee8fd51c471bac97e4e05810a000402d81dd202535c641a889b1ae2))) (q (ReplayFast.packedGroup 6 0x210ca1e8fe901fa0c7c19490190e6e4c543cb85ba913b131426b92a720010d9e002805300a20d9c26886e52a521b9426880511e864c8c4b74367800a014c00480511f863d5c7ba8029113a0214418924106ce3e9403b8fed0de6248a1b3cfc31eea3d5c0028009113a409c814873700a60144014808510624b9c1e48017003201fc3128185121e01f4816870106ce0c7c0c1891b8e6e1e543c043679f86002444e805300a200a40428831108650ea07dc3c9000a014c0288fc3086610b410693171b4e292c042883310624a8c973891b08fa0d9c18f833b05260d0403b828901f63f647ab8f751f4a0904ab78303017220743428ce1032612c207dc47d000a014c0288da7010a20c442192e7262e1b942588a591ed23d2c7cd80b901f6064c0cb89f910312966002805300a21b947e195692a0a4f5a48dd0151e7e242c7ea436786ce01446d38fc30792292cb53800500fe0b94148807700a601446d38fc30792292c042883125ce20cc95180171fb23d5c7ba8fa52b0255bc813890f200e1b14814902d123640aa525d317000a002444e90151ea6135c8008ed714b1227626884cf099640847ca900686cf0f2444e8366924f3da49e48fdc913b01fc7e1879700a2292c98b807f025a2d0c1a58b52879301fc002807b07920b94216807508660cec029800900a23f0c2938d59113a3fb47e78f4d124e3f9a6acc4db282122760028053113a40a47ee8f5b2016249e26b9568913b369c98b800500a64e6c4448839010a38141978d591e5a135c7a843c9800a01d403d807900a601fc1e482e70a4e25e4028889d124e3de47ba8f6b28be3dba493c96f106220e492089311e62249ca7e90289e633fb47f8940d1fcd25e626d92a6913b014426292a7197638144bc84d7148e3f9c7cf889d124e3e1c444883901b525e67028cbb1eae3e947f68f3d200e02e426a89789c0b3dd426b8f6e92f33ccc8108831113a036c7c6496faa3a3d221e4c00500ea01ec02883c90a4e4f621e4c42d000a01d4219807b067601fc52540519f860a8c0288f3112f20f2442a800500f606fe15180511e620f2442a800512f201cc0df43c985920aec7ec41bf9e6218c431585390e6e014415184310c5e25e438081bf2a7e0b2415d90151eea3e947ec847d00b61b5c42a80051eae0064004802901724c5413a8395072e3e343dd81cb025e50ac18f80fd108a211c40e88d5106a1a3c2578083200e131495341bf85920f22028c05105461b2c3d093ea80a301441518e0510aa51c400280790c6218ac038853880a306fc1518e0510aa3ca400280511e8e0abc7ce94710df601ec0398fa717ee3e847b28fa3099e409a028c2a31bba0144218842d0df60f7470282a30d962154002800904ea06fc794896f072e540431786f90c4a165c7c284072a6a0abc7c14f8583f6104a4b7c2af12dd0146151805090ab011c42a4e05837e5a941518e0480a31b2c0284f7b8d963dea350c6a10ebd3d8e36a84831fae13641258631041e18ac312862f042201347c58025289201dc3728f9b03a6168ca0988d712024abc9594f31837e3ca261cc1ad03f922360f280aa90ab1b5c1898272837f21547d6806d037e0a8c0028f851ec521560df82ad1f6106fe151862b0c5e06fc0e481f103ee07ac7c78c3904964efc79885cf1c0a21549818a051f2e3eec7df8f7f1f6a3f1c032888c90ab092c79881eb03ee07c41078211098a027c6f48025119a12141d38f971f763dfc0328fb51f7e168c42a4e058d96375e37d8050987306fc0f581f7054618ac3178c3912fe1b2c2768e05289530e64bf8f8f1872049415184ff1bad049609280049baf375c0574c39854630e27c7c2a300d201b40378c3992fe18ac3189030837f0a8c318862b187206fc034806d00de01ac7ce82b1206506fe61c82a3041e0834002803d016237a47c28f8f1f2e06fc0de83cb20253e3e1518f8f2a7e3e6c15e8fa49f0b0c4c7c250339f4a40c6a388538a02718ac31784ed0a02172a61ccc39202300246ebc03d000926361078211131930e661c812b000a024403682a31bae25fa61cc975030a0a8c31586250c5e02cc05584fd09fe139c03685cd244e16547c182b1200e3e3480a8c3920413e0e31786250b2a18ac0c285cd1fd63fa47f38f831873168c2b481cf1871401646394169ff71b141c1949a9feb0b6c274427d855e0c940e883ab2af64c4413e4fe58db250da7f1d24325c53f6e219820b042203b40788fd1808e0c5a257c4cb095d3ea6105821101e53e4e095803d015d3e2e1078211049601ec0124f738d8e00ec98492e29eb31b442744f55855202127a0c077078e0a62799c24310864904140827d01f61a340c888189e5f196c1184f27977a357e5e1880b1741294691c846a949b00140048fc109ae136426890011f2a404a523c4d709b24012511c07b29cd28569188b2893e3178c0c68fa292ff3f041588fac92f30abc1648fec92ef254c4b8cfdb06b925be1628fe48d330c9ca01939a8287074c2d192f880a31e843924005800a01444ba81430d32029c0508433041e08444b7802504920c54797897692df014434c84e7000a25d40a180a9014e13fc26282a30866082c4b789711e923ed47e08fbb0d7625fc18a89f101ae25e24bfc2a3085a0b3c16c8fad08de3ec4033897f07d20a0a4f8cfab1f6a00ec3638fa92b01) (q (ReplayFast.packedGroup 6 0x18c4219862b085a1894317890f068227e437d807725fa1a1434786eb1eb64aac7d3956f0172249c40e82d12a8604bc14d83771c760e9c0e883f508d21c943cf903493f312a46d893d92ae5243e02d80851062490400280731f8a4e6c7d6433989e25042140c009000a011c0228049004e03ec0288fc3086610b435a82810df60ce448789f906820a7416a8a3100b6293452781d714b2021c525883125ce249a52cd00b29c23dba527c009000a01140138e231f2129367118ffc9497248c0eb938910f928c68008f891faa25647fc49f9841600240028049008a1ad47e180fb0502243c4fc812701e20bfc023802700a23efc7bf8fab295e3ed24fccfc301f60a0437d8bf6921f1bec004800500922fdc701433981f60a0437d86b5001200140248fc313f2380c7e180fb0502002400286b50d960224072833905fe38cc02380450092009c0288a4f10664a8c4878f871fa6553c7fb490f9f8603ec1408009000a1ad400886cb0112039419c82ff0ec2011c0228049004e01444878f731fa927e627d8a30921f01447e1808525fa20cc34286ef24f64a8c9718fd3121e3e02140c2810d6a3f0c07d8051149a002400280491fce3fa426580271c463fc2140c6b50012001402480fb00a23f0c13c80591496380c52689f927b2293c418924127360a043799018949f009c0424a4d8f421cdc37a8a1c949709e435a8fc3148e03ea445c6f31115291e00486310c562fdc37a853913f310cc216833d000a08441068127024525be3c987808d6b03ec37c86b51f852566363957892471b1ca6b491992322c1c0a58b1c9233054c0a68afc909f1be435ac6cb0f420d9e272872281f701fc0288fc30866082c21680fb06ce13144328fc109a2135c5239001123200240138045008e1ad47c38fd3201614a41a086bd0f123dbc02a8329149e248c0408a5b106620c47f392a3109e1c1c981927f04ba4a842cf83a7028a066c7cf49238392072c9fd4919890a01447e1820b04223e2c99680f31fce049c17f83130dce3dbc7e98923005a490c48546e38492011c01243679f8203ec03f8fc306ce121448c8027005e00b40158f8b149a1b8a48cc3670a4e03ec1b38919090a01444b78f8b00920114023900b0f1225624b7c0fb06ce24644b780511f8629347f389f900b2292c0424a4d8daa5432525d3d9149525be7e180510012014c03d80751ab202147f395551edd24661b380fb00a23f0c1058211091624644b7800900a601d429380f305fe0c4c0428f731e76292a4b7c3670a4e246435d848b06ce03ec02889f927b225bc02a8085149720c441c92411262525c798496f9ed625bc02c895493f3049c795491981f60d9c2428f8b008e011435d8051123227e4a0685271f2127e60288367090a3e2c07d8045008e1aec48c8a4b106620c493d9241109e230c29384851f16011c022807f086610b44fc8341144649fc17483c70e0e4c1403d848b281a408c9e584e30b3e4c0a4fcc0f713f1292e2428f8b008a011c35d89190e0e0214000805503b24c1429b89f9a81a25be318862b0c4a18bc29492aa92330024106892b126249ec9518839093202140008057039224647be9445205e38aa48cc919202d25661068fd31f0e1af480586e10e2224ac49892a310724b7400080db1fee0724a228f9e921f33944874919829a0972487cfdd1fc23f7c39b87af0da64c52371cfd31f0e1b5c42a831304ee0e54173436781f63f0c1b386e3004e00bc016802b12b201447e1820b0422243c07983131fa63e0436a92b31f2a16447eb8f631fbe3ce497f89428dc71b8c4b780511f86082c108932d024e03cc7b882ff062601547ea808510ee242a371cfc30e6e1b8c023800900a20bfc07289192546242c7d549198672234ca0c8fba86730844106805b00b201547f48f710672048a371c047008a0124028820d0dc620cc042800100b6016402b81c920023e247ea8fe91f421aecabc94451ff11b8e0288fc325461b8c7c393e71fa61e0c35e825d0ebe0e0c369900c8dc74a8c93d80511f861aec24c856312de3e247ea8ce504ba406c1bb814d0da600043e7875f10721ebc3c18931203a1b8ca12436781f60144107820b041a0d9c125891912de4064370878913f2503435d892b126249ec41c8499010a00042b1805300ae07247d081bd078e3fe40eb93a71f1127e60288fc3041e08448008483009200944ac80532a5525be02896a6921f082c108890f024e03b248cc24b00a23f0c107820b0422009c001802f005a24643c48959290a243c039802509060f249f349598c62082c31586250c5e08441e494489233082c10883c91fb9243e10582111ed20f2618980f286cf0d9c7e286e700b20144980436781f601447e1820b04223fa47f8878925863f3c189804701e503ee0288fc3000a002402983c901f601cc038890f149a24641b38f4d1fd23e7401486e5010a20c441c92e71262504c7988f951fd50d9e028800501f601cc4878fc30792293448c807100a61b9c4b78cbb005200ac7a98f4706ce3d6c7a2903712b21ae47a793271eb925be002805300a202144189241292e0c9c02886e725fa406248cc00500a63d5c7f69029005235c2487c52d01f522760148f2486cf3d5c7a38f4d1ebe134448c40fb87920014029801900a23f0c07d86d706ce40547b88f5301722274a8e88312482) (ReplayFast.packedGroup 6 0xe923bbc77707394c46130831ca6130ff461c53058ff659dc981c2f920214c063f792592ced060e92c8182a5ff09941ce52e180d201c40fd52d3835612ec2e852c38ffe4ac691a822ea55f1ffcac1822ea55721ac11552a1849e403294dc29524e149e6b14929b1e5d495607b8340a44f069c71d513585ea10d286cc1a3286141ce03480aea0770674aea43c5823a0f1281cc20303fa01ac0575035823e5052819c20f06da4942818c5fb0401045608d8114a05f09a40b583a4a05b367c1f38ea0a05709a49975029a68600243f4502380ee0a727d8c15f02e20092390c7211f61408675083e9188940760d28e3aa0370e947a88598a0331cdc18b4c3d85d610d2080c42f086604025f0cc3d032e2f8280bc42f073d045608a8024a02b1a7c34e842f05ee0e841cf804b02b60092519c48714653a6660b8e99031a347a3ddc36f0f75404e1cf83a115c3012c1394adf95be2b8435950118a121cfa806c36d0049402e42a83a2a00f0a2408d833e9ff30cf47fc83408203498c0808434a00311242228d1e9ffb01cc9df4ff980e623327fbc26105c93fc61b784348fcf1a6c34b87e69fdb1ddc1d14feb886a498c17a86b29fd3294496b4fe780924aca7f0c06d05313f7e178809124aa0c527eec26906393f6618b8fd7871610d27eac175044d3cce3258f329fa717fcb1f4fcf88c210d2525c26114960e727e2c1970cb208ba7ddc26705d11dde217831a8ee71dcc3bb86b29f6302a47d6c26105d13e9e1358fa585e20c5a3bac7750ef21aca7d1c2bb2add3e8601b954a92831fac4a04f9f88b611c252dc2af14b509f602c827c9f3b082cb454f3780b23cda6f5c4cf1bd53e6e15e95689f2f134caaf4f91807652d27c7c06127ed3e3615894b29f1713249cf4f898db2127a7c3c4552be12c363288b0c86731b1419c44af80b612ba7c2c0932c8d08b632c822c81b700ac06d4f83887e56b27c0c2b52ab53dfe26c94929efb00dcaa74f79857a547a7bac2c325853dc602c950e9edf00e4a5b4f6b80be51722a9c4810aa50da6123836885df09141774823848a208a7b4c4411e7d1ffe32d87fe9e431144790492780de249a48dc6fd12353d9e26a93b899cb00e46724f6583ce585a7b1c64b2b4d3d7e03c95169ebb0ac4a1e4f5b88ba4eb27abc7870dd60ca439887709c77199c71d4a058dae28123d9c3930f65225e36c88969ea712147c54f51809e52927a7c64d0fed3d3627c945a9e9701ec9814f49809e4d5a7a2c457246e257c7a24f4788ba59aa7a2c65b0ffe08bc3e881850b9d3d0e31c86729e7f1904b4b4f3d8c8211ac92e96969e774a9c43283149e7349f4b4380ee9e6748b493e80bf25153cc60b982268fff115c3ff4f2d82de1f341d04f2b850e4d42790c6572b393b5e32d923712be08bc1d787fe9c77118c090823e9c671c0c2e184c29c57202c32986709c0b24443384db1831648a26d3c6510c7619c26b8c1b928a935b6969822e9ad719640c6822e9ab3178433a4ce18caa1fac4038673128224443b09237267603dc1184cbb902211d25f4c66716f7044491e4b518ce22c7696587fe961b176492b4a5988be44d2527c51d0ce529360d2846107a5292e2178a4784c20c5a518c33d068202fcadf4a17ab560e7a502c047062609da4fcc6d327a10a86150823a92b700b435e895a8f6704d43d949f180b2525a493c4e71f25243e93d92a32871225e026947a911713b4a2d483780761b1c24c479380d604cc0f281c28dc71b8c16482af21b11b8e81c82b1207518ae0c6818f1a45163610782110dc50ce61c1825c85071b54a1b428187662a1a07dc3ab0505024607d80911e51049620582e081230ce40488069024902467e18281012220dc037897507eb3ed47df84c71f75024619c9011050201443c984330c5610b4317820d00de0244036806b011e023419d85cd1ad62fa444b4339a0221e4c19c828100a218ac317806f00da025c04a806900d617342168433067608345a28b01165a2d440c688968673014414083f5000a10b4036843300d20cec2c6833900de18ac317806b0b9a3f0c106888b112e2d2c0498b0c912f3e741928f64911725d4502458d80de18ac317806b0b9a08345ba8b4516f62cc404989f116090ce61fa80051f863c84037833887eb40442c6428187ea0a040378837a0221e4e2c6800486cf02b405781f705c50a0607d8f2920221e4c1b382811f8610cc21689750b1a00140368069067620dc0348f66906f01b45008fad29860c940478b748f270a047e046b580ce222a1b3c0fb09fa3ca2140c0fb0502140479442819f861b2c14095f31f863c841408051086610b419e836707ea01a49ec86b50f2620dc047872a906f10cc5ac8b4505ba0c523c9c42d05fe1cac04782df112d1ad61b3800907ea1636095932c87eb03ec79443c980761b1c97143679f86291c7e182810d9635b219cc6310c5601a429c42818f423f0a07dcfc305020d9c35a80fb067216321b3cfc301f61b2c3d083c90df20d9a1e4cfbb050203ec7e183f5005a00bc1058211067232ec1e48fd28d0b0b4442a43f585020fd402d8051010a20cc9518fc325fa1a147d482ff06264b8c7d5468f80324c821facfc301f60fd429686f50e6e1e4c219842d142e51c4168931727e90fd602d8051010a20dc457883125ce4904419800508fa0a047e180fb0d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2b95d2752d0e3ce43f4967aae53156c31957278c964d02b92d6b520f52fae1e28beb00494efe43688a9277d5c8e2059608ae43113c22b8ea2ae3f0bb421e888ea77f0d941f293beae3b1a5c36b954eae374d04284875ead73198cb5c5719aca25a1c0bf56ed81ee5bb2961c45f050e115c32d8f2b25860f52b8bc6d90f9d5c56226836506655c4e21f8149070a3e0ab88c7b90aba0dd2b87c75b2d921fd2b7bcecf2dee3a82b86c37307a95c2e143845f24695c26143845f24e15c1e27380ac9007114440183b8ad875b0c7505705803603b2b81d23712be49e2b80c121267557d622c95f49993053466456ff87de54bc7c156fd8492092c17156fb831e4cda61ecc3d11615be61b883d6adef0f8473a56f5888a112c75156f3831a07821a2d23712be3cbcb1480f706895bc676783ef18895bbe32c8f10addb06143e8876124cd0d163b08344add71ef43fd47af8f5e1f8ab72c4592dc95ba63d796710fc55b9e22e8cbaadcb0ffc23956e3850e499ab70c45b07fe5b844028470adc3117c14383ff2dc221c44b387ff2c521f443b0963aadc30ffc22b865b1e5e08bc07b81852dbf29642178f2aadbb0dc4795533788a21f6499b8f20adb70f9475056d38dae5b4ab6cc29306755b5e1b88434adab1b4413a56d3808209d2b68d23712be4abc2179278a72f06b43319396ad9f10fc31f8153042d5b36222846aa4f3115c93c4fc5889e3f12aeec85f042d2cde0278b36870b21844528384876f065c32c83b72bba08bab65c2eb11615b2618c83172d8f011ca68551daa3a459ab62c047008a0e72b61c7d91e1d5b069dd8f68ad7f116c65d56bd85ee3ce2b5dc66724b15ae629c84b50a994a3e3339259251d535e39c8538a51f118c94794d705160402b5bc0f52aed557eaaf93b0ad6b004c00480eead6718cc2e2924c9daf114476b885cad63196c22b822ead5f1f3432487faad57115c76b4f2f88ae3cbab54d57700820e729dcd3b9188940868108ecea9af0484a6b4d47831e062c6a356a78ec203dc19f56a585ee5892b50c24d04960cf2b4fc2932bfe01c419f569d8a124d02b4dd5dd076955de1ce957704e55a66145833ead2f1df43bf86b2a557223c955568b92be5a2c3b09628ad171fac2278209246e257c79795f301ee22c41758340acfb41dc19f41b5836a06bc012564781e25892b1fc1211c76585ea8b8077067557ce228865b0ffe0ec41175517aa2e0d02827d05b20a20aac82755f18c46142c79c55e78f461feaa9fd53f1e9d56fe3a087f4ab5b15542cd85970bea2192ad3c55d0c654bfe0b892fe8e9f199c92c874ea68b1f349a2559d8dae0e7aac1c86d10b20782abcc7bd0282595255ccab515720092957c65b08ae48dc4af92aeaaef0e7436d83a0aae71f442ea556f8a7a18329e6c46127993f3e1b58fceaad307840a09650a97719642ee94baaacf17ec2a6555f90e2109aaadc39f0dae404aaaac5e9091a15bc30d8512aa9f0b8c174806d2529553603881bcaa97199411f5541aa823b3aaa2c45d2479550e22684551d45534e3339246a0ef1c143f15071905a259a832d07120ca0b0483b5439a872534c8295541a6463c6aa9fc3992ca154de40b92d8aa5f49742354d6d8aa219646b6485790ae078aa8fc63f2a3d54b69a18009265d54ae326965107321fea5f5c1a3288d0fae5f583eb1b0954a631f843b2a3f052c10b551d85564542a8bc77f119a0ceaa89c1a92bfd0e462178391062d4d9e9b38eceaa1f0e6c1898226aa1b20443ad9505ab5211c27eccfd9062e18941cb87fa87170e2ca5a54fda56654d40248314a9d709a49e354e784d24fea1f5c3eb1d4153963808780a9c71f2c3ae87f4a9c344d43c052c38fa2061496154318dee50c43f154dd8c52038406554d78ef60cfaa69c2c9055e4742a61c3c5288d40463a990110d6552ee2a88d6ca563115c32d92b12c5148d622b9234a96f0dac1e954b5861e10d2a59c23b00e248f2a57c95f1e41529601e80aaa9370f1411b54978c3e188c29c5407a80e14e2a49c06b0379522e0629343063152162178314a0f700f4056506fa0de41eaa3dc70500e60a72a34c9631e41517e03480af0016048aa2ec4ff0e55516e9bc806b015551261d99150a88b196422b8f21032e4ac2a1ed43d057e0acc89f543da0a20a9c8275439a8720ad4159905aa87345641659050a86f46348c78785231550c634d8724871f0e3c21a54258a0a14621f5c3eb188950561b59409834a29341eb8705053a01cc11b540384d205c41ce53fb807a0c529fbc071018948d6178833b24e203dc3b092351e5d4fc614a833ca7df117423753e786820cec38093d980da23329ebc45d08e54f4e036933ea70301b49c05235a46a58a29e6c1b52bcd4f2e32b8f86a4a30bc49474fa788c649423acc7591f4d4a3e231928ea78f03a418a52578bba495a9dfc18b076d4ef60c2823aa7733b842f48f029fab192c7ea53b18cb64b5a9d3d42b2bb249fc14c962f274b01dca16539fac6a49fc14c939380ee1742837d06f055642826c0c44507d211aa60bc41322dd2fae5f583f307d236025f5cc1707ce2faa9c8c42f07454e262939188a6cf31141f98d9ea6af0bc43ad87fb072e0c5a947c77b251d4d463e887fe8e9f0f1491e474d8c3e1fea343c74f0d0e1d32993c81722dd4c8e4048f18a643198c7a5531782de) (q (ReplayFast.packedGroup 6 0x1d6c3d285290f0646ccbe357cf84d240bc1c8839caf9b122435786a50fc61752be4c43b04315ee6bdc91f709964812bc6cb2f0cd21d6c29e80f7100a1e0c30697c92f9a32fc3d285292f1a5e0c05f97c6af9b1d6c3c1864d2f5e5944a9587fb07360c5c17880c5066201d417091b30f4a46eabe4cb2f0cd21d6c1068667022e0474be697c9024214f430687830f4a14a4be38fad23655f3632696510ff649647d8839b2f97093418b57c9965e19a43ad952b022e14f430687830f4a14a45d297c7af0646ec02480ecaf8b5ee484197c38992422abdcc4d109ae47c2bc2c6390c6e38c2bb7cfb125425dba79fc74101212cbe29e97b9165e08d4b258cbf102203dc4028f3f197e5e04bc39784af67016c7c54f3faf66194c3388911122648dc42f8f3e846b199c923811d02420834204977f0f4a0b9c174929504ca1a9411a54c58aba5312429c85303315f067b497bf90be244c33a4b2faf7214f440888052c962cbabbbc6390c6e2eb279fcb1520123cbc20b8bb316da3cfc5954b2f997e03dc5a181212eee5ecc5978b3508ae4022bbbd7812d275ddcb498353169d52de0d694b6af7b4a9c24f92d10db20e928f4d1e9058a0b1c84951e9a0fa0b248f457bb8d9a1b441cf57b98cd214f430687a30f4a14a4bdb80f1174a5e0a8eac2af059247525d2d6932f522e92bd7d7af09415e36bc69780af6f49d4b4387e8877311441dc55e38fb23b221dcd5e307713086bdb8c210bc23aeabdbc5e70bb2308a11ad1c3046a07e25d1cb6d17020d245d14cbf8c7618e431b8cbe9fdb013c7f64ab38c7218dc55957b59e2e176478557b3968259845d157b1acee1fea5a8c65316a15ebe0b88049043d08d608b90d9046a498ab20c20b2f5a1934b2087faaf5b082c3268632af57061483542a18e0a4cf4150577f84925dfa58acb6b162a3da459c57a98bd62c42bd3ccf31ed23152a30c36d28c155fe36b957ea98b0db4a6257a5863a0c5c998842f2d895e8e02a8698965b19d4488923701ee2cb432a82310892114c5b95769aed217842f58ede8017002c0048122a8ff51fc5884b9996962e641a68b74af43244c42f8acd9d6e37647b48cb695532aa42f28accaeff092c170569190be3da2b2fc6d5093d3f9e36a8fe6a73b34bcbbf8ce8a36746ccbc051d1a62209847d2952ca37745fc82c918d231e462c8b986eb09a212bc35b82c9273946ceb489693069a2d3a8d7c06f008202ba83fc869045d41ae32a965f045d419e0209072a0cb07ec1ca8200854f0a9c835906705560b0c832506b854e0b2c15a9064a0cf419c15b91ae854f41ac83f82a7057e419283fd1d1055241fa835d1bb23660acc83551c382d6056c1e251b1a38646c415582c320e946c683482b72361470e8e1909305524752bcfcbed0bd6363a7f6c049009a3fb2bced7671882176461d5773aee63b22bcdc4c30d461582bccc5e70bd63b72bcbc1a70bf61732bcac07100e652da597d661165d35762aa93410a3e17325a1cb431ab94036931900d0869456e194832522b55e4e4728672af235a4c5db578f8cd2523abbcc6550ce55d8e17482e704ca49fc29c8623259e089a6aecb732ec65de46ae51d986520c948ec578daf0e5e2e5f285e71a895e266a585d91a893c8e1308f22965b2cc459a834d16595e1e32a8449105d5e16b498b3a965f2cbc1a98b2caf0745fc82c90af231a462c014883eaf033b042f28eacaeff0f9c691577d9852179c760577b88a64022bbcc34716915ddeb498b64aeeb19543288d4a905f20bc11857738bb23b02bb8c5230c655dbe11380250c4204fabb6d7672ed1598632a84492cc15dae3168538968f0fcc1f48b46aed331042ef8c2caecf17842f38efe96872d0c5ac8353168916ae32885aaaecb17847644b4386920d345a15763868e2d7a93cc95f246e0bc422f9278aec3192cac6575f822259b2baec01500120602115c453041208aabadc6af0d3a1f3abacc46117d1590e22584491aa12f8678c8be12b420d3c72440518c4a590c028575788b211d2aabc6490c261fda5f0cbe11b3d0e160a983852d9d4d3622b818b2ead44b697686f526992f8673a8f1b08ee0ffc2058bbd16f63c64bac820b2b4219347a796532b8a1b4caab875f1c9207045f087370ece44b2bacc40b07be5d6cbae8c4506ca5d649d8575d96f6353abadc3ff1d412dee333845d16f55d66435885f1146335c21f81491f060e1c31a87bd0fed5d5eb4d93b0845748dc45388b104560cac1da55f9850e57e2baac85d1f055d4e1b2971eab0b06a414983d8a6c34d84ac2821e9d3310d41dd833a97c32f8474c53bf889e4efaba8c08710ee4b8aba7c64b24f95d3636b8276aa9b01dc94a4d47ae9255325f0cd4717c14f1e13193c6ae9703a40b2821e82730f3c09c54d1a9a209d436b87f4ae93006c00a81229cd7052c735574585c60b840548722827304e4ba257478812099404e82e0ae8b1edc1ba43b7889e0edaba1c6490ff1566621f863f2b315d0614c8fe100ee07e2b9fc20704123172b6ec19f2db94ef633393bcae7b065c99b573b835601a41004f318c9603a4798573980ee4a4ab9bc2272a7a0c52664c14919915b4622f96d0aaaf1b4caab560d84a6453aac7d58f2c1a1fd2b8dc0cd24e9555eb8d9556ae6b1aa43af5733847a353ab78d6f11ce95cc621b8386ae5f198c7a2572d897e) (ReplayFast.packedGroup 6 0x47a63298d56a3b3194caeb8670a3ab112c22384451c31438e5fd85e11bf1435e8ec90d7064e438a8ddc441043107a62a281e899d7194c32a8cea954b34647908d3095472b1c55285d915453eb6009800901e52b1e2ef85e5158d3656125944096e733e47b48c60946754bc10c47ef82b653120f4c79d03d11b8e3298655168108d62248d6a83d307a43f786690a7a1e8cb57860c83d307a42038d950cd2592c1fe84090fde0f7c3d285d7046a201429e87a30cea5abc489891d0c06217c4608a331f5a4e9c5aa8b3f16521b8c8ad8b73236711249754fad867e4d5c9f9949683d31e943f7880503d23eb4b2585d70cea244c42f8a3396d62ca42decf69176107a64088d950cd2592c3d287ef0bae08d4402853d0f4619d4b5789111226180c91b885f03d22d0cbd28a33035a07e41cd87fb292e288c2de83d8946728cc80ad43916a928ce93f91b283d3198c519833f2606092c0f4836b08be06b41eb87df0fba5a7c1a09677202a1aca0f4c33f04964c0c3318a332c964fcca4b97b10e0a50b40c281e9280e5f3c59f8b2916d648a47b48b9aa3675d04b1a81e928593e3633185388fdf20443ce8f8d0fde365411a87830f4a3eb429e87a32f9646cc924820304025ef40b58167266232fc135839b2376061440295f10ff6198c3109497146612f42e492cea3770bfc8ea96b327e646ea8d9c7ef0a7a08d43d28f8d2f523eb48b291e92d6658927c7c46508693e363ce82351f1a1e9429e96930f061e8c8d984072f524164867918f231645fcbe3832909a202dc7c751b38fde3e3411a87a30c4e525c3d2853d0f065f4c3fd9357072e1f2c18e93df23765da420491b2aed35e74bc686630b96173499e82e49f1b1e743d287ef05fe08d43c1853d1f1a101c20483fd27e65f4c19f91b323ab4164867918f22ae4754bd14f8d8a7a1e9411a87832ed2119c1fc840527e65ea4867918b1f1a455abb4c53d0f4a1fbc11a97d30eb65da41fd826105ca3e9493f576988262e94b59cfbf20b2433c8c7918b066e0ca41648b44ad271fbc3ad952aa80f198ca6294069697198c2e647ef96961fbc101816701e2492429e97bd0f4a1e8c11a97912fc1501e0d58a33280d189e313976aac8301e426155f1af125ed4bba84572b5741fc33953058caa5992980c9130ce52d2ebea879d16954a3eb5a927ca51b115c4a04b4b969614f4bd44fbb98962dd62f58ee696971fbc11a853d0f461e94bde928f0a7a1e943f797bd23d22d2c174826505ce5dfc3d1878316ea57c4242807b1e963eec981873f05f649fc077802503665dba7ddc5250e0e5eb25a5d18b20b245cc26b8b4a95532d3c2f38b008fdf5f543ce82350f061fbc29e87a30f4a20445544b75a3765e0cbd780f09553525c3fd87cb093e46ecbc0969308125ea23f7c7a3046a14f43d287ef080e0fe420293f3067e2dd4bef47ef8a3e14942428fbb072e1fbc55483fb05ca092c383930524fd2aa63e5849f073254ac0788aa903f601e400296b295531214bb497e1097a2aa4982978c9f771fec3268fbb254e4b441d18429085e0dac946927f05ca2d0a7ddc0f11f761024bd497e09f7703c47dd83fd27e60cfc5a14fbb974a5f826cac79d1f75362e6ca8d8b0bb236326cac5e50bbe3652967c7bb20213fb67f684a0a0231acc17a90109f7708d47dd86690a7a4b3cbe997dca59f3eecbe982350cce551429e82350cce28cc7dd875b2fca5ef4b2085390a161e947d692512eda4c0496795ab06395db6bb68b992fc75ee4be152cf849209a49675641846a3eec3d2853d2fca3eb411e9641067e5f8abf2cfbb0eb608d433397e50a72188c3fd8397062e10ac91e57c3a1065f0c84957e59f761d6c29e82350cce1e9411e9641247a10ac18b82612fc746ccbefcb5523ab475484982b120e95e7e34b84c29f775f543d18fbaaf27110410b5763af26259a58ecb1d0ce5575eaeb8910ac4b2c045a38b48a7df10a41cf530182ce080a7ddd3ef2c4a1e94173977f0f3a14f4333820d046a19a47dd823d2c825d8c29c860d0c06188c28481a726021c14a16576381e20ba413282e72efe199c51996410a72142c96797e3288d590693f8d711e954b3e311850b0ff643641cd81fea51f03c4bf04fbb8f4a0ba41328fbb0f3a199c106864d0ff61f1c1cd928f044e5d8cbed92cf1ae259029f7d62527de5f7a9f0d3e10a715db6bcf979d287235c49cf56258f3a08d433395452a5608d433380f114661e0c334823d2fbe10241fd923d288e10acb12853d0f4a5f74bf182e5267a49fc29c97c70c5a172cbb657e38492545413296852ed35da4bf0d173215e433c8c59059231a135c4645301a6021feabefc23d16855f76306966d0c055f6e00d800d01dd5f2e12497caa0570c5c8158318afb319343fd42358f3a08d2bd6d7ad0c9a1224bd857d788962502ad5c0ed04d256acb6257a9af522ea2a30c55928c108d611a97d58f465aba5bad79f2f522dac1a38b749f9f08347e74f3d88823cf2be9c75b2d5d5e365cc85eb0bca2c3a11ac8110469474624486af0d4a1f8c2e54b2f9f6248b2596c6530ce508d6597875b100a5e34b25823523a25f44be985d716595f4608c82f12fa24982be9d48b001601c48329330846b19a4bc6964b165e1d6c29e8117046a180cb35842b06325f4618b804701d908d6090853d165e5e3411a81172c96))) (q (ReplayFast.packedGroup 6 0x1f0424284832312131c8be50758c8e1a0a834c7c1090a11a48b18483098e4582360c6c12fbd3e7e54b848515be380e269918095bf12142419170952f120c26384cd22e91f068348e0305460a142418adf20fa0b7416b82df0f82478c8e791eb23724b8c8f9806710ea4374920939b23d91f06bdc8e03050a41f416f82dd15be41a415190750f8247148e4878f08d22a5c3cd93fd238d2a5e23b8a968f8341a483a80672f72380c56f82a309063e7c8fd921f25c647cc43a90e524824e6c3e04f9faf72380c142907d05be0b7456f84691f3e0c1454e950514753e7e23490752f72380c142907d05be2b7c26286a50d3a1c8c54e879b1f3e486c1938a62a0eb5ee41428e0320fa0b5c8ed846905be41d28f6c52d23d95ee6c02907ca5c70c141e451f3860a5f8284dc61f24592b7e56f909b0f42462a84dcadf2ffa462a83ed18b15bf41a42418adea0eb11dc54e493d8dc224f2834c48522fd380e242917f098a1a9434e87290906462c56fc4c922e52b5618190c2850b0a14c014aa186be2a5c4058af486bf20345504285890612141428acb098a1a9434e835f0e45267e35586a50d3a1abc56f85eb133d0d7e142848509062b2c3d287a130120d7a565d7b9099e136426a91f2850b2b2c14287a52f862b52142cacb30120a14be187a106bf2ba42f2974315a10a16242848321362b2c3c184c50d4a1a7400c80111c06420c8458ad50f421e6c3949095212e0a8c3758731050a41f423492e320d252b483a832700ce0d7a971c6bf00760c143b592e2850b1cc424190830d7e1214845869d08f20b5416d907520d20a1418289350e915f0e2428483301e421626384cd21092b5624284832f852a864038aa095971a7435284c51596120c24297c50e46424a565c69d0d4a13142428acb098e602a565c483090a1314352869d2102420c266872321092b1e5638ad50bb62b2aa4ec48509125272c04d8033012131c2678483099a4214262869d0d4a1504391580fa1026036269908cb0131504c018483090a1314352869d30124204c05c4d30e464232c04d8030906121426286a50d3a136426a872323e5601e1cd831cb00712142418f35a2e645fc26590589c0712142418e031e6956ae32a844f2b55514ea29916cafef118c91e4bf78cbe18ca1fac48509062fdcbfb83f497ef2fdc24384890cf65b1e33f863297ef5b1c2429189098e5fdc8ca4271898a1a9434e848504e260048c44271b006131426584c7300a4654831869d0d4a1ca43918bf705460b7c16e82d70f36468c8b7914f22be469c35f8270b00b1314352869d300109c601d806704e24b8ac01c4c50d4a1a74241917d30031e9439157ff829643e2bfec4c50d4a1a7439154b787fa52dabfdc245048e223abfcc53f15595b1eb6384830cf619fc7da9258ad1f112c23551d1ad1e12148e881b913dd5fde3408fcb2feb19e433e9258ad8f120c8be449b8ada126aa1ac6c12d8d0f061e09434a94b04aca5257f38e6e1cec1a046a18d2e1a82bf8c3ad064e09fa48fc06d27fd1dbe02b876e8fab1af4388476f805a074415f8086850b24fc92086eb0486019c193891f27360a143b782a30faa515c84c48c780b24c744639178ab83451c15d9058aa4b1f34ae05245808649128bcc6bf2a4944968bc91250b4a461a8bcc5a30b4244c2880d17921ea159c88051798ad615a48bc55db8b2a576c2cb57ef8d824b8abf6c70b1aa55a266cf8f190e163b829ccc6452d114b8e18282b925c54b6e0fb80b0911b01ac4465273a73249cc96d5525806a54923c9c3a70b3e1e4abf5c6e5095d5fa602d802b03ae021aa7fc04b29fd558e37a9562afcf1e8439357e592663d7252ed3f314ba3d2a40dc81b12851a663c38698aa4b144424b495d89ae549249ec6b7127913ae27585bf03da2572bf0c6f3054a3dac92183c8afbf0c1497150bb860a42eabeec06d00820b3c05757d58cfa16e2be3c6d924755ef640595faaf5f1aec2649358af5b1bd438082e4a27f413c16182b7227d5ea67a5851f26815e964058e2b0a3a5b32bd1c76712815e36330845d04755d460c592d707ca560a12fc0370d8a097a0aac1cd025e00e40aa56c7860a0aecba853a9872e5b1a906c06b007e4ea284dd09b241a4242bc1c87729f14886218842d07a51f0629692208d171a2c3e0520da3ea1354906509baf06426c26591faaf07131c2679088aedf01a4056531d80524c727aac02d1ea95db602c931d855e02127abc6f3263928a62888035145224924a2c9451ead45068a091510552414abb5c03b04bd5d8ebb195faaed31954403867325961ffaba0c62d0c46164ab7dc65d2b8d5b76bae9630963b194c58e56b380da0a72b52c8f90cdd5a7e31b86512caa509c33756938316113c835568990261fda91dc6430be648eab2ed3bb045d595e7c193bb1ad558b61b296faac4b204c23a55c186d60ff4ae055f18c762ca2aebc51d0ce922de3f582ed116e3e1aaa3c43f042d08ce22b8232a98b11545a8544185360a6434b95469fa7192c7e9532390164c8a4adc2c312b537ae0168deaa80f100cb6e503b82ba40ea19cc03706712e7e3668b9ea60710fcb44411982325a923bec77d26054e9e21980910e820c62440c0671101338622b8ce0a5d71a5cb2b4a31ad4228c2967c65b2cb935fe0c28d7ea56f11ec95b524980f258b2519c43b1465) (q (ReplayFast.packedGroup 6 0x589c7fc40198d4a0064a3b9294931f116c938432fa2ba469419790d29143039c18a46ab831656aa1cbc273002222843ad88110fea287c2a29331072e11da139c273130d0d7e0a0821684e715144f28ae9141a27dc4f28ae904e61aac504863b134a244c42f899d131e4c0c1af499d93ca2ba4504863b13ee09cc35589a51226217c31d8441042e05048ed85d71ed20d7c522899c934b09cc4f28ae90ce619d432786530caa175c8e889a494131aac4e549f793ca09ccba197f88f830fe4a7b46ab93ca2ba435586a50d3a00643e088a10c9a2b0c559875f0ff65d6c551965116ce0e6493a93250256561c237929508860b84392943914122844bd189f69587193445086ab0d3a20143af87f8955f115c6b547c18c96007c79c864b0d561a74450875f0ff614fcb28858b0f812a9e83782a90586477a410d0dd229d0ae641082b92a3909ce13989869547004400f80ef24e922de22a88b69543194c3288adc95175c0c94c42738d3a004413980a32b2e102c54587a505d22a84b108276954309cc20580a30d4a1a7400c801105d20b9c13b953325292a2e139840b01461a9434e801924d651dc94a96ad05cd09ce4f28ae90a8a09cc506caf3100e2bea139c273209211dc20385450d4a1a743928019119a2832139c54513ca2ba43528019100a51dca1e88cd04e6194c545896711ca28943394a8b94f22bca139c6a5003251dc46685450d3a1c94008827325ca284253cc0230ca63e1c5318113067d28a640295a093fb1afc51449e5933e19f4b0e8741133e19e4048925883df2a2c57d87d915b5008e0118ae90a8207ba3cbc80b2fad008e0f7879d13fa008c29e90e5155d008e01181ef0f3a1e5c53c89fd0ec25f5c4f28940952f101c23b4a79aca62892506c0110d3a09d45068a79239a0ac48db4a9188a22502522d7bf260527f601186af953a202c57d402383de1e5c3cd879d152214f42a284770ff219243fa86690d4a008c00c80110d5e007c5228d95015e5d6c1fc8407072e18343f19743293a2a8c4fe4a91ad7e07ba522c4052eb5287608797f693cb11543bd8a4493bb29c433649db9e9e26de2c5965092e702443c68fc08867201c22b91d886bf1aac34e875f2d5e26da0f7c9dd0a5607bc1af867d152e49621afcae903de14ac1af86ab0d4a1e0491c8ae886bf47244b941ef8d561a94295878113ba1d842a18ae90a7e08f40f78aa12f8a175c1af843324b209c432497c5090619d487289e512221fc44ed8af5158612348ba878d22ed276e242848712824b3c22589da88671a9434e848509061c8c500435f954e2abc548835f2fad07be35586a50f020064008845b03de18942198091000a287499287411f523f643fd8317059a5b220f7c6a50d561e044ee852b0a7e150c24286af09122b4c92c932528ee192493681ef0baa180a569d2590c9218324f2cad3251a27929a5c6530caa27ba4eec9dd0a5647224eec6ab0d4a1e0411e899f15d21d8451289dd0a7e25cc91cd239100e2bca91cc80515ea56841af49738d561a943c0823d0ec2262c512894108ae25ca4eec99f15d20a145578aa713ba201c9464a818c762a028d8c235247228aa551d1b126962a8abe6d3eb25c95f1631a8a2504164962be1d6a52d9d35b60cb8d6ca1cb120c872917c938318ec31b89c090af547c0a58856af73238c48b48698bc221a411a5743898a5d0abcbc0f72f0d5d0e3068284ad2314742354a71ad22244a50fd4b10eb65d0cbad49b794e2287c7b489b694f3283453c825314754f7691b8fc4950319bc47c930290d321a43374a6b88a6595a524c3652e25289631d8639137d26964d285e115b522864088f4f0f7a594c3ad864d0d3a1abc00f96512b423ce40a08cbb08ee51d4221845907be54fc9ee82850a9228945248aaf150229ac4ee843d05da1fac1b28209114150f6111864d2c965d6c7a787fb102250f28fdd5c523f555262428665034e59d4be655058cce4722a2bc64d28ae594aa58c75b0fe9515e3ad8f38a87b1aac34e95c50ebd4ff688090f8a65b192497bc8112b6d3e963ad8fa4a4bb204496c521f880a11da8fdc75f2ca547ce1fc9488a3db458c82984d122cd47ae3329796a3c7029410151db890612248e7c6490b294726105864d24b1471e92e8216a3730dac1fc83a0a2830dac1fc845907a54396242918904e213248cf50dda0c60aa48af507da87a45027cfc1852451380e32997bc958f4b2c33645478a8e1c8a54bc01900224cb4002499f8a761f0240ad125224d1f065568285850a380c26286a50d3a1f0456388148f831f0454b899e850b1f041428ae90bd62692142c7c1133e13342638285098a1a9434e8483130e028c394917495bf1174aa4499f9c062b7c1428ac70f821314352869d2962261c26286a50d3a150c23b87a50e4e028c4cf4adf9f3e2b7a701ce03153941a622d92f69f3f1f042699068902b20543914e038f8241f42668f9f1c061314352869d090660048ba507d89063e7c24291709f3f380c40287c1098e134c242827123012b1e14282df158d380e3e084850906380c7cf8ac720fa4374263846922c543762349160958f1314142801927fe0044a6080af0f821a9434e848509061c9c9c194570a9616642e88ac6a0d312148c04e038f820a14242906905be43742638e02a1bb12142419175099a45c2834d06920fb) (ReplayFast.packedGroup 6 0x3b2a4dc45d2c492946528822ea9030dacaff546b859e4f62a1fc36b07fa0e82476c6410296272c246886310c2238c476943d8a2a186c2b8542588963a9a9f2c18d0bc241aa9e8c76112814eb60889446a6ef118c0878236a69718f4aaa532b8bc219c27adc647044a3d6c91653158ca24392954c55d0362173a950c5e11b4d4a76066925aa53318ec7154f5baf1a00447ad528d901626a28fad65523ea35aa91cc80b24714a2e25a8b4a89070bc4241528985e24a0c241c33b24c2120c18a52718e8250928e3c43b238e0e5a7f9c5971fe6164a92cd237245148feac1822ea473112c5a85213831a52ea8fac8ed10d93f8e01682a900b23f8ca0d51db813e025401251d1855e4e6a008c0bf008a00428e4c7cd2b5a5aba8e1c6450cc248b41129687275a08ec05f8010a3631f144fc402980aa00a404050e58c6e19c286ec65d287d41fe32a907f0cdd4366406906aa0a31ba415697f0a06b1b2cbf347e9824e1fa280fc0491fce4acc808c6d90ff50046008923e965f00445974feb80223faa806c0112021401600897b09ff300449504fd38022470a7d8c01120193ea600895569f1b00447d841b5802206d25f5c01117d53dce00890d89eab0044a614f3380225a5a3b9c0110ee53b16008949a9d7b004481a43c580220f1208ac0110229040600881009b2b00447994a31802228c2612c01127a127e600889f898430044aef475380221d4a3bac0110ee92bee008968495eb00449444af3802259e2574c0112ced2b76008928a95b70044aac4ad3802257ba568c01126552a7600893148c27004430946b380221aca012c0110049214e02b81cb025e214c54e4ac3825241ca345c6b90d16507255fc04b29592ace8029552955b2ab482b84c720a92ab626a84cf22e12a8e02184a0954352041eb8298953b00b402b8086951f04cc0f2803f121d29f695492dc94f30c246ad4a6987c25b32531c06d05ae500252ac0591ea928ee26c8d8e944b0b4c96d4a1f8dca1f5250ec7a50e5528461828f72941304ac83d43b387663a72500c03f00d6079405647e18d2e1f824f5c3ef236127462aa85f30b25272e0a582149383004418c8317017e4a724cfc2f114b2117c21a8f2b012201c43a08479062d262e008845f05e20dac19b903304224e9cb6280252f2a5b624c3c4bd285925de217839c92db0af418189768b1b004407193e489132fb46bc83ef1b0d12167f397170ff509ce61082728907004436b93d088f300442c680048007407c00192fc87eb00349bb43bd9dfa202c75b428584060ef40fd42739d7a3b142ee8c2484e309c482d82af22b109c616482b120a107be21b83e12f49008e1fe94ce802300444c3401987be5b42008c01115d2008c55689d115f6202c00c85450509008e29e802300222ba4138848309122acc7e98a248047004457489d115f6202c011934b0ce624444af8e030fa20fd4a4e89d100222ba457d80232696202c339891112be380c91b81ef245209cc2d28ada84e7274457d801115d2202c1fa801904e50fd64e8801115d22bec011934b101619cc488895f0f2e09c42eb84fd0bf613ec0f78adb13a200445748afb10165984225906b00ba082470186e90032205c3f580232696121423c84830fa6064c2d485a712da2bcc8fa92132122521c3b186bb005e02f4afe41ef804627aa00fc5a922fd0046138899f0bfa28044e880110906007c5688aad07ea28244e58afb10122bccae980f314762afc24680d72159008e011820d0c925aea011c20d00462ba4bfa899e8047199c1389247004655244e881ef1016262a0f7d50513822a844e886731222257c4c581ef2f7928065008270941b043cb3748e191da2382504c80504e258dc32385fd2eb61fda500c601133d27be1308fa493cb4b64be9881684e309c44c349d78c7638ac28e839693a3006454e49bfa8d6244a4d9c10f08c64a0a4d4c437135126b631c8a4e8047199c01149a987de11aa243c4632b25008e0118485090e044429c4995acc21abe19491d88d4b194c34ecac71f0d182e3328a1c84e314fc556860b15d2267c352853f0d3a09c4391848509062804bfa460b84e2006433486af2ff20064142c81721c909c629f8aad0a7e152c57482850c165d0c32480190d5e1214243848304e228049a0439788765a3a139c817232900664df8273130e27945748023142228241cb934b0ce6244491b895f132a00644c789a9135a456c53c8a68935b3cbc118845314d126a64f78f8713ad265613989872b8a26b41cb89bf13ca2ba4508934b0ce624444af8a09130e09cc011899513de3e1cada89d6932b0e5c4df89e515d228449a586731222257c91b8a090046121424389b3132a114c7c3822f046226a40c680f71f1a2b724d9c397137e27945748a11269619cc489885f122248dc504827319c226a496b9303151e561c53e4995a46e12142438a69132a115c9678d6b0cc629524d6c397137e27945748a11269619cc488895f141209cc4e889ad1f0e33844d949bf930e09cc4f28ae90c6a18ec31c958d137d0e5e4f28ae9072e2832508c39713ca2ba45068afb072e2bcc5088a1f0ece298a50fca1113ca2ba433397c5128211545314a1184e6008cb804a09872e2bca4cec80713391f0622c87c093ef0fe495c49a58ca63e1a4cec4552f45006613980230d4a006422d82f124d6)))) (q (q (ReplayFast.packedGroup 6 0x19c1528b6122f600ec263919328364dc48b68f2511064a8c36083c929f2468417f91a90f421a84a7d4f25a7363dac8d2852d21a52d867a68366951b14b48d2479386ce09447929061283613fc3c9917b12ea54248d0831d151a2d823c9c3671e4a418427f941b09520a94a29879322da0b7c0f580b29e4b00b47924367a33a4d248ce86f3054a094413c84c509a21324266906122f6464ca0d94df00860d9c4a9806910ea434c9208f6aa9bf46741288279216a4d2426284d109921334830917b2326506c01e8367293a54e4325858924590216016883101094d2635e82a52691531e7ae90d2a8371bcc152812b025242d4869830300663dacbf0888322f64a8c7a6890b23391e4e3c99103124652e443a887d23264b9c9528f57106e167c2b181ed0c111e4e3798067151e220c469941b0f263d5aa29d187054a514c16f9371232617448928d8ca8a744c41529452a8cb14a419f542f8dca5ebca17892922064b9c4469413226150168818a8f12554e260ec81d3220600448984eaba2da46b423b84691d554dfe20087e4a6eb08e430f927ca63b15ec31952a989aa5012950c00d0012070a944c12f075e07340cd51fb8082537a8e8c20f15a64e9a6d0c45f2d1a47426bdcd7b18e236846ce8bef260623e495051e1889226a28efc45f06e20dcc5699288a3a3117c178833b05264744569820f2dad474622f82f1274e472695d9288a38710ec45d88bd246e217c91481cf042d03ee03180faa2b3577c04850eb8bee531a86ec649239127ae21b89ea939718fc4e550db841a3e9a24dc039093542162679084a193016498e500d87ca58b27f6c45f2bf1269640389a49fc701648e8488d807e22327d1c5f321b93e4633292a894c755548e149f788b227da4e8c64313a114062808a62923f0b4c48f4e998d8e5daa12fc38304bd08ce32d8232820310ac0804d7f88be3a623a7c20d0e9d03ee15a80fa957309e46bf4a7582d65f3a520d65f1fd928fe3b9900c941f1b2cb8e4a0788c658fa4fdc0331f45256615f8958938b116465d49b19b46201c6d249af8aaa17d4945424fad2219c2126d52f2192093412780a70869268686d90eb064a47824c9ca372f9628dc4c9875b014d264e3a0809124c51bc653a83ef1341005e0078017004200745198a030c762ae22a5cf911455151e353869f0a96151a358cf2f065258a2053c0a70d5b26bc4c18543102d0a063628fe282f3018c9cd91a526ea4662053c9c5135e2bbc4c191fb13f6282c05386b10502092c8af86ad0d4e003c010878108ca469c1fd89b1064e05e451f899302924412358c24b22be1a9c358822908c204443f190d5235a1bc49bf4a038c8228ca140caef0496457c4fd86a7002e0084358845f0fc606f48d68281226527ee4c18aef138a0724353869f049609248af914f1416028c17290630e4601640168081098a296c41891a728ca4e224fac2a5057a477a4e2c24904960a8cac992e4935f1a9c34f824b049227144d782a30e4a290423682b8935f29044e2881315de260c22d845908da0494ae280a7140e27d44d78a0f140627ec3b3863b1521029e353869f2dfa5dfc05387229483456409249c595de093412789c51f9610d24e2caef049609244e289d5a2be0a948a749c5938a2bbcad084590d5a1a9c3c0824b22be469c19380170042275452089f52b2e06f4aff899295df2bbcafe880715ed57f6af78ae4a3f7260c356869f23f557be2a18982ab070f841b29730aa5f1d6cbe5551d8c7628ca89fc24f04920e72533c399081d2736225844714cd2716106913e936326c44e2876713994fbe0f581f70b9d4aae21d8641042d447e3f693ee950f26841f48a86a1933cfcbe54f9987f6547256bcad71e422a1a7c8c8bb246e257c52b4a8d860e0c148554a7b86063e42536c80b15ed298621d952f2a51295e79796a72c5128f642e8f68945f28bc1a48a5693cf195431d8a4f08d526f6125824d08c6560a4ccc9bd13324c0c53649a7901a2bba092d5ef024a116c4d3840513cd269eaf7845b134e279eb3c8a60934f5dfc09295fd0d4e1a7cb0484ff0e450c8e4af88b106462002092d5ef024a11744f34125abde116cb2a8a3d14ce269c1a38a0f024a26224d3d5ef08b6299c51e82ed14f610f422c8a8d06ca082422e8443002e00840de89a70316432407b8f992555432622d8a6708b22a344d3818b0042005c22e81bd0496447c19290c8acab57bcb2a845b14c15956b3b95ef08b25954543412581460492b2ad5ef088629d41049654acef092caf7865b12c6110c43582312cee201422c8a8727622684acb9679946e0d1c5055677888620043b0915aacab1fac1b2971f146d57fe0c59132a1b70ca419390da86670cccacd55fd880a5bf2af7d555001e007400b824d049e10d40798004abbf0c147d555938d4e1a7c3925583821e0cea092c24b049204928acc24d049e5f2c79f8434a27f11749314f358bce5ffa556caad1e69413e89f904f22b20aa48a45337830a4cda9f0d2ad27c15566051977e876f1f641db49ed8892112c4f65557887e5bfa456c37d25ba076c45655558416498a8a5c3070606452aaa4c45f05e20d04105843506e20dcc24180e101d20092a99c09d04c60b82a63c7cd298d547614392b8aa0b0d04612833aa9874fcc4c75081a10a4202a5dc3412d420452a4ec0130012) (q (ReplayFast.packedGroup 6 0x158c2c4868b09b2464a019c0d9000601340368033229a1b74a8a82cf04ea05bc05840338d82464c06c80570102000ca2691a90d723f1c07d858f00664a8c49589432f52461a019c003289a46a41bf94f904b200cc85a8865010903ee001944d2352015c1bf80810d720134af491a101f60c1412c40fb80060134af491a10d82464ca2691a901024a8c4958943127a20d206cc0032a1645740018057010201348c980d909b21334830918700de25d429391a1234a24f43c28929125a490444d93e3226207940568a09025242d486983071eed036602b8709000651348ae86e72352020435c8fc7283a03ec4949131248204cc06c906100d6079444092d1230e163c2c08f5d0a6a434a06cc3df1b1e01fc17340578102000ca2691a90d7245b402b914d0492545406c85630b120b64166919320c2457426c80592aba2554494892f12624694920890110723d7486490d3216a14dc0089389224a17ba02bd16d0006019c8ae950b02860b4c830802d053a000c7e391930de644c402b81d31f3650d47b546f3849601340998f6503ce01dc1e381c3004a1994968850b26a90a760a180db00060b4c83084d90539050e0a1906101021b0451d91928d83542c001429daa16464a0a1c003123e036e033915c8103000c151808122da03648a682c30556418448f915c81b31b74a7f40818546000c02682cb05820ad4830914d22ba47ec36e951502de09d2029c0b522d900ae15182c71ff5000e00184f30055013e98f915c805702040a14003a0c2014c8ce91030056013c8d08003107e461a001c00313e1013e00190d3151a014c8ce82c9010245343c4804f107224c495384c50e29013e029919d059202048a6804f220625e49538f95230e13148c9805b282d020600190d300a646748818037057a020406c892b2546254c48590b505fe01243f440d9a0c2467415e8529230e03643c48a8c81b3134450f4081a33a0af404092a3125625d48d0878d01b21c3c8c340d9a342467429b86f281030af44a9890b216a0bfc9c240038102000c2799060800702042628003229a019c8ae8053233a0af4881803700aa546c7cd80db106620e485a91a1254624c47f38339235246c48d286e10f121f52040c003229a019c8ae8053233a0af4881803701020c7c19491a501b246843c686c1254624ac14e80db20c10a76881803700a64674986938122da0e9c3879187053a258489891a9039a55f2387c6bd0dca1c3a14ed16d00a646748818f5f115a464a06dc053233a000c8a682bd220600dc360887d10721e34033915d2a36036c7ba84d92262461c7af919281b3000c8a6806722ba014c8ce9103006e020419491a50e020c7c15e86d510ca42d44a9887d1072128c0048043053a4a5483082e901b60f1c89840818102418402a80d92342219485a896d1f361e242688835a34a1d2e293918681b30af43c686c1060a25c2040c2bd0086036485a8865010246848c386c1254624ac29386f3927a469206cc96d0f1a50448d040818dca0af435e886523421e34b5186c08007440c36e8003006200ac85a906109e64f7a001c00320c213cc95340038dba013c029919d22060b2404081d7039645b4898800322ba3d7444488392eda13142514003878e0b34a8c8077053223348c3831f0dbe13440014081a54e020426d918681034a9c26282c92af620c497380552831014e881805321a602048c380d922ba019c792914c81b3222c830802b00aa53a47928049229a42d415d83030172036407e831f14460b548b686f31efa21dcabd40d9817200ac4228847107a4a8c41a80d904ae05240144081a206542427890b5110e45747a692a720c245343a580812325221e278806702874a9c8a64053a20627cc038806900ea01cc8989061230e4574033914d005604bc0e5805300120abc0a1919309ea54542b18a2722da0b6ca7896d50dea0ddc8d28157110e4e6a4f9c9f3229a27fc8c984f5254d289e01586f314b6289c8d24ffba5b645b24ffc9f3229a3c944ff91869e4b013ca7449ff93e645344ff90611f8e541c8ae82af220607640158059099e4eaa4ffc04f05ba13e456149f3a206019c8ae95090a5213c485a91870e96464c040906105ae010c5614081860600dc15d81d900b6133c7d0808104b646a441991a125461e847be8b9f22d91d2e18180372782418415d805b13e60b548b686f30e95213e0978ffa8de707740eb9193275e440a152c1e52205021618291a080cf02148308067230e1bcc8bd888b233a1b9c35e82a50a4e46943c48f252fca434a379c6f31e4a434a379c08520c21bcc85a803d00be019c8c382a50a4e04ac8d286ed2736220c95183c905fe03bc05b89fe8de7017c0339187054a1bccac04085810a45ec0168067230e213c4f8436792aa1a62042c05900ce461c1528367233a02149cd8f5d234a14dc8694085805a220c92092a3010a254c36084c51ed742d443291a09e4b019c5b0c529230d27c629490d2909f0c940339187054a2d8436091a113e2213c8ce49f180b20a9426b89f124820212427c067109e461a5b0c0590de721d4920939b0d310d9e03391870a52434c1529509216a0d9c34cc52723490d9e37694da80cf0a9403383670f261bcc83084cb099e45ec8c99509216a0c0c51391a527361a6444191a125460a0ca8191a88de71e4c26283670de6) (ReplayFast.packedGroup 6 0x4694041804f22da000c8ae805900664534a809103282e20c49208fe28107000c8ae80d9010644c4027916d0006457402c800122f600bca8082db2206072c1578087106620c493d924119ca3f8c8d491a5275251c485a88c72341020e027916d000645740418033229a1b4416d8fe3234a1e6c9764083a3264dec8c3800325e64572027c00322ba0164000917b005e0acc042804f111220e446c8f37010e464c0e8913126f6020a042c00122f600bc001915d099613548c3919326f614a4898827d21a5013e0279187000645741598059010a149c040408596c2013e001915d05660164000917b005e4bec001804e81074c7c8c34081a2ba469419794f28067036c001c00122f61bec00182a305ae0b4416a9061229a45b40178033098a132c26a918723264dec294913121a60744abd8833254653e414e94fb235100ce0199103000245ec00182d1229a1b1c16b906105aa45b4151824b0102461c02d89fb216a021441992a301050216000917b005e546c3b78084810700048bd800305a2453416b90610102461c01782d522da0a8cbf783c923420bfc9fa8e2323490206000917b00060b5c830802f05aa45b4168914d0546020441992a32fde0f24a7c91a105fe46a43f693f5235a46943c584e5053a3aaa040c00122f6000c16b9061005e0a8c02bd51b13e100ce000917b00060b5c830802f05aa45b4168914d0546075c019887d107255ec8698b6109965fa2019c2bf1245000e02b803320c200048bd8003220600e404590d300aa0204467883b2af6020c15d84cb09aa45348c38f592325020604580570066418400191030df600048bd8143234240d404084c509f645b41018959058a2c048a686850259050e01990610116434c02a80570006440c37d800122f63f1c35f9553232613ec9c191a9093633947d085110996453485a9187008e01eca56408b80ae00cc830800122f6000c88180391f8e01cc2c28529234a461c265805b010620cc93d8ce52352022c8d0943513fa453485a80472959022e3668dd680af00cc83080032206075c0e5916d258a44c2019c00322061bec7e394bf229a00cc85a805721a613fc81a91a1061200048bd85110072022c420887d2706097c8d44057806642d4000917b1f8e52fc8a686c70df6000c8818585234a13fc81a91a10a22249449d92a52706126c8d4403380da13fc7c9400380061bec000917b1f8e0c6c830802f0066131427d84e52326461c892805b258a01dc8b68abf058a07748a692a9010e46a441986cd25460a74392403386364184001859f0df600048bd8fc7206a3d2c8d091870996015c8c99383235208748988033229a540455f916d00e60b140a190d2806700048bd802f04b645b4a76803324ee0a7212dc76f057e5e0a10ec31b20c200048bd80030b3e3d2c8c384cb258a45b41628d8e80af0c6c830800122f6000c2cf8f4b230e132c37d90352342092c7e39125258a01dc811916d157e087416281dd229a434c12d80568637000c2cf850109fe512c8c9920d2249000e0019501229a0c6c83084ff123d0c6e000917b258a44c401988cb119e2404414829d29da2e7c8c991a909aa074c2b385ee853b00048bd87a123420aec9714033800245ec3638081006646843c1879b234a1cc415d83050ed64b8a019c00122f653b40194081800245ec3d08ddd00672e7c8c98f672351000e04090d30066000c830916d0df640d48d0821d1446461c1628142843b1bec81a91a122da00048bd8fc7058a0a748c3807b26423d2c9f98abf0a3e117c8a684b109aa464c9bd8a5d270616cc2be94cf085e0dc48d4821d06fe42d418d8a78896340d48d08055000228448bd429d8df640d48d08143800245ec265802f2a3620cc41892a325ce4b8c9e4914d2aca4692040c033000641848b686fb000245ec7e380730b0a2afc8d282c5229a14a481a91872342132c02d86eb25c64ba42584033806613948c340338006418402d84c522da00048bd84fb232612b446988db24f620ec7b38deb235254f48a64003849601b401f8a19063e000c9068133111a13142768025020a461c05b90d300c24fb4256400380da286437d93d908be533c1eb84ff007e092c03686fb27b20dc4012842f1432117c7e394bf229a14048c9800122f64e2c058810523be000c8c3944b272e2b6c08340038952131c2e88d8d1cc2094c6ef400180024184019919d00064f048ae40038102000c019919d275e464c000906109f2050c90691250ba244c4033914d2a0245b41568ab8828700cc8ce800120c203ee16e80d980ce4532019c00120c213cc01940818002418444584e100664672000c00300024674367804d09e2128a000c0030066131406c915d0102461c3728897235213bc8c98001229a0b0c4ad894303ba074c494916d22624b9c03b83c7118a4ad2000c0d90002457206cc059056e00cc262800309de136c8c99187112e206c8d44085a262004486940018102000c36e808522da0b24001800123261624a9a4001a30e1b9401984c5000607740008839112e24c4a0e91a8810b0b34a7f408189b600ca02bc011216900ce001804d289a46a435c808100ae00cc83092a7229a00b4a7c92a312560214af491a1127a469406c93590e950366268874a810b4a9c8a68057000651348d480810066418401694f9254624ac43d894f06fe))) (q (ReplayFast.packedGroup 6 0x266455a40598a8a260a02acaa720de46dc15b91cc80a70614ab940338aaa17cc2e7402fa6aa12744c6402b825e017440c400380ba02e438b4001805e000c8ce800122f600ac26b90610992461c03784d323261314041402f80064674000917b005613248c38527234a00cc35d87891266000c8ce800122f600ac26b90610992461c017914d0082149c03784d32326131402985bf226205e48ae87072fba0b3c294946b144602c40118da1293d014e001919d000245ec01584c9230e13147a5915d0a52531a017c05322da00ac000917b00064674264918709a6464c26b906108f6090401d805503da07cc8989103025e4b741be887510f621340aa82130a52434c017805d216a206401e812b016e03b202ac02b098a00048bd8003233a13248c384d720c201bc50490b5005f000c8ce800122f600ac26491870a4e469435d8789005d014e001919d000245ec01584d720c213248c38527234a01bc2699193098a1aec0fb8a09216a1e24ac8914d005f5364181887911363ddc4f8402b80a64184017800122f6000c8ce86bb005620c441c92e712625fac02c402b80a64184017802b00064674000917b00ce138c29484b5096e464c86980551f2e257488181c903a6502c8984067800245ec0299061005e000c045919c80af426c11d4053805e00ac001919d000245ec02b915d00ce453427e84e72326461c04089431f02014c8d440818056139c8c3805728ce457202bc02b0006467404086e500ad0206017802b000245ec001919d010202143c68791234246b427e919324e61fb48d44085810200bc000917b0006467435d8711000245ec001919d0d7624ac93d84990ac624a4973802f005613f42739193230e49cc7b794132352440c89881e5151e04cc43f914c810300bc0158003233a00048bd8035007642d48a682cf09fa139c0959193285e461a017c081005e4182040c00305924672017c003233a020401791a1015a45740368085234a0a8c001919d1f8e215436b80412afe42d413a8ba7061e0b1c383916d230e0e2c1e090271fc20cd486940ad80060ac48ce4085800646747e382c905620b1c830915d053e45b2017c2a300064674000917b05920ac415e82c720c245748a6916d005e42d446489fd21a616148d2402f816a46a4036802b1f8e0a7c8d2802f00af139c8c3402f80064674370802b000245ec27e94a5232607240f58567294644c2015c003233a00ac83082c9010a00048bd802b20c200bc4988839015a015c8c340ad800245ec015906100065ecc8ce408baf66461a042c00122f6000c8ce86bb26b2016638991870067000c8ce86e10d3100ae019802b1b1d00ce0158003233a01648c386e500664574000917b059e0b4c8a6916d010a5ebc4a89404810b44c40328003233a00047c5917a8057000c8ce802b01030af48a6402b85460164019915d00da000c8ce800100820b1c015916d232602d4a60891f224a166488085d11db50166019915d00da000c8ce80590102020e15e802b00824532040c03322ba3d2c02c85bf01064fcc5118081229a0104bee91fb02263684011826e81030164019915d00da020ca00910314464fcc7a585bf010242d401e8a2522da533c6ba408380664574167914d010242d4169916d00b201b4001919d000245ec293812b234a4ed4a068a7d22050206001808323390166019915d0006467404082cf229a016485a80839ef21a6202cd193000245ec04082a300664574167914d05a645b4a5c91030e0e4c847a5806d00b207945044059800245ec8c982cf229a0b4c8b6957523520a8ca5c9103007601642cf806d049644c4b3185cf03aa15742ad8025017e020c495892f2546243c48097ef014617c48d0866913f22bccb5c408380064674000917b281a1c548d2878d13f24682040d19300b200cc8ae8f4b0b3e4c84036824b000245ec001919d0d763f1c9f98a23074e117c05880af035a4e5c01181132262173c869805d0aba4adc012910315b6046202cc003233a00048bd803d007e010485a9103229a15a453d404f86e258ca019c003233a0ac40199187009e5084869404f80064674000917b0d7600cc8c39037151900ce027803321a5013e000917b0006467435d805f06cd00ce0378033229a0104001919d0dce00048bd86bb0a6e46944aa940d064e018c4958929226249ec920827f074e13ac8c981291ede0a9405640338f26461c001919d055600cc494924104f2149c29490d300be0202019c003233a0004a31917a8007000c8ae80d900b21bd48d2804f20c2020ca649187008200cc27f8ac30e56434c3d093c9128a468202cc059009e13fc8304059810653ba019c083009e4184000917b098a01648c984c7230e1be4019914d0da246bc2a287268107013c830800301f6457202cc00322ba01648b68033229a13141568003009e41840208ac30da2558c197915d22da4e1c89883ab07b20cfc6b440598006457406c804f20c2131416f81f7000645743688041270e13a439480b12262461c37a8069234a434c2598ddd2341013e001915d000245ec027916d00b2132c26a91872326019c8a686d11fe90166001915d055e013c8b6800122f6000c8ae808301b6440c0a1914d05b6021402c8ab30d7e022a0a1c0590d8e0aa455940db809e45b4001915d2a020362045d47123410216001915d055e) (q (ReplayFast.packedGroup 6 0x23cc2d6818508f6120423f824913c208242c445f1828659440a0816924ea033436e8ace8353067c0d482a48ba7594493a80dd2d0e09322c7c6130b1e2b2431e8ab68b5704249ba458f8c6e18e455845899f6e227a084c10902060092276c463022a08da26fc47b090211fc31b868489bb18dc38841438286268a24ec42308c2192c11b8469835e1272211c1092cd11086240847f0412521a0a1c469031a050c4d5818f137211849de441b890211fc33884211222107420d889e828711a40c684dd159e27a40c7818515125154b28814300ea137a210c48108fe093c2108423290d137e23d847d22e216248bf44698de61944240847d0b5a23ec42d84df139213b4402846913d24f5c1ef956888d313b426e86f31392201423d965108d23d3c54989db0b2245ca234c47d090219442d688fb10b659440a0846903c113b6379847d090219442d6882b122a19d226fc47d090219442d688fb10e65ac457c44dd8c2613744e184df0ac61386326901f043e013444b92b30daa5f6226fc5630b3e184c23d860722e513762f885ab0e1e18dc32b87eb0ac6167c349847b09021a34344869108fa11fc37386a70b1e23a42b8856f029a072ca4388070ffa1efc4a6894b127224ac3a384ed0ba61314386860509ba138426f90928c0b181484584f52119181627b84f92409174e309847d0c0a174c903908b008657a22e9c5d3212e425437f80092bd1174e037979f0ba513b6309847b08fa13b430291f923e2420c03786fe89db11ec346868908fa1314386871723e2420c27691f68e2f184c303470f8ac6167c309847b08fa3ef47dc870f1f6516ae2f886370cae11ec23f85ab019a145446f93b28b571ca42d5871713751ca631b86570fd611ec240847d08fe202c225866f290e2444489841b11e623ac12785ad039a15c238bc6370cae11ec240866f122623ac2b887158282087a389c80b08d516ae31b86570cde18dc23d848108fa244448988f311d616ac2b8856f0fb205040a687bd043e26e48dc89b48e2315c4a13866c8be317c44e7470f89ba1812379c61315cd17c623d84810c9a1bcc32886370be223bc47588e3122619c440296530e822b0423d847f2e36146a379c61315d51b7623d848108fe1b72378c5db0ae11b9e240847f0fd6195c44f46a7890211f435346e58cbe1ae236ec63d0d8f145447085708d83597c7f287f28d77197435cc64510261a0a2c7c48108fa163a019c65d00651ace2d287fe8d63128c4e846ad8c8a203c34146a789d254ea34fc185275917be1d385ee8d331f94000468b8942127c004979e8d0b22d42b846138a862612126c159049917c6b01922c8bdf1f943ec80008b6718845a5458f89d223d42d6458d819a49f22c2c209090211fc30e8873045d15e633295c68aeb15d430885788b03045411f4567ad5e1f34805454786d657ac1d183fb2aa114461788371062e49840238024867b117c143833d0a9610bc1ef92c28a03243424444eba46e257c35844e988fe120444844e588be58f2271c64d2e55136e8b091670992458a1f2c4db07ca0fa472f44db981e0f8461444b39dbe179477f44b18c8a1fea24ec2a524f9126e0ac82a4878b1bdc1e587ae875719cc32986551aad0d9e0d2966f03f2040c08480f2866b18e4596432f8852499218dc73729ad0c26095803d00d24cbc0458a0884bb0e0c3e1825c85b70b3c8fd42d18da61ce4041400f801e4742008c00f00210b2600791da858f003caa442bd801e3d6a159c00f13150aa600789c0854b003c2c6429f801e2cba14ec00f147d09fe007900484fb003c7e9426f801e3ea212dc00f1f1906d600781b4849b003c5f5424b801e3dca124c00f1ea908760078f3283bb003c3b941d1801e3b120c1c00f0e9d05ee0078ebc82f3003c1e24115801e04520aac00f0305050e0078d948267003c3a94125801e1dd207dc00f15f503ce0078af481d7003c57940db801e2ba206cc00f15b9029e0078ad28117003c6104085801e184a041c00f0d650096007802480c7018c9db4059a78a1fda007c08300b2003c125824915de2752033c56b006e213a010c877067100762be8608802f04ac172400f801e005c0539554802f003c505801724ea1934126801d02563ce200bc64d0496092417287a10f4a1fe2007c00f049a0492007c9c71532282c06c800f2bde005c124899322b2019c93180a701b6008479e8aba8043092c12483df150e0b8c3cf802080cf1bc44c9843b08d63cf445e885f00cd005eaf7808a801f282c007898304960924051854705c9003e54c800f01b2282c00b95591305005e4e383df15ca0934045843b13ce274c79e89de801f036450586a70d3e092c124800f2e8a0f7c2018a99002e029cb354017810a271c21d846b1176257c56b8af6801f03645058a99138e022c1268a3701b603ac1268017001d03ae12487a32295003e0078249003a03ac855401781b60934007801d06060c1400b90b301d703acaac89bd07be547451740178f3e005c1ef96fc81b709340078249003a453c4c9830301e642da06cc24d024a036422589ed139a26f44c440d992fa2a7c22b845513b226f452140b1a36a02c48ee82a9213902c616182ab20f102b631c95aa810b021454c408b953229b45724085934e2b92041c0590d59008600780212d5e0fec0bd913e810304bc018800280cf) (ReplayFast.packedGroup 6 0x1f4491c49558a6a17524a9c75b01d2098c18e49518c4e2d2a4a7c40904c2024cb24494d886e29a20f7cd1503de348a465c1ab1195252e3b08796928b198c32986692fae5e1c33989110ec203dc7a2862d2d71250e25a891e927b089c412c0e110491b6e10582f108be4aec36d88171e9e594c49dc75d0f9d1b6e3ad8fa52fb21b6c3e749398eb64982499cc4b0bce3c2a498c6391df924be338891d118224b662589a91cf524ae9c785d4925318e475b49258cc62d2c9b685ca924318dc31c8eea923f198c1148b4b0c5a4b3c48883aa921f18842ae927d245a03a40bf490d88fa244247dc06f2e0d23d65f289a91a2923b67a797d90eb6205a446d3331e6205e444648e7885652cc56848e18c6e18e469d48dd8bf64b4a46cc1ab2b9d233eb139621264a116cba582f10416594493a843502b2079c0fa933501c2009425f85d09197068401248c98c722cf457f8b3b134a179c56348c7834205640fe48b38bf622ca462c2c90a0522d65688434916700941649638911b3cc420d488bacd610a40d3903b0491221e4bb95cb07492206130925b063a1fb480b487faca211dc32f81f50d711ece3d9956d2fb21a6cb9a4877802a00240bf48739e26201c78b4135803604d4a93485ba45a5a1c0c1484fac9a2814bec4841af3a3c3a0c1c66729ea060a41fc7ed0b311df63be827e907b118c53147758eea222241ad4ad067d20cebdc851690635e742c748298c6e18e4774482581d20092126c23d1c3d0596b288165049a49d240ed373000d206e95f91948e2f01dc38b48198eba1d5404147fd87f609841b587fd1f9d147628e8334901f18e44ce47fd92ee4f34a0182f302be00923f9cf152b5e3a6a276d2550461015e23182f12e96015c27681150496537491e4057833a056402b47d5887e08623cdc04304051d1e22587468d2b1dd434a42ef85de1e6a3e1c44b088a3a7a03ac44b08923532015c0750055000e03a8002800f01d400347a180ea20623cdc07511cd1a5603a86948f2701d4490477580ea20923b9c07510391dbe1f48e9c8ed7116c17893cf26491d6696b8ca48ea717a4476474fa2fa1d2e34091728e8f111c723472985e2118c10687591fe253ac092903329751c5e8198337038507460da81d08e2339bc9818cce8e1f0fa47f4470d867e37241438d628dff062c83f46f3ae06244419a4011aca2004493a46e782661442126c0e10499187632692f68c27033410f4605a77e4b5a2c7c6072329163623192848b0b117433397b7247915de22b87eb041248dc4af95f3116115be1b583fb258513a640995a081033cbc04097c889bf29c47a1408180ea020491544dd8c82115c5018ed72f91129e43589630ffe5ac4242c7d1030a1f02240c23f010511fe05181fe88f7127cb2f86d90fe901d657c86f30ca611ec03a863b090211fcb41930088f701d4379863b08fe120457c8653040e1fac44f88e9090a219c26f84dd157a201423d8f6914724bdca5886490f7a2b3cb67856f14ee2a5c25344dd95f2137437944df8de62a6c4058af8890b01d4379863b040e120423f87eb0ca6187223ec5552e5d108621d81970cb2294211fc55b0f75050e39c87f880eb184c03a8ae6817f199407d823e80eb27240a18421094e050c210858d0842163c0a1842115f2121426f847b08fa594493a968702b213a4b3680bf004a01d48b844e98ca61fac4f4820909d215dc4898805075512160a1842115f219342eb847b08fa49d4b2584b50c0a20142c289e923d6156c24291708b0b194c3f5820908ae1614274818512c64d442e846dd8dee1a462c887248aef49d4b298fe70e823d3c3de80cd2ca2050423d848108fe3edc8be866b113e22cc4748ab108f6120431b85768c0b594c23d847d24ea3f9c8b844df89be3e2436e821e8b231b3436597d88a3712fc5a544218286146c57c8223134617ac55585d72ca210844f4965b2ca211ec23e8805100e3d3cb298af10f8a164407584b922e1146e56c85e10d21129e28d89a280930124253458d95b21764567458b817e07ec970803d0049146e2f38ace884319942aa816102e6106c7ce80fb004a12ec2bc441b8cca1554325820b047249f4a0780fa8287050c56c8af90de6272420d868d084227a226ec80715e1108655e82090c9a194c3f5847b090211fc31c8605113e201446e96530e82163428d441b88362be437989c90842137454d44df809a5134af497d889bb112c40581410ca61fac309847b090211f423f84dd0c7219b44888913113e237c28987412fb2225c8018fff0b164e3a26ec99b09ba19d4558891d0b3623044d48a6e884359444e4441b9392594420d8a9b02862b6457c87eb0de6194c0a089c902d23d1c56789e90412137a20dcaf90de6202c32989c902861b9cb28880b0ca61fac0a0816702d21374539858f0842106c4f183e12cea2a0a26ec47b09021372373c47b09025944111814109ba2b12344c6650d09166e2aa864b0d121f34b5781751faa21942cd46dd9fce5f62353c5f526d51a4e10f864d2b5a5f62348c22313451a363328adf08ba49d4b28801104751a2632685550f9a05d42fa85968d0b1934088823924fa5a1c06e80fa8c0b120423f82090caa521a2f8c55d0362057ca284589abae26a20a1c9c90de6050c2f896510ca211ec240847d028205940b481590b1e1384558857111d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c130914f04b20f2435e917d09ea467a3ced37901e91b860f59062807b1f6c29e87db007a03a4af880392fa65e4437087d124722ee45d58bb3091a1e948b946e1afa65e443ad879d2be21b845e147db96fe0ab61a88bbe80b7104c8b78b4713562d5201ec039007a5f4c01e85550072167c334881712da131425a936b00b64a2c8c48055267a234c46d915f254620ec3ed8413055a45ba3edc37705fe0a8c130914f1d32096452a917d0d7a418c7a6919e807b262c8ca87db0a7a03a401c81e901661d6c1309311007a4cc23edc98b292a4652156c2ad16a91ea68388e028f4b127c36c8a408eef02bc8d7803d0eed1e763ad81a726d2266c2e8855b0ff612f43e5829c8ddf15542e5807927291bae22584451a491b4637c85d08d6f3bb40a58c3682ab32f42f28cca8287050c0aa45b78c7618dc6574579899246221e8ce7b0b6e3c2a1dac6532ec5097e310855b0fee24ec3fc415f8da21c8a01ccba101d257c412f83d1076a00e43ad86490ff61b8c3e487c50ce20a7448e88c102be2e543ef93971345057eaf8815f1785097e1e883b50aaa00e433180e90bae1d6c32487fb0f921f1414e84bd0b96571c3ef818509b6097c59f44db8c7618e466143d1876a00e41e883b5041a00e492885550cc6175c3ad86490ff618cc3e487c50a160a740ee84bd0b9615e499e86f70fbe03ec0d3840f0726459c26d916322d245ac8a886b7206d0f4610685550cc61d6c32486330a460f442fb81a71ab90f466b88663105e0f4411c43b5807214f41da46e18f060bfc8ca918d0f4a1e748c5918f0dc21adc3988749126a24fca3e8771219e5314193852929161f449c991568db719a449e45b9881e0e4c8b745b7ad9e337a286c17d123244121e8c20d0cc616dc285852301f648f42158fd1063100e62cf80390ac61554a4a83d1039217dc4b684c5096a4a2c0d69195231223f402a44ad808650421e8c5550cd2254c4b685f500b712d48c484c5074e4dac94583cb07a245bc8af82ad12050156256931f095601848af86eb21aa55ac8d3403981d219a401c83b5292a14340d385fb00b60152286d5f1167e19542868672876b5e4433a8bb71226217c07483b48acb14bc2dc450d9226217c1da8bb689332c84b678b84876b2ca4b678b8884bf195433995ab122249645c6422997722ed44ce8b788333156c40c4087841e569a032c043009a07ea02dc663248d0156945855b0c5e188425a85d1098a08a483b926d0fc6189c37b8971022e027c82380270392198c2cf86db2a6a013402a805b00ca12b446b88db26e620ec0cc8087025e410a032d1172382214c848405ba27a44e489b92f9209900e64b684b5098a03a40be86690b3e251440b8953220a46241d3806511ae4dcc27e906300b63fbc899866912da251440b80e905fe13140be9105096a462403288d304be46ac46b890524f6254cb3a859f0b820004377803909f6467a01cd671197e19a44a983a7102e05f48828039234620643d487da80731adc7e48fcd0bae13141d5891309de217c8be8039093245e424b85650a1a521c32996590caa5f2463140658b3e12ac25686ef00ca0ed212fd27b2546339412f917d2a6a453a4a2c0e90cd2264cb3a8cbf102e4654499977d128a5e2a49ec60d1279264e3348953881e0e4c99349438a4e5a0249ec17d1279136e8f6804309b524f65d290f9123324645928b0f02922e1a390c4090e41231629e9790911b1d5459f482f881e0e4c8b247558caa20ba36dc5cd0a9a1574462458d835606840f744198eaa0f96a9097d887270e4c1f28e8687270f941c943b580021704899439398360fbc72942979c2e0fa460340e997861934105866901d2155479888ed052e175c9a085090a16021425e8b4b124a03ec59f429781d2166c798855517421934105866911da0a5c33193410a12142c04284bd072618e459c89b712490e4e7158959123a232c4d34297911a03a20f7c82524e904761ba86a3119903a6bbb866911da03a42eb9791131604740b28b3f03de06b44a141efaf22175cb748b95096a17440c295aa823b19343e38167127a00240d592d3097602540ff899307fa1f8a074d777174219a4715891101d204740af8b950db62dfc2758b3e82bf38ac1d381ef171210dc4da411dac9619a447687c701d22e84bbb92390fa21934916927d02be0e641cd8825023a2e540dd83d929ee0a5c2158819062d04765889693167d03a60b28ba12eee38ac48e88c101d20474b3a8b94823b112c1f28713086e2e22074cba12eee38ac48e88c11222229c91c844b23b219a447687c70f9617c41da8b951ae211840bc811d01d20e4a1dac7610fa2112c326820b0cd22c441f48713083216345bf834d0ece0c9c4dc8b55177e0ed43068953053a06144b8898693731d9c29e8bbe936b112c488891d2d56230438949ab87ce2c224d3c8c113472e8459f8b1123c22e2249ec1670fde24f24cdc621299926662aa8b4a93271a5c37b92b30a05262e4c58bb6931b0dac1ee498b8bce2c42347c7df0fba1a3a4c4c44b25192616178831493071834b4085cd24da189a1c9c20b0726087a4bec1b701f62b44065439382e223b45688393086925e627d82e492e305e42ae8535169525b6334854c8b03118c2c0496187d20fbc72a495d8c46032a4adc2f1278d252e4ac894b0c4d25665a585d50bae) (q (ReplayFast.packedGroup 6 0x52ac38095f10fe24f842eb85f520fe2ce44648b40834300e4005846f085a25b425a84c505420a8c17082e704c6098427d84f11382252c3b682a911960684101858d0a16270c0c042a9807211bc216898b137259fc93e935c80170a8400582d9055201a406242a980160b4c01c840b054219a42a682a909fa252a154c4b5012e131415194932522157427984fd13821db42ca898a801700e4150800b12da0aa403982cd01890aa620584051a8e26bc3a484b5098a24fca968919207e43dc854889d21e104e65b78b312ea22dc2005c13912da13140058039080a102c2368669096a26bc4a584fb05520b344dd801310ee0a4418693a10b6a24ec0768919218e43dc854830fa04e43fa186c9d328590aa64a584fb135e12d433184c5054625141728479126a17549d096b9292e142c01296e90ff60c3c189882f24fa246486390f7284243c2056cb77166202b45b8413992da131401c840508160a841518669096a04e416682d5267a01dc7b2893d252a5ae4b2886df27d217d448c8a05207e00b4877413980720a8c150840b080a002c4b684b50cc6131423683df100a119c17f859f0cd20aa42aa85f50b9627049d0813917625ae431c85050c6210d41e282e50a060c34245927d0dc63fcc33987af12261b7c46f85150a26170425588d511360d841ad87870f1a456c87445c1a19a536c8aa43c589e20f142c942a9830a1314151898b268e19d43b689150b8221640009651123240fc87b81e12651002e33489fd0072102c150937904c6002c004896d096a252c4dd8978854359d401c845d08de00e442a866508ba08ec0d894b305420aa410684050d7e1fc4bb842a18cca00e422e823b0362239c15080a112d90a8601c868d1e8e199422e823b0362239c01394b3080a0a8c4ff82a124fe4a5436f896d098a28142aa86a6940b05f448c903f25fa43da4ffc0391e8e2154332845d047608340d888e704c60bd4172896d0e361e0425a84c50546148c27d89c3131627224fec0a10a990166b29864d00b127ee6258807188d0a6e14d95d90df61e9a4fcc75b29624ea418b49f38c3a15324f8cd53100e355a4f6d6b90c5a142c2a685fb096a12bc9f488cb267a54ca4f4c60d1695278e73d8a4519bd27862f58e2c936f26dc2e849df9cf65c4c66f42aba2ae0aac8a349d9919612ba02cc059103125be39b86f512dd03160629343062927562f38eea93a71e044e7c2f52031255699c83188f6f116495d45338cd25a042e581850bae41fa1b9c29306e611e421a411d823e49ac33193252c420bc422d86bf086a233cbe887f10c6614cc4c78ffd023a06844aa42c7a0d20a4c16346e78cc61b9c08f92930baa1edc93689cf131d14de3a08fda877f4c9417883bf0ed635fc1e096810a6e263a373c663267641a43bf973927aa17521b9c373052a1b9a4e7d29320ee17522bcc6630af21afc3db81390fc612f42e649cd9fae0c524e4d15722fe52448c749c789fa13ec13843cd8cc617442e68951079a1c1431794e0938719249a049c1896a1884a4b93a126d526f66258c07133a311a4bec555239d02fe11b81b1017e142c4be413f885e04fc568472d8d361cb225cc5f5097126ee99f92950e0250b24dcc4b50cc64de40de965125224d1c03b85550bea5c9c17385cb0e3613c43d79740936f156c3f149ab92ee496a4d3cd0d2d263862065c2f30195268ea08944d0ff5264e021803f0b2925c6035806f2b8d12e604284b90e36140a4acd33d0b99252e25a85d125164e84313488784c2221a0afd27f02bd251625d807c809f06cc027415f82be1be4173415f85ce057c170493fae925c6249ec2e52f5a4a5249dc66305ca24eca4b922d10ee4d1c99f85d492774e84bd6954d0ba906f69bc949d037924d62ae8ad10d7d24166a3928a9207462c1589156837b5c140de48fd84c6261246bc2f12ba249820e2c1c5207e414c0ed905890ab2b7c01c48538c5e1afa423c537298520d69fe91910ada45ca417c20f253d1f6e93f933f0ba11e96a4e907a853349fcb1795d9053258d49d247778a4218ca3b6d15722fe50848674749ae92002c0bf46d786321b5c18a47318aaa243a2bcc6630af210d235fd71108691af6a1c944126c515e6b8885cb0b9e12fc94940398cd23c9c01c44af8bf64a2a14ec63b0bca5f0a074c5eb20fd02de76a88071da10186405805b901a3c7202ac579233d00e601c8ba0807b1924875403980aa03a401c803d053a3f2c3bd875b05e2498418b902b0f4e5274134883480ab00e401e829d1f960cdc178831f06ee03a42cf896d098a12d48c4805511a623549518847016e018496c82bb04c2215402d81190fde17ec16488cb20c90aee17f914f062a3a647f3917c816f0ddc17f802704d2539c8a790630576095a030c317063240ac13480ed21aa02dc03080fc853b00f401c80e9292a24e47d2826104d24cbc07680c30cc607a43bd89270a7100f63ed8783007a03a4af8803905fe198c35e87770bee17ec3d2917d0eb6538ca5895b723461f1c31086bf053a077436f84bd234e46243988749126a4b9c49f84af0eda418c0f689588eef1f6c29e8039007a1af433492d90c191af601c803d0fb6198c07495f103d21d6c35e85fb03da07dc0f98a4b105e1ddca2f894b17851dde25f8776905f59acb36842920ce0e7235ed7d30cd255ba12cc37705fe) (ReplayFast.packedGroup 6 0xc321e6c6390c6e30ba1e5c00b07890f1e31c8bb0878b0d245b543bb87d20e5a1b9c1111ae21994342830d07760dcc2a28cdf19b6203c66143738a8a111c31d95570cd2205c1b9814b077e4b6473b899d1cf50efe783899d1e150eee5ea85450c7626f21c5c80d1c990dce21d922b10be0d4475288bd1b010c361868d5f06e60c3215ac2ed05690dce2a280b6861b38941868ba086c3193440b96531e9e1b4c3af86a90e765a74ab8430d8cca1a1465b86650d0a0dcc186836107160e562f5853d1d590e2ebd0867486e70c3460f8c2b17ea18e432986731226217c7b48bcd0d122c2a186c039061a32dc2a283618c760b62199c53f0c190cc621c8d80861f10ecb66430dab8a00e216cced1133a3b52154c7cb0fe905c6053925a81f719942f8817101c6037408480fb047105c633285f102e216ac07d810905510ad6220820706ca0cca0b8c171043d0ac675a88071d710abe7b48b58855348f4215895d24f90a8612d821e84ef09dc0258047043d09ae4e19718812f198c4e195b0801700e400580972b4109a622d82f10a362d2c42395168247116c17883172a6210d208ec2f106e5025e01c800b012e589c04b800b0072233c40281232fa23cfc08e4123abe22f0c005803926761d845488b94812f025c01c800b08b60bc409193251fb21d040488fdf27b64372091c0970072002c334823d024608a4331876b135e0efa091c1230453024429b93a6824719242aa845b05e210d44e185790dce1594298933a812f201401c800b08b60bc44c580970dc65ddc338891117860316b818b3e812f08f4005c09700164cb401c40978072025c0628a97007203147a386e30016187429e8bb716522e2414e8ba8818b025c01c800b08ea11dc21580c5243e1d6c4fc8318818b002c01c861d0a7a1b6a04bc0391022002a024c36b263244d456881bb0d1e53da005c039009208a411195f1012e412400585f7273e048c055896d22be0314158919e84535ddc00580390092025c82482990156457c7a380c7045212d42fd80c5233e2f0c59f82b5056e247c370916e845302ac395919f037b2efc3858ba8812f2014024800b0072025c2fb8223037a57c432490eb018e25b44d780c5035a08a435e82b903ca2cdc4be41bd853211640de409792da2014bbb803900923d1c2fd84b517862cfc22b892527a2025a114c46d0802101c4bf8271012a027c0f58935095d06f60d6829914460f34a3d85d0818b01242fd84b50cc6002c8968097095e172c0d69430812f12d401c80491e8e189c07b80a1012e115c2298b808093002c01c8049018a15540de8299027252220dec0c50aaa158c024800b0072167c0558b5522be25b426284b50bea26bc9b59189232a3d5c46988db24f620ec0de826908e608a422e845928b509a61e5841104d209ac1ca94a127d644148318f7f233d06f6262914f104227d441b84f922f90316024800b0072031414c8459015611cc09c83f9121e1432062c00b1316031c4b68bbf018a06f20dfc5e70dfd06f602489c7232904e614c8663144650ac1e385d481572f0c4038bbe8093002c01c86690092288c331829908b259d4237942b078e0eec2ea862d0c5e10d489a833129ca5ae2024c00b007201242aa864916aa02ac2368139096a26bc2fa936b07961044b5781bf0eba0e2cbe640ab8aaa198c0de85f526d608a44b880aa845350e483e86f72ac106f639580b328710126402800b0cd2262c02481bd138e18320ded15712060abc39584ff20b101265a78637009104e639580b304e1048e0058b548157264c05540c796a62d145a6880f16ad01265a98b4516ae2aa4352400b801600e4acb8048812f1d540504049812e00e400596e50cd2012406389af0a99031ea3a8d46809300e40058049243e05f448c8bbf220a03164038bc2812f00e4005959712da12d433184c50072002cb728669243e0124af88477018a110c22e86e3012e15542fa89af0b9606149bc81bd27424d744aa96b9292e16543a08bb1167e1414245822f10de144a04bc6e30546262c0be8919220a431c87b89fb284204e48788329059a025c87f40498072002ca3a820b12da12d433196e5018a10ac9e380c72666192c4d7949324fa5a747a780490971031e01c800b243e5b944878f4f2ca25ba49a385d4818b002c23a803881432cf4598899d1681002e01c95f50015025e4e794e480e31f74b86400b8542201404b80f72e92002c039833129164d0c09180c5252a11e492d80c70d460dd4a5a89c308865ddc446400b8542025c151800b00d24c2ca459343018a496c4b684c5015212d46a389af2eee1d24a9a84fd0a5a1fb411491011391002e1508097001600e417082e712da1c6c29184fb01420aa403895ce8553198ca458479015b20643f89728814312d46a389b71209025e00580ad012e49fc9c082cf05ae4f4c036954f12da02846f48663292e50b427e93e0812f02b44b680a9012e131415082a3096a13cc27e876d1296262c948897c83434a9c79d831681db164439140ad801619a44b681a1015a17ec4f6894b0e025532056c039001611bc215842912da0684ae684b5098a02b44d789bb00260054004829110ee5c6407689192956431c87b90a926a60c3a056c039001611bc215842912da0684ae6842d05421b8c2218663100a061499e8077137202b494a9291043e))) (q (ReplayFast.packedGroup 6 0x5ce31c899d02e6340c2468d0682e710cc4698789097a03b48c54139814218e4024803916f604e40b9826d855e30120b9c6690c1a18e432986711226217c488923716f6198c4348d0d11a65ac47978f45097a12fc0c3855d0ab6058c6468f69110a284c06a800282c7029c40c8319063a0bd4568826d010504e631c8049133a194c338891100722dec2b240498cc6028431c86690cea0c9448986490aaa237c024922d106e211c0b0817324ea14142858025019a12fc28c87412fb216743e486ef12e2233c290926f155a240c4e440498cea244c42f832500722dec31c8163027233746248d55148a3da4b498e791bfe3a9cb5787cd23720fe422c804882c718e460489a7113a323c22c8a451c1a5abc3e691b907f201263a0875d02c605dc048804882730c9c05083250aaa192401c8b7b0cc618e4434813925b21fe43fb87410f8a02444e195110a42148c16889a10e0a0f3c2ddcc63148a345a1e7c4530a6504e6050832502724d3c290879912e6270a09cc03916f60c9443486751226217c2aa86391aae5a4c229900922b604e423783cf08b2153e6558f691b9d04e609c83ff080a32ac5228e54879f11bc214842b08b232ac14c8a452b9a3952193c0a1064a1554324803916f618e42a7832719ba31246aa8a452d2639e41e78ea68a9f192460489a7191e291470683cf8f9a0dac1fc95a4864f02841928fbf13860c9c290918e864b0284334860d079e1934ac684e12d0e49d48b987e90256433c1928e2f091a38fa192c329064a463c8ab934f0b76149c6128aad231a3b943a28de4879f0284334860d232a19d448988eb10be0284334860d00722dec31c83cf1dca33747278c491e1235545228f69091a1d4c0a5969308a641fc73c8dff019a15c4753818506d645041fc88810a9e116428d8aa0879f00e45bd8869111a0284334860d00722dec3318639079e23549a785bb0a5a149c6ab845320fe0614186898312361bf43fd87810e7a2d2c22c862f2ae12356334860d231e0c9e3c38789064e46348c5931322ad233e4ac85ca879f198c3108625119e149c2e585cd27421f7c22c83cf2581233e3f8918f0f0e4632434c63913790abe33a891112be48dc6458d0b10d22914b5887ff090a3822050c53d055e18e425a88cf0ca619cc48880530a7e0282029c95f246e198c96796b100a61ffa469c6530ce6244491b8663259e5da4b5880538c5a014a157c639119e194c339891310be14fc00580390d1a0abc29f800b00721a3431c88cf0ca619cc489885f133a2c9c7b48b68919f14fc5e148c999ee3da462f48ad933a354a44ecd0f1b6a323c32a84de911b343c5328c8f06e638fa3ddc0db0f75221663989cb1b590abe1578b1a90df25ac58d43bf877e38f2434cd0b2d26385242ad19509735e6425c484f839a26fa426c5eb1db1211e02689a2876b202c1da425f8aaa097a389c44b0e251086227842086130c249c2483b8c76470a41bc20b2e4d2086023884e901b176498a458596f61612280c4670a0117be2cf85ee8f5f202c4eb46eb88921baa3c6c00b17751db61788a588ed7117c7cc4749a64a0bc422d93a713991c6e3318d5c8e2b112452846e78bc25a7a371c2c111591b8622490d88db7196443446bf8eb61fea35ec80d1df11a9e1f48e8e8193032417e4695888e112c5c04693888a5092344c00b16c51a1627589108be318ec21d824e861f0fa418745e782720f722e0c7eb05690f2e06d87f6807300e41e585c08b1319a42c441bf9d4a06fc78345c1807219a405b85898a8a3c9a14bcf691bb500e601c82970af318e471a42978b8215e414b84490caa00e4339891d118226a47058589007216d62a28b7e8b1316242e082970af2112432a8673122248dc1179787030a16d41da87d10f2e1d8407b80390cd2205c2cd8669285a12d49c789e12329170601c8c068b6b00e47284589807216242d5c63b0c7232122c4c59f007215e414b84491ca2162432a86731222244c48e923710be230411782d919190cce19991948b13112432a8c0113222f2431c83b50ce65e1c4888913123a48dc42f88c1045e48acbe48397025e0174944803101a2207214bc039052e34322bcc0391c49144e06c869285b310ec91581cd145500e601c829705b2144c49886390c76111c2bc89211986596c2cd8ed91cce17ac2c445798c7234fa289c2d9088e00e428986530ce60d341a48911052e15e427582970b56002c67c45ab8ca619cc48e88c11226217c47a8cf919d25f4c3ad93111a8a039ca948c608af3194c3398911133a15962758d528a270a5c01c82d9088e14dc6ab86550ce6244491b92d7045e0d241a681850ce624744608ea9125a38042898da48a6f0d4478e42d992520b64249c5451741124624984910d29087e47680e7300e087a0d9c1850366078415287148a63013c1524039807218e461a4039985226f41a480388a271d6c1b58a4704c20fec21582f5142e0f5c3ef80da807300e45fd450d8a8a2c4227cc0d509e304bc00144b9910a30b201cc545007112be426800686e7195431c86731226217c48892371396547c06a84170eaa08bc0c38002861b14fc4a14297861a0dcc14b84ab9016394214bc373061a2dfc33281110d0a35c47288653191a0a5c31d8a4f072d122e19088b086e70c341b983cb8cd23c9c405880d0a8a3c721b9c3730796) (q (ReplayFast.packedGroup 6 0x5a1cb2893470c9a1bfe33486fd8aba198c043853f0a3e27a20ddc65508b611bc1ef8475100a155432586ef245a0a4c0dd810b0282146c25f85d700fa19c403f92c88de733a41298cf88ddf5d3c99982a48d0b4fcc02945bb8d0a16ea346c911122648dc42f92d71ed23732342ca290071184e4888913246e217c96b854e8acb0214700856523e65b9422080d710c6218473d8da5112a22940a482530092277a2facf831ed236fa2ddc0390b7631846ab86530c2617d4335c6391a462a443b095b48c27194c2e585f589be33e22ddc5bb0bea337a302c76127e117d62dd86550a8a00e422d86f30b6a244491b92d719520bc4b708cdb1902179e1aa8c6e8b7700e42dd85e70caa137c70045e78072172c2f345eba0663f643a0875d01223f7c7f880a7021654122f3c6390d563aa22e5c1131b4116ee32a845b0c7216d44888913246e257cb81885f25ae5ac43ff82f11f063da40c287d11b7e1f046e645b58caa3d0a2cecf831ed233ba2b2c5330aa720448f945339f063da46e045159222244c91b885f25ae144e7c18e548a1b0fe49924509819a1d22212c08700490f1e31c88e51172582a1c4c80719b50c96331820b0aaa192c19285cf255a172a01dd6a51ed100e601d803904df16d4028ce4d100e3942024c389084a1ef4adf830a807301241e3803b100a012449086350ff21fdc36986390c7609bc01c8cc30ebe082cb4e403980762014024892125b200e420880490c7200ec335863b197e0144662426f8c7218ec074d5c5198501260248bc3009203a477e425f96f631820dcc91310be3da45fd40e9807201240dc854500760124402803901d2097c66f826f077f54fc23b426f900a594c7a786d30ebe1ce4326820b012d097e07489fb100a097c73d91f30caa021212fc65513f62a0429f8fba81d303a40dfd5c519bd03a622989fb100a03a496c91f312661bfc75440e988a619544fd880504be39ec7c1885d246e08bc0c28a810bae4a2c7dd40859d52021470040c990be0f42042d6c125ad0126042804917610216024803b100e151477c4051807600e4b738d3f041230d422a86530fd620142aa925d265a192473384111bda1fe43fb843d19860bb43a8814926060214ba8885d1d1e48dc45884592dca1f7cb58836308e206142f3404980920144055803a80a300e4028804908aa00ec403880513f62decb728d531d4a062c074814c80a3012422a803b0ca6201c402803913f6368c02880c9029b14fc77140c98bd619bc48988df11d6032466d864d2ca63d3cae287410f7a1b4c9a5875f2d3a0efa064c5eb150239dc96c947523e606fc6a940498072032434680c908aa00ec32988050a8a012401d88052ca61d5c3a88f4f0c9a00e430e820b16222cfc4c5814d079641fc0c2818b172a11641fc87df29ed05365db80970f9e2e24285814d05fa5d443db8b948093594c3a886630b36012441b826f0aaa2c4459f8b890a124fa42fa85328a131f443ef8605172912e622a87eb2ea512d62a2878c8823594c3ab861d04ee3d3c3a8808508ea116423b92752666104415287190522023c17240c98a1a115401d86530fd6201401c854500162dac59482ed1ed21104103885d10be20b4213923712260d8c25a8b3f041a117421a80c9131619ba064c64913865a7406444b5a7625d5c5ca4433acb634fa01dc43300762ec2219c03b1c6a00ec77e803b186a151401d8ef9134a259c1e7c8e50cea17ac29f8ed8864f18ec66143258416198c325922d1e72142c2be42d1896a014a157c5bb17cd06e65bd8d5682c332acb498bd6827334dc2f58be48143288c029403b814204e40b08fbb08aa194c01c84b90076204432487f90ea209bc3fb87c50e824cb492e86390cd219cc58e891112261f4442f88df0a8a0abc0dc416193c2301a09cc03b0072204409c80a10cd20582157c837009214149f485190b3a184a09cc03b0a8a2f0c0508669055e183401c803b102219243fb87c50ff21d5c3a8808324ba04e42a2800b0cea244c42f89110c7253143e881b98cc612f40299681162a083422e81b103724d041ba850b2a4d0abe01c803b1022465209cc0390076204405086690272058632681611e9d09b633180531e8a12f42ad80ea82c348b42ce9194827319d448988df007200ec40880a10c7219a42a2800b10de03c47b090c50c1a19244e192710ff104c66288a4519f900ee0508639007200ec2eb84b90c9215540b0813908aa2c7433181310fa2172c10685352a8905864f089bc826304c409ccb75137904c625c85d70ca619cc488847d0262267469a85eb17c504c64f08bda809320dc285864904165a7425e84bf010a144a01dc0a112da18e402486530ce2244c46f8663014219a409c86490aaa04c4105958d245a20dc2cd969d108e058493a8505054a033441084bf0a2a14643a097d90b3a1f2404286ef12e2451c8bf88cf0dbe49bc82c8aad04e200ec97e4131827218e4024803916f604c41368d5302e7194c3428670826318e45bd899d1a1a18e44ce86530ce2244491b87eb0b3e0824219976911a65ac479784bd00ba0abc28281730262521a157c9c30f0e02420b9c6490ac618e4338891311be14142849487010a1eb43fd85530e822124a1d85188273012401c8b7b014218e4334860d02721934ac684e12d0e49d48b987e9219e05ccad184550d5d) (ReplayFast.packedGroup 6 0x201c31d86aa89fb115c77c8cc3100e18ec219976920d629143e881850f82399a244cef91b220d546f6443393aa10cc42643f198ae3e0c68841b7816e3bf20d8ccc31f06399a05fc463021e552c0db81b11ae20bc405380bf250e281a1ddc3570d25099613282e8864b08f401c40b7807208f405b42bb99020eec6e6423f814e24e205bc0b717ca02dc625823f016e27ec11f880b016e06cc614423f8caa02dc31c832507e2002c33982bb1626002c33484571282193493a97b70ec208fc79c43f187e20c9432a80b70c7200e42448c2b18923d0cbc38913123a03dc42f88c106ae2ff46d082f1183a253460884fd17ae039c92d835917dd13f6be48359019a496c5f744e387be5b445f94489864a16d448883f10cd2205c3348fcb00a614fc28f89c3271e21521f8c0b707e22c4c33480b7064a0fc431c86550ce609b6136891087e3312c2da89110072244c42f845b2e060bc417b866907aa07860f096870c9a48dcb58818500a612fc37e802487ab2fec7b48bd48733053c0a28002864b02dc2a28b13016e06cc2a2800b0072115c32a86390ce625043b082bb064a2fec6148439136a2c22192c45f09c50aee489885f16063da457e427f9c02202c6ec40eb9c02201c6fe40b781d602dc6af80eb016e06cc05540eb81d616d415d40eb81d602dc59f426d92be48dc797962901ee1d84029851f2d7103ae48880eb016e2f0c168896c847f030cb5c40eb8c7208fc05b8b3f016e244491b865525ae03ac105800b0072193493a96872ca23ce4bed80c1018609b413f8ea905b3117c98c427f938605fa136c911246e257c3ff87d12c521d84b5881850c9a002cbdb80390cd209fc2cd826d130e1df213fc00b24ea5f6cb289687064a05fa136c26d271e014a075c63901d608fe7a1865507a903ae05b800b1226217c58a891d1182244c42f8911246e02dc0058039036608fc91482d919be03ac346423f816e06cc489885f00162b320ddcfcb26320c32075c91112be58a43b087ff0fa248dcb5881851e5e03dc933829508be18e433485bb2e06122417c80db047e03ac3fd96af07e106ceb5f8038816f02dc0dd81398a8a016a05bc4fd0272151448e88c104fe06cc27e80b7037600e433488170dd626a468a86691e9e166cbc5853f2ca218341cd839923de192c1f48ea506ae33c2325c2f1114106ce0d984fd05750f568f486728267117c10582f101ce498436b92bb0266049494d41b384fe2474460891510b213f405b81bb007219a41b083d52b8a166cbc581b287ab23d42258d5684ff13f40dd8d2e8367193422f820b06d60a8498381b304fe03ac2ad87dd0f7506ce1b5845f0ef21f7c19f898d07aa042c1ef81b28a8f0414085802489fb19547a18545016e13f432a8911246e4b5c75281bb0a8e0d5c6e68911123a230401c866905e2039c45092610c9a192ca8788ec8c9711244d48655246e4b5c729454789fa1954488923725ae06ec743453386a635da298c45f04160bc407391c889fb151405b81bb007219a41b0c45f0416044c6d083608543082c22f836b086a0bdc983864d052a0a4c13f80db0542096c20ac7570a8d089e36b950483ab039c49c404f92be1ffc3e896290ec248dcb5881851e5e03dc52b845f03aa5b4414982872cf6105412d804f054a089c1f8c6210c3e24ac4cd41d588be192c91b895f2e06295c17b829301b214c4113418986ae31da07fc43b01fe20ec515885d03aa496207fd22b087620ec0ed8a2a816f06ec2a280ff00b719a405b932300b503fe0dd80ff03121ce439e81398cea14fc09c418981fe15140dd81890576244c42f88c92f4e0dce1ab8cf886b711244d482db98ea0d5c64d4189807203fc0dd86690a8a18e440b85b51222244c48e923712be217c460818925b22474460891310be0c7c2dd83df07f60b6c1ad8a2b087231fc1ac8c6486b731e4634835519690b6e7b48533072e28841b98dd283130fc418640ff8376151401c8749031203fa12cc94d18a503fe334881712a64b64bc591950c1a03fc209939d22dd03fe18f825910ea210c07f811321a90aee8f48f428313195417886690c720c7c40b89530b6a2444489923711be4b5c96c8189082645bc0e68ea883130ddc17f86390546098492d8317019a1d0415d887510f2210c44d835b24525e1c28c81890a0e03f20e6c91112be48dc1788f2f039a5ac452b80f7019a075418a812d232a13f416d4749807206ec3348545102e3f2c19b830d05e23fb239ec91310be2dca39cc6550c721a3433941cd9222244c91b96ab10be5ac40e6821519511a3632a89110d1a48dc65b8db119511bfe6ab880b1a5d16ee4888913123a48dcb68885f11820a5c91482d919bd0a5e14b8cb88a673da46ed95291bed122648e88c11226217c488895f246e10541f8c28714ae14cc65c91e1193d0c3620a916f09120fc49af41bb8072116c2dd846f0a8a57140dd830d080a354c1c6cce906aa33e2186c0390dfe16ea0f0c59b0e7106ee01c85bb0a8a571422d846f07be11d4402820b0376594493a8141019a037437f8f632a560e3412d87410d424c1c085875f0d361f8c0f0853f2f31078632a86390cd219c4489891511be216428c81e10a0a0614331830d06851bfeb28864d2d0e1ce4b8c93470dfd1ce622d846f0dde5864085833f0a4220da0ddc0390b7618e4ac381bb2e32)))) (q (q (ReplayFast.packedGroup 6 0x2fe6d78f69191101fe329863900722eec2f083bb0ce2244c42f8b1500722eec31c86530bc219c4488895f1e420eec6918039177601fc31c83bb1aa62674686932505e208a43db8d7f07825f444c7877f103101fe31c86530bc219c4488895f1e420eec4e28b32809f15140278161017e3b4c03f823d1c4e57141a58dda80ff00e42a2804f02c202fcb398ecb0bc218e4769866d122a21644898893122248dc1b08d3127ca5a4c116841f082e3a2407b85311bb61d140c685e124ea59440668141061605cc0ef835504a20f7c03f964f1b1102fe5bd80392eea18e478b85e10cda245442c80bf264a0f7cb2881411aae05ce2f096f2817f18e405f4161809e151431c80390ca605cc1c6848f09e209342f0866d1222257c4d28f2102c1093612686530c7219a44d2896711ca0d2c3368dd52ec209ca278cea51d8e3c843ec900d031e259472e882b1ec6495c75f448f8ca618e424785e1077619b468c94af1221123e69486ab1d010e360b980392eb218e42784173809e15145bd8172846f043c11b41738ca618e40b98f43122248dc4af838d07760c921c6c0391a96194c96b8e9c83c71f645a841738ca600e4ae281731e86244491b895f2bea078c1c695a12bea19a4b148a57052a0a4c37786072ece1e1c3c4918d1ef6462a0f1c639133a57140f183bb1a19078e3298f431226237c48892370c7226746848a531b5e3cbcb58874500ba061c93a80cd0a32145c28380fd108a1dcc247853f1c5105ce33495c50ca618e401c8173264a57d4ac383df26c251cc3389651122224540a0923712be21640f1807f0a1257d46a48d9914ae570414986ef0c0d05ce31c803902e614261dd8d5282e73524721947302e510ce357977a87970504098c7cd2bd5013e02781b30262013c2a28b7b0bc2194431c86711222257c79097591d0a26940b0c23d1c1d04c6027803905f2013c10685450c7200e432981311d8e32c426f8673133a37544898e1f10be118c087937705e23e0c19d87171cb104c65bd804f8c7200e4bba813107961784338804f1222244c6988361246e217c1169693052e03dc6d08e88809f5dd42198d570c721784338891310be4f9402781610c26145420b89a70a120862219c5e12b0e278a1e5d7750c723b2c6698d4d1e862444489923710be4b5c7c18e9f2b0e39ca098c0392eea151431c84330bc20eec09883cb1a5a19c426f899d122233cc680895f02263c846d08d18826318e41dd85e10ce224444af8f2102620f3c69084df133a33c43358cfe826318e42f086711226217c1dd85bb133a04c408995871b42167463045bb98be3e0cac38d1288675dd431c843307963b1c69484df1e8626746ea89111c3e48dc93c92d71d0110cebba85bb0c1a352c31c845728e63d0c4ce8755128224444898e4501ee1d8491b885f26764b5c2198ca48c1b352c31c86711222257c22b9693201258a474d8ca501ee1d844ce84df1c264cec6e445bbaeea18e430685bb28e63d0c4ce89111226217c722927908663342306c6391a92316c4ce84df1a12172c67a45bb8c7219c4489885f1222257c91b96b10ffe06143e887c10e2226742dd96e124f210cc635835518f916ee7038a81191104c6ac381308b6b49d4b4380d901ba06d49bb43e5abc63a1a11bc461247a08dc30f83e489fb355c3158d230fb244ea234c10f2c2e4dda1f2c42308d104d6b4393472ca1036693a80dd2ca21934105846108460a9406c829f026a1d441f244f19d920eec69744339ed237e21e7c3bb1e42314a1e5ccb9196231541ddc45727c90d866988e27009e3b2a192cf211a450be65bd8eca84d72dec76440bf817e355a0e6cb7b196d06ce5bd8ed4817f394478b804f88a64f9201cc0b7186a06cc05b83bd064a013c00581cd016e0d6c027800b017e082c01c864d24ea3ce4bed82f701860b64135404f8072182c0e680bf016e00e402783611df20be41ad843705e2039c733835924b636421b0c0b7039a013c05f803903aa0d6e6f6843905f334fc747865508921c3a027c0bf036600e43348361017e02dc01c81331dfa37b40e680bf036602dc01c86691a7e013c45d89891cce0d4c2b78d90839b06cc05b8eb6817f02dc66180b703660ef405b80bf039a00e407f823d167107360d980bf016e2e6a07fc43b0c76195422480ff0ce2093c427906a83773e0c72b40bf836602dc1de80be836f1af475b40bf807202dc0d98545036e043c6b880bf1d6e1a9c0e681bb079e22fa0e6c439087631ea0ddd6cd0376371205fc039017e06da0ddc3bb08d506de0db81b30cd2151401c80b7102e34fc0dd895325b232fc4ea84332d2624742788e7d194223040e68396837706cc2a28669102e00e405b84fd037622ec48884330c7632fc65692d906b506ee01c81b30cd202dc2a2881708be115c329923712be08c411787ff100203dc0c287d10ec25b8c933830d03760a5496c82f913aa0f2c8ca86210c3e24aa27ec45f05e25c2c0dd44338caa10cc33844f1923a2304489885f159a330c35383968867330c07f8eb6836706cc05b8c3483c300c427841b3807208f40db80b703660784136c8071df1078605b8d3f016e06cc0f084330cd209b433a41e1816e3bf401c845b016e11d440284330cea19a401c84fd016e244469f845b08ea49d406e880503c113f60d980b71a7e13f477c8cc31d1e) (q (ReplayFast.packedGroup 6 0x13c01c80bf1e2e18e432885e10ce2244c42f80111ed2380205fc639018e02fc78b86510bc219c4488891d246e229c460823504e6076c5958c63191e32ac1788463021e0fa4222818f06765b3413c961083b719c4489885f08760864a8f80cd03b6110c22291d50dd62e5c74b82f1021e0834b578ff1044d076e21d8671123a23040ed42738ca21784139843b19bd09ce338891d1182111c0edc46b07d23aa205fc961017e19442f086711226217c0ed84450a2632aa0edc671123a23044d4824f0876327a05fc7c3017d031e31c80c706d63c5c32885e10ce22444489923710be08d40ed827318c6436c647427386d6119c334843b0432547c066827321b6279471f42739a1e4e9c19b41db888e0d3466f86711226217c1b5843b2456093c0a083df073a09846d240c7818e18e40ed86510bc219c4489885f06c2031c31c86510bc219c4489885f04e6244491b82350cd20abc087876d1af60d6492882ba86c32e2c9818b2a857739e49818cdc84e738349818c8e83b718e45dd80bf1c8e01d40878da0818f18e422380bf0ca2178449740bf9ce6555c669401184e6013c31c80c70022178491c87d9017e2e5431c85e124721f445b5834906a62dfc3b58b54817f013c31c80110bc2112c8ec876124721f641dd80c704e602fc0ed82bb06920d4c3268e171a46360c231810f200e59ec14f42bb8c72178491c87d91b99076e139804f018e004405f86390bc238ac48e88c124721f441dd81db069210e41ab871306a60f7c15d8e4d0ed6368a15dc2bb08be0a8495c42bb81b234320edc0c7002218e41dd975919f102fe31c85e11c56244c42f92390fb202fc0ed8f691951076e31c8e2b123a230415d40ff885e0e8205fc6390bc238ac489885f24721f442a280bf06920d5c7b48c8b06a61dac63640bf8c721784715891d1182320405f83f3072d02fe31c85e11c56244c42f8c811ace0d8491583fb079637d2008c0c7009e00e400886530c72293c6fc84390ede1c4a008c273009e00e4008804f007237e41ab8f12802302fc31c8669002222fc4728e2b108205d47ea96af0f9a1052008c0bf06d619a40b980111bf210e438983df268a2102008c44b0c7248e48ec87d10ec23914150845f067e00444c640bf889618e40b981db117622f445f895f10be239470180bf1c561f4407f83f319a23cf487141db879e3914668839707e6076c07f92ab0fa21ea21e7c639247238ac3e8891310be02fc3b583cf18fa0d4c63543cf872e3da41f98d6282e70d246fc40ff8ed6366a063c273009e18e401c80c701fe178491c87d902e657145ca41738c7203fc2f08e2b122648e43ec83bb080a05cc31c85e124721f647158913080a217c488895f089647643b083bb082e107c1ac8e1705e2121c1e78ce308764a7410c441f9a4226cc70a44178c72178491c87d91c56244c202891112be119c4d2841e880b5f4c10fcca906c23a5207fcbbb043e57143298639149e194c31c84051e861e5c4ce89110ec2105c91b89b301fe1d6462d40ff81fe0e5c1f48d1c882f384c1878c88880b3a6c1878cce843f119c33497d30eb61dbc42087af043e3342063c273009e18e401c84050bc20eec715891112be105c247820b066e13c4ae287fd018e0d341ac8b7c89e3354c4d28d0c891f18e420285e11c56244c488895f08ce123c4d285e10cd2205c96c8607204a0cdc64683611c79123e31c85e11c56244c233841f8cd2205c66d92d906c23c1a20bc6390776105c10583372b8a2cfc5bf87fd069a2d5220bd7d30c721784715891310be105c5db95291651105e3ad97d30c721784715891324721f4420b841f091e31bc1b08d96891f0d341f987af191910165dd95c50c72123c28e840509e2366c1b583fb133e3912278c35907e60e5c66744058ca613c4202896689e32694789448f88ce19a4be9875b108248e43e8841f043e19a442084171b360d341f987af1911107e19b82b30c4a4d5a20bc26107f64c4452595a901ca03d4a7b440591ca3d0a139c04f0072101420b8b8904e618e42f092390fb2112c8ec87610c7239dc729899d06ae0d647058dbf2e1235e2139c6390bc248e43ec83bb0c7238ac489885f1ca634541398dbf0bea0d2464e82371c1509ce68a84611c56244c42f92390fa21d6cae28c9d08761ebc10c83df0a02033413944179ce2101631c8653149e2622185d2d90b1d04761b583fb25fe06d4795411b96be3da4590407f85e211841059261062e038408e84350676046c288404f809e2e84027807f1785060e326885a80ff013c03f80391776178431c83bb0306161401c863906162eea1ebcf4f058f206cb2841838c9a00e45dd861d2d0e5944163845d03050b1e3298639167a19b4488895f1e4226945998b3108b20bc4163882f02f50f063ec95f6871b3c845ca430b87762cfa0b9cb33047a0c2a03fc04f02c205cc03f86390ca61784338891112be3c844898b2910be17843298a811ed22d6c5ae83f906d63f3c1b08b6524ba1f34b57839f0e764a5a1b0c8eb10be178431c85510296272cb41824d8a1e15c20b9c07f02c2093432985e10c7219b4488895f1e420d841788173163e2a045c19325080a281a0b9c6530bc214340b94361977e26745bf430b972626745b8427386320c7421782f304c606d41eb424dadce01fa0b9cb2915022e220b0c0391775) (ReplayFast.packedGroup 6 0x4404780610242047401c8669102e0f5a090c80b0561047601d8061011e004401c8669036e205c08e92d9197e08d4489885f1d6e330ca948eea823b0c9c11a822d11f206d2030c0390022018408e8ef080c3023c008826d0076018422e808f0306004419380111df208d4488895f134a0484008850d1c6901860478011007206c4778826d0022178432980610c2208dc0c78d1a8363023c0d88011037600445d841bbab8a57d424441b1811e004401d826d03620c9c1dd82351222244c4af885f134a0fc42868d04836334f4660863b0775023e0088efd03622484047825b002206ec01c8ef1043e3d8c7338989117e23946ac425b811e06c4008825b100a0ef449092d908222ec212dc03900223bc42f086350cd2248412d8eb704fe04ccbe9835a84ff34fc4f58e6684b7204416387f6846f5114747418f9e42063c1e041b1826206c400881bb0076178400882371a7d06c60088efd011e00440d8803b0bc20eec91c87d91a7e3a3c5d895c50b6908b67788235123a23044c48e668363004401c8ef10362018210fc01103635b9c75b413180223bf2047c011064e023c2338011077a004466180390022023c21d8ef10bc208d4489891d10be23049158f831b0205040988e690d6e3a44be987cd1bde57ac1fd83531b2504c6489885f2456050421d891d11823604a9487af07be06c474781311dd5023e0088327011d04762f78e8e811f023c08e801103775b9c1de408f802200ec0908eb7007219a42f0808e836b06ec6564121846a244c42f81b0823b00ec00884db1a7e3bf42f08236811f20441854061877634fa01dc0391de20046008803b00c2004440281b52ca61d0432695b7023a00ec405846700723c5c13f85e12e36194440586390cde244448988f311be0d2428c8e510a0a186c3338e3b0ef604840c2808f0a7106d6008803b1016201431c803919be3c5c32885e10cde2a044898e7b10be4b64a948f0a823b00e4008803b101618e478b86db1aad00ee08e803b00b6004208ec011053e012206cc38919bd01d67b48dfc809300ec06c80490072004443988052ca63d3c369875f00ea5dd431c866f122248dc00889f11ad608b4221845301ee5fcc02840d98072004401d80752eea0124439863901b219bc489885f19be3da407540d98c7208dc4f840498072004401d804900eb17844394049aeea21cc4f88639031a19bc83f891108a6115c2279237045a03dc75480511b4202aa01dc25b0022201401c803b009251d476a8ec90cd23c9c93a96870bde037474381b526ee0362024c03b00ea3b540088bc3100a00e402440758072004401d863900ea1bfcbb282371d9101d60088039100a01245dd85e10c7208dc59f40499e9e193433484752b4248b423b92752d0e116495f953f01ba07043f2841110ee4bac000979d252a449c8ab862b076500ee01c825b00923c5c32885e10c7200ec7004049809200e412d86390ca601d42f096e72d4a2b3203ad6e71d91012601c801104b601242f097750c7201d437f811d2d4a0a5a08ecaaf010b4eec56640758072004412d804900ea5dd466f88050c72355c042856508b24a0203ac03900221784bba88050cd201d492e91f30c0e047431587e509fa44ec55787d9043e21aa03ac5e10c7219bc4888913246e217c557807480933b2478b88050c7237e46a58cd11ed2035c42e886310c248dc44a88a527623a74b728d9b08b211048f984711ce20f7c129814900925c4a01dc03b19bd096e01c801104b60a3440295b70c9252c43de875b2ca60abc65b8ec102961b9a157c011053f2014a3a428d900a51d4764427388565c3a12dc011100a56dc324875b2ca600e4334979d0c0e12d412d86ff031a449c1fa80f5196e3cd4760425b80222014adb8649007219a4303979d04b6355c008880500720634bab81c1224d096e12d8545167d096e31c8237831a115c83f42358ca24caa113cd0b06ae33b20edc35118fd05d61a48c80808f011c518413386d605d47ea934507f6159a08ec1c107ea0dac1fc96e52d6d02fe3348830811f12a42d6407f866e003c0858da080eb31847c18d14809f0bdc16c4011817e00440278639007201d403f8f170ca217843388911123a48dc4608235011e08f467d83311a49023e8ea80c707d2023a063cdcf06923862047c6510bc219c448a8859049e10e46e7818f2ad101feae28bc280eb02fc008804f0c7200e403a808f00fe3c5c32885e10ce2244491b8235018e2d045b68fcf05ee04741a98b56818f08dc6ab407f80ea18e478b86510bc219c44889237046a01fc063811596da0d245c040c78846193493a80dd053d023e01c804f002202fc03a86391e2e19442f08671122248dc11a8bc3011e355c0879377093a06bcb8c408faeb201fe67d83491a1d01d631c80750ca217843388911122648dc475823500fe57145a08f631772023c5ab834d06b22e043948bc0811f0dac1fd8261073a55e4ae4407f80ea18e432885e10ce2244491b82350416023c22f82f12b8a2d0421a837100fe2f041ac8b5712b604543b6407f8eb601fa047c0750c7219442f08671123a2304ae28b8b0d2a26a203acbbb03b601d40638e73011e36741a683591c8e04cc78a408f81ce0fec130925b12ee0bcc12d808f051a57b203ac74700ea043c29841dbaeb25dd2063c9ad135102fe0088cdf0022))) (q (ReplayFast.packedGroup 6 0x5ac4b1484571e5e1ffc0c287d101760d8c95783dd07fe028205dc6e91f062184452882d029210fcb898387084e090436287ab01761cd419682ee821719047c1885d12be48dc20a8be1100a042c5578e411f0e3c32085ce4b14d63c42007c32b02163acc2848cb30c82396c2848cb30036072413b96f1001e3e9409f825114923a0a085c27706560bc418f801b03920bfc08587830eb6075449c813f2de2033420796f504e645a432481b12b6e0a8c402835d113224dc3438a0319ad042e195800f8036072400788172a8216e2007c277003607246d081050216205caa0800f061a047405388fd00490e260a4843f040e5c4c10b825110ba5b2c18b4199897a0662195c545077a3b3a139c1c902fa13c48798e6b193108fe3209556803709dc00d813107e22044280959704e611d2119cca714063a3210dc365070904fe6d0810b047e003c08e40b58c921f1435f401b803604c405a8477080e2f8205ac01b026202d413b9269051a588419041238fde048c04680a68247037c3f788cb05320e24053410d8fda40bc1cf83a10626056c14f8025011a043409640b584ee02d4072801b026251dc09f82f108b649ac08992832a2e0054290852b0436143c484812284370bc43a0875d0fe2541404892f1086904fe00d80b5019a2014098813f04363c6400d8b7b04ee04c4a3b8f1b06c239d47248d4f087e1d9cb15846912c60bac42f81b12b323c0a0d8c6490361086e78c8f1b003604c405a80a308162dec066880528ee3a841b08ef51cea39246a7843f0c820d943b3865b2c5611a44b1896710be21c4acc821b1e06050410181f90bee0614b6182330656200a09fc2770eba0c4c09f83219e3239241a78d9e827f102c0518390816b09dc00d8131079e006c0988f1b064209dca55840b063a0c6429f96890e5602d421283bb1e3102d604c808d016a07ac9ff87fb0c4204fa212c12d0a5a4662190c80504ee1d743f88f19026209dc00d8b7b28ee3c6c75083611cea39246a7843f0ece0d3c2348d9f06421094b0a8f0e884b198c14f840b014604b41c8810d0a46098c212450f85e249acb6443cfa4d6044c1e7450dacda1fbc084436186c209da284d5c504ed14064088a9689fb07e405196a889f30414b3d437186e20574aea433d8bee11f2038c45f0146100c1439695067a01c438e812489e305f466490f284ef151413b8f18891f14fc39544898d4251ba1fcc3f906d65eec3928f1f0dee27da234c7eb1a9e3a84104962908ae584a1ddc7671c9109fe051924a84ef09dc5bd83ba84ef37ec13b827f077649ac23442fd85fa0c4491742779bf6353c1dd84f1091e1224b908f1b188a09dc75093b110d6217c66b8f691de909de622865b08b63d8cb28846f02820f7c750818b04ee48fa278c3bb0912123c6228f1b1d421274402921f08d112769d8887112ce58ac724448f89120eec13f8f1b08b6123c2108e75087a3a84b458cd7147a3bd2247ce750416116cb2887b3086a0bac78d8c450fd65c84104843d1d420d94aaf44898776122478d96e108d112261dd95f506960d546b7446986aa367a210c80517c10eee1dd8ece86030c04458441f825e05440014417852a4fe220ac65b2ddd10461a88e3884ef14fc9dc41118c9a581413b4107820e0264088416388460dac1fe8461282a058c1478a4c880b029481843f18a8a006a081c10301460cc40fc43678146100c1b3401b80363bd21adc2f106b50f5e0518110879f0bc493083152da604b2125c0df014e232c04682008037006c7674007915e001a00dcf1b00363c641dd82af0496172c816424b847a0c7cae28cd7058e353a083cbe9275a10ac0ce81a30496029c08343cb8fda556a163c209058d0f061b283e12e790c2e40b830a80373c6c09883bd07765ccc78c95c5102e335c571801a87770eec78c4111a75a04440ce81a3014e04b21dec2cd1e310b1e21d880908961fac1cb88bd2ff60b1a1ddc3571bf50ede0db84f925550b361a88e48858f196c21d864108960e5c5198715238e22ec06a812f246e000c11841718fde05c200dc6411012006c21d844b07be28cc2a580cd059a261200dc11307660c7c1db82c72dee10a4130894f02e20e7400d8330876f196c21d8641089628cc86f91c709f21c520b1c40304c20dacae4839d0f8e056c0b1439185d20e44170435ba6ee2834231810f033a068c23480a706b50ece14394070eda100c08581052a6600920b8c2f102e10e4637d96ac87130434b9643698a7e180c0fe4361ab8a335a1adc0a302590cc60ad816b00490c9e326924f04460c2eb29961f1e9d0b66324843f2a8e08640a080cd0b2e1fb493042c785e25bdc816903302e3253c0b842bd88065b7a15dc619045d0ac6130840913550abe1ac83511add0a7e1798106851b10ac21484092b9909fe1a58e48848f091412388b084db1f6460d421f844a4e64b0e86d31026191479c875f01861aa439b821e84bb0da4003425b8856068211bcf6910ba112c00c8f3c846b0d941db413182623112116c78b0f22466210fd5a1057a567c112820b0cbe150c31990750afa5f6c814961b0ac106ee1f08420836f1904be441b58b9a17442ad926d2cf906c63fd96af2d91063e1c896c88263150c58841218efe1c1ca32411d85e2117cb6b408fafc62b2c8404061a9aa44ca01dc6c504b90046098803b0bc2) (q (ReplayFast.packedGroup 6 0xac68680bd03a6391411985d92a4a38f20e9cb7f007a0d8205ec50100a202f4b258e45191a3944a22863b08ae2d4470b848520d503469fc94970ff502f6028964b007a0c3432a84070ce2244491b8e5108ae2d44b5887d1030a014c3e0927f1c2e5aaca24402b845603ec01580bd1a1a0ccc068880525b2074c7224333807a38f42f28e2d0a922dfa0c8c655246e5aac91482311466471c0c88332817b00ac07d834d1a1a02f42558e24817b08ac7128e450af2112432a82090f065984835805d032e385ca928e511c7a1fac5a891d90aa21f5ca4380bd0e661dc44a3884901f90d3607d8d0d0caa167c115803d14be389471e8e51089218dc4058b510ce25984835891300ba217cb258c8d0be248acbe4812f2512054405c881c861b18ec31b8c86805708ac07d830d069a343401580d19c8a176471e95251c6a0dd470b402b81f60d346868e4d0456592c32a830d0392389422485ab0ce25984370891310be39140cb8a5f1c6a323495581b701a217c4018802b06b222ac1fb43758c720caa1a6c0fb1a1a08ac01e834d06760d8671e85e50a7e38b21aec3fd035a1f7c1ec87070ba10d36115830d2c96195401e97850ce2244c42f8911246e297c7128e35191a59841db92288677002c10243338062000a195c1972b550c860cb913a861b0e2c71242f598e60d5c6454103a9a608ca07dc10316f603ea177c0011cf61f64729410382062e22171c7b906e90b3673d88071ced03ee08180fb1cbd0ade96c816f0812221a0d8d4bd20f9040e07d81b1056e2dec0818ed4851f3b242ef8eac8207040cbaf828e856f06c407d82b717410aee2f78b94856f117493442af8bb2332a147c7e507ca000213cc7d9172909460088c288363052407d801116f630a20c7c01113f5058e3ec83b481f703ec705818f02c603ec0d8835106920d346de83d71aed06c62a2818e82c706c407dc163031e03ec11581030467391470b85ef1ca103ee07d80390a1a069c119809902d6175c7288c8d04a207e2139cf6917f1040e230836b2cde0ff40d294090846040a128c3df0f5d076e1a481da835f06bca304163831e151429b854504a209cc0b1827306a23a942f78277aebe3c4a139c3510022311a128c54504a1095e4d28ea51e42333a128c351069237f2120c01106922fea119c50d02d614340d3809903f5063e0c78b7e8457004460341d38bb238f20c7c18f171106c60088c0e831f119c3348f2702920f14156800b2fa65e3cb25875b17761944af88447031610ec1a6824f07be29d4998826116a9062eb258b2882930044588413f9bea17946f141278b52462208ec01117a9043e3ec8f2111ee2c32085c7d9163903d65dc8f211721039e32d81970fb20ee206dc19f2df102ee1b2827b1f8a065cb4d40a7801a00240e340a1a31a41740ec90fc80c343e487681d3207d005e84a9217056e475a007c277001e005c106806105e2121c08784631f4e3fc4241833b206603940538701051201dc40c8581031e1d32030c01716f60caa00dc0e51fb9005e0078277002e006c178932508b617aa00dc00f002e006c90f85450641006e00b8061003620444028ea11a9e3c6c24e8f18802f018400d81c9204209dc0078017021602ec03082f101ce006c0e492d90142550460b40bba9c60bc43ad8939296256dc3e38623024a1cfc3d380db0df6049c19f40a185e227bc92d9541019a02ec050811d2e423b3c66b860f08761c3a073c0e70c9a3d3c92d9736802f006c0e48061002e0fac209810b22de1514aa040179a9e006c13b800f00c2042cae294e304c203d43fc87f526220c5c31a87c7019a0bd4041811d0e321e9c54e8016823b5c840e490212a823b3c5198cd681eb006c0e48277001e018408595c525b2538c810826105460ddc17f875b2a8245bc8a780f514ce441401b825710ea21f492092a5023a44cc9bc92b322fa04fc8cf82df05aa25bc831915f1fc6469a09fc8c3066504760c581cb039e3a0c6538e930876215a07ad54103924b64a71902104c21fdc8d5863501ea0e8c882842f29fa45f42b68ecf08223c0207ac1c902821e74899818b1d0604fc65340a19d064004119401784ee003c130801680c3003c13b807f2b0e151400d81c90216142400792d904ee5504030936701ea0474b218a61014104feb218a61238e3c1208ece211d9a0d3c6c240f599660b3466a40619f964b64a71836b05fe0a8c13083fb229e520c8b7839f0f8e225c8be83c910ea4904030842b1fd60a3ca2186f705c501861518317062a206407286df051e03d4030915e8217151440b40bb9a5631746a1964314c102861578f00801f003c5bd8e75001e0284b5f8be1003609dc00795c50176335cb6d80a108b60bc44028f1b02160d946a7934d04f248d2085ce8d1a3e1904b819754817702842e582768143003c05080bb1cea09dc00d92f70c6a1d6cb6d8f1b0fd63924aa183611d420d941c440bb9cea0284007801b01762dec7508f191a9e108424e40bb80360284b6d8277001e57147258cd91dee3a8caa1864116f60d9466c843f1aa23e0c0c5885d246e0aec11540a1801e116465d800f16f639d4007845904ee571400d80a107be11c477a8e491a9e3c6478d8cd7100a1904b1590711f05028677a8d4f04ee003cae28cd700361904b9f82ff02163c6c2108f8310ba257c91b84590fd6) (ReplayFast.packedGroup 6 0x3a9212ec25d057f01d4b108cb684bb195403a84df2c423ada0f4c3571e0d06c64da867282b7195433889131222082483590092ff622c402e825c82a30a1ca5b414780ea056c0b5814702de5abc3e6957f074a4e441d181f708520db42cc93e7008605ea0a3c15b00ea19a4b2581472f2207a4a47414780ea056c0b5823d063e57c459f86550ce2244c42f8bb7165226045b58b9506c646ec227814702a206c2157d6b100063cba150c2af19a10a5e14b8df882d70dac1fe816a852f17646fa41e98fde0b240788118836341ac001900882d70a24b54415b80ea056c2038ba102d6195403a964b02b60f7c22481b10bae2dac21c846b0e2a22f40c2885f03f605049158b288363112432a85f116320d4c58b416b847a2cfa0adc23d00ea07a4100820302b605ac5aa8289036206ac1f588cd0d2e1bec5709362851b5ed4bc485d9288a3a52080d3f302022332144c36b2a26013c19841b1838e0a2403b81b083d301d433481e916aa588440b9063058a45ba0f4c5d7047a01d4992828d2c960a5c0c281e925b245bc65f939d20d6115c2278b96852f01d40fc816b03d2418c8b78b5505960afc8cf94bd229d0a36334807506d6544ca92804f066207e40d6853d0c05013e108804e85134d8ca1c8077038e233400694ca84db17ec04f81fe83ab0a5c75c41d38c6e20342a894288237046c5cd4123abce1fda03fc35706aa2d2203ac12306ee038c0e0807f05ce048c1bb80e3038200441468669007201d40ea97d30c0e5e741eb41c186ee038c09181c104520cda0e0c12300220ef43c6412383a6201403a801100720a3409192d90382154c61441c1988219a4303979d17ca1f940e0826d0642306a0e9c0390512438c150807500220a341bb80e324ba30a40e9813317ca30d4625823717a9074e03a80110542497401c8c29051a3d8c1de833b1862074c621428985120a84099838685130a341508f630511074e5e88bf903a63052150c011189601d4008837701c60a3401c979d05ce30a41c383cd08962f941ee82a123b22d4480496ed20d50f7601c810d0c722d441368c40870f00e4146977500220f74338891310be0e1a1ebc1c10fca0ef48938001188630541d783d687ff32a466f856f18dd0fee0a08362821b004401c810d07150946328825080eb00e403a82e7ab0e004401c828b877a3102144c01107ba00e4bba867100222444489923712be217c144827304da04347e287ff0a9d09ce01c838b04e62f42144cbdd178a3da45ec41018e0a174204dc2e705d20a2423c809b05ce00947fc8fb105164c1c080855f0f750fc62f083bc87d706c4a1c43dd8c7618e45e74265abba244a047d7e3011e2b2c842980c8137026c13243d797a21ebc61143bd8b3e1f94000826d84da312a1c3c3d518690d8e220863b042d0d7e326924d2fb10cae4db85cc861b0bc4807428d86ee08f407142418e0a4fe2071c049069a03ec0718011048220142cf89fb24ba5e745f2845323e630ec60d830d189509060719587048109467a18c34848303ec024801117ca306ca228c4a829b0cac60d40e38022094407181239016312a071c2510022038c024834d01f62f9409197d30481048e2cf979d088e30ec6258637132904366099445186d038e024859f00eb19a402d881700e90126024814d0a02006c1c34049869a03ec0a6801b009251dc3f280010fe63bc44078f168093119c1c58049188102fe220863b0caa08243b389a5116e4ac44b18363030a217c1af84fc80eb4b6405f401b829a038c03a801a81af03c45e18b2916d6035c7b490bf10ba217cb5584a7172902de402847680eb140405b401b829a038c00d83bd016d006e1a6814d01c603ec05b840700ea002ca3b926908ee10a4215828d021a006c091831880eb02dcb2583d719b601d431c83aa87af203c1a58e00879f313c1a58c5e81c700e40a680e3077b201454b40e381c615145d840e3829a00e41a683bd1df200f420380e3197e0f3c3528efc879f14fc1dc43c99e0e059e2f28ee281c71fbc0b3962301ba038c15288cb011a07e21dec039069a592c1de803d197d0ef65d7899d17650eee1ba88ac8757217c48983aa8713355c3528d52829b0e245dd854502990e2e0088c30871305342c48389069a00e40a6838b096a18e42a2803d118a0e8632a8671122213ac5d1438b87160d341d0814c87733bac2f28ed8874315141d043b788a626541a48dee87430d24344438b892605321c4c0fb069a05341c4854500160e2a1cfcf0b0bca3b9a1bac63b0c6e316219dc01117bd053602d814d1e260d340a683511d9105361cf834d06760dd41d083b7077200e401e8f070bca05321dcc453007200f465f89951e390ede1a8834c87433b441a6833b06ea00e401e83a1076b14fcbc043a1869a00e401e85b70d4a3b5210ac0d502a208521cfc0fb069a0e241a88d5287170d2467c438981f634ba1c3c01118810dd61ba964b070e00441a88c3e870f592c0088c2286eb592c01c436186c20d441a48cf686c334b41a58cf286770cec5dd41b7832e41fa003c43b0c76112432a8f431222244c48e9787246e217c460835924523f140db846b00ba064c1fb80b901aa001a1a6c02b1c150cce4868f42861b1f646b6422b8c76112432a8911122648dc42f9229046248ac20f97c883a7035c26e40bd936a3d0a015c22b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x318426f8d3e810b0ddc067802b86ee008c015804f009201d404d822301a20d2403a95251d0e02147e240d186ee008c0248075009e54946e694451c01026e03a804f080e3cb4214846e809f0ddc01180fb0136013c03a964b18c1026e1bb8023009e01d4b25809b005603441a48cb681a3013c03a964b1901026e1bb80230056114c027804900ea592c203809b0a0202fc1b590492bea0fe41e58cbf06ee01240158453017e11641b5859f054201d420386510cd241ac338818512221f04957894919ba035ca1b40bf8b3e0a8465f906b032e32a204dc04f031601d2027c377004603ec027802b01fe0d246978377004601242cf80fb009e5e2431d802b00ea14041c4404f86ee008c01580490b3e026c068804f06925dca027c3770046012406885d900ea04141fe809b009e167c01585011e0e02fcbda40d1820a0e9c04d844106ee008c01582ed08a6013c31d82130092167c03a86692012369c83580f9122606140c9885f23765e4c1a480d3028203440ea87eb16a21f4c0ad410586ee008c024859f01f60a3404d8377004600ac229804f0c7601242cf80750cd2369c8358913030a065c42f8f692f260d240a08e7d01a3101c1b4409b809e15141bb8075004601242cf8297013600ac229863b20d6061480480f701a237641a88dfc81af14fc30140d187fa0dac82487c1228257d44a4870514460f2c068409b86ee008c024802b08a618ec83581971b99013e1bb802301f62cfc31d8377004601242cf802b009e5e3c1d0404f86ee008c024804f00ea0ff41b58146809f0ddc01180490b3e03ec02797891b4e24444af83251681013e31d8377004601242cf802b08a6013c04d978f20d6065c1a48b8c8137026c408837700ea101c011802b08a618ec10980490b3e03ec14680d720d6065c5c7409b84260ddc01180fb00560414011820506ee008c03a809b07fa0dac024814788b2167c334948f1b4e24449578bc28137084c1bb8023009203ec015809b020b0eec5a040ff86ee033e01180fb19f1026e2298b950c76167c3348197291e41aa027c4530b3e0a5c835819716b9008e0118075009e08f41118c6101fe033c2338023009e08f403a9525007a33e46918445043a026c9ce8f3d1a7d033e0118075047a08aa011c04f0046549403a4023819e041421c802301fe087403a804f044619540b787cd25b25abc01e809b0f2a05442eb84db028d0546224901b0b320f7c7a88a2b27220e8c45d8429246e13b20a3c43908921954127906b02aa0d4c1d78c66820b01d402782231902008e03a804f2a4a013c07f821d019e051c011826d0876112403a816f0f9a0a1c31d84490caa19c42f8906b02a2244c1a983af10be3da46be4023820a033c21d844900ea013c0b787cd00460a1e2eb901b07be279a136c09b00e9033e03a804f2a4a01d402782232c4232dc1bb80752c42195402781c90c76051c3398dd9088218ec32a85631222244c91b885f019d0416027807501fe08740a3809b820a028c20492d92d5e3cb43ca879f0eae1f9421484f9013509161ab835318d9033e10c821701a6033c1228231045e0174097815710961e8453f81971529087603a804f0cd20872082c40906d60a1ca0395132e8e009408282f714b109162278e86843b5884a9b414780ea00f402740ff809e1f3403a816f028e10249b78f2d262e03fc214836f06da099c10e817b068108aeb108d2e8337080c0fc85d72f5501c61ab8bbe8033112421c86550ce2093c0388019122101c621c86550ce226d41ab8ea4809f01d4b25823d00e233e4038822b19020a5c038822b027e01d43f7819b06d60ff4a898289009e06b41368024833701c432a8dcd048a0afc7a18dec8047195431d8671123a2304489885f122248dc03a962103363764914922b23660afc0c2814107be008c6e6419b8caa18ec338891310be244491b80752c4207242cf8dd92cc248a491597c9057e017409780310172066a115c0711902195431d8671048a01c418f8df5146a08aa0cdc19b10a228d43b942bf887626d4700424580e201d4b108dd880e301c4122823d00e20dd411e8d3f07563da2122c23d18c106467b4835710be3554489929882d70d5c6a941558caa19c491c891119a64f74655407180e20afc21c816b19960a840aa807503220ffc65482a306d60ff414481ad05cd064666f863705960afa0b5c071199601c415f84490872195431b90e5049e24441ef8cdf136a5b44654407180e20644785816b1d2a15bc1a98d9682d7064403883211e15054631d86550ce248e44888913246e217c7b48e911f8a3bca038c19102a20c7c12282c50bae17642f2832100e23a742b783531b3501c619d844100ea0e1c1fe81ad00e20a240b581fe870f1524745433b828e15bc5ca4321888218ec165c65503610b163f58449088218ec32a82090ce2244cbfd822a848b09141cf8549178509762a484b2848b18ec32a86711226217c7b48efc80470dac22f943f0046105c1e9419182a201d4b1081912f0215245d041918c7601d4b1086552f4219c20a8c25d02a20d5c66d41678c7611240c882450aed054612e81e904ba01d41ab82c50bb2059c78e8f1305963a941b583fd08be06b40a8828905cf09b4abb42cb95da18ec224831f03222174164cf691df10b1631d844908721954338824f12220f7c78e89b52da2) (q (ReplayFast.packedGroup 6 0x59c7528191035a0af41a98da283233bbc11b8f1482cf11241f081671e7a3bea0c5c0231cee3be40c58f6906a621746d192371f3e0af20c5c1bb1d49062666d815782d603440c485630392062c31d835702ae06441ab831f0bae38040b3863b08921954339894106b224443b0847d0e1906461ab85df0a7e378a0abc655004636e47a197871222244c91b885f02ae48a20c5c65500460d5c63d821918e905be7a18cc28213026c69f40ff813633e2068c0d10212053c07f863b0c72330207fc65501fe19c4489885f059237f20a7c35706a236ca084c09b031503460c480230322042431d86391982034464941098322112432a867120d6244c48e818510be23040a780ff236604244a683ed0592372c15e8d648213008c0848dbc81ff05bc07f414f83221954338891310be11248359661063e158c0e4835702ae05bc91597c9029e051451a80028323026c0b981b319ee064469e42278c7618e462b41b381360dca068c0d10ce906961a48d0c82af017401182db143648acbe48031025e055c05c84ae831306940c483b4834b062411386550b6e008c338891310be06cc65781a51ba506ce0c48023044e19542db86711226217c0d94227813634ba10eccf31a5a0d2c6804217ad9e397a0d9ccb7034a06ca107c85d03b748dc4af81d58d665ac20c4c545031107360118dbe82cf10ec4a68167117506260e68655031232fc0ea81db041e085c6f996cf10be244c96a853f1bc1085e21d8655043a379c5168f431222244cbc38351246e217c10b9228843b1954b67885d10be48dc45e891306a20d64914894d1e8636ac6b08185057a3712107c189039a0d5c78381d5197e083c0ed41d58caa03fc0ea8c7b18fe08667a180d19222247491b88c106b248a44a680d083ab03fc0ea8cbf2ef1085e10b83990431083e32a815a83d318ec0edc6550ce610ec31d80231222244c48e923710be23049148217145606140a083df08fe076c6de83591ab5076e1ab853283ab244448e9237118248a44a6835301a3061406841cd8a8a05ae04d816b19f1062e1b082268313026c01185d7197e06240c58d2f0caa19c4489885f034a374c0d9d6cf1b6d06967b483631d5e054c72b418b831232da0bac175191906262a28cbf0bae062432a84492cc219c4835891310be062c0b796cf03d237d20c5c5d7197e19c4489885f004603fc084922b2f9236ec50d8dbd06a2107a0c4c5d7013606240118d1306ae33ba0c4c1730cea244c42f96cf1a8905ce04d8c6082df112432a843720d6093c0c283e107da034207fc02305b5034606880ff057a062475240ff848a3192063c181041e508a04dc0ff0136031c7a38bba818f031c04d80ff177617dc2aa81a70a36008cb36811701e659d40fd81fd11160274206411586ca0f8499b409b8136088c063409b813603fc5b5409b81fe2f0c04d80ff1652045410380ff1e42258c25c823d16fd0456a698b94821f177c5d440ff81fe043c11e97591d0e373470b834b2dce3a92087c0ff018e08f408797591b99043ebaf8353069235cc1b3823281ff031cbaf8223022a03fc0b7826b2ebe043c6fc416f82de31f46448173069632c4b738cce81ff0454baf80ff05f105ce0b98c8882df182c6684115822a05bc3f584511e42258c0c58207047a03ec1b2843f111e2dec71282ed1bb1062e08a80c7044607320b7c1b3022b03fc3ec8f2112ca22a411e80fb0d3e241a07fc4450046045477e8e7b01fe380208ac0c70446337a087c63b0ca6043c339410986ae3da473240c7818e0424bdb966d24ea193479c80c32ca20564b43820d004619a43338585049249341af830b0f463d3a084c5d3018d035e1e28b7e818f035c0638bb681af031c31b80d7022a0424329809b02b75994b6741098046042442f8913101a2eec7a38ed4822b035c31b80c7047a03ecb67885f12262cb408a410f88961fac21d82071222244c48e895f10be23047018219072e0ea41804109ad9e2e2a06bd4d301ae04247a38cb6821318dc0638cdf0ca60a84338891112be2eec7908ca881af199c923823d01f6031c084863716562c6c329835101ae2c9c2f2853d16450426223844b191d035e21b824f07c22c7a063d759021e08f40638b7b2ebe03ec06b8df11c6e0d2475d40d7840e042406b8ec2821304240a88dc7069238420a8cf2124662532087c23d01f6031c66697591946043cbaf8cc6821f3c844b488c1129a0542084cdf71d2e3bb422280ff87c23cf2063c637047a03ec07f96cf087e217442f895f117a244c087880d01f618dc063874702b611ac92381a507be0fb432786710bae17940b740c7acd6110c0d3966d2cea03ec4a6846b018e0f7c32995fb1c561f442eb8f9104020264084416f84fe08040528d8c82b7253470983491b9103fe11e86372ebe5d6407f8cd082ab0f8465440d7847a5d6470e8e7f01ae51a20a8cb7b195d043e5bd8023021e05443f58155047a2fa4baf975908863ac46ea8e1f056a3a020aac0fb244e39620a8c10f2ebe3b2a087c6510bb23b5404d9759275a06140878e7d1b86051eb33959a820b033c66f40ff8ca2176466f8e050b3e257c7908c830a8a095a06bcdd3097239fa068c1db05e9033e3ec8ca8813708f407d408599be32a4027c197021d00ae8a087c10482404a011c04f00ea088c01583770046012432880fb010a) (ReplayFast.packedGroup 6 0x6a40f484b31c7a151c33184bf036907a62ef8edc835317941aa8d8e82eb03742eb9325040206a4b0788cb054e362a0b9cd331a72203c6814147828e05cc0ba82191e0e195426f81e9069638c210cc1471e1507a631d8655063e04ba0d2c63b0caa066c1008141030a59741b14175828e332a0adc67301a726740694147828e05cc02785e50a7e18dc32a815b197905ce04d8d4501a205cc1038175028e013c04d85e51aa634dc0f48d570ca606920f4c43d07be10042058d230de6086a0d2c43d264a101468681ad116e0d94691417582ea013c068809b0542069477f85df1dba175cbda828d03b6100442e83fb23c5069632a85d909be3bc20bac04f01365e220a7cc5b0bb231620a3c0230136345432a8c9d0213137c73340d78caa0994338404f81a2026c011804f2d7e204465d947708ee565c22183df01ae051c0a78109048a31bc1a38c8c829f05d469f41479cce34541228c9c821310f47478cc31b223bac1b28253070903b693a96510936023420582e105d20a44076404f8046034408481472ca2050493a80cd009e07a40a78655041224840d284570432087478381671dc508760d289210d4a0d5410e81671b2e49ac71e421d9b1e49ac71642198fd610f406896510046082c77c94770d4a3a3c3d9866d1c6a0d94488845b187906967858efd02ce3b9a0a7c22b1ccd051e0848023028e06940a78cda834b04240a380d10046053c1a58c8d24d6179a0a3c10900460872084c04f01360424b289275028203340f482191a7d042604d80231a2a04246ab8653028d02166ab8d530d4a3432027c24101a2026c02796bf102232eca3b84770886021406bd65103ea4652042c02301ae05d4122808482eb31846a28d571a1a170469140d79a2a091406b404f8046026c068824102ea04440d29775048e3c4c0688f1d1e0e013ca3b8ea4848f594493a849b011a03340a0864d0c721d141a583c70cda259c489835511be23ac28c861b28ee091c6cd926b1c89091e1238e951e423c2a123c5732dd6091c205926b141e0e42123cda5009e360a0d2cd531a96594493a849b019a1d141e3896706aa355c79081a4848b195431c89dc828f18e463081471a89090604d80d11a7e51dc7788eeb1dfa013c747417581a2008c0ba821d197e053c66d8cdf010a100499286a51919053e32a8cbf0ce2244c42f83d12d9e053c783408599960214668421d9cee32740a78e7a82eb32fc068809b1a96354c6ab8651158e4f2c7908d0d2c4e348a06bcc9f192a325c0278c9081a3035c0688ba082473b042468eac81a3048c06b853f01a23ab2091c0d71d6d034606b80d10446594493a8141019a059c76040ff90663d0a06bc0ff01ae2daa07fc0d101fe112432a80d700460444111965124ea126c0468ded0c72048c21b817503d204fc12783df07da0f846b396451b9905d621b808d08921954334829720d6093c0c283df07da08046b3860309f656f2091c0d7039903fe07f80d784821954091863902ea08740118b89149e10e45158353129a0f7c5ca81ad2f2e035a120c21d031508de0d6924a843b0344091863902ea008c08882232ca249d40a080cd093608741ab81e9045608dc32a867306a62474460894d1d2a3e146cb423782ce1514771422b9cda059c731421d81a2594493a8175019a05041118123013607a410ccd4502ce34da08dc653023507a6b28927509360234b4380dd1196056411184e10bf623742a488b30976140c3f486dd05aa25120b3c639091a17940b389130cda185c30a86c682cf237c475943c82472ec406896510282088c08484490caa008c32684390cd20c2c2a483b91cce048c1ef8921049d048e1dc812312420edc71a4123824619d43de89111226228cac18166812f030c04b41a599d23e14691417581365dd40d28bbb031605d47a18bb0834b034411180d1013610e40d282191052034404d9775004619a4185965124ea126c046825d03d108660118921013603440d297750cd20c2cb2892750936023421c81e90bb2177c2a48edc83d31124334906b049e06141ef85490c0608020d2d77508722384bc48671123a2304b2892750692126c6a58d570bde48e43898d231a1a1f441ef958481af008c5c48b55129a2e54b6f80d682eb10e4488891d11820d244af8a2b07be2f0c1c696d116fd046e225824e81a305d40d280d101362cd431d9305023503462a280d083ab17dc92f40d181a2026c0ba81a51742044c10e865501ee0754229863b0ea9075670d84df1b5106ee22b84531c4d069665b817581a203dc0ba81a503761954224823110d6217c2de81a516d506ee04d8b3f034b05d431d80d101ee5e1c07f809b01a2044c0d2419f833e0dc20d9c8c104b105d659480d1022605d20c8c96310d6244c0ea867081a306440688ba0832306ec32a81b30c7603440c886728377026c0688b3e8367034459441918c76244c42f8a152f91062e04d8b3e82d75e1c194879682cf3bf4b688e8e81a31514068414f8caa18ec33886a501a503460b5814f0caa03440c581671ba1062e32a84df1d6d04be33980d3922248dcb58891310be18ec22083632376034c0978189a46e08243f58457048e0aba0b5c0d1196d059ebd08f4282af06ac28d414f813634bc068c14f1bfa03440a783491c99053e0a780d182d603440ab81891bfa062c2eb81e9063e))) (q (ReplayFast.packedGroup 6 0x5884935872b1e3a03746ab8ea91cf61c2c32a95ab053a3f040c281971e163c5c32485f70e350206029804f00e60d6c2a280a30c763b5478e8d570caa19cc1ac8913123a369442f88c107665f2491591b31d5203340a083e1056239ea029c04f00e60d6c17880a300a651dc992962108b649ac0d080811a4602142eb85df0bca352c6a2885312fa079c134408588a2028c02786530c7619b4488811312be580499d40818ca618ec54540538ca6013c039831f0a8a028c31d80850ce62444489891d246e217c460808d2ed249e404096ab2366257c051804f246e295c93c95e300a60cf49f98ec102e2085a040d6b10c763a1c5428080811b194c051863b009e0d6c339891d1182244c42f8d2f2f9248ac1cb8359019a05042e58ce91a460ac41f08d14810b028c027835b0ca618ec7688d53087619cc488803b24f23a92039c0a30c76084c027807328ee02147548b7b1aae1954ad58673030a065c48980491e2e217c73d83d10faa033432485f7274e1c6a042c0a30a8a01cca3b8b7b011a18ec042899d014618ec22a86530fd6081c75294450092250458e86730eaa56ac73b832d0762244421f88b0810b028c2a28073009e51dc5bd808d08aa1fac31d82071aa6021469189a50bae177c2f280e906ca258c6a58d45087e223c2aa864905d60d3c0d08ce90b2a164c205959702da05743f6824b29550236329863b069a3434339829d027901ce2a280731daa14dc72840738a8a028c31d8073011a0d344ce8ed1025e354a046c6530c7619cc489885f122210fc09f87d52a8e00c40a2808d1da205ac726413f9aa634bc1a88d0c80e715140278073027e5d640a183511d4a054413b4143aebe08ca09fc653014618ec7128ed10d3a5d7c147413d922238f419e8232825f0d3431d816a81d3177c0248d148147151405140d388aa1fac19140bf87fa0aca051c04f2b8a336c02795c5014603a4069880f1919028e02780a32b8a0bc422d80bf0caa034cb81891102dd03a6074804e820f15744ec40d3837e013a05fd5c504bd028e02795c5196e336c05180bf09b6034c1a88c8c81a7013c32a84370b96034c7a1891d1182055451540f78fd6017410485a703261f4c448850701fa211441187930ee6223c24a825506f61b22069c655086e33140d88ca0817f028c05f804f06a2041c62840bf809e0d6c6318c570ca63d0c48e85cb0365028e66d8cc301460d344078cde814704bc6618c9d009e18e4bc380f71b42112433480d3102e4b6405f80a3027a10244a7826106623fe41ce413d8caa3d0c488895f246e04f452b868519a104f61ac8c70825f013c0398c60825b17640e9410988be58ea072c59f07c9026e314809a81c700e41c540df8c7a085202dc05b2a81035e22481ba81a70394186401b8b3e006a068c37701c501261bb8048814b04f417140a381be0a7a008c1c90021016610580588137188c0a1407789de1b0201dc80b136900de01b803a80e70d6c07d404f80e62dac2a2853f00ee01cc02782230136028c32a804f00e637e47008ded0bee0cca051cde30caa008c2ef86711222244c91b895f10be37f46408dbf146a3804aa387d51e5e5ac47c381e0813718ec31c8c7a811b26740c44077813633e4039c073011a01dc29e863b0caa19cc489885f1ed23bf40698ef8811b013c1118b290a7e01de06b80a501ae023403b80d1009e088c01188110c92581c0788b8916aa48c405140d780e601dc046863b177e2f0c4ce86550c7604bc5e140a5ae460342051c2532179023603b804f04462ca203bc54500ee028c068840b00e6013c111846f264a110c046863b088206940cd85d70282035a046ccdb0696323203bc073009e008c324960700ee023431d872b0caa02946d1815b1b49029632a8253014a137c76c40a59f564524324870b014a451c26691452f524b92052c5d7048a3be2046c0770caa042203bc22318de088c1aa8cda80e7062c2a2818b011a03440278223004604b420580a50bfe19dc0b6846f0c92116422d807700e5029609680a301a2102c151804f0446026c011846f08b2116c0af80731e92089c0b98aad0bae17dc05282332f820f3a096c04f0446026c1aa8c4d19d6137c6734111afda34da046c09b1aa501ce05182e905c21bec94a80731f5a04b203bcb672e9a1fea027c04f1bea02342a28077011b013c5b54077809e37f401180d1009e023408885d700ee04fa088c1a9011a034493a80cd2ca2050408886550c6e013c0118ded02ce19b46f1891100ee257c0fa8f87264a36ca046c04f022207340d48175087e5b3c046885d027e0b4414b41a9809e38020bac04f1901051e21f808c8223026c67c804f809e034408888112b425c8c5bf834716a904460278bbf009e04441a58b7e82230344027926b01db0d545aa40dd9ca249ac6d240a59a7a350467386a524d63412046c63702a6035a03ec07d060e42ea03ecad52389013e068807d009e008cb5f88112b2e563c2a4808d1cda58346cb408d8bca38b41a38d8e80fb14fc0464077814a082cb28968724ea1384193815901ba0a9403b84010816079c23687b3086a0bf42a384b70a0601f437d869080ef59440ac9275054a138408880a5040201dc03c850305c21a4424496712fb1023602783c901a2051c01181112ca25a1c93a80ed02b20a94395808d02ea10040f385d70696) (q (ReplayFast.packedGroup 6 0x6405e8bc300b20ddc00d8bb7101a24444af8b1100761dec326801b009e0204062c75b0d7e0bc4b8496c88103006c1c640598036006401d8bc300b208f405e807380365ddc02d8911010200ec22d801b05e2031202ccbc306ee19a440b80590f1a0c2a02ccf4f06ee59c400d8bb7101a24444af80810076006c178805908be0e32028c01b009e014c3c6403b80220144039859f180e01cc081803a80a3006c00c8073003601445824073802201ca055c5ef0fca000406780d31d2901ce039803b16f62c44039803b16f6035400d804f29a60aec3c64073815601cc00d8019029101ce00d805301aa00ec07d95f11742194c5948673040e10dc22a89111226247442f88c12a8e01cc23540ab807601240558b108193032448940d78036006458940d5803600645e1403b809200ea068c01b0216314a05bc01b029e078c629403b80762cfa02ec6550036064201dcb7f017a006c02e804f016e00ea02ec0b700ba035400d932d178657c40b58ba0816f0174111814880bb004401c805d01ae03445878bbb160e02dc57e40d78036013c3c6805d01ae0d345bc80b71635035e00d804f0f1a32fc5e1845300365234219405d829200e45dd864d01aa006c027861d0d7e1ef45e180d70072006cbbb978f201241ac5a891d916fe2ec45db898100ba064c3eb87d30ed203e407140d581aa2cfa071c4910259035601c8bbb0036004432a820901c62e04582897b16fa2ddc3f584571e8618e43aa8b1d1282244448987d30fae1d8c91b81db11d65ac40ca81930b4e521c28380fd108a1dcc3c98743092a03fc06680d500622c6c2b8822116f1038e5e18bbf101e2ec206ec01b00461e343288075172a065c8358715021e0f9c3908b54817b00e45dd40b7803617640a340ab80360594027408d811a2f5204cc13702fd00e600d80390016013a042c499173902060278b1080b7194400d867280a31e3402740498032006e00d80511abd006e00d80aa8057198c0da401b8036016c51480fb0109006e06e8a2901a2101cb25805b069a006c024925d00a22014334948d0056538c29e94b10eb6543430187c723e611c413081dd08560a6c81590d68057037451480d12c960264040805b069a114c00d80490caa014440280b71ed2217491b8fc5045e06145ca8407017a0dacb72802a81bb016c0288b8881b3070458340bb8df60f6202dc05b01570144055405b80a2357cb5f805a816f01445b5409980a22ca2040c0511761016e028866901023c9c0088051100a016c7a393d720922eec9bf8001012f09e45e1408180a219a4793805106ee201404c8bbb0102082c3268f4f2ca61d5ca2b809724f9020602895f104de021404c878d0412004402d808117861fac5948b95142a2dac21f87d505da5c5204cc01100b60144402904905762f0a042c051167d0206402904880b72c44028c80500b604e40408545059a151409c880500a2565c0c74081ab420122028c051016e04e2028c545031e15144d888050a8a020409c8401010a3d1cad0837708ea10ac22189f101b202ec028827b01ba038ca6894410132123c13840e381760d9421f863b0caa08240288315019a1f5442e923704620a647d7848a81bb0d1c07540bb9d52201c752408590e6016e40286690a8a0214ad0805a810b151404281390176034406c89fb059a18ec071880701ba3942071c545010a036405d89fb01a20b3409c863b1c9a03765358b7b13e102ee09c88052092037440388050a8a02142cf80d91d52394431d844d01760b3407d92d913e25ed40db40bb81ba201c72888050272565c6d285451d522dec05d89f081bb201409c90490a8a3a942f78f1c81a718ec32885d92f8502f61fe836b05521f2cace40bb87c6114c05d40a381ca3b52046c075181e19a4303979d02fa30ec0a990f8810b15140c78545100a0206ae283268033014c01c80111882020400880530032043431c814c803300440298c4b010a020400c96e100a6151400882511222311c5f6927906aa2fea042c08500a6004461a40858a8a004402988688077004461a8c4b17aa2fec04283d48033028c02980111852014c0088c350102023402980750caa00e400886390a8a00ec60694451e86302c48885cb03b600645f8403b810219540298039002210dc05e8c3f1e860d5c488803b17f249e460a40bd886e18e4040801100a602f4ae280d30022014c488825081a751140ed811b0032138a05ec0530022034c05e8bc706ae2f4a069c081288a10dc31c8457063e1954008805305fe172c5e58c19132e034a046c08d014700440298c4a811b020406b805300221514051808d18020d44619408d810218e40b5863900a60234040865500220d344c88c05086e3d0c1ab875512822c744888913122e1e1c3b187650f1248dc0ed922901ee046a069cf43058e1d544a08b1d1222244c48b87890f0e1d8c3b2923701ee48a2042c20f04890206029808100a6004401c8084817b014c00881b904a1028e60f8bff101e309a046c0390022300c61f880f01c50216bac828a810300445f2407386f2034a029c53f0146013c2a2805300e60d6c0408ee70c763b8c6708d368103014c7738053009e01cc1ad80a30ca63ab469b843b0b963b6405e8e8a80e7014c77380530a8a028c31d8e2d133a3b8a029c545014618ec0278073063e0d6c029808128ee) (ReplayFast.packedGroup 6 0x4112039c40d0401008e2a1802280e345a482e81d721f90176003801080b7099c24040598a3e18ca02bc4d311fe230a007d18b0b464602003c007001d014e003813080a3001c2f6404fa93a3e4a01cc647249e00e2017c0130a1600ba024c06f0985007e892801f0001011e3f685928077001c2a1800e8073004400c8bbb0bf2197400d86ad174200c60388b6a8047001c770401b80365d2c00c8bbb00460bc422d926b2c4e214c46b80e1119609a400d8023264a07d4b284023803600645dd8023005717e435d4023800e00e4015802300365d2c00c8bbb0446082c30e858d2ca249d420c86dd02b20384012803b2dd24e7c39693352fb23d3c13a8311086a11b4018403b88021f7c100973b0f0201bc4a840398056006c00c8bbb0816236446381ee8057006c30e802a80630ae46cf402b8032559c5dd402380322eec00d92752ca2056441288dd13e5006e008808b2e96005400d817b00360bc40088019177617e404581ab097e00ac22f96d8803700645dd8011011606ac323922d044608942fc820b08320594add851b0ab6006c00596e9062212c200dc019177617e404581ab0c8e088cae98225203e146c31684bf2b7614ec3478591269e0d0c034973b011e100c5cc4019803258dc00840198072006400886470b3e082c111965124ea5edc79c81592d6a030c32f86332f361584313869b0f62022425840198022006411180230b3e00c400d40398a760042018c65f08be191c10582f101164aec21a80150526047c2b08777065d008e008801900622014011845b2b3e11cc0fa95e0804700c4008803b0a82006411e80391786202475280231aa500ee01888050022006422f86470416088c7a796530da61f3c95d82f12d7900c6008801909d200c201cc0a30b3e1a62018c0110a8200c40088039003220f459f8b9507822f0a01cc0310022006418f80a31d0e3b5441e822306ca195c7908d2f1d825cf40738965032e15441f1882b0b6216bc2ed86b48063088c5df803b002200c493a8011007203b45b540318032022c018835916a900ee111801900223b4476a965124ea05040ac803b1bb200e41aa8d86807756cc6978ec10aa21964104845f0c8e167c10582f125763adc2b0863d007623a429d81230de23ab201dc7eb113e14145fb40398032501c22f86470b3e082cb5e8f392576030c2b08bf68063047c3b6402387c208d200dc7e505dd0066008854116fe0ab45d08011102621fa008c0071779002eab68f8e800f00ec11e80d5003201d4028800b000e00440188072802318ec00c807500a2006c02980230076588422b9445017e3a1c21d80dc800f002c003863b0036006403a80530062004406a805102c62cca008c0d5003201d4028803b2c420162003c01b003201d406a8051288a00c4752800b007218ec00c807500a2115c02e801b288a081c3f5805300220ddc21d97fb000e2e3a01cc01900ea014406a801b288a00ecb1080311d0d002e06a801b0032008c03a80530016014401d962100ae00e40238c55017e5f4c2258375016d011e00d801900ea0144a2280230076014c02b8229066e32a201cc0d5003201d4028801b004600ecb1080570072315405f844b044e034201cc0570032006c03a80d500a251140188ca11d4a18e408297688063006403a801b004602fc01d4019803600645c4801b003202f401c808d006100e601c803100a2011c00d804f00161f9401d8bc3009218ec178845b0bae015c02d8229122610d442f80a52b420b64055404980a2015c0828000808f035c01cc049006203540238039010210dc1c98713117a217c1f880848103014400d8151172900e60238031016a0e4c0408038816b006c02780510016028c34c40478092011c0188161011b167ca3f4081872a30a2023c03100a2006c027804701aa00ec5d0948d0c92020435f80b5018a1f2409240818c92112c01d82f10c76117c00d8669102e1fdc3fc89410f8a181440c40478092011a018c04900362f0c32980310102023431d86711226217c9818b10811b0234040c01b00a202046d3891112be0e32040c01b009e002c3f2805100ae033c0004039803619a4207932680632f0c329801b0072032431d843f0ce2244c42f93030faa551c01881450ca6006c338891100760c7c0c4808115fd032601c808d80ae047201cc03b178600e402396270036013c01d863b00a2369c489885f0faa033449c891105e2117c3248669102e1fdc3fc87c510320a541a2901d167d011e02b8b288073015c65f801b0192194c33889111226257c42f8039086e112c91c811b23b21f441ef83ed0ec2006c0428f2100ae011c07a80d3163d011e008803b09ca2c04084829508be006c02780db05e208a495d88190632011c18b403980ae32fc00d80c90ca619c4489885f00720216008805700a21e3413940398192021402b803901550216064808501ae00e400880570119035eb13803a810b015c65f801b0ca619c4489885f0109032602b8cbf0036004406b80510ca2032433840578022015a040c23d007501ce2f78d2280b3006c6938aa525960cd202bc01b0032016401d801b01b2013c028808100ae088c0398bc28103082c00d8669009e01445e180811222038c4f28b8881c7006c406948d2eee38ac5ce40818076257c04083371711016600d801900b2088c58840598036)))) (q (q (ReplayFast.packedGroup 6 0x1720c8c65d00b9063e33c805c831b17cc02e418b8bfa01720c4c5f900b9060632f805c82fb190c02e417b8c0201720bcc66100b90576409805c82931a0c02e41398d02017208ec67f00b9042633e805c813319ec02e408f8c8e0172042c6330afa0262036d1652242168c8b1404f8a520522025c72b02ca1c8a022c10920b245fc082917280374bbc00494588023087c008400580ba17e40d68005033e15549cb96fb0c86146c28f85c704220094079899303a90016a3b801b000a01740ae809d080606b42a080bb00961914022404b80ba06b42fc80050806021409a40458a3e171c7a992208037017401d8039000a057404e85f9080630e40498663035a04742e89663133614a404380c7004a4af41b5842b2b9a591a002c05d0bf200ec0d6800507fa58dc1ae93090402150401f9631009e2b0c25f806d290225448a094b726a652a45a1400580ba17e401d81ad000a080461c96dd2c62191c00d928e800b01742fc803b035a100408881fb0a8202ec2fc92d1011e147c25e854100725d7433186452b86031c0258045000a5b1c2ad813900ff2dac03f8bbe81771cac201816502ea02ec3914177880604420bac72b02ca49ba0b9c7e50237025c00040db902600e200dd637003500d62ee863f0296154432b8207031a115c5579657242647d4435886d0fa6217c47588591056272c2b881df0b5a036c3618035020a046c41387be82e34e340b2879882df160ca91416b8022204c1df4167a55a59020b2c71d0e3e001e00386cb0d9a12c20a6c10920b21d3c082917e82130534011810922e1058e1d68000800f001c2a6401d8a3e544400e41618d0204d20afc3fd03f1041e0479411020d04be1ed812e82bb17e411b415bacbe1fb4ac5410782b60574083810b2129057684780fb240d056e84e92170212483a0acd05d22ee04148c141558d421fe20a9d059020e415a0a8c0fd176d053e82d814f20b103b685790ad022642c203ec07d021203b20a7c11320a9053682b80ff20a90526293833e803300645dd413d827a415482d810320ad051e929812e828b2d0c839906727f5050e2048110827f0e3c0c0404d826a01343cd413d827a45d40829180827b042c08a9170825f3d2c1ec41258c8e0064ae18bba8247140c09a41118222047e02e81f70dc9045e08b8bbe822304c4031c05d03d604b4031944f023e048c8394063825a5174031805d03d607dc0f881111f8243ec8c58125027a352c007812f07b6000209ec6430e3504960888d450ad615a48cd924522e904460888ce8823b266cae140e7a20220d205cd19101ce44ba031c12d024a018c05c804300ba07ac0fb81f11546128c094869b0a862eec561801f2866189a05cc04300ba01bc2a180ae80c704b40fb80b9026a249c03140b9826204b43954063824a04b402e81eb03ee150c09a83db00022eec097852900c61694089912280c701bc057802707b600047a59127219e455c08e90af0326065405c82430eea018a09ac1352302462c07f91748273206418e412583e2017409681f7027204c4395812507be25f42a18bbf022e43ec8c591750ad22ee45928b9d01022eb208bc11716a904e602180e4826b04d4083811322e104d68bf810322e504c62a0805c825f462c2d29128825b14ec02e41298c86576a092c05d007207c409593a2824707c40f5805d0cc208eca27807300820034214820d02460e8c3e380cd0f9a1584bb8412380ba56cc206411f8252513a007c00f225104767a591af0555046e26284968047135401141178e16008a08ac4d70045044e2698022821f178c011410d8bb6008a085c4d1004504262678022820f133401141058996008a081c4c9004503fe263802281f7136401140d5acda0352062c4f501f5026e318809a80bf017c06240fd8bd2008a00fc01f102903ee02985fd258d023632e808c81f31bd49fa88190f621fda07bc203038a014a07ac137027601860fd806081b305dc06c40cd819a191400840cb8c5a15740658024815701bc28f80ab09850156011805522f9025e04b8bba81db03b485c8305218103b61818307237d03ae0448b10811f023c01140e9891a008a019c44b135222ec4af83ef0cb627ac3ff8715030a1f440198bba8047008c5d4406180c2014a073c5a32309039625197c70941038e01d964b003503867908bba81bb04545dd40db8c8223ac42f951f029617742a8841d049a224206cc7cd2721035e02f924101890356b438665083604d411c40d385be1caa068cf1d2b5e3a92067c69b0fc1033632280068193030c35840c58dda507a051cbbf01462e82061c9d1009a48ea05ec05d0a82150c11e80b5011502de24f965f202102d6a4d805c8157190c9a040a390122f0a046c8d10d05022e5df8ba106a22dfa044cba107d22e52039c0730bf2022a039c08b034e028c039808d013a59b4ad980892ebe199429485d106561bdc0478ba8811b59b40d386650119028e29d808a80e7022cb3695b32ebe489c0d38f470cca207c0bc80730b16028a039c27d007e01ca051cf472cda59ac21581a703f6419c18a8b4280af15a402b408d903e05e2045d75f002102260d38065034e59b408b81790aba041c5a584bd2cea3e449ea8f9120761cb42524085a5a2128402181fe81030d441634075a25641740e590fc80c3018403a81cb03b2449a03ad059039e) (q (ReplayFast.packedGroup 6 0x1ac09885270a3e14a42548005023a0264012809d0126130c7a583db1bd21a8c35096990c661fb403f8599056e15640f281f115a208e41ec800a80ff024c254802509865a647a5979b026e0134073915b1c7901ae0ae803b095a1e8c002941100125624030807f0daa597c3f680c900d608f41fa8403025101aeb2f817d0f46056c2ab806b10320812035d2a72b125044256965f0ac61e8c04f80050fda1b5406480ab0d420bfc0358f4b0e0a025484c92190216482a055c72f00961bec17f806a813f597c03f86d50fda03245dd810f000a014c201817280ff562425680f680d71b7c013806100fe07248ab92a1074e01aa03fc0f700a6100c3f280012322451c87c87ab0706255a035d05923220a048a3403f80d6148c02586f901321d0401f8091038901ae0ae803b009605c400296990115017602e80238046053a02ec13900a3027c0a7404f823a04e439786a10fda06ac0278123098600ec0098f3900b5013e09c87ed0b32013c0b4927502565c92027c72f007604e402d403f809e15640028139100a05c439786270fda166402e806900a200fc568404f800a04e4402816102e200ec397804b0d46189c0278561017a071c9fb805d00a30b740d98314809f003409d80f5026e5dbc06981fc807b012c09c803d0c4e013c09a4047823a04e4023404f823a04e40ad403d807a012c002804f00923d2c172404f81321d04048851f015900f63a080910076001404c831304c600f428f81c5009e0d0c065404f9e96013a01ed2a7009604e409197dd067e022a002c03b0e56014409c803d0246147c035811d01321d0404881c500fe1fb43ae8b55000a0804a1c92ad1e95001607a872b0246001403c92ad03ce1664bcd40058e560184a7f92e51e9601ec002810080ff057403f403d815601ac02881390e824a9cb2f86d5012202bc3af815d0e7600f2057d58900c203dc39581a105e23d048278b54807b5044004958900c203dc0578129007a1032057c285278502ae08e806b047a014405581392b12018405780f710ca597c9538099248e083405985230afe03040ae8204818352141d1815d081902ce36a831b2636096c3af40af841a14a40b3931b04b61a82055c073013208343958139024614a428f8f4b288e07140ce81a32f361fb42cc81e72029029e29492ad26c901ae02980510e5604e403580a5a0b6462c0ec80232b1243ea035c03b022d014601d84ad027202cc08880a5140201ac81c800d00a2029c2e2883f2f35029e39584ad02c101460528139095a1cac09a80b302220264254851f004a07141068431085a492402840a581660444256872b027207f4b18806f0269027e07d81150369008e8c5802322e902563a08123020e597c0618bbb011a462c2d09180811b054c07d810b22fd021e8cc918f01f6417a02bc0fd021e3bfa028c06b014e02ba021c025008602a404e80e50942225c0f28156809b432c867811321a100960268043031200ec028802500ae021c2e481fd02620b4c027c04f0115021e0c881890076009402b80390152024c002809d010e050c16993ef014a18bc2ae8073009e119445a805a810f062404e81fd1196084406692ac80af06242058477070207f408e92ac804b00ac039809d0322021c31680570c42062401d8039018e05242e1855d0c5e009202dc0f1142a03b2012c189007600e404e8093004a07940f880a90a4e001425e852900b6013c17b8341059e447c060405baa9e11941cd805b05f604fa043c093013a064428f808d004a0334043408d83ca06240c885cf0a3e084406685c680af02a40498189032215548e781e501e64e5410887030155014602680430152062409a404d8262010c0b280a90e461be48b880430152059439186f902ea06b437a8189038e079416b82df05ba0014151804d000243dc8aa9163075a15a474a404da3a647948de91152412482c491924320a1010e0268043031201ac0378095000a046409a404d808604440c481c90396027c01f81fd009a0144887910d2222073c089911280a3167c028916100ae4592028c0510b9207348f34051a2ce073c50e808c809b062408881cb007e07f404f80050082010c2cf81c9009a4fcc2e481cf03a607540b1814d0572248c43d8901231615a4028414d86fa015c16092dd10f622bc8ab814d0001058e0ea917522e61b8c0b1915283ab43ec87c811321e9074e0e991072216044c88441d3a286452402b9146839f1be4098804a809b027c02681cd82621caa026c111013e062402641cb807604b405740438322062401d804312e2529a021c1890076010c08881cb09e64b420e5c4f3207104662e886f703220caa060d7dd0fb6030408c4157835206ac2aa81890322055c94580f3005e03220e3c04b02ea1b420a6c3ad07ed030607880c1062d04a605381c7094203d4094405d829a017206dc0db00b90716b63805c838351b402e416182c20172092c12500b904a6094805c837f1b9402e403980720172062c0c500b900ce019805c815702ac02e41bbabca0172046c08d00b9030e061805c81cb039402e40c981920172015c02b00b906e6ae1805c836f1d3c02e41b58e9601720d9c30900b906c635c805c835b3e8c02e41ab93a201720d4d23b00b9069e9cc805c834b5f5402e419fac4a01720cdd61d00b9065eaca805c832b56e402e4193a6b6) (ReplayFast.packedGroup 6 0x4b400b800501d245cc8bb810d177601cc59f8007030a1e1c958402183020004014401f807610dc019401b80760542007cb89001e2eda00bc0cd016d00560718730802700ec06d8124801f057496c400d80021822004c03b0019000609c8009000203340bd800f031601dc09e801f00350026066800f02f6062c098872b00961bec09c81550fee3c8cb384001807606240bd802b02f6003c0098015003e062401d8109031604c401080090002005c00380d0802f05ec009800f002a005c00fcf291f8204547da4017821204e40c4818b00261fe43fb86d30a3e063c00792df004205bc0af87ce802b05ec02640138272003c0bd813d0026007c831401382f6062c009400f83da005a004ce33002a1ed2003c0070262003c0fd812d00124b44011803f00890026096800703f606040988008801f001c0e4818b02f6003c009813920c60314027801fa33e042c8c44013900a11ea007c18902f604c409c8025000e04f4293822d002500260be816d032a0014004801f008a0234ae39459001e2eea00fc12d0302147c293803f0046021c9aa87851f81001e09680070952010c7a583db003e00ec08d401f82ee0f62003c131000e05d401d8017003d001e00b803b000e007e2e8801f1775001e00380170076058403284a1254e128c4cc8bbb223a005c01d89991776003c36c80b9004e06043f3817703fa01b4017837f058203cc0498d78802f04e4003c12d007604c40c080170052062c0208007001600b2003c037000e04840244029819a052200bc037026200ec0124007807600e40be8131002e00dc5dd8109007a149c00f8007025a00a201ec017007a00e4084800b0262018c0fe812d2c62517c0379496807300e40ca400789fe1bdc0038726807304c400b8037031605ec395804724a6252406792f502f604c401c8bbe808f04c400b817b03e6062c0058063008e0f64b5997dd0d461a5ca4187cf0375011e01b8172807b002c00b81790476511c215803d0326051201ed44700d2005ca69800b0262018c01b8bbb021207f4b1884e70fca007a00bc017006f062402181b9095216ca00bc0a902e6100c0978173026202a405d8017080607f409a8975289a070200bc1f70152005c0a38172802f02a4015818b001604c400b80cf25ea00b60518054802f002c5dd81310002028c00b402b8262009605d81728017002c0ae8476801700ac9bf81bf031e04e4084813102f6102c395811f0802101c01d818b0056069c0cd819f2a4259c43698283085a020c96f851f00162efc04b802480532a8c09a4027825a05f40c58195000a5aba00ccba107ce2e5200bc127226500365aa83f31741002600b905d0012460c08591968013005c0ac8009002e4174a84803b254e01f418e8b6a801300240e480c480134ebc3678fc31eda003400480c5258e01d4038803d031a070c1fa83c30a464c6a00bc017039e006482e401b821201e402380210392009a00cc115232d005e00b8fc30076147c01b80290032270c0d292d1258e485c88d92250ad62eda00ccfc300524a9c29485271e961a2c00d80b1005a006201bc131002e00fc8fe4019a396439c91191dd244a446c02f92430671005e7e18017210e006485280299f12060428f857e8033006484a803b0e123f0c01491a10a4a4b3482592a720da147c01b8f4b0d1602c49aa8bbb2082043c03340378a3e4b344e192d100c100a63d587091f864a9c83680290ac605f4bd480b1006e4104016c1810a3e4d52014d2a720da006484a803b25a241042b58037026206f200cc0190b7e542c03a804e80331c247a590791f864a9ca85868b20da02c4820817d0b0e15ec0c08535214a18cc81e83390a5e21d406b90a2802f3f0c8bb8019002e1a2c0be857b0043060402c4017802e16fca858074803345dc00b8fc30032147c4e192d1014100667e181810a3e1a2c9aa80a0802f03ec384804f007600847a5801723ae14a429390e100a64a9c90d8019238a3dc44418889254600b441c890b00520bfc07890c2804303ec0278fc303224a9c8e282c3004205f42aa805880434a9c8e29539218614a496890e11f12446401480212439013e029804d8316062434540478212063c9be851f0c66014c0c5930e808313dc5514025900a1e0c3c787910f1602448d0804123fe00949014041808248440129214808303fc0829099214e427c084818f0a4203e4319403f8df2012a01ec17d031e4c7201cc22d00a9009637a804a8047053c011811501f645ca009d19f20c604548be400ba312002c081810b2111002e85081052401001609c815d00d604c401f806b026a04c401d800b007201ac00285290a4e00940098015001201e4037807b09820184020803d009d0106047927d02fe3fdc0774025801600ec01c805300d6009402880a4804b282493a400b804a14a400540278276029a005c0250076147c04c80270016014c0358041038a011c0da804d2316045482c404d804a04c401d851f013201ac02081c50a4e0474013800b11f601bc3d2800d014e38cc076979b130e00f450a404780ae066402d40419f6a3efc0898fc0804f00940058053026200ec0358005054614a4293804f05fe0134023817d0c5e1554bd48bbb021e06d48ab918f2316045402f814f110623ec95180270082242c8a3402580d604d2005c06b026a002c035805c8017))) (q (ReplayFast.packedGroup 4 0x3a003c03b17850016098803b177e0d3c5aa400180762e8401d8001176e001c5c48005004e014a002c131007600140008bb7000e2e24b57820d177e0d5c5b58009172a11847e7836b035e52d417980d903a10026098803b00022edc0038b891ec62ca45d886410f9a119c0518bc307d20c3c8e388bb0282257c0d480e0800f04c401d8005041a2f0c2258467014600045db8bb106ee001c5ca800900a608fc8068b291776270c29180d4801304c401d800508ce0024231808a801304c40c0803b000a001c5ca846701462f0cb3580dd0475001e098803b000a2f0c225846701462ec4a69846100a6060c11f8b28800b04c401d846701462f0c5d88bbf167e0014594835701020d445b58b7f000e2e24a3c83e116aa5c2c5ca4007826200ec5e18bbf08ce2cfc0028b2906a22dfc5d880a306ae2dac0408007017e5c2c0048052800f04c401d8467167e00145d88bbf16520d5c5b58bc3010200045db80eb00320adc5aa4005826200ec23380a3178600045db801300a6007c5c4859b02662eeca228b94800300ec5e18131007600c4098803b177e20242b18bb10002004c2708053025a03a400d81b6800304c401d8bbf10122ca4225846717620004029823f14c22e241ef800901120dac4cf808a800304c401d8bbf1012158c5d880010042) (q (ReplayFast.packedGroup 2 0x2eea002c03b0262060400081b1034e0574066800b0416594493a816b2d0e276c008801d293259c4042800d002a026c2ea4003807626045d8800b00a6001c5db801b01d2052c2ba88e911de23c491b88e310ce4ec4b588f2f0a2e037c5ca818700065b9400240098076001c22b8bb10c82002c0299657006a) (ReplayFast.packedGroup 0 0x96803b000a00040d387bd03361d0405a815d167e2ca40018009032e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40202 : (runProg 6 (evenMask 217) (s40202,get4 s40202 0) p40202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h80 h94 h102 h103 h104 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3235,Z6534,(R u1 Z3 1)⟩,⟨(R Z616 u80 80),Z4288,Z7758,(R Z616 u80 80)⟩,⟨Z1445,(R Z4970 u102 102),Z1445,Z1445⟩,⟨Z2286,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2286,Z2286⟩⟩,⟨⟨(R Z162 u8 8),Z3498,Z6839,(R Z162 u8 8)⟩,⟨Z959,Z4476,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5099 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2478 104),Z5657,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3729,(R (R Z7199 u16 16) u80 80),(R (R Z325 u8 8) u39 39)⟩,⟨(R u24 Z1098 24),(R Z4735 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1864,Z5224,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z5843,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z510,(R (R (R Z4037 u8 8) u60 60) u124 124),(R (R Z7455 u16 16) u80 80),Z510⟩,⟨Z1323,(R (R Z4825 u8 8) u127 127),Z1323,Z1323⟩,⟨Z2171,Z5358,Z2171,Z2171⟩,⟨(R Z2835 u127 127),Z6178,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z6630,(R u65 Z31 65)⟩,⟨(R Z719 u80 80),Z4325,Z7829,(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5005,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z5537,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z183,Z3563,Z6873,Z183⟩,⟨Z988,(R Z4552 u127 127),Z988,Z988⟩,⟨(R Z1760 u102 102),(R Z5129 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2511 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3767,(R (R Z7296 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u24 Z1151 24),(R Z4757 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5254,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2673,Z5954,Z2673,Z2673⟩⟩,⟨⟨Z542,(R (R Z4110 u60 60) u124 124),(R (R Z7481 u16 16) u80 80),Z542⟩,⟨(R Z1356 u94 94),(R (R (R Z4856 u8 8) u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2197,(R Z5411 u127 127),Z2197,Z2197⟩,⟨(R u104 Z2878 104),Z6258,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z6759,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4374,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z5572,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7004,(R u65 Z226 65)⟩,⟨Z1004,(R (R Z4619 u102 102) u127 127),Z1004,Z1004⟩,⟨(R u103 Z1810 103),(R Z5161 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2529 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3821,(R (R Z7400 u16 16) u80 80),Z459⟩,⟨(R Z1198 u88 88),(R (R Z4783 u8 8) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5284 u102 102) u127 127),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2734,Z6026,Z2734,Z2734⟩⟩,⟨⟨Z561,Z4164,Z7538,Z561⟩,⟨Z1391,(R (R Z4900 u8 8) u127 127),Z1391,Z1391⟩,⟨Z2225,(R Z5442 u127 127),Z2225,Z2225⟩,⟨(R Z2970 u60 60),(R (R Z6326 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,(R (R Z6791 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z920,(R (R Z4410 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1591 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z5611,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3674,Z7153,Z281⟩,⟨(R Z1036 u88 88),Z4696,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z5193,Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3881,(R (R Z7434 u16 16) u80 80),Z492⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4803 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2133,(R Z5318 u102 102),Z2133,Z2133⟩,⟨Z2787,Z6098,Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),(R Z4219 u102 102),Z7629,(R Z588 u16 16)⟩,⟨Z1414,Z4932,Z1414,Z1414⟩,⟨Z2249,Z5469,Z2249,Z2249⟩,⟨(R (R Z3046 u124 124) u127 127),Z6394,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3273,Z6550,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4300,Z7778,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,(R Z4978 u127 127),Z1453,Z1453⟩,⟨(R Z2292 u124 124),Z5517,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z166 u8 8),Z3505,Z6847,(R Z166 u8 8)⟩,⟨Z968,(R (R Z4503 u60 60) u124 124),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5109,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5662 u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z331,Z3737,Z7208,Z331⟩,⟨Z1114,(R Z4739 u8 8),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5229,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,(R Z5849 u127 127),Z2628,Z2628⟩⟩,⟨⟨Z517,(R (R Z4046 u8 8) u127 127),(R (R Z7460 u16 16) u80 80),Z517⟩,⟨Z1333,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1333,Z1333⟩,⟨Z2177,(R Z5372 u127 127),Z2177,Z2177⟩,⟨(R u24 Z2847 24),Z6198,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z6658,(R u1 Z36 1)⟩,⟨Z724,(R Z4334 u102 102),Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5009 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5545,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z187,Z3575,(R (R Z6902 u16 16) u80 80),Z187⟩,⟨Z992,(R (R Z4578 u60 60) u124 124),Z992,Z992⟩,⟨Z1765,(R (R Z5135 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3793,(R (R Z7301 u16 16) u80 80),(R u104 Z386 104)⟩,⟨(R u24 Z1158 24),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5262,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2678 u124 124),(R (R Z5970 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z546,(R Z4120 u127 127),(R (R Z7486 u16 16) u80 80),Z546⟩,⟨Z1364,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1364,Z1364⟩,⟨Z2209,Z5420,Z2209,Z2209⟩,⟨Z2893,Z6282,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,Z6770,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5053 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5578 u60 60) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R (R Z7053 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u24 Z1008 24),Z4655,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,Z5173,Z1821,Z1821⟩,⟨Z2548,(R (R Z5740 u60 60) u124 124),Z2548,Z2548⟩⟩,⟨⟨Z471,Z3830,(R (R Z7405 u16 16) u80 80),Z471⟩,⟨(R u24 Z1203 24),(R Z4788 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2075 104),Z5299,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2756 u62 62),(R (R Z6042 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z565,(R (R Z4179 u60 60) u124 124),Z7551,Z565⟩,⟨Z1395,Z4907,Z1395,Z1395⟩,⟨Z2235,Z5448,Z2235,Z2235⟩,⟨(R u126 Z2989 126),(R (R Z6345 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z6799,(R u65 Z115 65)⟩,⟨Z926,(R Z4420 u127 127),Z926,Z926⟩,⟨(R u24 Z1624 24),Z5077,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2435,(R (R Z5624 u102 102) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3707,Z7159,Z290⟩,⟨(R Z1041 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1852,(R (R Z5205 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2586 49),(R Z5796 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z498,Z3886,(R (R Z7439 u16 16) u80 80),Z498⟩,⟨Z1278,(R Z4809 u8 8),Z1278,Z1278⟩,⟨Z2151,Z5328,Z2151,Z2151⟩,⟨Z2802,Z6114,Z2802,Z2802⟩⟩,⟨⟨Z595,(R (R Z4243 u60 60) u124 124),Z7712,Z595⟩,⟨Z1419,Z4942,Z1419,Z1419⟩,⟨Z2257,(R Z5475 u102 102),Z2257,Z2257⟩,⟨(R (R Z3050 u124 124) u127 127),Z6414,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3305 126),Z6566,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4312 u127 127),Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R Z4990 u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),Z5525,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z174,Z3521,Z6855,Z174⟩,⟨Z972,Z4516,Z972,Z972⟩,⟨Z1729,Z5115,Z1729,Z1729⟩,⟨(R u49 Z2500 49),(R (R Z5679 u102 102) u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3758,Z7241,(R u103 Z335 103)⟩,⟨Z1131,(R (R (R Z4748 u8 8) u60 60) u124 124),Z1131,Z1131⟩,⟨Z1943,(R Z5238 u102 102),Z1943,Z1943⟩,⟨Z2651,(R Z5856 u127 127),Z2651,Z2651⟩⟩,⟨⟨Z524,Z4065,(R (R Z7471 u16 16) u80 80),Z524⟩,⟨Z1342,(R Z4842 u8 8),Z1342,Z1342⟩,⟨Z2182,(R (R (R Z5387 u60 60) u102 102) u124 124),Z2182,Z2182⟩,⟨(R u24 Z2858 24),Z6218,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z6678,(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4354,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5023 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z5552 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z191,Z3589,(R (R Z6940 u16 16) u80 80),Z191⟩,⟨(R u24 Z996 24),(R Z4595 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R Z5719 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,(R (R Z7305 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1186,(R Z4770 u8 8),Z1186,Z1186⟩,⟨(R u103 Z2016 103),(R Z5267 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),Z5990,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,Z4134,Z7494,Z551⟩,⟨Z1376,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1376,Z1376⟩,⟨Z2215,Z5427,Z2215,Z2215⟩,⟨(R u113 Z2927 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z87,Z3424,(R (R Z6780 u16 16) u80 80),Z87⟩,⟨Z883,(R Z4388 u102 102),Z883,Z883⟩,⟨(R u29 Z1566 29),Z5059,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z256,Z3642,(R (R Z7076 u16 16) u80 80),Z256⟩,⟨Z1019,(R (R Z4664 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1828,(R (R Z5180 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z477,Z3848,(R (R Z7412 u16 16) u80 80),Z477⟩,⟨(R u24 Z1210 24),(R Z4793 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2084 45),(R Z5306 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2762 126),Z6062,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z573,(R Z4188 u127 127),Z7582,Z573⟩,⟨Z1406,Z4915,Z1406,Z1406⟩,⟨Z2239,(R Z5455 u102 102),Z2239,Z2239⟩,⟨Z2999,Z6358,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z6807,(R u65 Z125 65)⟩,⟨Z931,(R Z4436 u102 102),Z931,Z931⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5087 u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2458 u16 16),(R (R Z5640 u60 60) u124 124),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z297 u102 102),Z3715,(R (R Z7189 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R u93 Z1070 93),(R (R Z4711 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1856 104),Z5210,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2590 49),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z502,(R Z3980 u8 8),(R (R Z7444 u16 16) u80 80),Z502⟩,⟨(R u93 Z1292 93),(R Z4814 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,Z5336,Z2158,Z2158⟩,⟨(R Z2810 u39 39),Z6134,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z605,Z4254,Z7734,Z605⟩,⟨Z1427,Z4953,Z1427,Z1427⟩,⟨(R Z2267 u60 60),Z5488,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u126 Z3198 126),Z6434,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z6586,(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4316,Z7821,(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),Z4998,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),(R Z5531 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z178,Z3546,Z6867,Z178⟩,⟨Z983,(R (R Z4542 u60 60) u124 124),Z983,Z983⟩,⟨Z1736,Z5122,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z5693,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3762,Z7273,(R u103 Z342 103)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4753 u8 8),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1948 u40 40),Z5247,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2661,(R (R Z5863 u60 60) u124 124),Z2661,Z2661⟩⟩,⟨⟨Z534,(R Z4086 u102 102),(R (R Z7475 u16 16) u80 80),Z534⟩,⟨Z1349,(R Z4849 u8 8),Z1349,Z1349⟩,⟨Z2186,Z5404,Z2186,Z2186⟩,⟨Z2871,(R (R Z6235 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z6735,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R (R Z4359 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z5036,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5567,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z6950,(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),(R Z4604 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1799,(R Z5147 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R Z5724 u102 102) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7369,(R u65 Z446 65)⟩,⟨Z1193,(R (R Z4775 u8 8) u102 102),Z1193,Z1193⟩,⟨(R u103 Z2029 103),(R Z5276 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2713 113),Z6010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z4143,Z7515,Z557⟩,⟨Z1386,(R (R Z4888 u8 8) u127 127),Z1386,Z1386⟩,⟨Z2220,(R Z5434 u102 102),Z2220,Z2220⟩,⟨(R u113 Z2939 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z6786 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z905,Z4405,Z905,Z905⟩,⟨(R u93 Z1580 93),Z5066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z5602,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3649,Z7101,(R Z268 u8 8)⟩,⟨Z1029,(R (R Z4683 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1838,(R Z5186 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z3866,(R (R Z7417 u16 16) u80 80),Z486⟩,⟨(R u24 Z1219 24),(R Z4799 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2116 109),Z5313,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2773,Z6082,Z2773,Z2773⟩⟩,⟨⟨Z580,Z4210,Z7614,Z580⟩,⟨Z1410,Z4922,Z1410,Z1410⟩,⟨Z2243,(R (R Z5461 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3018,Z6378,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z6813,(R u65 Z129 65)⟩,⟨Z936,(R (R Z4460 u60 60) u124 124),Z936,Z936⟩,⟨Z1659,Z5091,Z1659,Z1659⟩,⟨(R u104 Z2466 104),(R Z5649 u127 127),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z314,Z3722,(R (R Z7195 u16 16) u80 80),Z314⟩,⟨(R u93 Z1083 93),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R (R Z5219 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z506,(R Z3992 u8 8),(R (R Z7450 u16 16) u80 80),Z506⟩,⟨Z1310,(R Z4819 u8 8),Z1310,Z1310⟩,⟨Z2162,(R (R Z5349 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2820,Z6154,Z2820,Z2820⟩⟩,⟨⟨(R Z612 u80 80),Z4265,Z7750,(R Z612 u80 80)⟩,⟨Z1440,Z4960,Z1440,Z1440⟩,⟨Z2275,(R (R Z5496 u60 60) u124 124),Z2275,Z2275⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),Z6498,(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z6541,(R u1 Z4 1)⟩,⟨(R Z617 u80 80),Z4294,Z7764,(R Z617 u80 80)⟩,⟨Z1447,Z4973,Z1447,Z1447⟩,⟨(R Z2289 u124 124),(R Z5512 u102 102),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z163 u8 8),Z3500,Z6841,(R Z163 u8 8)⟩,⟨Z960,Z4487,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5103,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),Z5658,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z328,Z3732,(R (R Z7200 u16 16) u80 80),Z328⟩,⟨(R u24 Z1107 24),(R Z4736 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1868,Z5225,Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z511,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7456 u16 16) u80 80),Z511⟩,⟨Z1327,(R Z4826 u8 8),Z1327,Z1327⟩,⟨Z2172,(R (R Z5360 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2840,Z6182,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z6638,(R u65 Z32 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z4328,Z7833,(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1476 29),Z5006,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z5538,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z184,Z3564,Z6874,Z184⟩,⟨Z989,Z4564,Z989,Z989⟩,⟨(R Z1761 u102 102),Z5131,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2512 113),(R Z5701 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z347,Z3769,(R (R Z7297 u16 16) u80 80),Z347⟩,⟨(R u24 Z1152 24),(R Z4758 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5255 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2675 u124 124),Z5958,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z543,(R (R Z4111 u60 60) u124 124),(R (R Z7482 u16 16) u80 80),Z543⟩,⟨(R Z1358 u94 94),(R (R Z4858 u8 8) u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2198,(R (R Z5412 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u104 Z2880 104),Z6266,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z6763,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5046 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z5573,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7017,(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4620 u102 102) u127 127),Z1005,Z1005⟩,⟨Z1815,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R Z5737 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z460,Z3823,(R (R Z7401 u16 16) u80 80),Z460⟩,⟨(R Z1199 u88 88),(R Z4784 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5293,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2746,Z6030,Z2746,Z2746⟩⟩,⟨⟨Z562,Z4171,Z7546,Z562⟩,⟨Z1392,(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),Z1392,Z1392⟩,⟨Z2229,Z5443,Z2229,Z2229⟩,⟨(R Z2971 u62 62),(R (R Z6330 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R (R Z6792 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z921,(R (R Z4412 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1593 93),(R Z5072 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z284,Z3675,Z7154,Z284⟩,⟨(R Z1037 u88 88),(R (R Z4697 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1849 104),Z5196,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2577 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z3882,(R (R Z7435 u16 16) u80 80),Z495⟩,⟨Z1254,(R (R Z4804 u8 8) u102 102),Z1254,Z1254⟩,⟨Z2136,Z5321,Z2136,Z2136⟩,⟨Z2789,Z6102,Z2789,Z2789⟩⟩,⟨⟨(R Z591 u16 16),Z4227,Z7690,(R Z591 u16 16)⟩,⟨Z1415,Z4933,Z1415,Z1415⟩,⟨Z2251,(R (R Z5470 u60 60) u124 124),Z2251,Z2251⟩,⟨(R (R Z3047 u124 124) u127 127),Z6398,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3274,Z6554,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4302 u60 60) u124 124),Z7780,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,Z4979,Z1456,Z1456⟩,⟨(R Z2293 u124 124),(R (R Z5518 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z167 u8 8),Z3506,Z6849,(R Z167 u8 8)⟩,⟨Z969,(R (R Z4504 u60 60) u124 124),Z969,Z969⟩,⟨Z1712,Z5111,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z5669 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z332,Z3738,Z7209,Z332⟩,⟨Z1120,(R Z4740 u8 8),Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5231,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2647,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2647,Z2647⟩⟩,⟨⟨Z518,(R (R Z4048 u8 8) u127 127),(R (R Z7468 u16 16) u80 80),Z518⟩,⟨Z1335,(R (R Z4837 u8 8) u127 127),Z1335,Z1335⟩,⟨Z2178,Z5375,Z2178,Z2178⟩,⟨(R u24 Z2849 24),Z6206,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z6662,(R u1 Z37 1)⟩,⟨(R Z745 u16 16),(R Z4336 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5011 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z5547,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,Z3581,(R (R Z6932 u16 16) u80 80),Z188⟩,⟨Z993,(R (R Z4579 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1786 u39 39),(R Z5137 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),Z5713,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3794,(R (R Z7302 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1160,(R (R Z4767 u8 8) u127 127),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5263,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2679 u124 124),Z5974,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z547,Z4123,(R (R Z7487 u16 16) u80 80),Z547⟩,⟨Z1368,(R (R Z4867 u8 8) u127 127),Z1368,Z1368⟩,⟨Z2210,(R Z5422 u102 102),Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,Z6774,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4385 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),(R Z5580 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3637,(R (R Z7072 u16 16) u80 80),Z244⟩,⟨Z1009,Z4656,Z1009,Z1009⟩,⟨Z1822,(R (R Z5175 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R Z5742 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z472,Z3843,(R (R Z7406 u16 16) u80 80),Z472⟩,⟨(R u24 Z1205 24),(R Z4789 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z2076 104),(R (R Z5300 u60 60) u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2757,Z6046,Z2757,Z2757⟩⟩,⟨⟨Z567,(R (R Z4180 u60 60) u124 124),Z7552,Z567⟩,⟨Z1396,Z4909,Z1396,Z1396⟩,⟨Z2236,Z5450,Z2236,Z2236⟩,⟨(R u126 Z2990 126),(R (R Z6346 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z6800,(R u65 Z116 65)⟩,⟨Z927,Z4432,Z927,Z927⟩,⟨(R Z1629 u16 16),Z5082,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2447,Z5633,Z2447,Z2447⟩⟩,⟨⟨Z294,Z3708,Z7169,Z294⟩,⟨Z1042,(R Z4707 u127 127),Z1042,Z1042⟩,⟨Z1853,(R Z5207 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3922,(R (R Z7440 u16 16) u80 80),Z499⟩,⟨(R u93 Z1281 93),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z5330,Z2152,Z2152⟩,⟨Z2805,Z6118,Z2805,Z2805⟩⟩,⟨⟨Z599,(R (R Z4244 u60 60) u124 124),Z7713,Z599⟩,⟨Z1421,Z4947,Z1421,Z1421⟩,⟨Z2260,(R Z5477 u102 102),Z2260,Z2260⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6422,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3306 126),Z6574,(R u65 Z24 65)⟩,⟨Z671,Z4313,Z7786,Z671⟩,⟨(R Z1464 u124 124),(R Z4993 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),Z5526,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3528,Z6863,Z175⟩,⟨Z979,Z4527,Z979,Z979⟩,⟨Z1730,(R Z5118 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2502 49),Z5688,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3759,Z7242,(R u103 Z336 103)⟩,⟨Z1140,(R (R Z4750 u8 8) u127 127),Z1140,Z1140⟩,⟨(R Z1945 u40 40),Z5243,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2652 u60 60),(R (R Z5857 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z525,Z4066,(R (R Z7472 u16 16) u80 80),Z525⟩,⟨Z1343,(R Z4845 u8 8),Z1343,Z1343⟩,⟨Z2183,(R (R Z5389 u102 102) u127 127),Z2183,Z2183⟩,⟨Z2867,Z6222,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z6690,(R u1 Z41 1)⟩,⟨Z750,Z4356,Z750,Z750⟩,⟨(R u93 Z1496 93),(R Z5025 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5555 u102 102),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z192,Z3591,(R (R Z6941 u16 16) u80 80),Z192⟩,⟨Z997,(R Z4596 u102 102),Z997,Z997⟩,⟨(R Z1791 u39 39),Z5143,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R Z5720 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R Z7306 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1187,(R Z4772 u8 8),Z1187,Z1187⟩,⟨(R u103 Z2019 103),(R Z5268 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2693 49),Z5994,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z554,Z4136,Z7495,Z554⟩,⟨Z1380,(R (R (R Z4875 u8 8) u102 102) u127 127),Z1380,Z1380⟩,⟨Z2217,(R (R Z5428 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2928 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R (R Z6782 u16 16) u80 80),Z88⟩,⟨Z894,Z4397,Z894,Z894⟩,⟨(R u29 Z1567 29),Z5061,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z264,Z3644,(R (R Z7080 u16 16) u80 80),Z264⟩,⟨Z1023,(R Z4672 u127 127),Z1023,Z1023⟩,⟨Z1832,(R Z5182 u127 127),Z1832,Z1832⟩,⟨(R u113 Z2553 113),(R Z5749 u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3854,(R (R Z7413 u16 16) u80 80),Z478⟩,⟨(R u24 Z1212 24),(R Z4795 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2107,(R (R Z5307 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2764,Z6066,Z2764,Z2764⟩⟩,⟨⟨Z574,Z4194,Z7598,Z574⟩,⟨Z1407,Z4917,Z1407,Z1407⟩,⟨Z2240,Z5457,Z2240,Z2240⟩,⟨Z3011,Z6362,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z6809,(R u65 Z126 65)⟩,⟨Z932,Z4443,Z932,Z932⟩,⟨(R (R Z1655 u80 80) u94 94),Z5088,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z5642 u127 127),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R Z298 u102 102),Z3716,(R (R Z7191 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u93 Z1076 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1857 104),Z5211,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2591 49),(R (R Z5806 u102 102) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z503,(R Z3984 u8 8),(R (R Z7446 u16 16) u80 80),Z503⟩,⟨(R u93 Z1293 93),(R Z4815 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R Z5337 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2816 103),Z6142,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z606,Z4256,Z7735,Z606⟩,⟨Z1430,Z4954,Z1430,Z1430⟩,⟨Z2269,Z5490,Z2269,Z2269⟩,⟨(R u126 (R Z3205 u125 125) 126),Z6438,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z6590,(R u65 Z28 65)⟩,⟨Z696,Z4317,Z7823,Z696⟩,⟨(R u29 Z1471 29),(R (R Z4999 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R Z5533 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3547,Z6868,Z179⟩,⟨Z984,(R (R Z4543 u60 60) u124 124),Z984,Z984⟩,⟨Z1737,Z5123,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z5694,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z343,Z3763,Z7278,Z343⟩,⟨(R Z1146 u94 94),(R Z4754 u8 8),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1949,(R Z5249 u102 102),Z1949,Z1949⟩,⟨Z2664,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2664,Z2664⟩⟩,⟨⟨Z536,(R Z4087 u102 102),(R (R Z7476 u16 16) u80 80),Z536⟩,⟨Z1353,(R (R Z4850 u8 8) u102 102),Z1353,Z1353⟩,⟨Z2187,(R (R Z5405 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u104 Z2872 104),Z6238,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,Z6742,(R u1 Z45 1)⟩,⟨(R Z773 u80 80),(R (R Z4360 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5039 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z5568,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,Z6952,(R u1 Z206 1)⟩,⟨(R u24 Z1001 24),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1800,Z5153,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z5732,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,Z7381,(R u65 Z447 65)⟩,⟨(R Z1195 u88 88),(R Z4777 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5278 u102 102),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z4147,Z7516,Z558⟩,⟨Z1388,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1388,Z1388⟩,⟨Z2222,Z5436,Z2222,Z2222⟩,⟨(R Z2942 u125 125),(R (R Z6314 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R (R Z6787 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z906,Z4407,Z906,Z906⟩,⟨(R u93 Z1581 93),Z5067,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z5603,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3651,Z7106,(R Z270 u8 8)⟩,⟨Z1030,(R (R Z4684 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u104 Z1845 104),(R (R Z5187 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2557 113),Z5768,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3868,(R (R Z7419 u16 16) u80 80),Z488⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4800 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 Z2121 109),Z5314,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2775 126),Z6086,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z581,Z4212,Z7617,Z581⟩,⟨Z1411,Z4923,Z1411,Z1411⟩,⟨Z2244,(R Z5463 u127 127),Z2244,Z2244⟩,⟨(R Z3023 u60 60),Z6382,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,Z6817,(R u65 Z130 65)⟩,⟨Z941,(R Z4466 u127 127),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2469 104),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,(R (R Z7196 u16 16) u80 80),(R Z321 u8 8)⟩,⟨(R u93 Z1088 93),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1861 104),(R Z5221 u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2605 113),(R (R Z5813 u102 102) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z507,(R Z3993 u8 8),(R (R Z7451 u16 16) u80 80),Z507⟩,⟨Z1311,(R Z4820 u8 8),Z1311,Z1311⟩,⟨Z2164,(R Z5351 u127 127),Z2164,Z2164⟩,⟨(R u103 Z2823 103),Z6158,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z613 u80 80),Z4266,Z7753,(R Z613 u80 80)⟩,⟨Z1441,(R (R Z4963 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2277,(R (R Z5500 u60 60) u124 124),Z2277,Z2277⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z6510,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3264,Z6542,(R u1 Z8 1)⟩,⟨Z618,Z4296,Z7776,Z618⟩,⟨Z1450,Z4975,Z1450,Z1450⟩,⟨Z2290,Z5514,Z2290,Z2290⟩⟩,⟨⟨(R Z164 u8 8),Z3501,Z6842,(R Z164 u8 8)⟩,⟨Z962,(R (R Z4501 u60 60) u124 124),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z5659,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z329,Z3733,(R (R Z7201 u16 16) u80 80),Z329⟩,⟨(R u24 Z1108 24),(R Z4737 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,(R Z5226 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z5846 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7458 u16 16) u80 80),Z512⟩,⟨Z1328,(R Z4827 u8 8),Z1328,Z1328⟩,⟨Z2175,Z5368,Z2175,Z2175⟩,⟨Z2841,Z6190,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z6650,(R u65 Z34 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z4332,Z7834,(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1477 29),Z5007,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3566,Z6875,Z185⟩,⟨(R u24 Z990 24),Z4568,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1762,Z5132,Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R (R Z5702 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z380,Z3773,(R (R Z7298 u16 16) u80 80),Z380⟩,⟨(R u24 Z1154 24),(R Z4761 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5257 u127 127),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2676 u124 124),Z5962,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z544,(R (R Z4112 u60 60) u124 124),(R (R Z7484 u16 16) u80 80),Z544⟩,⟨(R Z1359 u94 94),(R Z4861 u8 8),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2199,(R (R (R Z5416 u60 60) u124 124) u127 127),Z2199,Z2199⟩,⟨(R u104 Z2883 104),Z6270,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R (R Z6764 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4380,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5574 u60 60) u124 124),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,Z7021,(R u65 Z232 65)⟩,⟨(R u24 Z1006 24),Z4651,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,(R (R Z5164 u102 102) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z5738,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z465,Z3824,(R (R Z7402 u16 16) u80 80),Z465⟩,⟨Z1200,(R Z4785 u8 8),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5295 u60 60) u124 124),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2750,Z6034,Z2750,Z2750⟩⟩,⟨⟨Z563,Z4174,Z7547,Z563⟩,⟨Z1393,Z4904,Z1393,Z1393⟩,⟨Z2230,(R Z5445 u102 102),Z2230,Z2230⟩,⟨(R u126 Z2978 126),(R (R Z6334 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z6793,(R u1 Z103 1)⟩,⟨Z923,(R Z4417 u127 127),Z923,Z923⟩,⟨(R Z1604 u127 127),Z5073,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2421 109),(R Z5621 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z285,Z3677,Z7157,Z285⟩,⟨(R Z1038 u88 88),(R (R Z4698 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1850 104),Z5198,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2578 49),(R Z5785 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z3883,(R (R Z7437 u16 16) u80 80),Z496⟩,⟨(R u29 Z1255 29),(R Z4806 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z5323,Z2145,Z2145⟩,⟨Z2792,Z6106,Z2792,Z2792⟩⟩,⟨⟨Z593,Z4228,Z7698,Z593⟩,⟨Z1416,(R (R Z4934 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2253,(R Z5472 u127 127),Z2253,Z2253⟩,⟨(R (R Z3048 u124 124) u127 127),Z6406,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,Z6558,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4304 u60 60) u124 124),Z7781,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),Z4985,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2294 u124 124),(R Z5520 u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z172,Z3517,Z6850,Z172⟩,⟨Z970,(R Z4510 u127 127),Z970,Z970⟩,⟨Z1723,(R (R Z5112 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z5675 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3741,Z7238,(R u103 Z333 103)⟩,⟨Z1127,(R Z4741 u8 8),Z1127,Z1127⟩,⟨Z1930,(R (R Z5232 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2649 u60 60),Z5853,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z519,Z4060,(R (R Z7469 u16 16) u80 80),Z519⟩,⟨Z1336,(R Z4838 u8 8),Z1336,Z1336⟩,⟨Z2179,Z5376,Z2179,Z2179⟩,⟨(R u24 Z2853 24),Z6210,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z6666,(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z4341,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3582,(R (R Z6936 u16 16) u80 80),Z189⟩,⟨(R u24 Z994 24),(R (R Z4580 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1787 u39 39),(R Z5139 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3795,(R (R Z7303 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1164,(R Z4768 u8 8),Z1164,Z1164⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5264,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2680 u124 124),Z5978,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z548,Z4124,(R (R Z7488 u16 16) u80 80),Z548⟩,⟨Z1369,(R (R Z4869 u8 8) u102 102),Z1369,Z1369⟩,⟨Z2211,Z5424,Z2211,Z2211⟩,⟨(R u49 Z2907 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z6778,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4386 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5057,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z5581 u60 60) u124 124),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z247,Z3639,(R (R Z7073 u16 16) u80 80),Z247⟩,⟨Z1017,(R (R Z4662 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1826,(R Z5177 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z5743,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z475,Z3845,(R (R Z7409 u16 16) u80 80),Z475⟩,⟨(R u24 Z1206 24),(R (R Z4790 u8 8) u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5302 u127 127),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2758 u62 62),Z6050,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z568,(R Z4186 u127 127),Z7556,Z568⟩,⟨Z1401,Z4910,Z1401,Z1401⟩,⟨Z2237,(R (R Z5451 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u126 Z2991 126),(R (R Z6347 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z6801,(R u65 Z117 65)⟩,⟨Z928,(R Z4434 u102 102),Z928,Z928⟩,⟨Z1639,Z5084,Z1639,Z1639⟩,⟨(R Z2456 u40 40),(R (R Z5635 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3710,(R (R Z7173 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u29 Z1044 29),(R (R Z4709 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z5208,Z1854,Z1854⟩,⟨(R u49 Z2588 49),(R (R Z5801 u102 102) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,(R (R Z3962 u60 60) u124 124),(R (R Z7442 u16 16) u80 80),Z500⟩,⟨(R u93 Z1286 93),(R (R Z4812 u8 8) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5333,Z2156,Z2156⟩,⟨(R Z2808 u39 39),Z6126,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z600,(R Z4250 u127 127),Z7714,Z600⟩,⟨Z1424,(R (R Z4949 u60 60) u124 124),Z1424,Z1424⟩,⟨(R Z2265 u60 60),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u126 Z3195 126),Z6426,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,Z6578,(R u65 Z25 65)⟩,⟨(R Z693 u16 16),Z4314,Z7792,(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),Z4996,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2302 45),Z5528,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z176,Z3531,Z6864,Z176⟩,⟨Z980,Z4529,Z980,Z980⟩,⟨Z1731,Z5120,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z5690 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3760,Z7258,Z340⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4751 u8 8),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z1946 u40 40),(R (R Z5244 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2653 u60 60),(R Z5859 u127 127),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z530,Z4068,(R (R Z7473 u16 16) u80 80),Z530⟩,⟨Z1347,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1347,Z1347⟩,⟨Z2184,Z5397,Z2184,Z2184⟩,⟨Z2868,Z6226,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z6698,(R u1 Z42 1)⟩,⟨Z767,(R (R Z4357 u60 60) u124 124),Z767,Z767⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R Z5026 u60 60) u102 102) u124 124),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨Z2329,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2329,Z2329⟩⟩,⟨⟨Z193,Z3595,(R (R Z6944 u16 16) u80 80),Z193⟩,⟨Z998,(R Z4602 u102 102),Z998,Z998⟩,⟨(R u103 Z1796 103),Z5144,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,(R Z5721 u102 102),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3810,Z7323,(R u65 Z440 65)⟩,⟨Z1191,(R Z4773 u8 8),Z1191,Z1191⟩,⟨(R u103 Z2021 103),Z5273,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2694 49),Z6002,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z555,Z4139,Z7496,Z555⟩,⟨Z1381,(R Z4885 u8 8),Z1381,Z1381⟩,⟨Z2218,(R Z5430 u127 127),Z2218,Z2218⟩,⟨(R u113 Z2933 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R (R Z6783 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z903,Z4400,Z903,Z903⟩,⟨(R u29 Z1568 29),Z5062,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),(R Z5597 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z265,Z3645,(R (R Z7081 u16 16) u80 80),Z265⟩,⟨Z1024,Z4676,Z1024,Z1024⟩,⟨Z1833,Z5183,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z480,Z3855,(R (R Z7414 u16 16) u80 80),Z480⟩,⟨(R u24 Z1214 24),(R (R (R Z4796 u8 8) u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2110 109),(R Z5309 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2769 126),Z6074,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z575,Z4198,Z7612,Z575⟩,⟨Z1408,(R (R Z4918 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2241,Z5458,Z2241,Z2241⟩,⟨Z3012,Z6366,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z6811,(R u65 Z127 65)⟩,⟨Z933,(R (R Z4458 u60 60) u124 124),Z933,Z933⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5089,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z5644 u60 60) u124 124),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R Z299 u102 102),Z3718,(R (R Z7192 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u93 Z1077 93),(R Z4720 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5216,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z504,(R Z3988 u8 8),(R (R Z7447 u16 16) u80 80),Z504⟩,⟨Z1304,(R Z4816 u8 8),Z1304,Z1304⟩,⟨Z2160,Z5342,Z2160,Z2160⟩,⟨Z2817,Z6146,Z2817,Z2817⟩⟩,⟨⟨Z607,Z4258,Z7740,Z607⟩,⟨Z1434,Z4955,Z1434,Z1434⟩,⟨Z2270,(R (R Z5491 u60 60) u124 124),Z2270,Z2270⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),Z6446,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,Z6594,(R u65 Z29 65)⟩,⟨Z715,Z4319,Z7824,Z715⟩,⟨(R u29 Z1472 29),(R Z5001 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z5535,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3550,Z6869,Z181⟩,⟨Z985,(R (R Z4544 u60 60) u124 124),Z985,Z985⟩,⟨Z1758,(R (R Z5124 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2509 113),(R (R Z5695 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3764,(R (R Z7293 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4755 u8 8),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1950 u40 40),Z5252,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2667,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2667,Z2667⟩⟩,⟨⟨Z539,(R Z4088 u102 102),(R (R Z7477 u16 16) u80 80),Z539⟩,⟨(R Z1354 u94 94),(R Z4852 u8 8),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2188,(R Z5407 u127 127),Z2188,Z2188⟩,⟨(R u104 Z2874 104),Z6242,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z6743,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),(R Z4366 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5042,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z5569 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z6958,(R u1 Z207 1)⟩,⟨(R u24 Z1002 24),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z1808 103),(R (R Z5154 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),Z5733,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,Z7382,(R u65 Z452 65)⟩,⟨(R Z1196 u88 88),(R Z4780 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5281 u102 102),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2720 113),Z6018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,(R Z4154 u102 102),Z7532,Z559⟩,⟨Z1389,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1389,Z1389⟩,⟨Z2223,Z5439,Z2223,Z2223⟩,⟨Z2946,(R (R Z6321 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,(R (R Z6788 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z907,Z4408,Z907,Z907⟩,⟨(R u93 Z1582 93),Z5068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z5604,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z275,Z3671,Z7121,Z275⟩,⟨Z1031,(R Z4692 u127 127),Z1031,Z1031⟩,⟨Z1846,(R Z5189 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3875,(R (R Z7421 u16 16) u80 80),Z489⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4801 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 Z2122 109),Z5316,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2778 126),Z6090,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z585,Z4216,Z7618,Z585⟩,⟨Z1412,(R Z4928 u102 102),Z1412,Z1412⟩,⟨Z2246,(R Z5464 u102 102),Z2246,Z2246⟩,⟨Z3041,Z6386,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z6832,Z139⟩,⟨Z957,(R Z4468 u127 127),Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2472 104),(R Z5654 u102 102),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3725,(R (R Z7197 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨Z1091,(R Z4733 u8 8),Z1091,Z1091⟩,⟨(R u104 Z1862 104),Z5222,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z508,(R Z4006 u8 8),(R (R Z7452 u16 16) u80 80),Z508⟩,⟨Z1321,(R Z4822 u8 8),Z1321,Z1321⟩,⟨Z2166,(R Z5354 u102 102),Z2166,Z2166⟩,⟨(R u103 Z2829 103),Z6170,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z614 u80 80),Z4276,Z7754,(R Z614 u80 80)⟩,⟨Z1442,(R Z4965 u127 127),Z1442,Z1442⟩,⟨Z2281,(R (R Z5503 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3216,Z6518,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3272,Z6546,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4298,Z7777,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,(R (R Z4976 u60 60) u124 124),Z1451,Z1451⟩,⟨(R Z2291 u124 124),Z5515,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z165,Z3503,Z6843,Z165⟩,⟨Z967,(R (R Z4502 u60 60) u124 124),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5108,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3735,Z7205,(R u103 Z330 103)⟩,⟨(R u24 Z1111 24),(R Z4738 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1880 45),Z5228,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z513,(R (R (R Z4040 u8 8) u60 60) u124 124),(R (R Z7459 u16 16) u80 80),Z513⟩,⟨Z1330,(R Z4831 u8 8),Z1330,Z1330⟩,⟨Z2176,(R (R Z5370 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u24 Z2844 24),Z6194,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z6654,Z35⟩,⟨(R Z722 u94 94),(R Z4333 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1483 29),Z5008,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z5541 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z186,Z3572,Z6879,Z186⟩,⟨Z991,Z4576,Z991,Z991⟩,⟨(R Z1763 u102 102),Z5133,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2514 113),(R Z5704 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3780,(R (R Z7300 u16 16) u80 80),(R u104 Z383 104)⟩,⟨(R u24 Z1155 24),(R Z4764 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5259 u102 102),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2677,Z5966,Z2677,Z2677⟩⟩,⟨⟨Z545,(R Z4118 u127 127),(R (R Z7485 u16 16) u80 80),Z545⟩,⟨Z1360,(R Z4862 u8 8),Z1360,Z1360⟩,⟨Z2205,Z5418,Z2205,Z2205⟩,⟨(R Z2888 u88 88),Z6278,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z6766,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4382,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5051 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R Z5576 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R (R Z7038 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1007 24),Z4652,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1820,Z5172,Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z5739,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z466,Z3825,(R (R Z7404 u16 16) u80 80),Z466⟩,⟨(R u24 Z1202 24),(R Z4787 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2074 104),Z5298,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2755 u62 62),Z6038,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z564,(R (R Z4178 u60 60) u124 124),Z7548,Z564⟩,⟨Z1394,Z4906,Z1394,Z1394⟩,⟨Z2232,Z5447,Z2232,Z2232⟩,⟨(R u126 Z2979 126),(R (R Z6342 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z6795,(R u1 Z104 1)⟩,⟨Z924,(R Z4418 u127 127),Z924,Z924⟩,⟨Z1606,Z5076,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z287,Z3706,Z7158,Z287⟩,⟨(R Z1040 u88 88),(R (R Z4699 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1851 104),(R Z5199 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2579 49),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3885,(R (R Z7438 u16 16) u80 80),Z497⟩,⟨(R u29 Z1267 29),(R Z4807 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,(R (R Z5324 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2796,(R (R Z6110 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z594,(R (R Z4242 u60 60) u124 124),Z7699,Z594⟩,⟨Z1418,(R Z4936 u127 127),Z1418,Z1418⟩,⟨Z2255,(R Z5474 u102 102),Z2255,Z2255⟩,⟨(R Z3049 u124 124),Z6410,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3304 126),Z6562,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4310 u127 127),Z7782,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z4988 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),Z5521,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z173,Z3519,Z6851,Z173⟩,⟨Z971,(R Z4512 u127 127),Z971,Z971⟩,⟨Z1725,(R Z5114 u127 127),Z1725,Z1725⟩,⟨(R u49 Z2498 49),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z334,Z3756,Z7239,Z334⟩,⟨Z1128,(R Z4744 u8 8),Z1128,Z1128⟩,⟨Z1931,(R Z5234 u127 127),Z1931,Z1931⟩,⟨(R Z2650 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z522,Z4064,(R (R Z7470 u16 16) u80 80),Z522⟩,⟨Z1341,(R (R Z4840 u8 8) u102 102),Z1341,Z1341⟩,⟨Z2180,(R (R Z5379 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u24 Z2855 24),Z6214,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z6674,(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z4350,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5022 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z5550 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3585,(R (R Z6939 u16 16) u80 80),Z190⟩,⟨(R u24 Z995 24),(R Z4588 u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1788 u39 39),Z5141,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),(R Z5718 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R (R Z7304 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1167,(R Z4769 u8 8),Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R (R Z5265 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2681,Z5986,Z2681,Z2681⟩⟩,⟨⟨Z550,Z4126,Z7490,Z550⟩,⟨Z1370,(R (R Z4872 u8 8) u102 102),Z1370,Z1370⟩,⟨Z2212,Z5425,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R (R Z6299 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R (R Z6779 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4387 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5058,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R Z5583 u127 127),Z2382,Z2382⟩⟩,⟨⟨Z255,Z3641,(R (R Z7075 u16 16) u80 80),Z255⟩,⟨Z1018,(R (R Z4663 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1827,Z5179,Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z476,Z3847,(R (R Z7410 u16 16) u80 80),Z476⟩,⟨(R u24 Z1208 24),(R Z4792 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2083,(R (R Z5304 u60 60) u124 124),Z2083,Z2083⟩,⟨(R Z2760 u62 62),Z6058,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z569,(R Z4187 u127 127),Z7581,Z569⟩,⟨Z1402,(R Z4912 u102 102),Z1402,Z1402⟩,⟨Z2238,(R Z5453 u127 127),Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z6350,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z6805,(R u65 Z118 65)⟩,⟨Z930,(R Z4435 u102 102),Z930,Z930⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z5085 u60 60) u124 124),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5639,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z296 u102 102),Z3712,(R (R Z7188 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1065,(R (R Z4710 u60 60) u124 124),Z1065,Z1065⟩,⟨(R u104 Z1855 104),Z5209,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2589 49),(R Z5803 u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z501,(R Z3976 u8 8),(R (R Z7443 u16 16) u80 80),Z501⟩,⟨(R u93 Z1287 93),(R Z4813 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z5335,Z2157,Z2157⟩,⟨Z2809,Z6130,Z2809,Z2809⟩⟩,⟨⟨Z601,(R Z4252 u127 127),Z7717,Z601⟩,⟨Z1425,(R Z4951 u127 127),Z1425,Z1425⟩,⟨(R Z2266 u60 60),(R (R Z5480 u102 102) u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u126 Z3196 126),Z6430,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3315 u124 124) u127 127),Z6582,(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z4315,Z7818,(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z4997,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z177,Z3545,Z6865,Z177⟩,⟨Z982,Z4540,Z982,Z982⟩,⟨Z1735,Z5121,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z5692 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3761,Z7264,(R u103 Z341 103)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4752 u8 8),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z1947 u40 40),(R Z5246 u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2654 u60 60),(R (R (R Z5861 u60 60) u124 124) u127 127),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z531,Z4073,(R (R Z7474 u16 16) u80 80),Z531⟩,⟨Z1348,(R (R Z4848 u8 8) u127 127),Z1348,Z1348⟩,⟨Z2185,(R (R Z5400 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u104 Z2869 104),(R (R Z6234 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,Z6710,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R (R Z4358 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5028 u102 102) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z5566,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3596,(R (R Z6945 u16 16) u80 80),Z194⟩,⟨Z999,(R Z4603 u102 102),Z999,Z999⟩,⟨(R u103 Z1798 103),(R (R Z5145 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7331,(R u65 Z441 65)⟩,⟨Z1192,(R Z4774 u8 8),Z1192,Z1192⟩,⟨(R u103 Z2022 103),(R (R Z5274 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6006,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4140,Z7500,Z556⟩,⟨Z1383,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1383,Z1383⟩,⟨Z2219,Z5432,Z2219,Z2219⟩,⟨(R u113 Z2934 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z6784 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z904,Z4402,Z904,Z904⟩,⟨(R u29 Z1569 29),(R Z5064 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),(R Z5599 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3647,Z7100,Z267⟩,⟨Z1025,(R (R Z4682 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1834,(R (R Z5184 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R Z5757 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3861,(R (R Z7416 u16 16) u80 80),Z483⟩,⟨(R u24 Z1216 24),(R (R Z4798 u8 8) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2771 126),Z6078,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z579,Z4200,Z7613,Z579⟩,⟨Z1409,(R Z4920 u127 127),Z1409,Z1409⟩,⟨Z2242,Z5460,Z2242,Z2242⟩,⟨Z3016,Z6374,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z6812,(R u65 Z128 65)⟩,⟨Z934,(R (R Z4459 u60 60) u124 124),Z934,Z934⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5090,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z5647 u60 60) u124 124),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z300,Z3719,(R (R Z7193 u16 16) u80 80),Z300⟩,⟨(R u93 Z1082 93),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5218,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R Z5810 u102 102) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,(R Z3990 u8 8),(R (R Z7448 u16 16) u80 80),Z505⟩,⟨Z1307,(R (R Z4817 u8 8) u102 102),Z1307,Z1307⟩,⟨Z2161,Z5348,Z2161,Z2161⟩,⟨(R u103 Z2819 103),Z6150,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z611,Z4260,Z7748,Z611⟩,⟨(R Z1437 u60 60),(R Z4957 u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2272,(R Z5493 u127 127),Z2272,Z2272⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),Z6494,(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,Z6598,(R u65 Z30 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4320,Z7826,(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1474 29),(R Z5003 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z5536,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3559,Z6872,Z182⟩,⟨Z986,(R Z4550 u127 127),Z986,Z986⟩,⟨(R Z1759 u102 102),(R Z5126 u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2510 113),(R Z5697 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3765,(R (R Z7294 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1148,(R Z4756 u8 8),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5253,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2670,Z5875,Z2670,Z2670⟩⟩,⟨⟨Z541,Z4108,(R (R Z7478 u16 16) u80 80),Z541⟩,⟨(R Z1355 u94 94),(R Z4855 u8 8),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2189,(R (R Z5409 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2877,Z6254,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R (R Z6749 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z776,Z4370,Z776,Z776⟩,⟨(R u29 Z1506 29),Z5043,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z5571 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z6991,(R u65 Z221 65)⟩,⟨Z1003,(R (R (R Z4612 u60 60) u102 102) u124 124),Z1003,Z1003⟩,⟨(R u103 Z1809 103),(R Z5158 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),Z5734,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3818,(R (R Z7398 u16 16) u80 80),Z455⟩,⟨(R Z1197 u88 88),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2731 u125 125),Z6022,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z560,(R Z4156 u102 102),Z7534,Z560⟩,⟨Z1390,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1390,Z1390⟩,⟨Z2224,(R (R Z5440 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6322 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,(R (R Z6789 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z908,(R (R Z4409 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1590 93),Z5069,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5605 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z276,Z3672,Z7127,Z276⟩,⟨Z1035,Z4694,Z1035,Z1035⟩,⟨Z1847,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1847,Z1847⟩,⟨Z2575,(R (R Z5776 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z491,Z3880,(R (R Z7422 u16 16) u80 80),Z491⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4802 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u109 Z2128 109),Z5317,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2783 u102 102),Z6094,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4218 u102 102),Z7622,(R Z587 u16 16)⟩,⟨Z1413,Z4931,Z1413,Z1413⟩,⟨Z2247,Z5467,Z2247,Z2247⟩,⟨Z3045,Z6390,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z6833,Z141⟩,⟨Z958,Z4469,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5098,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2475 104),Z5656,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3726,(R (R Z7198 u16 16) u80 80),(R (R Z324 u8 8) u39 39)⟩,⟨Z1095,(R Z4734 u8 8),Z1095,Z1095⟩,⟨(R u104 Z1863 104),Z5223,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2613 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z509,(R Z4008 u8 8),(R (R Z7454 u16 16) u80 80),Z509⟩,⟨Z1322,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1322,Z1322⟩,⟨Z2170,Z5357,Z2170,Z2170⟩,⟨(R u103 Z2832 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z615,(R Z4278 u102 102),Z7757,Z615⟩,⟨Z1444,Z4968,Z1444,Z1444⟩,⟨Z2283,(R Z5505 u127 127),Z2283,Z2283⟩,⟨Z3234,Z6533,Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40202 ok40202)
