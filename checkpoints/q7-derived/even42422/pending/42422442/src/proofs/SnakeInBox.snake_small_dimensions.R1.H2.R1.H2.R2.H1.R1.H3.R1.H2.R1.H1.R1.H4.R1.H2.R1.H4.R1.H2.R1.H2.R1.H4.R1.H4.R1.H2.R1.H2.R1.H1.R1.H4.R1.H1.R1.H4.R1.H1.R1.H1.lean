import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s23761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 12416508069) (lf 1130504671606538262) (lf 12416508069) (lf 12416508069)) (lf 1026937276964839556) (lf 197919140266056)) (node (node (lf 80396297311661228071944203) (lf 112160655638556) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060943) (lf 1130537660177088582) (lf 61026184060943) (lf 61026184060943)) (lf 8707854109071898132676) (lf 69826975031351)) (node (node (lf 44533509398537) (lf 139651667968076) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 8560226089090658467876) (lf 134702591025301) (lf 134702591025301)) (lf 16577650899) (lf 70926889394241)) (node (node (lf 221203) (lf 139652339056726) (lf 221203) (lf 221203)) (lf 2056363) (lf 14967038111) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 15637881009) (lf 936838890701586468) (lf 15637881009) (lf 15637881009)) (lf 44535120453641) (lf 13429788191944845590604)) (node (node (lf 95118293049483) (lf 98967589650476) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 1108015258624950299) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12322920488879407054862) (lf 17249001657)) (node (node (lf 1543675923) (lf 95668115193886) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 9076861030542101807152) (lf 65424767508503) (lf 65424767508503)) (lf 1745097) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 1130533257969762312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16980123837) (lf 1925351) (lf 3522875))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 1153059504457252902) (lf 15772016811) (lf 15772016811)) (lf 14027399365) (lf 140203773485231)) (node (node (lf 25840603750411) (lf 138550143057966) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702673) (lf 7674485120582419595272) (lf 11879702673) (lf 11879702673)) (lf 1008921229187940496) (lf 1007731)) (node (node (lf 99516339626131) (lf 7379562416274619760686) (lf 99516339626131) (lf 99516339626131)) (lf 9076653869361651925142) (lf 6510321741) (lf 3162391)) (node (node (lf 6510092319) (lf 1130534357749841932) (lf 6510092319) (lf 6510092319)) (lf 12953575607) (lf 15638241445) (lf 3359055))) (node (node (node (lf 13355835527) (lf 7084333429808762830864) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 1130534360702631992) (lf 97318390243469) (lf 97318390243469)) (lf 59928551710789) (lf 9224480056519836713138)) (node (node (lf 9346855575561) (lf 138550679928886) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 7674584203072756809742) (lf 31339638579237) (lf 31339638579237)) (lf 14832804037) (lf 2089087)) (node (node (lf 10256777044239291965458) (lf 112162400469046) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12953526453) (lf 14832738461) (lf 3260709)) (node (node (lf 15369281669) (lf 1130485979774369812) (lf 15369281669) (lf 15369281669)) (lf 869299194305118384) (lf 6912794663) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 1130531059885998102) (lf 11879637129) (lf 11879637129)) (lf 5839052807) (lf 1908965)) (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1130533262801600592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854107422429315212) (lf 16577880247)) (node (node (lf 97316511015049) (lf 139652204838996) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 9076734923155465437220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16577650887) (lf 17249067233)) (node (node (lf 1269899) (lf 1130480481410842632) (lf 1269899) (lf 1269899)) (lf 4362575917) (lf 12987084341976450695248) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230564) (lf 1130538757407031332) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 57729259970569) (lf 139104127639725)) (node (node (lf 112709673787525) (lf 116559775957036) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 1153051255569743899) (lf 35737416622125) (lf 35737416622125)) (lf 5436448785) (lf 2105589)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 9076861041537218084932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 680011) (lf 3547567)) (node (node (lf 105014031999119) (lf 1153059502443986952) (lf 105014031999119) (lf 105014031999119)) (lf 12684992669) (lf 1876069) (lf 3522881))) (node (node (node (lf 1543626759) (lf 100065222246416) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 1130517867491098672) (lf 24741897609229) (lf 24741897609229)) (lf 13490495625) (lf 131407344877742)) (node (node (lf 87420906365063) (lf 109963242962996) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 7305658325498614562824) (lf 106114751766673) (lf 106114751766673)) (lf 14295916691) (lf 2056427)) (node (node (lf 117110136348821) (lf 109962840309806) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 8389369941) (lf 3391773)) (node (node (lf 6510092305) (lf 1130485979371716622) (lf 6510092305) (lf 6510092305)) (lf 12819292335) (lf 16443547845) (lf 3424597))) (node (node (node (lf 1188959098322862084) (lf 7379562399781945344016) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 1130512371275055172) (lf 130303739076749) (lf 130303739076749)) (lf 59928820162573) (lf 13724936101522781798484)) (node (node (lf 26939175854089) (lf 116561118134336) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286613) (lf 7674584206371291693076) (lf 33538930286613) (lf 33538930286613)) (lf 16443416725) (lf 115457138711704186634616894)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 417835) (lf 794719) (lf 3260711)) (node (node (lf 1324114369164197927) (lf 1130504671472320532) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1153027620231119024) (lf 16577847527) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 1153059503383511062) (lf 15637733513) (lf 15637733513)) (lf 126457260597382) (lf 16040960235)) (node (node (lf 42334217707533) (lf 98966650126366) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 1153059507275825232) (lf 131403519221927) (lf 131403519221927)) (lf 6376005647) (lf 16577781975)) (node (node (lf 114908697043081) (lf 2064508) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 7674737338654227218470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116066455) (lf 17249050817)) (node (node (lf 33537050976269) (lf 1130493675550572552) (lf 33537050976269) (lf 33537050976269)) (lf 4094074909) (lf 843877) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432214152) (lf 1130511269750145062) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 128106595147973) (lf 1135037413930598572)) (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474381430828) (lf 1153059509289091182) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 53331750395921) (lf 2007225)) (node (node (lf 14161207443) (lf 7896026213243641315372) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 9076861061328427384936) (lf 135802102669491) (lf 135802102669491)) (lf 2056413) (lf 3260681)) (node (node (lf 999903581552459926) (lf 1130494775330652172) (lf 999903581552459926) (lf 999903581552459926)) (lf 4362592303) (lf 7047258149) (lf 3293509))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 1130537658700693552) (lf 59926672416781) (lf 59926672416781)) (lf 630859) (lf 7986913395)) (node (node (lf 96217938911367) (lf 1474612) (lf 96217938911367) (lf 96217938911367)) (node (lf 11289920813158069854226) (lf 6493893502061884063756) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 46734814781461) (lf 114852675792889672658288700)) (node (node (lf 954862087049461892) (lf 100067638165556) (lf 954862087049461892) (lf 954862087049461892)) (lf 171528109367350) (lf 8389369885) (lf 3473695)) (node (node (lf 1315079681447600132) (lf 1130511268139532302) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 17114325167) (lf 7449944167) (lf 3473751))) (node (node (node (lf 1188989885118226436) (lf 138548129792016) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709976289488486540) (lf 1130534361507938372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 114912724082829) (lf 16443662517)) (node (node (lf 44533509398543) (lf 138551351017536) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 7305658333195195957270) (lf 64324987297813) (lf 64324987297813)) (lf 1761367) (lf 9445881521099734106302)) (node (node (lf 819742003734659206) (lf 117660629778496) (lf 819742003734659206) (lf 819742003734659206)) (lf 1548459) (lf 6376054815) (lf 3391789)) (node (node (lf 11745419399) (lf 1130531059751780372) (lf 11745419399) (lf 11745419399)) (lf 11953940561512800755716) (lf 16577781927) (lf 3195235)))) (node (node (node (node (lf 872488965) (lf 3309943) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 891802896575283236) (lf 12416491657) (lf 12416491657)) (lf 44535120453701) (lf 16040943787)) (node (node (lf 81000834017446539126980612) (lf 123155906297886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 1130538761970434152) (lf 131404458746023) (lf 131404458746023)) (lf 7449862215) (lf 17249001717)) (node (node (lf 936828446616682632) (lf 98966515908636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638441930791) (lf 7674737344151785357360) (lf 34638441930791) (lf 34638441930791)) (lf 1843415) (lf 3162371)) (node (node (lf 846763051944411276) (lf 1130511267736879112) (lf 846763051944411276) (lf 846763051944411276)) (lf 8389107741) (lf 1594336947366314084) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 1130533259983028262) (lf 11745468587) (lf 11745468587)) (lf 114912455614601) (lf 1135037413527748780)) (node (node (lf 7527046280383705464964) (lf 112161863598126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 5239505895649074839560) (lf 11879702701) (lf 11879702701)) (lf 123159329734856) (lf 1153056760913526968)) (node (node (lf 46732801122323) (lf 7379517380278345973806) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 2056395) (lf 3195149)) (node (node (lf 4362330141) (lf 1130512367516958732) (lf 4362330141) (lf 4362330141)) (lf 8523341879) (lf 7852564549) (lf 3293511))) (node (node (node (lf 11208302727) (lf 7379400270195359711248) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 1130512370469748792) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 13758980235) (lf 16443662547)) (node (node (lf 783713206245908618) (lf 109963377180726) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282388627) (lf 7674584201973245181964) (lf 12282388627) (lf 12282388627)) (lf 12544308438262509879316) (lf 9445872513900345131196)) (node (node (lf 47832446984211) (lf 112162266251316) (lf 47832446984211) (lf 47832446984211)) (lf 12953526455) (lf 14832804045) (lf 3244321)) (node (node (lf 12148121765) (lf 1071941932995690510) (lf 12148121765) (lf 12148121765)) (lf 70922862534705) (lf 7449927751) (lf 3440987))) (node (node (node (lf 13490069641) (lf 95667980976156) (lf 13490069641) (lf 13490069641)) (node (lf 26941189349415) (lf 1130517868967493702) (lf 26941189349415) (lf 26941189349415)) (lf 130306155323589) (lf 16443547829)) (node (node (lf 3288473613) (lf 116561923440716) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573461) (lf 7674638258362913259556) (lf 134702322573461) (lf 134702322573461)) (lf 12617996332616565440534) (lf 2105473)) (node (node (lf 963870386419851398) (lf 112163608428616) (lf 963870386419851398) (lf 963870386419851398)) (lf 1564843) (lf 15101321431) (lf 3457327)) (node (node (lf 100617059360903) (lf 1130538756333289492) (lf 100617059360903) (lf 100617059360903)) (lf 1026937276964864197) (lf 1621353597059760200) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 1130511268676403222) (lf 11208532105) (lf 11208532105)) (lf 1630279) (lf 197919140249672)) (node (node (lf 9597722763) (lf 116558702215196) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 1130538759688732742) (lf 25841409253391) (lf 25841409253391)) (lf 8117504253868195217548) (lf 13798732086116386390070)) (node (node (lf 79724190736521) (lf 117661971955796) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 8707800041680603316260) (lf 103915996881045) (lf 103915996881045)) (lf 14430134423) (lf 17249067261)) (node (node (lf 1286299) (lf 139654889193596) (lf 1286299) (lf 1286299)) (lf 2056347) (lf 17114587295) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 15637815433) (lf 1130517866685792292) (lf 15637815433) (lf 15637815433)) (lf 57729259986953) (lf 13429720636300764741676)) (node (node (lf 112710479093899) (lf 100067101294636) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 1108015261108060268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1712209) (lf 2023657)) (node (node (lf 5570207763) (lf 98966650126366) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 8781541992974418231352) (lf 30239992635415) (lf 30239992635415)) (lf 1843401) (lf 3318163)) (node (node (lf 1302559) (lf 1130534357481406472) (lf 1302559) (lf 1302559)) (lf 12685058221) (lf 1990887) (lf 3350935))) (node (node (node (lf 1543577607) (lf 94567664025616) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981860438154) (lf 1130504673351368752) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 128107132035269) (lf 140203773452463)) (node (node (lf 3154370575) (lf 139649654702126) (lf 3154370575) (lf 3154370575)) (node (lf 106114751783057) (lf 6124994647185017716744) (lf 106114751783057) (lf 106114751783057)) (lf 5839167571) (lf 2072827)) (node (node (lf 117108525670547) (lf 7822284274044454305838) (lf 117108525670547) (lf 117108525670547)) (lf 9076626847213796245654) (lf 8389402717) (lf 3277079)) (node (node (lf 4362313745) (lf 1130537656284774412) (lf 4362313745) (lf 4362313745)) (lf 12953575599) (lf 16443613413) (lf 3408207))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 1130537659237564472) (lf 130304007577765) (lf 130304007577765)) (lf 59928820162629) (lf 2007157)) (node (node (lf 26939175854093) (lf 139650191573046) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 7674638246268285353998) (lf 64325255864371) (lf 64325255864371)) (lf 14832803989) (lf 70927023792239)) (node (node (lf 10256777044238822162438) (lf 9298122883533751631926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1515701) (lf 16980353181) (lf 3309861)) (node (node (lf 1026919682631049348) (lf 1130493676355878932) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9445602264933595545776) (lf 16040927463) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 15637815463) (lf 1130534358420930582) (lf 15637815463) (lf 15637815463)) (lf 12027736550504451858438) (lf 1908937)) (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1130534362313244752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8707854109071898083468) (lf 17114783975)) (node (node (lf 114908697059465) (lf 1753174) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 9445669804630327558180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430036119) (lf 17249067201)) (node (node (lf 1286173) (lf 1130481580922486792) (lf 1286173) (lf 1286173)) (lf 4362575901) (lf 15101321425) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 1153059504323035172) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 57729796874249) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365777) (lf 1153059509154873452) (lf 26941189365777) (lf 26941189365777)) (lf 6510223433) (lf 17248985273)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9076861042636729712710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 104576584825608356753915930) (lf 3178761)) (node (node (lf 122606218043535) (lf 1130481581190922252) (lf 122606218043535) (lf 122606218043535)) (lf 16980091053) (lf 7315726437) (lf 3547567))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 1130531061630828592) (lf 33538393350181) (lf 33538393350181)) (lf 14027399305) (lf 139654017663150)) (node (node (lf 96216999387271) (lf 112162266251316) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460881) (lf 7674638242969750470664) (lf 12953460881) (lf 12953460881)) (lf 14430134419) (lf 2072701)) (node (node (lf 810733704834072708) (lf 9371909855430677545006) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558581) (lf 6241820701) (lf 3440925)) (node (node (lf 1297071879068286992) (lf 1130494775464869902) (lf 1297071879068286992) (lf 1297071879068286992)) (lf 12819292319) (lf 16443547813) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 7896071233846752313360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 1130517868833275972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 59928551661581) (lf 13724936101522781798452)) (node (node (lf 44531361898505) (lf 117660629778496) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 9002902902068126203924) (lf 31339638464533) (lf 31339638464533)) (lf 121510330671253) (lf 115457138711704186097745982)) (node (node (lf 100615985488007) (lf 9371846814931498893376) (lf 100615985488007) (lf 100615985488007)) (lf 94905178124558540946620442) (lf 8523620447) (lf 3309863)) (node (node (lf 1324114368627269638) (lf 1130511268542185492) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1153027620096901296) (lf 16040911047) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3211639) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 1130494776941264932) (lf 12416589989) (lf 12416589989)) (lf 1035945575462789254) (lf 15906726091)) (node (node (lf 42334217805837) (lf 100066161770526) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 1130533264412213352) (lf 131403519221903) (lf 131403519221903)) (lf 7449747471) (lf 16577781943)) (node (node (lf 114910844559501) (lf 2080894) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 9076861025044543668262) (lf 1499191) (lf 1499191)) (lf 9076798001593970114710) (lf 141304224555201)) (node (node (lf 85837127663780156267462668) (lf 1130494775062216712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8389107765) (lf 876645) (lf 3178809))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1130512369261789222) (lf 1400875) (lf 1400875)) (lf 110514274869385) (lf 1067481769849749676)) (node (node (lf 112710479093893) (lf 98967723868206) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842879504) (lf 1130538762775740532) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 123709085556937) (lf 2105577)) (node (node (lf 7748434236364146507923) (lf 7527136367765052981292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 9076870070726705397868) (lf 135802505339063) (lf 135802505339063)) (lf 1827019) (lf 3293449)) (node (node (lf 999903581552459918) (lf 1130500272888872972) (lf 999903581552459918) (lf 999903581552459918)) (lf 8523358271) (lf 7852630117) (lf 3342661))) (node (node (node (lf 4765048839) (lf 1179664) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 1130538758212337712) (lf 59926403915789) (lf 59926403915789)) (lf 5167996939) (lf 7852679219)) (node (node (lf 6420178585566483398790) (lf 138550545711156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 7674485122781442850828) (lf 12282405043) (lf 12282405043)) (lf 64327135158293) (lf 114852675792889672121417788)) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 171528109367348) (lf 15101305037) (lf 3490079)) (node (node (lf 1315106070263595045) (lf 1130512367651176462) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 17114325151) (lf 7986815079) (lf 3490135))) (node (node (node (lf 9731907719) (lf 139647641436176) (lf 9731907719) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 1130537660042870852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 112713566560397) (lf 16980549861)) (node (node (lf 1140957193) (lf 139650862661696) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 8707754997987748134934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65427317907527) (lf 9445881521099733975230)) (node (node (lf 963857191810515078) (lf 9371909865326282195008) (lf 963857191810515078) (lf 963857191810515078)) (lf 1548443) (lf 1040479) (lf 3457325)) (node (node (lf 15503581351) (lf 1130533258775068692) (lf 15503581351) (lf 15503581351)) (lf 11953940565910847266820) (lf 15503777959) (lf 3342691)))) (node (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (node (lf 15637880997) (lf 1130512369127571492) (lf 15637880997) (lf 15637880997)) (lf 57729259987013) (lf 1941613)) (node (node (lf 86321394720907) (lf 1294366) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 1153059508886437992) (lf 131403384938639) (lf 131403384938639)) (lf 7449665551) (lf 2023669)) (node (node (lf 936845489248256140) (lf 105563585773596) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65425170178103) (lf 8560226095687728234544) (lf 65425170178103) (lf 65425170178103)) (lf 1761481) (lf 3187075)) (node (node (lf 990878240020267148) (lf 1130512367248523272) (lf 990878240020267148) (lf 990878240020267148)) (lf 12953559221) (lf 1892581) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1130534359494672422) (lf 11611234443) (lf 11611234443)) (lf 15638012103) (lf 1957999)) (node (node (lf 1171471) (lf 116559910174766) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 6493884492663606050824) (lf 106114751783085) (lf 106114751783085)) (lf 114912656949392) (lf 2056315)) (node (node (lf 46732801187861) (lf 7896026214343152943150) (lf 46732801187861) (lf 46732801187861)) (lf 135801968320663) (lf 9224371956932425629850) (lf 3522835)) (node (node (lf 6509813789) (lf 1130517865075179532) (lf 6509813789) (lf 6509813789)) (lf 4228243487) (lf 7852564517) (lf 3342663))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292621) (lf 1130517868027969592) (lf 97318390292621) (lf 97318390292621)) (lf 128656552321162) (lf 16443662515)) (node (node (lf 783713206245908614) (lf 112162400469046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308953267) (lf 7674638245168773726220) (lf 16308953267) (lf 16308953267)) (lf 102762974726246480931749908) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 12953526455) (lf 16980353237) (lf 3178789)) (node (node (lf 15369347237) (lf 1130534357884059662) (lf 15369347237) (lf 15369347237)) (lf 8657575993) (lf 7449927719) (lf 3473755))) (node (node (node (lf 900799099506311300) (lf 98966515908636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34637904994343) (lf 1130531063107223622) (lf 34637904994343) (lf 34637904994343)) (lf 114912724033677) (lf 9298262528114529304756)) (node (node (lf 44533509398541) (lf 117661435084876) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916265447573) (lf 7674674287159932289060) (lf 103916265447573) (lf 103916265447573)) (lf 12618104422856248672278) (lf 70927023841377)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 2056383) (lf 17114603743) (lf 3522863)) (node (node (lf 127005875364007) (lf 1153059503249293332) (lf 127005875364007) (lf 127005875364007)) (lf 954875284611965060) (lf 197919140266084) (lf 3260777))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 15637733541) (lf 1130512368188047382) (lf 15637733541) (lf 15637733541)) (lf 5839069255) (lf 1908967)) (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1153059506604736582) (lf 34637770711055) (lf 34637770711055)) (lf 8707800064226900869260) (lf 13798700558169410289718)) (node (node (lf 97316511015053) (lf 1736788) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322458773) (lf 8781587017975575740452) (lf 134702322458773) (lf 134702322458773)) (lf 14967038151) (lf 141304359002337)) (node (node (lf 1302683) (lf 137997836312584) (lf 1302683) (lf 1302683)) (lf 9224227824150015983770) (lf 1843297) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 1130531060825522212) (lf 15637880969) (lf 15637880969)) (lf 57729796874309) (lf 13429788191944845393964)) (node (node (lf 86321394720901) (lf 105564659515436) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715618958) (lf 1108015258960576620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436448841) (lf 2023609)) (node (node (lf 5570453523) (lf 7084369466302363254814) (lf 5570453523) (lf 5570453523)) (node (lf 34638307581975) (lf 9076861034940148318264) (lf 34638307581975) (lf 34638307581975)) (lf 123159665344712) (lf 3449251)) (node (node (lf 2080563215) (lf 1130537656016338952) (lf 2080563215) (lf 2080563215)) (lf 12685058205) (lf 1990891) (lf 3375425))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1130511270421233712) (lf 1417261) (lf 1417261)) (lf 114912455598217) (lf 139654017663206)) (node (node (lf 87420906365067) (lf 100067638165556) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460909) (lf 7305586267904576503816) (lf 12953460909) (lf 12953460909)) (lf 7718232147) (lf 2089211)) (node (node (lf 99516339626117) (lf 7896071250339426730030) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651826838) (lf 6510321693) (lf 3326231)) (node (node (lf 6509797393) (lf 1130538755796418572) (lf 6509797393) (lf 6509797393)) (lf 12953575583) (lf 15906676933) (lf 3457359))) (node (node (node (lf 13355901063) (lf 6715425569931664982032) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 1130538758749208632) (lf 103915728511117) (lf 103915728511117)) (lf 44535388872717) (lf 68727329415221)) (node (node (lf 44531361898509) (lf 109964048269376) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 9076861011850404134926) (lf 64324987412517) (lf 64324987412517)) (lf 16443416773) (lf 115457138711704186634747998)) (node (node (lf 10256777044239291965446) (lf 138550679928886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1581241) (lf 9298167940976408625308) (lf 3162407)) (node (node (lf 1368103) (lf 1130494775867523092) (lf 1368103) (lf 1368103)) (lf 1153027620231151800) (lf 15638257863) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 1130537656955863062) (lf 12416508041) (lf 12416508041)) (lf 126458200129735) (lf 1925227)) (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 1130537660848177232) (lf 97318524510351) (lf 97318524510351)) (lf 7449747527) (lf 17114783959)) (node (node (lf 114910844559503) (lf 138552827412566) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002839869819446395028) (lf 9076861023945032040484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16577650839) (lf 141304358772929)) (node (node (lf 1946329101) (lf 1130484879457419272) (lf 1946329101) (lf 1946329101)) (lf 8389140541) (lf 17248821457) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279761125512) (lf 1130500274633703462) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 114912455614661) (lf 139104127393965)) (node (node (lf 112710479126669) (lf 1409068) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 1130537662861443182) (lf 35737416605713) (lf 35737416605713)) (lf 5436416017) (lf 2007273)) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9445804931310846591046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827037) (lf 3211529)) (node (node (lf 855771350710796430) (lf 1130484879725854732) (lf 855771350710796430) (lf 855771350710796430)) (lf 16980091037) (lf 7852597349) (lf 3178821))) (node (node (node (lf 4764852231) (lf 112159850332176) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 1130533260654116912) (lf 26941055082509) (lf 26941055082509)) (lf 15638012041) (lf 139654017630382)) (node (node (lf 96217938927759) (lf 116560312827956) (lf 96217938927759) (lf 96217938927759)) (node (lf 864788446912544912) (lf 9076861008551869251592) (lf 864788446912544912) (lf 864788446912544912)) (lf 1089988771796639890) (lf 70926889558125)) (node (node (lf 954848892909928580) (lf 7822239241346715402292) (lf 954848892909928580) (lf 954848892909928580)) (lf 1405158271937331252) (lf 8389369933) (lf 3522845)) (node (node (lf 10625756967207314882576) (lf 1130500273023090702) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 17114325175) (lf 15369543845) (lf 3359063))) (node (node (node (lf 1188989884648439812) (lf 105562780467216) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 1130531062973005892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 100344827939109294114947084) (lf 13724904574675183108148)) (node (node (lf 3288473615) (lf 123158187999296) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864357) (lf 9076861015148939018260) (lf 64325255864357) (lf 64325255864357)) (lf 134704470204565) (lf 115457101795695841518534718)) (node (node (lf 118208171532423) (lf 7822338327135587500096) (lf 118208171532423) (lf 118208171532423)) (lf 1564861) (lf 778327) (lf 3326247)) (node (node (lf 1324114369164140550) (lf 1130512368053829652) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1613893) (lf 16040911015) (lf 3539297)))) (node (node (node (node (lf 80273610948740) (lf 3252619) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879620745) (lf 1130504672546062372) (lf 11879620745) (lf 11879620745)) (lf 126458200121478) (lf 15906726059)) (node (node (lf 80999653353768227677749252) (lf 105563719991326) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 1130534363923857512) (lf 131403384971407) (lf 131403384971407)) (lf 7449698375) (lf 140204310421687)) (node (node (lf 114910844559497) (lf 139654889193596) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772796967) (lf 9445804913718660546598) (lf 31339772796967) (lf 31339772796967)) (lf 15101255893) (lf 17248821441)) (node (node (lf 103914386137229) (lf 1130500272620437512) (lf 103914386137229) (lf 103914386137229)) (lf 4094009373) (lf 942181) (lf 3211577))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 1130517866820010022) (lf 3154485291) (lf 3154485291)) (lf 14027399367) (lf 1135037413930401964)) (node (node (lf 112711552966797) (lf 100067235512366) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430800) (lf 1153059509691744372) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 114912724066449) (lf 2105529)) (node (node (lf 1220629) (lf 7084360467899201519662) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9076897092324469669996) (lf 101717107859607) (lf 101717107859607)) (lf 2056415) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 1130504670935449612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228309039) (lf 7315693637) (lf 3162439))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 1153059505128341552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 614411) (lf 111830139851395719213236274)) (node (node (lf 711647915559436422) (lf 139650057355316) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 7674512144379207122956) (lf 12148170899) (lf 12148170899)) (lf 51132995510293) (lf 114852565098911132447113276)) (node (node (lf 954862087519248516) (lf 109963242962996) (lf 954862087519248516) (lf 954862087519248516)) (lf 106115288719541) (lf 16980386013) (lf 3522847)) (node (node (lf 1315106069726666756) (lf 1130517865209397262) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1581121) (lf 7047274567) (lf 3359067))) (node (node (node (lf 9731907717) (lf 86871887822876) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488437388) (lf 1130538759554515012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130305886871693) (lf 16980549845)) (node (node (lf 26939175837705) (lf 1638472) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740181) (lf 9076861016248450646038) (lf 101716973740181) (lf 101716973740181)) (lf 65426780905495) (lf 9445881521099197104318)) (node (node (lf 963870386419851410) (lf 138551351017536) (lf 963870386419851410) (lf 963870386419851410)) (lf 2056381) (lf 778271) (lf 3359023)) (node (node (lf 15503646887) (lf 1130534358286712852) (lf 15503646887) (lf 15503646887)) (lf 11953940565911115702276) (lf 9076870068535266164902) (lf 3178857)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 936838887815544859) (lf 15637717129) (lf 15637717129)) (lf 40136939708425) (lf 68726792478797)) (node (node (lf 95117487743115) (lf 138549069316126) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 1130534364192292972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12322920488879407054918) (lf 16577896633)) (node (node (lf 936845489248239752) (lf 138548935098396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772698647) (lf 8707800048277673082928) (lf 31339772698647) (lf 31339772698647)) (lf 15101239497) (lf 3195139)) (node (node (lf 990895282651873428) (lf 1130517864806744072) (lf 990895282651873428) (lf 990895282651873428)) (lf 12953559213) (lf 1925349) (lf 3473723))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1130537658029604902) (lf 15772000427) (lf 15772000427)) (lf 13490512009) (lf 7449960495)) (node (node (lf 2080514063) (lf 117659421818926) (lf 2080514063) (lf 2080514063)) (node (lf 97318524526737) (lf 7674476113383164837896) (lf 97318524526737) (lf 97318524526737)) (lf 123159329734800) (lf 1024123)) (node (node (lf 10182981059645083369476) (lf 100067235512366) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 7010591510958326464662) (lf 1810525) (lf 3195157)) (node (node (lf 4362330129) (lf 1130531059214909452) (lf 4362330129) (lf 4362330129)) (lf 8523341871) (lf 6778560549) (lf 3457357))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577771) (lf 1130531062167699512) (lf 130304007577771) (lf 130304007577771)) (lf 1679437) (lf 16577880275)) (node (node (lf 783713206178758790) (lf 117659958689846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1089971177462849682) (lf 9076861010750892507148) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14295916693) (lf 9445872513899808129212)) (node (node (lf 10256632915856606773254) (lf 9371810780636921724982) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1515703) (lf 14832803997) (lf 3195173)) (node (node (lf 12148056197) (lf 1130538755930636302) (lf 12148056197) (lf 12148056197)) (lf 8657575985) (lf 7986798663) (lf 3490139))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1130533262130511942) (lf 26941189316623) (lf 26941189316623)) (lf 130306155323533) (lf 2023543)) (node (node (lf 3288473609) (lf 1671244) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 7674728330355460833316) (lf 101716973625493) (lf 101716973625493)) (lf 103367511432038389123694614) (lf 70927023841345)) (node (node (lf 237595) (lf 9298113888429124780108) (lf 237595) (lf 237595)) (lf 1466539) (lf 15101321375) (lf 3178801)) (node (node (lf 1035927981531652230) (lf 1130494776001740822) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1026932878649892996) (lf 1621353597059760200) (lf 3309929))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3482023) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416589991) (lf 1130517865746268182) (lf 12416589991) (lf 12416589991)) (lf 4899528711) (lf 15638257865)) (node (node (lf 13624254603) (lf 123155772080156) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1130531063778312272) (lf 61026049777679) (lf 61026049777679)) (lf 8707854109071898132620) (lf 17114783987)) (node (node (lf 114908697059469) (lf 138552693194836) (lf 114908697059469) (lf 114908697059469)) (node (lf 6936804533563976614036) (lf 9002947946860493013028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14967038103) (lf 141304359002305)) (node (node (lf 1269907) (lf 137998775836694) (lf 1269907) (lf 1269907)) (lf 4362575925) (lf 8657838161) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 1130537657895387172) (lf 828759099600830600) (lf 828759099600830600)) (lf 44535120437257) (lf 13429788191944442740780)) (node (node (lf 95117487743109) (lf 112161729380396) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1130538762238869612) (lf 1450033) (lf 1450033)) (lf 6510223437) (lf 17248985321)) (node (node (lf 82814444134824463330082835) (lf 7527091324072197799966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 9076870042139403075640) (lf 65424633159703) (lf 65424633159703)) (lf 761883) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 1130538755527983112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16980091061) (lf 133056612319460) (lf 3408193))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 1130512369932877872) (lf 26941055131685) (lf 26941055131685)) (lf 15638012101) (lf 1144045712696983726)) (node (node (lf 96216999387275) (lf 105565196386356) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 7674584199774221926408) (lf 11879686289) (lf 11879686289)) (lf 14430150867) (lf 2056435)) (node (node (lf 117108525670533) (lf 9371810776238875213870) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 6241820749) (lf 3375389)) (node (node (lf 6510092317) (lf 1153059502712422412) (lf 6510092317) (lf 6510092317)) (lf 17114341567) (lf 15906676901) (lf 3539279))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 1153059505665212472) (lf 130304007577741) (lf 130304007577741)) (lf 51132727140365) (lf 68727329169461)) (node (node (lf 1140973577) (lf 112163071557696) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412501) (lf 9445804900524521013262) (lf 64324987412501) (lf 64324987412501)) (lf 14295802005) (lf 115457138711704186634747966)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 516123) (lf 6510338135) (lf 3211559)) (node (node (lf 1324087980348203014) (lf 1130500273425743892) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1153027620231151792) (lf 15638257831) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 15637880999) (lf 1130538756467507222) (lf 15637880999) (lf 15637880999)) (lf 117661167575174) (lf 7449976939)) (node (node (lf 42333143965709) (lf 94568603549726) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 1130538760359821392) (lf 97318524477583) (lf 97318524477583)) (lf 5436399631) (lf 17114783927)) (node (node (lf 97316510998665) (lf 1835104) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857884217955877012) (lf 7674638259462424887334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 17249050849)) (node (node (lf 4093878293) (lf 1130485978969063432) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 1153045214564942032) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432230536) (lf 1130504672680280102) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 13490512069) (lf 1135037413930598604)) (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1153052355081388059) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510223377) (lf 16443580601)) (node (node (lf 12013723795) (lf 7084360466799689891884) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9076861048134287851600) (lf 101717107957911) (lf 101717107957911)) (lf 1810635) (lf 3227913)) (node (node (lf 999886538786652302) (lf 1130485979237498892) (lf 999886538786652302) (lf 999886538786652302)) (lf 4362592311) (lf 7047258181) (lf 3195205))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416805) (lf 1130534360165761072) (lf 59926672416805) (lf 59926672416805)) (lf 1663051) (lf 1144045712696983726)) (node (node (lf 96217938911371) (lf 117659824472116) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 9445804897225986129928) (lf 3691421747) (lf 3691421747)) (lf 1744981) (lf 114852675792889672658419772)) (node (node (lf 954862087519248530) (lf 7896026217641687826484) (lf 954862087519248530) (lf 954862087519248530)) (lf 171527639580724) (lf 6241755165) (lf 3440927)) (node (node (lf 1351717) (lf 1130504671069667342) (lf 1351717) (lf 1351717)) (lf 12819226783) (lf 1892455) (lf 3424599))) (node (node (node (lf 1188989885118226438) (lf 112159850332176) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8707655931444491223180) (lf 1130533261996294212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912724082885) (lf 16980549875)) (node (node (lf 5435957263) (lf 1572928) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864341) (lf 7674584207470803320854) (lf 64325255864341) (lf 64325255864341)) (lf 9003002017000365523092) (lf 9445881521099734106334)) (node (node (lf 118209782210711) (lf 112163071557696) (lf 118209782210711) (lf 118209782210711)) (lf 1548467) (lf 8523604055) (lf 3375405)) (node (node (lf 12282355879) (lf 1130517865612050452) (lf 12282355879) (lf 12282355879)) (lf 11953940565911115726917) (lf 16577781959) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 3277175) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 1130511269615927332) (lf 15637815461) (lf 15637815461)) (lf 1646665) (lf 16040943819)) (node (node (lf 81000833945388945089052676) (lf 117658348077086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1130537662458789992) (lf 105015105872015) (lf 105015105872015)) (lf 5033746447) (lf 9372058511608756486326)) (node (node (lf 792713258540826760) (lf 86871887822876) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424767508531) (lf 8781478938181588418608) (lf 65424767508531) (lf 65424767508531)) (lf 1761493) (lf 1157564759124213952)) (node (node (lf 121506572181645) (lf 1130504670667014152) (lf 121506572181645) (lf 121506572181645)) (lf 8389107757) (lf 942183) (lf 3277113))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 7181000715) (lf 1130531060959739942) (lf 7181000715) (lf 7181000715)) (lf 128107132035271) (lf 9298226494919463764140)) (node (node (lf 7526974222789667537028) (lf 105564793733166) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369129474381414416) (lf 1153059509825962102) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 123709085556881) (lf 1908921)) (node (node (lf 29139004465171) (lf 7084369475098456277038) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 9445840980998586548332) (lf 135802102669463) (lf 135802102669463)) (lf 2056403) (lf 3457291)) (node (node (lf 2080612369) (lf 1130511268005314572) (lf 2080612369) (lf 2080612369)) (lf 4228309023) (lf 7315693605) (lf 3260743))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 1130511270958104632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15772262603) (lf 16577896691)) (node (node (lf 783705509597364358) (lf 105565330604086) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308936883) (lf 9002677717688710758412) (lf 16308936883) (lf 16308936883)) (lf 64327135043605) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 7822338320538517733428) (lf 1237015) (lf 1237015)) (lf 12416639157) (lf 15101304989) (lf 3178785)) (node (node (lf 1315106070263537668) (lf 1130531059349127182) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 4362543153) (lf 7047274535) (lf 3391835))) (node (node (node (lf 13490004101) (lf 94568469331996) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 1153059506470518852) (lf 1433647) (lf 1433647)) (lf 121510062301381) (lf 16980549813)) (node (node (lf 44531361882121) (lf 139651399532616) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 7674593222366639472676) (lf 99517816152213) (lf 99517816152213)) (lf 12618104422856248672326) (lf 9408965512754617893054)) (node (node (lf 963870385950048390) (lf 139650862661696) (lf 963870385950048390) (lf 963870385950048390)) (lf 1564851) (lf 8523603999) (lf 3408175)) (node (node (lf 15503515783) (lf 1130537656821645332) (lf 15503515783) (lf 15503515783)) (lf 117111747289221) (lf 1908841) (lf 3211625)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 936838892849070116) (lf 12416589961) (lf 12416589961)) (lf 57729796874311) (lf 68726792233005)) (node (node (lf 112709673787531) (lf 95669054717996) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 1130537662727225452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12322848423588385046542) (lf 2105591)) (node (node (lf 1204243) (lf 94568603549726) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 8781587024572645507120) (lf 65424767508519) (lf 65424767508519)) (lf 1843413) (lf 3219847)) (node (node (lf 990895282651873420) (lf 1130531058946473992) (lf 990895282651873420) (lf 990895282651873420)) (lf 12953559197) (lf 1990885) (lf 3506491))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 1130538757541249062) (lf 11745452171) (lf 11745452171)) (lf 128106595147913) (lf 8523735087)) (node (node (lf 3154255887) (lf 1425454) (lf 3154255887) (lf 3154255887)) (node (lf 12953460911) (lf 6493893499862860808200) (lf 12953460911) (lf 12953460911)) (lf 123159329702032) (lf 1040507)) (node (node (lf 10182981059645553156100) (lf 9371765740242601426990) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 9076653869361651925158) (lf 6510321749) (lf 3277077)) (node (node (lf 6509813777) (lf 1130533258238197772) (lf 6509813777) (lf 6509813777)) (lf 8523341855) (lf 15638241477) (lf 3490125))) (node (node (node (lf 11208351879) (lf 94567664025616) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 1130533261190987832) (lf 130303739125901) (lf 130303739125901)) (lf 44535388921869) (lf 16577880243)) (node (node (lf 1187857) (lf 1490998) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 9445804899425009385484) (lf 1482805) (lf 1482805)) (lf 117112149942421) (lf 9335178535360133824700)) (node (node (lf 10256777031044682629126) (lf 109963377180726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953526453) (lf 16980353229) (lf 3227941)) (node (node (lf 15369412773) (lf 1153059502846640142) (lf 15369412773) (lf 15369412773)) (lf 96718788228421268288241712) (lf 7986798631) (lf 3539291))) (node (node (node (lf 1006739467) (lf 109961632350236) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 1130534361642156102) (lf 61026184060967) (lf 61026184060967)) (lf 130305886822541) (lf 65428660084791)) (node (node (lf 5435957257) (lf 138552156323916) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025317) (lf 7674737337554715590692) (lf 134702591025317) (lf 134702591025317)) (lf 14430134471) (lf 70927023611969)) (node (node (lf 253979) (lf 138552156323916) (lf 253979) (lf 253979)) (lf 2056371) (lf 17114587351) (lf 3211569)) (node (node (lf 11879637157) (lf 1130500273559961622) (lf 11879637157) (lf 11879637157)) (lf 1026937276696404100) (lf 1621353597059760200) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p23761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b62076c265162231e4563805515c203b457c821f15f6317c583805915ee015c577800900220c746398c4115d21d94273881f02a21e4c16f834e98f3039c2118ae100c22bfa588c03f18f22b1c02d805900aa2bdc5888ae118f630a263cc0e715c2017c030805d15ee2c4463c8c7b903e1fd42fe4c7995de1d946208c59063a2c243528afa98ef0f4c63ac5830361315e62b876c98e70c741778bcd188131be00485c9185713941ff4265807e2bf46158ac7003e10a40738ae100be01845888aff189a31ba12dc26504b60e1261ec31d02ba30f40f64c718fc21daa615c03f15fa016c57f805916222bdc02a8ae1185631be20d85fe98db002400785ab160616bc1338afd08fe02e2635c5ab0bfd141e2f486970b4a193a281c5070a0614ea634c5ff18cf2f5c3fa4c6580362ba40948c53002e039c57080830029318e13f81ea97cb10cc5f24c6180ce2e3a3dbc051083613d462887b702c5317e2e484e517cd31760218163000601b262dc5d30ca21a1427884f515fe019c2f98413082e10bc62a843d15fa1ff456387e10086007c399806c98b30c9c6204c578f461ffc2fd4c55882e10bc2ff85af15f9314e00e801915b11ede61d87b698a3177427a840a989f30c40238c4d8ffa01b41bbc7e10e650d162f7805b08250d0e1a183770689312e01581031839012602481a502bd312613b80da988f0c7c0f68bf10c0131162858412988707ac5fc806c9883175c02781ec987f048418e81ed02c630f63b48c3b900a1d0a188c06108210c36188836f061905e6284840c82eb05e4008817497731a3c5dc4c398252052a31cc01301462d2a31ac6390b3a18d261bc37506da1c1437a4c358d7a15340488bc50c3e095c619c82b0ee7201c3b94c318baa17fa26fc23505150dce2e681e28667137c29d41b386e60db42be81b286630ccc1988384985f0f2c1e781fc985b0f2419e4173825205ca615c7f5103e30a63b280bf03d5309e36280da96870a2c35f8b42984b1e8c3ff4b118baa175c5884c238042094c0ea4c218252054260fc08301ad307604180b897bb0dac5ee882296ab06145aa853a9837243c60cc1bf1135305e2f881fc836f22240db889a97870f0c5e14c1591de06f444d423b81ae08ec041827298270d941f44c0d839223ba36ec6dd1819304641e87a186d61eac3d0432b8656303e41b8791903a1e42606c887036e2262605cc0b039206fc44a4c0b913206f4476419f8306067a32bc6570392071443e40b7810602da604c8211015035604180d4980f08ec00a4c05863e07b2601c2770c9130061fe800b08b52ffe029840a97fb17b42d34bfb83da2fe6325872a8ebb01ac3ae8bf790421cb25fac8150f012fce2fe81eb17e3192c3fa4bef903e1df25f6c42b083e266a5f5c23905392fa653182eb13ed1f2640e87c897cf11245f2c03107fd2f8e436885b037221725f0c5a70d8e197429d4bdf97aa22225eec8330f312f6e1d883de97b30e343674bd7903e1ed25eac1c311dd1b3e35e86ce8cb31b1c32c4bd38b5e10941f846598cb214ea5e8c2eb0b622f3e01281d6979b0d3c5e5c765103e1e4a0a6c12902992f261e983cf01b52f1e2c183d30de92f161cb861f0da506c60c281b0978315ec5e04bc384720aec1514bc18d8a1c341e386f48dbb07140df88748caf221c0e188ec87d7157c36e41558d861b6c36e86570b86169a0a7c14f001a05521f4c3eb06da0fa25dfc03b07f51c7e003871f0e39185e30b845a971301945c44bbd90621f8a5afc2bb16bd2e262888b88977716c40ea4bb9879a2dda5dbc5d10c012ed634285950bfd2e5e0008b96976700ec0a84bb1973e1e525d7c2ef160d2eb640f87f4975709141664ba9825205da37bc6c50ded2e9e4028796974b10d4208480d90421cf2391c723101927664ed89d90a752e8e2e6803d07f92e863f087b0973f20843ae4b9d8a1610d42074b9b8bca10425ccc50b086a104a0c4c12b0709022e0c4808a972f16bc2ff8b7107e52e5624f87270ea12d162e386328f8b2d143e24b938c2219125c8c7c110452e3e2f98410971b04a40b84b398aae2ce25c5c147028600525c4c5ef08292e1e2f9841496fb060c5be4b858be607f25c1c39f07cd2dee1d083e69007060c5bd47c190661f0239fc8050e7d1e3e40a88028e531ca43c74b818d861b725bfc8210f5d1f3641987cc8e4f1c9c3e24771904e1dc23e9c7eb0fa51c9639287ce96df060c5b74b7d8ac22dee1cf819e96f31ec43f087629677158459d4b6f8ac62dba5bbc6c50de12dd600085af07e22dce2ff8b718f5e20843fb4b6f875a067a5b6cb6316d718443184b698f1620744144b678bd219125b2c5a30b4a19125b1c59b0b3a19125b0c83110452d7e1ce83e096bb02cc0cf4b5b847209c25a4c6bd16911d26413874896b32d341ef4b5781a206ca5aac13103611e26413878896a7130c27d4b5180ca10425a7c23907460e125a6c8250f4d2d2e0cf819b074a05425a4c5510da12d1e2e483fe8c9b1d6c325c81f0ec9036e32585a10c99036606c800f01b51fbe41e83df0f531ca43d4477b8e521dea38dc71b0fde16625a1cb430dd52d164038838968720e43bcc8070ef11dd64198774968304a400a4b3f830a06ca412c82710491d4e41d87eb0ea520c64198830967b0d7c1cd83e09677060c05a8b398752067a0cec1830339) (ReplayFast.packedGroup 6 0x31cc5834cbd80ce105265dc52b0f9f1f3c40e87d89973175c5884cb7810e14ea65ac5af196717442fe4cb18ffe1802657c0f500d5321e3fe87e10e66321a378c5ad18610a5e56381cd054e17dc11582310d6a1a94358835d16122c1c2e985ad0bf61fd43fe881f0fc21ed43998caf15fe019c2f98c7900ce2e140e68b090ba616b42fd87fd0fc21ccc5858b09144601bc0748ae1052e0a6c58286f10dc6244a657c1cd0ba6108c023840b18a213c4577806302ee04a4656cae9194f006c0364ca396e230c2648c5d318a9309639a8c250bf90bee0e68423099e139c17d8afd003e0fcc580cbf700d907360e686b7160132265fc80688fe71db42cc87a30fe510ee032843a89bb137429d4c3f96a22bba5e6c0650a22104a5e5c04f187d1e4e5e5835084cb179440541cd839a2c042f28265082e1e4c405c05b08211e4e4058af715f607345808ac7179a0194577831d19122c240228c050eca207c3c983510d663242644c6a3160131e620b8410987301142ef8ca2979b0734132841717362c02405cb01039a179413284171003019c208475787b20d420e6cb01191207343ab8ac700b22bdc02b8aef063a2bfc2f0803f16021a8c3568b09160e13d43288685102e20143b485b28eaf073401f800915fe099420b8b01083a2bf435b86a30d5a16fc22383ff15f62c245838ae9061a145c177873d119e2bdc27a806315dd1cf61778bae8bbb208440041cd96021adc57d8aff16021a8c35986ad0e7a2b1c0e6822315f1073658086ad160e1acc58586a31612099420b81cd179a2bda0e6c3d90ca21774029831f180a1d9c3b6876510421e8c40f880b10361d5c3c986830d0a0d3427884f505be0bbc5778ae9025200b421f8ca702e630e40a880df0346062c26786690df607325e6c21116011e562dc84d70cd91cf65838b0b16122bec13284171602011c20e8c7915fa16fc2238ae905de1cf457c8baf0f2a2bda5d7c31f179a30123cac20b16011cf61ec83530f2a1e5c41088050e7a1cc403480e901ea2b845d78ad897df2fbc1594cab80260372223c5bf088d2ebe01b808307fe005426784e5023e2ebc09e480f8eda19b43d1880e8bcf014c2f34ca98af6163a3ccc3d70569111e27384468f0720cc3cc836a84cb2c0413287830d6e019c57b806115c2016c563806515de00fc57d831d1952079c3b2881f0e56039c0374ca980ca016c0338af7158e2bec01f806115c22bbc65485df1612176c582827701b61a3430585e5081932a60738bfa994f16a42dc8ca185f62f9c57e47839602099435b8782990f03f403747838f06015c02c8af715f62bbc18e844d0d4632823c1caff158e321c57d803f15de1a8c3568b09160e177427a832118a219443c14c8780c6017457b8ae101ce321a652c5a50c9116ce18e860c887f00b403d426584ca2b1c580843f01be088c57c85b30c1601ea2d9c02b01f22b6221fc265158e2c042d985e5087e1042651cc050ca21a1464a876c99430d0c46c45b384ca2b1c58086b715fe2bec35986a30d5a2c2c5848b070bba1944108822315ee2be4029831f180a1db43b287a3103e206c3be85b30d062c1437080db04ee31ea64fcae915f62c1c18682ef1191179e3068c050626179c58448698aba066a42cc85910d20e7c0cc4c9d95f62be41eb88e507c22cf41cf887f187206345744c9b83d60ad45f7cbef0ec90a3640f874084cb2c04146826498ff0c740f6447f88fe10023d8c03718fd1e0e3dc87b10d090bee27384e90f062bf217ac2fb05ea0e122d9c6b30d461ab45858b09160e1b8c3288682851b32241468c8115fd0a3602386a316120a3457b831f0c1a1d9440f872b0b65326630786228877179421d8c44992f09dc06b4c71864e31443068c710f710a36105828c98ff11fc1fe45e78a1a05da2d9cc7900d90a3607e8af884cb2c042d9826484bb0a3412e8089048516ce2c886a3161216cc57b8c89008a0c7c0f68765103e1cac63c806a8b6732242f385b318fe2bfa3c1c5b9160d16ce02385e70d462c242d98b030b2a164463c86b300d62c2c39a87830e651a1e34385a68b6716cc3568b06992b1e8c40d481990421fc42cc47b18fc22062391c7230f6119ae405866a9927020c08280d684cb2c04640826499230f6c5854c8f808a30162ef8c0480e31844319406f80de00040384c8d803e0fca132cb0115fe09946438af6991718443244c87808e31e435186b700d62c2457d8733063e1f843b5860c84cb09945808c8719131adc57d4c878bce2bfc0238c790d661a8c356806b16162c2458387350e66177432887838f461f8440d8783190e1a0c18981fd041609dc63d8af8990f1b843718b93160932161eb835084cb2c046408264990709041c24bf797ee1eba640c5e518ff10ec208426596062c041328afe98fb2c1424d8ae0888f00ec223460d8bc207b2132c04718f201ac39987e10f061cd43d187bb0e5a2084405860d15ee1a8c5848c5115de083c57d86b30d5a2c2c58386510d9a19a433584cf05be0bbc574820b02522be40a883d90066099415b4c7b87b20ad2306c04718f201ac351860c98f3005c00f801b18f1183658485e10e5a1cd439988210f461f843f887bb0ed6102c0f681eb0cfe09dc2cc860d0c1e2c142f1864898f32ba457e84e70b7e111e22383fe97f70c745fd806e962309f40f5426584a2)) (q (ReplayFast.packedGroup 6 0x3144584869b0d3e2c1c58583d906a60d4416f8313182e09dc15882b501be10fc224852115fa053c2fc8ad9032a065c1f486db11d21c7633388f08bf3008c04883f089e7000c02c84f30b33082457c44f389f607342ea84f30bfd13ee00181cd0b5216bc65044f3839a04a42ea87f50ff6207c40287b50f2e102c278817709ab0c4c64241638ca213d41938162827304e4001821f15f21ad41b28b0b07ba23ba268c4d115de31c462944d18006087c57c81cd0baa015c3588b070b5a30c43fa881f0eca1ed40f681eb08160c4c13b827d09e22b840bb801301ae01e435a836516160f74472431b8b5a17e209cc2910271058e0b18685192a1d12148cae915f6000c0e68aff08362bf462f8b0705de0c34468413995f62ba40e68aff0baa288450e82910e662bf42d7813915ee0ba46188317804e1fdc3fa8821103e1ebc3da83f107e6102c26a84d10ada114429587cf09f50ba6602829797e217fa09ccae90e662bf457d813915fd08de00580d68273009c0e685af000617545108a1d04122be414b8b090bfe1fdc3fa87fb1042207c40287f10f5e1c743da879707e20fcc205854708a21344279852b0fba1fac3cf83d706a20d4c18b831b0cfe0ba409c836b000e08dc2cc47338006317c2248c9e85230a4457f4639985e06b2148c00315d22bec31c8af7041204840e685d50e661124148473395f62be41eb8c9f11ca1aa41f44639839a31c46398ccb16110a5e01381cd0b5e175414b429195fa16bc013829116120a5e2fe87f710421ebc1f984d719950a4619087b682f32ba450f8ad9031a03e442c40ed8ac218e2001cac7039a0a4420b842315fe000c01f804500862bdc57785f31889000e56381cd052210a457e842315fe105c14b8af9000603b4273803b07fe16a42cd85c9160e103427885090a162c2457785d30e8219443428817100a1fec2fd40ed958e0734148842315fe105c32c8ac715d2006c00181cd0522108c57f8417052e2be4577812101da13c42848b090e82058c3a188050ed231046308af681db0734563829108462bfc2148afd082e05e4584873318de019c5838af70b5a03b462c4733839a2b1c148842315fe165620b840e82f317bc0bc40ed8eca207c39580ed00d1000e56381cd052210a457e842315fe105c2ca84e700760ffc2cd8c3f158e0734148842915fa1654273841700760ffc2e48b070b36108c57f8afb000613c42848b09064230e44008af680072b1c57d81cd052210a457e859509ce105c01d83ff0b3616a42118aff0826018403380ed15c22bdc2eb8c7d0eca207c39581a500d2000c61e45958522105c56381cd08462bfc2ca86598a1633022cacafb158e2ba414881cd08462bfc57781210cb213c42848b090ba60c840b187430e8a20143d187fb10361a142ca85fa8cb30a4420b81cd158e108c57f8afb15d210a457e8aef197e17dc20985f3045913ae0328b8688ff196429d813109990cce1478c1e85f713ac1994291852e2be456381cd05f60a4427885090a162c24577873315f611fc3a0c32718511cce190847f88fe1e8c664447f8ba62ed2148c29715f22b1c148847f008a30a223fc29105f62b1c0e68c6515de1ccc23f8b090ba632b403281cd17520c4c19a8af70eda07b223fc47f0e670bec6328aef00ca073439a87330e821e8c3f08af70ffe1dac2eb81ed062605dc00685ff18aa16a42d685af160e30ac57e4c6d89ae0fca632c291039a31b457b85d718ca2c2462c876d8eda1e8c3ff85ff0b5a3332632cc6508ff0bec2f7847e98db319417d85f308fd319614881cd0e661f843b5874115ee3164629c6a516111d06632829185f62b1c66281cd15f61d0458485d305f60a442f98cc68e830a5c57c8ac718a60114021804115ee2bbc570828f0e81314e17d85ef05230a4423fc2fb052e2be456381cd00de01b406f801f18a62bf42178c6d08250a4617d829715f22b1c0e6873505221e8c01f8045008601043ff8af715de2b842f9828f08261d04648429185f60a5c57c81cd0e6a1ccc3d187e10ffe1dac23f806505222c242e98c0518aa2bdc582c5f308250a460e685ef179a31542e885d7160a0a4457b447f8e661f843b587350f461ffc17d81cd15de31f457b80670be611fc2098c9199222c2263ec5d718fd11fe65e82fa84bb185412e42fb95fe31f457b82fb08fd333e079806a85f72bfc17d81cd0e6a1e8c3ff86f1199b1ac45834c7d95fe0bec632c297040e2be2614c20715ed0a46148874088ff2b1c02381cd0baa0a5c57c806f00da005c00f801b18a62bf457484e708fe1fd440f87651852333c0f58ae104ee324a17dc1cd0bee08b456382fb00c631f43d1873518c932c6070806a98cb011c6324c7d839a1754658474180c60cec60b42fb839a17dc1168ac7008e2bbc666806f00da005c001801f0036314c57e8ae905f61d045848c5118ce11fa3a0cac7008e0a5c57c85f10e82333c0fe828f052231f2667c0df052e2be40e68c6d98da03b23a0c0df062607bc23f87f5103e1d040ae81a3017a0364570447f839a17546188c6b0b5211fc5814ccd958e2bbc0e680470e6a1e8c3dd87ff18a22c2461885ad19971a6c5834bb58ffe206c5da4cc98e6a1d1462e4cc7988e2bda632c06f18ca01b265ec5ef1979331601f8045170e2bda661c69f16153306032840e997f07340338c6f15ee) (q (ReplayFast.packedGroup 6 0xac199807a96bb00a42d885fd0fee2dfc5cf83f103aa11741228c4a8667020c0848055082e10e42228b2b16522b1c584833316252b1e2d78ac696af11ec2604b4b8526035a5a4c215161a2d1e2d885fe96732c84585c293192513ce01587ff15b9122e01483f303ae133c2794485890a14bc2454a1f8c962c243068013143d001e2f080530c962f5c584860d081601f40ac8006961317840298b078c96325c0f54b038b5e328c4084aff853617b40fe417382521d140b944e387960d0226ec4e309b90576090815c84bf097c042c6150109090612085a695fb13b42004afb8b4218ba042c08504852be61e283e695ef118c5e943398aaa0ce2577c371033d0cbe197817695d3013c63e4ae187a6160c59f4ad9862609d2563c7f51861288e3fe8600944316bc13a4a1f862605da408c023102128762dc83f29433139c1ff48ed834a224a44cc39f0339221e16a81328c0715840cd46018c061644300487f8afa06ba434c4ed168d216602d840e9067160c0da482788b2022a410ca19143614ea40fc46507e111ce04384730c2d20760258cb89037175c0f548178b5e17f2209c5eb08252056143894890271fd42fd481188ca2f4a330c6090d461ab433085a69013026c00a48078afa2cfa402c71507d11ffe23280230b5e2dcc5e947f180ae01ea3f5c5ab0bf51fa647688990372221a3f0c8890fbf071c47747dd8bca104a060c0c10e3d1f6e2eb8c468fb3011462147d78846313a3eac18316951f3e2eb860085d3175c1744639830a18e23dfc045175d1ef61cb8c348f73010465c47b7863e30e239ec0450e791ed60228b108f63014c63845b380a616ca3d7c6bd17891eae2b08b5c8dab1af436a419382fa064a0d3c17f034d1e8e1e78b568dcf1afc37346ed8d7e1bb2374c6bf0dd11b9635f86e48da31af436846d38d7a1b4a375c6bf0dd5049e3d581268eab1eac3aa474d8f561d323cfc7eb0fd11e763f587be8e6b1e8c39a47218fc21c823cdc7e10f71020640380808f33201c3de4655903a19523c5c81d0f151cde41387368e33209c38c473b90661cea3cbc805102d1d6640a87588e73208439c42d1903e0b42003c81f000d195640486548a571f7c29547858fb214aa3c0c7db0a551cee3ea852a8e6f1f5c295436b8f3a0daa38cc79b06d50b463c282d0824f1cec09340818e6e0202003c719000d1c8639080068e87060c43447338bd61032306c0530c1916de2db8c228deb15ec61b43eb8d860faa379c3c316bd1bbe0328b9c8dbf01945cc46db83062ce2099c1870265198636386608db31b1437746d78d8a1bca26ac6c50de906660c181988337060c0cd41a183060682268c6c30db5101e36186d886731b0c36b41af830a06ba0dac185036906b60c281ac856b1b0c36f42b187322d22148c5ef179907363628bc682f3019c5c2413988f60ff2001c2b10a36000a03ac16f03de0362001c0030e862bfc09c805315ee08340268ae10e66015c0bc80750206073414882b502521d145c642b595b2000c3a18aff0272014c57b820d04121ccc50f8ae9031a327443f836d03310a46001874315fe04e40298af7041a05e403a81cd04120134570810315b21ccc19c8c9c839b1d0c57f80030e66015c0e6841b15fa0a4427383fb17ce17140a6417980061d0c57f813900a62bdc1068afb04122be43998057039a01ec018802d00562bf420d83d702f10ac6001874315fe04e40298af7041a08240268ae10e66015c158807900ea040c56c82b502ee05d409481a90522327215ac74315fe04e40268ae100060ac40818ad900ea01e40298af7041208343998339193a1d0c57f840702710ac63a18aff0272014c57b800304122be41068afb0e66013457083d7039a175402b879900f6105c268844918622bf43fc87fb16ea2054402845d0f021e5c26a81770026035c13b82b5056203e41228c4b15b113563a18aff0272014c57b800304122be410684d515f51e66005800d01ae07bc0bb429185221d0e3a180030e661db602b87658a16103a3a2c0c500291d0e21e800284eb175c14b81ec84df09bc1b882748e671d14001873300b22bbc028874315fd1d16001873300b204e43a1c5f3087a1042399caef15ee000c0278139039a175c1a28b09064e1cca3a0c4f1081d1cce2688c57188119ae02d85f98bd610422f3c05b171d0d1621e85090689065e2ea8197175a30c22ccc5c50f6113ee2f6864489e70b7c0a844d1800607342d685af160e317c57e41978eca1ed40f6840b032b0c4c2788176827304e457f8003032a105c0e6841b15fa139c5df8be70b8a13445778b030b36317c58384fb0baa065c57b84f315f61ad43528b0b16121b3427a83270ca2058c342811f10262ecc41082df0cd513ce0e685d5032a105c20d8afd09ce2efc0018c5f160e2f9c2cd85c5032e2bdc2688aef09f6315c63e44d1805a015c0a6807a832f13ec001802d039a016403d820d0412037c57d8af90bf61fd43fc87fb103e205440288110f021e5c0a68aef0f3209dc0fe831318b60d4458483d919850536094814d002a02b42b08459090d06560ca8af7032e134457d419789f6000c0e685d50bfe1fd440f876518fa2bbc02b81290bcd0656001820d0006166457d84f315de000c02c84fb039a175451182a70bfe1fdc3fa87f90ff6208440f8815100a1ebc3da87810f2e) (ReplayFast.packedGroup 6 0x2eea132c077164212ec010805916260154572829710390086003802b00422ebc03d40218976001c2258449165e2ca428182650fea2c4c3258053091e07ac57282770206307a003c211164a01dc5908add089a2bd410c8225041a2c345988b13049a00842eb804f17761d6c3258b1115ca01543738417087a01e40038b2a8dcf0844592820d162601dc590844d15ea013c1128b310bae08645868add004209345dd875b0c962c44572805503d609fc5998277173e1fdc25d85f91656140c597810b046e01ea281c41f0bf9114e35b8b30889b2b741088b2500ee2c8410c8225041a2c345988b130b6209342eb85e70eb61d7c5cf864b17ea1fdc40e8ae5089a2cbc07d85fd0566105c20f827f16562ccc2858732889b112c08586e708271bbc595430d834a2492132c4250ffe114a108c21116260c34598844d0826178413244138826140a2f3c021049a0752209c5e7161a16ec2de84128bcf0c3410e8b308a070c3459882111626140c57a83330ece2e7c2f3821d1619179e1868b310bce2ca462f8447166a2bb41778bce8bcf0c34598802903ae0bb43568b348a070c34598807716420844589843b1656014c2818ae516221d9c5cf85e716520874586888f00522bb40eb802d02520b7c176815109d22cd2447c02705d6075a2f3c30d1662317c2238b3515da08741778bcf1619140e1868b3108762cac22680771642084458986e70bce317c223850307ae2cd4576876105de2e72373c05300ae01dc590807b0016005c017802b161a2b7412681d5160e1d6a2f3cb29089a040c0858add090a2cbc232841912f1140e02b830d166211340188c5f088e01ec59a8aed043a040c1778b7516190cce0278c7e861b01dc59082111626175c1868b2b00b610f425d85fb0fea192c199804f0eda2bd225dc5af0b5a104e5948c5f16690cce2eb81eb04fe0cca186c2111626175c029830d1652317c2248b350b5a12ec20f8b2f0a06315c209450380ee2c8406f8bb489770c345948c5f166a16b422482111626014c2eb8077164217fc13a87f50ff20c74325875915ea104c40e81eb00ae065c06f8ae504ee004c094810301ba2bb456e81a3031a0c5e1eb81ca861b084458980530bae2a8455285af083630c413a831d15ea0c5c02b819702522bb2108c21116620c3420b843d089611245958b2f16522c0c229cadd0baa123c5728b5d111d0c361088b31061a2a845528203161a16c425d82ed05d62cd45768c5f005a13a459481510052047c0948af50bce175420d805118621fdc3fa8b7f0e3e2f5c1f883f308a6102c2a384c30ada13643e48784897708445988203161a16c402c84bb0a062bb225dc203161a084459885b100b22f445cf87f7097617ec2ea86e68977173c2fd430d861a12ec3568b3089770c3462f8b2905be12ec447c203161918e61eb8352897716bc02c8bad097618e2186c2df00b20d2459a8203161a0c342dd8211166212ec281c5030c732e3c595450380b22c3403b8b2104222cc425d843f005a2a9c5518bad1652139c5f383fb0b362f1420f8b2f0222042c25b846f08ee2b741378ae50a4a140c1268af50c7206944474bc598621fdc5cf81d700422ebc56e4bad8052106c5d681d68977105c21e844916562ca4618802909761fda5dac10b15ca0f5c5634baf820604442798ae4975b2e7c3fb8c309743124c1994b9d974e0d4a5ccc2eb17a22e165d88352958f012c13e85d71935179e2f38b2a91b311ec5974815965e2ca42df81388dcf1044595464d98221b9a03bc077158d10ce2798b2a88272e1463e805715e90cce2fc8b3284cb0994595407780ee2bb4111821f042a2cc45928b0d0bae16c45e8814d973e1fdc2fd407780ee2b9401683331656016c21e843f022a043c1118209043e08545978add16622c4c5928b0d009616c40108413084a2ca443484e7166a0fec176814d03ae193457a441386662cac02d843d04122c4c21f82c100ee2b9440a8b330826142c2198af4866701dc57288d906652d262238b28866700b41048b13169210fc10f805704460854592834315ea2cc458685b30b621d9c5cf8333083e106c5978b2910d2139c59a83fb05da11ec5bac1d700422b725a4c44b165e01dc2478ae491b30454279c48f165d12ee5cf81d68867055c104821f00f22c4c1a18b2506670c7446c4077821201541118209043e2cc45898b2516ea10cc59480770666109420d8b2f165610fc576840f0dde13c421ccbcb15e90cce03b843316520854586822316620ccc56e80210b622dd410f8b25021210e4279802d165e2bb45e8876317420fc422e84ba80ef10cc594841700ee10e2219c215161a088c59885b116ea087c59282091626042402a8b99082e10cc5958b4900a609d43fa831d16122bd400981968c9b193463e4b9980aa04245c2c03100f51cfe39f876096eb175c563c209162510e6084805500f6088c1048b3116260ccc56385d715ba004c5a487f70fea2dfc5848811165610e45974ac786662b741048b130bae2b1c597881116fe1fdc5a44b5f89d20542563c10906662b741048215161a00842d88b1300aa01ec21c8b2b00a62b1c003819715e9288618e8a2086670424015808306662cbc104821516262c342eb8b5f165210945ae4b5f80aa2d7c20b807a96bf16c42eb80550bfa1fd45848b2b086601ea199c10900aa)))) (q (q (ReplayFast.packedGroup 6 0x1cac3258106827b08dc5988007159a10ac59784230825047e0108add000e2b3425d8019008601a40038acd046e2cc42148b2908462cac2158b2f082e008456e8019154e2a8c396872b173e192c0eb8107023e04f401b846f0822166c2d08c00827b11dc27083f9177e172457682f11669041e11b8b311666019c0308106823f001c56682371662108c2ca8b2a820f2c4c2498ae4806f141427f853a804308dc5988007159a008420b842b084610a45978b2b165200dc23d849917460fec2d4859b0b922c3426784e70dbe2cd400e8aed15ea0bc4090813d03ad00865998237166217440038acd00422c342d88107008a2c4c08f82071642321c2fe411f800e08dc0108231000e2b34083804115ca0114589803f051e324a083c2371662008458685b1020e2ccc2e88007089a2b3206ac50b09d501de07f8b2e8043041c0038acd01aa2b94020806d01aa2b940108b2b166608dc59885d106ee1ff440b85fd165216a424c807681ab00d40838021165608dc5988007159a020c0308015023e2dd406a81a3170e01b4395864b051a110c278816902be2bd25c3c007159a010c0228af5162605a45c34b75966608dc5988007159a037c0378b7386ee1ff45db444380c2035c20a82770be6110a5aec0e700d5124e143881a820f041c0108b2b000e2b3400f8b29003a2c342e68499165e2ccc2498ae50106018406b827716ba2ccc11b8bb716612d760038acd003e2ca4000823716621fd4325881b162617cc2178410820f2ccc11b8b31000e2b3400f8b29003a2c3400d8aed002e174406f8107166a20562d685fd0d5f1ff41bb806e893310b409c41078b9a13b41828401015e078a010cb330042126c2468ae5020e2cba010c007159a011c5998237166217440108017006e2ca42d7844d989a17f2221c81b162500865998021000e2b3440a8b2f08862ccc0038acd008e08dc59885d10d5e126424a840b102a2cbc0468aa1154a2d74036872d16fe2e7c2268b2908f602dc60e824507522eec0ce8b0d0aba17342004b5d966608dc59885d1000e2b3402386af0816126424a8815165e02345508aa516ba2dd459485af16e611325bac44110d111362d7844c96bb2ccc0038acd008e08dc59885d10d5e126424a840b102a08dc5988b350b5a2cbc0468aa1154a2d743fb8b7f089a2ca423d844109ce2efa5aec23716622cd42d68cb316651abe40a8b2f000e2b3402387bb0e6a01b40038acd0887007400f8b0d165210c62e68441027108de0038acd046e2c8407e823716422ccc0038acd08622cac02384430422107456e8b290032111c57686e70e5a1cac5cf864b124a2c4c1028b0d049a179c0e885bb05d61aba373c007159a2b7400c806888872ccc2188b2b0bb2001c5668047046e2c843738b290b7e2d74589827f091a07ac597876b08860ddc09c806b00322b725aec6e716522ccc2188b2b000e2b340238237040a2d742468b2e96bb16fc221813915ba2c840038acd161a0074035872d173e09342f381d10b76083c59a8b2505d62bb43c0c03b10d104e601b81388dcf2ccc2188b2b0bb2001c5668047046e2c845508aa5003e01ac24a8499091a1cb43958b7f173e192c5eb892508162c4c1028b0d0b7a179c226c3f307e2151c261846d0f321e02218cb330862113459780610dcd2c0e2788414924b176c631443195ca001c5668431103f007c00d8b29088e2bb2218c43116651cfe176881e8863124c24d84310e7e2cba3eec00700d22b32218c007159a08dc59080e900822ccc24d8b2b1736019c0348b130e56176c32587b4846f2ccc0038acd16ea2d7456e8019042e08841058b0d164a2c4c2ed8431046e2b940708287191207aa21cc065173508de20b8007159a08dc59580610fba11342788b2f084e2ca4223843b08722bb211bc417000e2b3400c8b75084210745978b29021a16fc2238aed05d612ec034872d0e562e7c32581d703d60ccc2dd827715ea2cd402e84e5046e0ffa218cb3304162c4c1108b25000e2b345ae8add00322dd42188b2f124a2b9408680f31666176c0038acd00d62fec3958af50c9607ac13b863f01b221cc0d581a90ded11362f2844c924b176c00c80e1124910c6599820b1626085c5868007159a2d7456e801908622c0c2468b8e903f16ec0eb4431882e001c5668b5d15ba00645ba8b3301ee01ac3968b7f103e10c4594481f8b7a207a357cb350d5e2c92218c431091a2caa5c7cb2b15ca17941884b75800e2b34022820b16251cfe21b8b2a827b1cfc09e4b5d9666082c58985db000e2b340228217161a08845928b7503d60ccc13b828715ea2d745724b75800e2b3400e876b06ee01b4034841704222dd45954211800e2b34108841d006e2ca25bac007159a179418880e715c92d7602e8c92960f2eac0e84b038bb601140758925850e01ac5fc81ea902b123459946e7891a320459544bb800e03cc566444d886e0c4214bc43b15e909966368b34844b1adc5924211800e2b3420b8421083a205203bc493165d008624d8ae4800f001c01580211656016c21e807b0222040c5978ba115c900861088b250042175403b402184222c940108077844a2cc2010c007005608445928077164212ec010800f00b201545898ae5103a1d9c3258b9f0fea140c597844b02220864586826508362ca423d83fb0172139c1228aed004a) (q (ReplayFast.packedGroup 6 0x1a43988ba70e5a203439c811315ba063403f8095012e091422e813708020d2c09f4123800e2b34576801b15ca010404c80df00d20ddc3fe826481332bb40038acd00922c9414c8b1300362b94020809907aa048c1578b2f01d601a4396872b16fe192c21c8b1116420644598822d07f22ca4408813d15b906460038acd0036010407580690e622e9c10b8191161910e65728007159a010414c8b1315da006c0248b25055e2cbc075806901822bd421bc5e102bb175c595843b16610306395828d0c961cb418e812103ce03040ae43f9800e2b34576801b00922c945728041055e2cbc07580690e622e9c3968b9f024602641ea8bd1026e2c32157c007159a2b9407383f916422bb4091809907aa001c5668049164a0a64589801b15ca0104034873106ee2e9c3fe81d1161a04dc59482171662175c132c429102d04de01e813706e507463988ba703230bac1a9413f899e04fa09ec72d173e2dfc0038acd003604f42d485c104ca10a4598413d806a1cc45d383d503c604de16f8352824702640918b2f07f20b145904123848a02641ea8aed000e2b3414c8b1300362b9402080eb00d21cbc5fa8123164209f41574123858a02665768007159a012459282991626006c57280410fba164409b8b2f01d601a4396872b173e192c58881eb03da2c8413b8283050a0c541668245013207445864099800e2b34576801b15ca010407580690e5a1ce45508aa5048a098456e807f0132025438f845f08ce064409187a1092214aa09bc7dd0b222bb40038acd00922c9414c8b1300362b9402083f9164204f403687d90e5a09dc39c8b9f059a09140e88b0d04c2076456e807f01c2025438f813710cd074617581d0827b0fe45908aed0fba001c5668049164a006c572813d166210e4396872b042e2e7c3258b0d086e0bac13b8b06827b105c2d485af0b6216b409e8b288fbb2bb40038acd00362b9402087dd01ce01a23eec29916261f7459885d715da001c5668049164a006c57280410e560ddc32587fd18fa2bd440087d71655200601085eb00ca31e42ff47dd90022cbc1fc8b2115da001c5668049164a006c57284390e5a1cac5cf864b166609dc21b4439800e2b3402080e70fb910de14c8b13000e2b345728041086e07aa1fccaed000e2b340248b2505322c4c00d8ae5008203a413e83f900d22cc4395864b162210de0f385e1063a2cac57a8437087120060038acd15da006c14c8b1300922c94572804101d601a4395864b10022cc45ab8b2104fa2c440f385e1063a0a5e14b8b2a96af012459282991626001c5668aed00362b9402080eb00d21cac325872d173e20045988b3304ee079c18e8af5091e10ec5954b33859a085c12281d5161920060038acd15da006c14c8b1315ca0104075806906ee1ff42eb842b0bfd01260248aec8eaf0c5c5724049800e2b3457280e7009117462208b5680931adc59883f916420a6458985d7000e2b3400d8ae500820124035847786ee1ff42ff85b104262c3208fc5cd023d01260038acd0036010401084170856108c5978b2b0bd61b7c2068af509e20484034872b051a01221fcc2991626001c566801b15ca01040748c8910390c5e00380e715990a6623b8b31044a11dc5988007159a2b941fc8b2101d201044008b0d003a1f74396872f173e1d6439f8b3505322bd42e882df05d62bb42748317029d122e2de848a853320045868ae5004217b41fc8b2108ee2cc42e882eb15da04a40318007159a007402080e90fba1cb45cf873f166a1cc45d386a7166e1d5c18981fd171a05dc14c8a198b022cfa400c477040a2cc218bc18b034a0c5a32dc65b05b917460038acd003a03a402080690e5a2e7c39f8b350e622e9c3538b3707b20d4a279c731174e3212132c265111e2c32132c5a90b9a172c1328b28889b00842f68007089a2b3223bc5d1165200842f684f31656019c63c8007159a007c572804107f22c8407484768c33129c48745d189e62cac0038acd15ca0fe459080e9008200842f6806718f2001c5668477000e2b3400b801d00362c3457685cd0b2b10bc50c44f3800e2b341fc8b2115ca03a42ca84f3165104f6586813d166916562ea8007159a108c1fc8b2115ca03a4020801f00d60ddc3fe881689e7001c5668041020e2c3401e85cd0b2a13cc1ff4595800e2b3427284e7166a2bb4282c5ad00361f5a279c44109e513fe2d885e689d7173401e840089c3021c30b44bb88de01ba23bc06b08df0ddc51141078baa108c00e85b1020d090e30c824288870f3406d43f987f2082c59843f9804217b45728007159a0fe4221844d882e108c4008b2a8887001c566804103fe2c3400e8b5c8823007c03643f987f207fc58643f9804217b42d882371656019c20a851b082108de1bb87fd000e2b342118c3082bf00640208cb0806f04a417e81508043057c1fc8af5006e008456e8b33046e2cc42e88007159a110c01f8045008e2c4c595844d165e1ffc594850b085e2c12226c5f30dbd110e01b8007159a008456e84138032333a1fcc037000e2b340108add0032010c036815f806e2ccc11b8b73166104f6272811f807a0ffa083cc2500d500de11b8b31027a2bd401b8b0d0b62047a01bc007159a04f457a804300422b7420b8237166210ac5978423165610a459484bb00322a9c5518ba308de11dc01b8069081e) (ReplayFast.packedGroup 6 0x8845858b13164a2b7430681eb05c2092418c819081bb00840248237027a2cac0e5872b0c960a5c3968b9f16fe05ec576812900ba07440c7812305f601dc03a8007159a2a9c551810715ba020c01980dd035608442458b28842300cc2df8473053107460bd8aed024608dc2de85bb16521e0459a41cb831e0bec0e8418f82f62bb40108049046e04f45958075000e2b3420e8b4882f7048c17d80750d661adc3568b37164a2cd4175873f0ec22e9c1ed8352824700840248237027a2cac03b8075000e2b34586821b042e2c94590831715da048c1088add01ea1b9c39886b30d5a2e9c59b8b3507b20bbc1a9412380ea2c3410d8b25000e2b3418b8aed0042012411b813d1656081458985e1042e2c8417d807715422a9409187d90e561cbc13b827904f6192c5eb875917ea18342d9840b06260c5457a84f102f6068c07e83d7039606340c7836b0ee6096415b43178042012411b813d165601d41028b130bc2086c59282fb00ee001c566831716521074091872b0c962f5c30685b308160c4c57a84f1068701745d44317888e01d217dc075000e207c56642af80ba2d0214cc2fb07fd0a5e03b8049004209dc14d8b1304cb17840f542378c1601d20e8c0770245057614d822b01b603741e68c74820f179c07a875c80ef01d40038acd0086011c14b4075809200840038acd1662041c5868077007e010c022804715ea2c4c59582010bda0a6c0ff844d02f22c945908313082a01d406f84f300dd01de03b8b2b166200842f5804900c231e40038acd02ba2bb400d846f04c9057603b8b2b004217ac024806118f2001c566815d15ba00640e8837704c907465988077165600842f5804900c231e4511415d8042012409e815d085e2ca20aec107161a00e40248061010600540948af500422cc42f58c79000e2b3400f846f02b9025609582dc80ef2cc40038acd0baa108c0e88017003e006c00c8b2915da2b7404a8b31000e2b342118107161a1ff41bb8076812b041c58685cd16620c6c59a830509da13ac0f180b5029d01de04a807700dd08ae02f8afe83a32cc40038acd0846048c1bb87fd000e0744566417b80ba32ac0bd41d188461802091c00700da2b32083cb31009202ec010863b000e2b345508aa5039e00740918b2b008e108c083805f162608ac153806d0b620074396872b173e192c5dd81d710360e3c11a81d0820f2cc40918b2b020e2b740038acd084608942d88236851b007407a875d09fd041e0038acd02462cac02381cf166201240108083161608ac14d80d701be041a132c04900c200842f5841502ba0992142caff053605bc06e415d8042012409e8007159a010c0ae806a84cb142c57a422581e601ba091c0490042018409141d18bae011440d81ed059e0ed40c8c28b0ef20daa0aec15d086a2cba0aec04900c200840038acd01ee040459c8adc82a701ac1bb87fd186104fe2bd86d6827b01842fc41238bd617e428d84148183135c50e4097803e1f5a04ac007159a0ddc036801f00322ca42188adc80ff175c2ff4049812a001c5668ae5008201fc594801f0eae01ac1bb87fd012e012440b8b3080931adc024409780920a6458985d708a5012604a8007159a2b94020807f1652007c3ab806b0e56192c14c8b1300920c4c1a181ed0c1a0572024c0c10246025c59f8097009204a404a8007159a2b94020807f1652007c3ab806b0e56192c14c8b130042160c2c0817700ca2cac2f08137989207aa091cb2505322c4c57a831d01822b940d688ec81832c9404a8007159a2b94020807f1652007c3ab806b0e56192c14c8b130042030409b8af5063a06940f3889304ee048a09bc0c100422f2404b412387a6036a060c0210792110a04cc4f10819025e0248129012a001c5668ae5008201fc594801f0eae01ac3958bd705322c4c0b8817500ca13c459585e1081502565728007159a039c0108007159a01fc59484291662178c20e8b2b082e1034278843b15ea0a645898ae500820254395828d034a059418e8224812b01fc5948007159a007c572804100d101fe02482991626001c5668ae500822a84552807f15ba111c2738b31012a2c3400e8097062e01ac20b842b11b22efa04bc5b1003a175c020872d0e562e7c3258bbb03ae1ee440d81ed059e0e3c14182850f061dbc12b4095809200ec273807f15ba2b942e684eb0b2a11ec219407f812a2cc4024803b013221a459a85ad05322c4c2eb8007159a2b94070807f0082008427383ff07f6166c2ce85cd08ba2c3404b8767180607aa04bc007159a006439c8b9f012e075c0c582df029d026614c8b13000e2b3404a8b310bae2b9420b815f0e56192c02081ed06ee1ff406080991649044e2d18ca481830a6458985d7009200ec18e8af50bfe04a42d485b10b5a2c3459a830509da078c2758b3b02a5026614c8b13000e2b3457280951662175c0af872b0c961ed423b8b20812b111c024c2991626001c5668ae500822bb400d8049164a026406f806901822bd421b82991626001c5668049164a2bb400d8ae50082026406f80690e56192c5888b21012a2cc43968b9f042e2c3439f8b3503a21a9c1ed8b36812b001c5668ae515da0124592829916260264020801b01be01a4395864b03da2c44590872d173e2f44586812316520254597842b08dd02562e6803d000e2b3400d804101be))) (q (ReplayFast.packedGroup 6 0x9e62b98278895b1b2411e8384816b02d45a5449f893e101429484fc893f12b4202849e96e703445b94091889a048c04846eb828a1baa59ccb3f01062ce25c3c5650a752df60a08145002902462a6861f01212dd63ae81b086fb0df41b8830896e7033c00a4b6983622d540bb47238e4603025aec69f16692d5e16a8014969715840d041498ac20e940a487ab033a1e8c0768b49828200525a0c19d1682067a120c24107092d0601980b885af0b5c1c24b3983622cfc02e80d6966f004c0bb48ed95ea23b40e64b358b060f4c37b4b0d8c86169a221c55d1619024604884a908852cce1e5838496631dcc3174b2f874a05220fdc5a70d1207ec19f46898d121a4c2d344e385a6138a595c3a5033909661db82589653175c635428580c60a12592c5bd1759140e2ea85028fff10943ff40ed801603b257ec3c515f92c462b38b528fbb16b43ee4ac58b762b123abc4a70ead1ce62b987388ec307243b047bd80361ef2133c3ab04cd1b060868b4a89270114249432f825e0cba0c0c04b1621049e0c081268cab1b0432a41d587720752132c05304c9029e2a480a688ab0e8422a40c1804e0302083c3a9020d05262ae81488b2b00ec2ca4b2180a23142576c3c5100d1eae0c187aa8f4706143d1465b8b8e2bb217cc2f90cb52b362e48acc89930e8426446a78ac61a9a582c06716090dce01e83729627067c3bd80b8961b06740cf808317152c2e0a381a0960f07bc61641d58ade075257fc57b079a1b5a57ec2c907cd2bd62c183d30dad2bc622885470a5518b62b0819e87d718b41f546878d161a1a419c3d310652bb601a826903c52b96033842f0a122c123a9c56d09861d4c27c4add803a16c43eb465b8256196a40dc04510352b3601d8afc9593015c5d446458bd61912562c2f103ad2b0e109830a954f0c7413a4aa5868205e24a9c3d912a521d60e381c110e92a8e0dd887c911f16f444746af8d5e32d2550c5af07e110b6216847988f22e8a50ec03302311e563588a1c8e471c8c3ca418d831a2462511cbdf17c5287635a84d091db17a432444eb9746148427548d9808a01aa2a8c55107321b4a464c4ff0efe0aca3e8c27f17de2492222c5c5006211143e848938e220f9a434c66f09a1219e17588c8905b218c43682a910bd1d6601c8758903f10d447a480d8376226a402c047081520063088bfc8c67168431947dd8ba617fa3e9c5c508821f4623c83fc8f8f010c03547bd808601a23dcc41b18611ed62f58ba482a7011c2d5842302a51ebe235842907e11e761f88bf700d51dfe5cf877e8ef72dbc01985a48ec3071c41f475d82d205b400a4759860a15fa3abc54108851ce611a80bf0e7105be1e5858102de06c23a9c49f0e4e1f4239cc2ab0e3f0ef431f8b428ddb0f2c0b581ac8dd702cc0d046758aba1c3c33a86a68dcf0e9404680748d5b184c22d46a7875a1342280c5010a75114e2b184528b4b158c2d2462f87120aa4317457f8b96078a152c68d0afe1b5a150c2a506f20a8232ec541064a1eba317c23504ad182e261873a8bcf0f4426a45bf815a2dba2d2c3ad0339167e056819a8b3b1e643a844c98aaa1322279c23505561ef2276c66705e511ce2bb83bf0d0211ca21cc439105111561e3870707c90a2e1e182c307c10576145815d09410e561ca81cf0cce1d34417845489931c4c5c04491825a1974266448b8cbe025223bc39b07c911ce0ad86ed0ea6069a237c70d195111b61b083e483230d940c84467826a066222fc0ad16f9115630f854d0da9114e1d68b80889b15343d743698ee21e241b444478cce092a221c45108d90da612b836905e510ee387823680e3170c03844398f9213620fcc1f9185910de1d986e8814f0e4c33386d0813b029c04e801487ff17141ff443387561c3c2aa84d0882b303c374424b8726092c36843f987520fe2200c4c902650fe62ab8106864715d4191426796de158c1338b80878302ac5b7436b81560662194c451094103762cf80dc864b20b43cf85888647030c0d3431984fa0ca218bc3c106b60f8217dcc3304a9084635f8681059e084214cc3c106b60f9214bc3a1041d06ae1e781aa84f715cc228824684f318fc37542598aea056c2028b95034d092e5b482f2848f1bac3e284a0829305240ce42378cee1342110c67509a1084660886ec841f0b0c1e183e68417155c44c41d58d021ba20e8c51f1209073e1c785470126072e09d819283570334403419185960fa20c7c2cb0e2a304a0bdc0cd054505763bd87c682b31f4c41d41238f3a20b2083c0ab033d03762d2862e81030d6c40240778aae200a03ac557033d0126024807500a60144561407580922b240278ac48093010c022804715e10086094803316bd001e010804900ea08dc09e8b2b000e1784589820b041e2c8406e815c800f07440c7812305f600840248237027a2cac03b80750176001c5668aa1154a05ec57a81911642041c0ae820f162601b4396872b173e192c5eb81d50c1a102c1258247064a0c8c0ac836b0e3e1154040415d8092001c5668077031e0bec0e8812315ea0644590810715ba020c0e78021044e017c0ae41918042012411b813d165601d4105822103962c4c592872b0c9616ca0bdc1d102460bec0108049046e04f4595807700ea02ec31d8aa1154a01740e5872d0e562e7c32581d503ae03741c78b210416) (q (ReplayFast.packedGroup 6 0x1b241c0837b0d8a01345b3829e809b30945198c1f06ea0dec1f088f5009a272c03c80d907ae05bc29a837b167226c407c840910d53096519804d1396307c1ba853506f60f841eb88e500f2034c611c84b01f22ce44d847fb8406085410c8521171a18043fd8ba70eda307c1bd83750d8a0f841eb8c23147e0d4447288f30d02146c4754c2380a62a0c18f8350983f29640298a2e982f28d40298a78982317ac3274b8d8c9628b45218ae913fe2e34529831f0c1a291c3b6c43d0ed92e363258a4315d227fc32586c5068a143452382650c1a09dc1898507149e126c24689cd1492042c49f4521842a08743fa85210c02292a290c7f504320854101821d06f60dfc3008a5d146e148433e831f067e29741ba837b07c221861eb88d68fe71b243638b030b4e29b42e580c1152d148610e8203042a08643fa86010fe629ec54c8c1110c217a458185210f5921861c0837b053e2a5424d848d13ae2a1c02a810b01ae020c4de8a5d06ea0dec1f080f907ae21823d6c6c91719148610e820304321fd43008a6d146e1eb43f98a7b0bc2014c60881eb0ed61e6c5d684f1153229743be802f0d8e0dec362837f0b36172c0ef8697152e0cf4060805713e204a40a8869f0a422a6c03d80df18f5304610e8a99040628dc36486c504ee09fc54a8c0f8bd2193a581c6c90d8e17342d347f3843a1fcc1a28a988fe708741018215043228dc52e86c90d8e0dec362837f0cfa177c18f833f1272169c2d485c70b962a4c54b86510fe62a545818c0b84ee193a581ca37063e177c02d81e90ed21e5c58186848fe709fc30787f2927328dc18f838106f617ac14f8a9504fe10f449c4c0398d60c6c54f4c018baa175c5194bff94be111452d4bfb8c96207451d849b14652fe653d8a6d083a267a5fbc5af0b5a29ca57ec3a115f91dfe3bf82b6886f1bfc21b4bf390e2187c43747b98b5e1ee25f7c39f03311c8e177872297c7175c5f94a1d805a287221dc3a70aaa10ea5f0c57d078a06c22dac01f0b6a0fca5a7c3a3169e12b4324494d89ae25325e7c019195d2eb62f08bfe812723f4456809311112bce0ad8af297571c3c3534afd8e261342562c3a10e260f9a15ac67705692af63888bce89530f445bb4439814e199c21c40ed830603b2203c3ab080d0ede1db84a884f30ef413c4ab9804a2b1250fc39d15f9065e0298196927f017450f4369871e0da2108c3b9042105ce02e81728cc31814330416380a6058a1d7c3b307620ebc49f40f189ca0c2a071c0e501d2038c0788abc81f7040407d8ab8974717cc2d34b4d8f4e0f7a15ac3a705692cde009800d01712cce2b182b4811302241c2483f8b0a20fa589c18516652aee5be819c92db150429f896c9083158c5b78083162510562b5865c865b0ee420a832c907f1b7441f85850dba210241fc1bb107d21d61d28b5716fa0c2a054c0a900291d8643a8aa310ea225232bc5850ec2195c425497d80ba017c5d1465f874a060c5ab83848c5b02b4316462b803203d40a946278a86150429f897c8ae3161460588410382212a007c00f166d152e2ae8106895315c40ad81a680e31a9c038845284b7096c5614171859e2be2069c0d302e10cde1d68bac85bb0f4c31382a502ed096e57a839f17560f4c2c181b1066e2e8457081cd03061b1416e83850486096c0cc82a51751002e0058aba81a7004c00880d2880f18ac339840685bb04bc32f82dc872315cc05f84a883970e442a581ca8fdf1fbc0ea4b0b969a2f6a23bc15b06550d7e1af8476816b0ea405a46cf8aba0ea40588b0a84930e3c12482ed05c21b3a5e7c3a104410bce1c382f28fe71fcc0f44b07871a1b4a155c5ef17c1057611a82ab02b92be611a838f0e312b0e1cf8af8895318fc254435986ba2c1a17cc0db0be90b962d2877b02a1021622986a7075a1b0c0c183c517562dbc2d283e706b20be415f82c5010909563b8871905ca0952434c36507c90fae1d583ea8ab70eac43442db8d1e1bda0b2c2db067d05861e78185178e2e341c2400582ca00140b042218ab60882254c4510952128216cc2d906811e862f285a6852b0f34347870b0dad090e14a824286570ee4340832b03a91b3e3d0882f0d9d13b609d84ec846f0e9c11b4301874e0c041f2430f95860c3a586c64116192e3e5e48b8f01712f36185803906112f2600780090171209e4d286cd134107e611f80a3104d05ae0b581f88cf3171c318467185a619e433881fa978f1b246414adb82d6059c00a42d78d8e0b5a55dc00901ad0c0618086a68487022412140e581ca2aec07080eb15b52eb62b18453175a18440e64b498cee1c0c35346eb8ac20e943754b2b965e1eae1d281830ac21eac0768b4916552f16032817682bb0ef405f863f0ae612a4228815c96670b4c5994085810a0e120b8c05d02e12ed6385862686030c042d24baf84720ae413642478ae6091a5d6caf5039a17a40aa4bab878a0f92323c5ed0c8d2e8e169833c974306c402e8b3e973b0e8c0a280b103312b464118abf9062075255dcabf15a203dc57140e5957e2aec0728aca876b0c541da4b9b805601ea326c2f707090ed61da831f050619325cac05702ed2e3e0068176971b1b1c2d34b4b846208a402c8c168c4f1a3c57a44698a9a11a436942d585aa04a41834625871a1b422c9c6270b261892294c61b04ad13f631d867d1669) (ReplayFast.packedGroup 6 0x139c62f841f06660dd41bf830b0bd230041bd869f07c617ec3fa864b0efa290c5178a61183e24923bec77d145a279451e8a4105de254a3bec0530b6627fc4928a0a82673004099841b140628c452b8ae90c961fd434d821d97ee17ea099cc01043904862048161004e105c10c8215040604cc60081210efa087652c8a33140a29a410e8ae88f2716341f087168efb106c3c946659506106c53a41218a6a14dc289811f18be133c273812114ca28fc507816393f231cc559412186ea0dfc1858c0106f60cf43328a2f140229644f48a630242058a332cc010cca27f451989e5147a0c8427a82ef129d199618f8665141a278450285ad05de1944407860c8ccb2ba43b487970cca13d43b0ca8118e627b2332c31f0d862f2c4b1894f0d0a19944fb41338812058401384170432085410183750a6a0dec298813307c206c43be84250f2617345f28693033a016c3b0840f0a2a1fa23beca07149228d43be8a5a8f27280c5188a57148a1df6574831d07ae1e4a349c5cd0b2904ce02d8027082e00bc099807a843b192c2d788128267016c1bf837b043210240138417042a087401783810a720dd429886c30d8a14dc085811107c2067c04580150266216428b8519029e0c14224c7170d7110f63b087e88813009c20b8659042a080c10c802702c2105c01784090892047c3f8850d09ce10f2224c37506f60dfc286833f07c21a4c20d8a59148e28cc2248a828d270dd41bd83e106fe0cfc53a8a3114ae2914224c31f10c1102620b802f06f60dfc204833f15921fc40ba843d08921486290841f084a29a2290ca79083629aa224c53506f6042c59f443d9802105c017838106ea0dfc2e6811f07fa317c267830b03c602bc138861b088a10f420f8a8f06662ffc60b8a3513de2a3418f865103da0bbc407443d86ea0dfc185837b067e29645198a8313da2a0418f82ef12a1102620b802f07020dec3f8840914b2291c519843d0bd20a7c53f827f148e29641ba837b06fe1a7c34d869307c62a145408ac907b227b41858448887b037c5818a690d3e10945428a7907b2042c56389d28813300420b86c70d8a106c20f840916061a5c51883130d3618341998c5688131a4c2f4859b005e1fc406f838106ea0dfc564869b0616078c1228333081229145248445027209c2204cc010bf61fe45fa82b707ae28bc5308c1f0fa10cce2d585ad17ee2a342228a9e85670acc3be8bf50c961fe413285fb0b5a28f20b0c219042a080c10e838106ea0dec1bf8a5d146e292c0b08333087a0c4c18f8a99081217a414f8a9504fe143456489f10d3e1a6c1f18a9b152e0c2c1ec844985de24d2204c6c70d8a102221eca5d146e29ec3068769174e32145254333843a080c51b816114f6085410c8a5d141216cc18e8769174e292c6428a5c82c3085410e8a4b040628dc013841704321db40b0827f04fa2a5409e89d682c328dc52e8a09063a0dfc1bd833d082e0e04199813d053e0582199ca3714ba282418e837f06f60cf41c0829d02c3292c52e837506f60f841eb8936804f086410a8203043a0dec1bf85210c96009c52e8a3714960584504833314f60d1421e8a99067e24e45a84333804e0874290864b043229741018a37042a292c0b08a0917ae1b1402985e104ca18345d68925030209dc189844909e2141c54a41618d921b140278333063a24942e781e7009b302c54a40278a422f5c3258219042a080c1bd837f171a009c19e804d103a175c0b08a0113921fec507831f0c1a07a4502827f087a04f450547fb8d8a0d14502805304ca2eb4492827709e2141c50541618bae1b24362804f066631640f5892514c2299413b8c0e809b080c1bf837b0432009c19e82150a422e345eb83810d8e14d436289fd009a300451980511642102c51f84f10d2e17a414f8bfb1476272c2468a35021606c406c404d887a23d2013c2030c021fdc5bf80270b9e175c3fd8c00804f080c10a82190a422e3432586c70d8a0134013881d03da0c4c2248161089717bc288869682c32f5c325892503da0c4c22581eb04ee207429c86c706ea14d41bd85310d8a14dc40886970bd229fc4ec83e102c1204636486c509e2102c615444b8d8e1b1453085e90d2e13c4288840b14b111262908bd704321b142248a65139e1db452c8bad09e21a0449f807911ed1126290864b043208541ba837b180a27743b683e1150605861eb8bd7175a13c449f807911c9009e0268203042a08642908b8d0c021fdc5bf8bd70d920e041ba837b0d8a0dfc3b68a33081613c4224844b067e2b2401389e51606193c51880c102ea28f42e5816088971b243628b66889328cc517838106ea14d41bd829f17f628ec4e5848d146a0f8408583d718460362013c2031592279410c8a2f043a18043fb8c0916fe00bc51f85f5001e05d461280790892112c5188a35004e204457b8aa1136228e422e82690171309601786c50fe2309451885af004e0fcc26785250356036a612c11f18be133c51e85ad0ca20bbc33647fb86fe0dec1018219068a0cfc36486c71606169c51885cb147a03044f2850b159101363fd8b890ff6080c10a82190a422e3432586c90d8a01340298c25185209fc615cc0f14fd30a660f837506f60f841eb88b6984b0e04363837b0d8a09dc14f81e90bd221ae18984098a1a1a5a026c20304321fec10a8521171a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c3ed89a6816b2c0c2e6803d004e0dd41bf89a50b5a02e408f83fd09ce263418782ef06e6098405a818d131102e6029841708820ba44ce89a7091a17a44d140079606173c2e680270bee08bc04c86c90a720e0c29a837b0a621b141bf80071326266c15585eb067e269c4d1831f0432259c4d087eb0fea192c31f81e8800f009c2fb822f026e001c10c8a7c800f04dc04c80270bee08bc29a85cd0a621b2429c838305560dd41bf8693085e047c272830f06e6098c51c80b9000d04de00281370b56026458185cf1466065454182150fee177458185e914fe183c34d869f15022a14366862108ba13aa10acb030b9e1faa0cacc57191d02e64f9873d153d0266002809914ae02e452c813780ca142c217840e8173026452b8b030172181452e40b98132295c58185cf004e265c5178045000a17dc211822f0172296c30087f50ffa192c1bb81eb091e09dc4e7805d192626d400c80f700d502e621186c90d8604dc59480b914bd04de21180450d8a1fd43258bd703d6102c13b84f101b6298424d89cf021a24fa078c7f501c3192c09b4099945e009c4cb8005013229642f0841d01c208bc52e80f114c2126c24689cf14b6043440b805d083a178402287f50c962f5c584860d0816004c0ca40f18b5e009c4cb841d008a1b146248be281c3009c4cb809914b21074517838106f6085c2e08a430f5a181c2f1829f14c209fc4a440998d921b1c04c8a5d0b821e8204cca2f000a009c4cb8045013229942ef8429102e10a400f80450ffa0ddc03580ff0dde296a04cc6c90a721b1c1c185350a621b1414885110bde0aac20b86970b521824189827514b900160138215042e00144cb8a2f14ba175c04c8a6501c203c452b8817008a04ce3fe8377040503c60138997042e297407086c90a720e0c29a85310b9a2c0c15585e914b2298407887fd06ee12341128a5b086226d2078c027132e085c52e80e101e21a6c53140f18bae0c6a070c4290846295c52c85ef160502660138005132e28bc0228a01042a085c52e837506fe31643b5864b06ee1fd404c80e1082e10a42118a5714b21a4c1b980f1023d03863ee8a630eb2329c4f44099842a085c0028a5d145e280462c864b0fea175c13187eb14bd005e00c85ab0f5d001610a8217004e1b2436380170cfa04cc1a78a371412011418f85df191e1da43b58c3b06ee0384536801f00da105c5fc87bf05be102404c81db000a169a04cc57f03c62a5c2cd80990f6d1026004803913e21d045e540e1842e28dc647876b06ee1da461d831f0cfa2c0c00280d986e60b7c3df4005842e28dc02286c504c20ae416389bd00320894034841701c2275c17c80d900c2068c20784f100090d3e10a801706fe0dec19e834f0432174c0998045191e1dac32583770fea1fac3df82df0812080c537440984320dcc13089bf003203cc034434f93fa0c8446f42198d921b0c05c41638d921b143224133842e009c4cf8993131e316432587f5009e175c01387db0bf6105c2d785ad13322694272811e8173098c33c4017842a085c1bf837b067a009c36386c5002e02e402489a681731b1c36280b9147e01262f780488173011409985cf0bde2a645078ae90ed6192c1bb87f5040629d405c8417023e139c2728162840710a42084133808a1b2436386c51606169c2d48133040601245538a0e84071b1c362820282671b1c36281330407012454c41338d8e1b142148a750093142434b4017842a085c1bf837b067a009c36386c5002e2c0c024820302662fe434b8c0109e20864199c423085229a210cc0270432266a024c04908120ccc4cf899314422662199c409069e0cca204c6c70d8a28245078a051406300434b84f10816319c3dc434f863a0d3c2d98ae914f50d3e36386c50ed21dac61d837718ba01b4278801f0d2e29d2199ca37146628c404bc5af012d005e0138049042a085c2e78017146e264c5198a3f084617a451d833306ee1ff418d869b14790cce211822500da26c400f8a31091a10c451a40178b9e009c0248215042e005c2f48a99134e283c541842315d21dac32583770fea02e6112806d0636271400d8ab304c21d644fc4017804e012410a821706fe0dec19e86bb0bea005c18e898f130e28245028a0b0846126c4e483330fee1fd43fe8b7f17ae0ddc5d6856d091a1254503810d069e280c01e8225135e020c130847b01710d3e21185af003e0fcc1f884c316a6151c65d4219882e009c4cf898f08362f2c4cc898d09ce047a00bc5cf03da192c3fa8769174e1d9c2ee859b042e009c36486c30b26086413b82b90c62005c204899f0fd6268200bc5cf004e005c4cf8c6b1341005e2cd85cf0fb2005c1a745938b36009c53d8a7f069e0b7c5db899b082e2fb42148a7914d200f41b987d307fa1a7c34d824514fa11745428a810d9a164a10cc5cf03da192c3fa8217004e0862204c02708460d3c5fc82df06e5005e16f801703c50cce4c78a091416108c5db4219843224f420b86c512ce18fc3008a9484331b144b3837506f61b0c4b2895f0d3e086437e83e512b5086654d842313510856013822f0c0a009c11785c10f59080e4d38a83083a29d20b0c31f064e2802099c993146610745184121863a283a013c203042a086401381610812048420b834502662c0c08f8c5f09ce0ccc52c8a330ec22812199c3450266) (ReplayFast.packedGroup 6 0xfc454984cf08c62a1c3da87f303c200440a889f0806b1ec43528a98802f01145258b0306e600141228a7b0f622a642f487d11529001e000835d06c6086c51b8027133e084c525800714da007c01a801700960134032c0fd11b10136013899f008a1b24363872d0e562dfc3258925152a17ac2d387f30b5207844f880231919012e2138a870a161b7c5e2859b001a078a00bc0270002084c10d835d133e0d8c0038035146e011452586c90d8e09140ed85a70bd6005a01ac99f14da007c51b8a4b14f62fe42f0803513ae0604074876b06ee236201ac01f00ba03f446c872d0e562dfc5eb8bad09e22ea44f880c10d622a5a003ca37008a292c5818373048a001c2f48017952a03f43e84007946e001453d8245160600f40228a4b07020dd42fa8007137a09c407a86b50fa62a6c5438421179e1cbc5fa83dd056d001e0028a7b1606173c01e8431008a292c3628a870202108424789d700ba020c00a812913e2006c03580e10e5500161228b030b9a011452585eb152a00144de8499150e04043e84005960617ac54a8245008a292c07a87d08003009c1bd837f000a02640008017000e08bc51b8035067e2a640258a7b00ca00f405a807d009a27c205ac6c30d8a0b14217811f09ca147c2244065806a2a6418f85390a6229b4032826304c22a4c24489bd08d62582032c06515321b1c361807d13e21cf40268a97001a07740f0867b0a2e05da03ec1290a162f12026c73d0f7e2a5c16f857e809702640008007146e005c0028027045e00d454c8c8f0ed60ddc0228403009629b45fc84108097001c0008017000a0264013822f146e00d420186c5160617d402582b901b5012e06c8a98806b00d40264041891a2a1a01ac03514da0dd4361837f0082105c08f84e509ce1a7c54b89f1061e2a6c17786cd11a5010601a8a6d160617a454a8535008214c4364853907060aac53d86910d1201141ba837f0936275c34d804b13e20c3c00d837300da0b1c49f872a8097126c1a189d6806b1a6c01383ed009600d4026c2191525012e20b829117f100d654b85b900820dec361804b006a1a7c54d835f07b61b3447840358c362a5c1f685390a6214dc0f18039006a27c427789bd09120bbc26b846b12ad012e00f804504c226f42358b0107e1010602280270d8e1b142cd85c70b9607842e681df15262a5c536804b14f62fe42f0804110d607b2025ca6d152e011436486c70d8a0a4428884170d2e0c4c02081ed03ce176c02640418ece2dfc06085b513e2008e2678c20802f0004013899f000f170430287ac8003026400280270bee08bc0038017132626642eb85af0046266c02080010096262c2fd85d70fee2dfc013807d0dde267203ec0270ffe2f4c4c4845d006a09840828c1c8083009c011899b0bae1b1c36280410fea192c60281ed134e0c4c22540418b5e175c2fd4023804e1ee42d7841b00a60ba44d385d7130a055c35d86c50fee1fd43fe8b7f0c962f5c0f581ed081609dc189831509e215b428389a309361254246863d1316267440c805d1926043458484c5131201f4011872107e60fc42a38af10f0a049c0608654802f001c01385f7045e02640028017012e108c2ea8a31008229d405a8423008e175436287f50ffa192c5eb837703d607b42058277062613c42838a710936274402e8c93044a26da020cc8f17e202e200bc007004e17dc1178099000a005c5188a69008a0104647864b0fea02e421586ef14d502e62eb80b598d60864537404194d21b1c3628a75016a14442f782910b521a5c20b8ad8802f026400285af0852005c02080b916fe1fdc2ff807f18022e2451f40b9800a026400b8041085216bc64684cf01720ddc3fe85ff00fe165c51e80f10e46279205cc099002e10a409b80b9147a03044f241378b5e10a464684cf000a026400b8041017203c609480390d9214e41c185350a6228cc51f82ab03be0542020c4290b5e0dec1bf867d0ba60cfc2ff87f70fea2dfc3258c8f146628f403280c113ca142c5d44017885216bc00f86c90d8e1b0c2e580f10ba617fc3fb87f50ffa2dfc3258377191a0fc464784cf08ba19ec0ee81d90c6e28e400b806d00de26c402080df183a272a078c5cb085216bc36485390d8e0e0c29a8531026e169c15585cf0bfe1ff41bb80f0826f1a6c54140f1947e02e60228202816b1b2429c83830a6a14c453a82ab14d1001e00380b50846011c2e680270bee08bc04c86c70d8602e4078818d147a139433d8305026e27920c6cb030bd228fc2e786c50b5a0c6c32887f71812063408f8441146a123c4e5829301b5063626784e70cda0bbc4f240f188062c0c2fb85f514761a6c51e85ad091a28d421889b100321f5a05cc0b5000e2c0c01385f7045e001405c85e90a1a1a6c58185cf06ea0dfc078830f06e609841638195091a06320cacaad0a0a27d20c6c4230936063418d87f50ffa24fc1bb822513550636546844111e903c62118b030b9e04a4273811f088203c45458a8d093616b44ea805d032d03c621180f10fea0c6c2468aac81e3192c306848f062612340bb805d13b502e600380b50846011c2018b030b9e009c2fb822f01321b142fa80b9031a2acc078831a831b173436386c309ca19ec18289f9026f006c626860081731b1406d82b901b102d600380270bee08bc04c899300a602d4272811f082e)) (q (ReplayFast.packedGroup 6 0x268c003848d1339001e000820103fe0dd41bf8441000d00660008205004e00144cf8403040207fc1ba837f082e106c5f68999133a001e00c811e800b100c000820103fe0814013837506fe0014003841708422fe408f8a8700331394273830b0095001e0008205000a011c36486c7008a17345fe8a95000e1eec39a803d003226f42188040800f00140008205008a2c0c2f886c90d8e17345fe8a9503ee07d42e781ff1496080452e880509e212340038a870e62012c5d382df0c71011600081ff040a0014100804714da007c01e872d0e561cc45bf8bd7174e00d454a849b13ae007c5258a5d06ea0dec361804514122c8454c869b0d3e2a5c1f18a9b0b720f641f9871d06a501165258a5d06ea0dec36283e107ae0d44189822b152a176440284f1006e2a6434088f2807b00040ff8205149603f403440358d921b1427d4005884618040008005160617c40fb81f50d921b1c2e68bfd0846011c0ff87fd06ee00d4527848d01b2292201ac4230baa1fd45eb880509e21ff41bb8007084600863fe8377003704040374007808e01b400c801b0042055c0bb8007025210c44f740218042271459089ae804300845908431151d00862188a06800f26b45d489ae800b025c0028a730846175402380070f761e6c39a87fd00da0894635801b136e29bc4f583050cb5001e0028a730b9600040ff8a45084617540238007140600f44db80350ffa0ddc036801b13d60c1401040358d921b0c635803514dd00f621186c7003203d4112815306ee29bc3fe8bb7100229c201bc6c70d8a17c419d8696800f2c8434d8a74800b108c2ea800103fe00145228c8706350016211804702661bc2000c0270002084c0028007145a264c01e8a31009a28cc01b86a5147d00de3588a3d08521f743fb87f516fe2f5c02280c11642133c4f289fd007200da026c429003e1ac451e86a5147e1f743fb87fd16fe0ddc02280c1099e279447a803905fa10d40a88a35025204043e389fc807b009c00389930002084c516800507020dd42e6803d1466013451a842d093201f2026c5350b9a14c4364853907060aac51f842b02021ac42178693147a27943ee801b0ffa0ddc3de806b13fa00fc3b2403d804e001c4c98001042628b400285cd007a28d4220813908f226c43158a38807b1ac451e85ad0846011c581803d091a140c0808a3b0fea1ff42f48bd706ee28fc590806b13fa006c4f282fd09ce3082003c007004e01343fa864b0002084c4ca80611336014c49289a301320992030c0b9000e009c0008213132a001402687f50c9620744c5806106ca175c03f83130fee2dfc35886b50d4a26944d489a718b2263c2858ba9131a03044cc83dd085e25a205cc007004e00041098995000a01343fa864b103a262c0308417027a268c492804f0eca263a03fc1e90c1a09dc13f899b01c2268a026c007004e000400285d70bf616b435889a4806b09a433c4007800a001c32587f5006a108c3008004808b16bc2148c8c806b001c32587f50ed60ddc00285d70002084c358804d0bf601142d585ad006a29445408a9f08562f3c2178599138501962148a6a809b000435880070c961fd400285d70439005e1348636800f011400280010426005c20b842b0852108c1b18007148a012c5244007903a2494026804b14d2001c538404b80960dca026ca8b14f204f44ea404b807a0e041ba804a806b16ac2d68a9f151a10b45404017800a000400b803501721f3a01ac01f0069005e0008213000a005c026807f0ffa0ddc03280b9808a00041098005002e01343fe8377179e1fd45eb8925103a175c0f68313103609dc53889d1136e020c05c8c59140601740708a69175a2c2427880df175201ac00d89ea81c31b243628c10817329c436486c5181e29d2032c01f00c901fe5fb807e809b175c0228a450b5e04cc2ff40358b5e1b1c36182ff0b9619ec26783f316e201fa00bc0050002086c1098b03006a013400b85eb176e293a00bc04d1606206c13b8a470de2294434e8016809b2c0c3fa87fd06ee013452785eb0bd2291c5298c5913fe03844e6848f02be02e452440e197ae2eb4278893f01be01ba026c81b04ee124c4e680e1009a2922070c7fd06ee011406cc0d9086203cc4d940d980d6006405cc431136501363fe83770fee17742e680450bae1b2429c83830a6a14c40268373048a02e40358019003626cc4f3865b149a16ac307848d0c462064523845d05562b34529865114a102e606f80f71366020c2468a4700c2035a026c2fd13ce006c07f806a806b01140028925006a013454580b5820212ea026c0b5000900d60028045124a00d43fe8377179e013405ac81b013309dc613407d84e20d8c1b9404d8862270201ac045124a2c0c01e80050002086c59480350bd21f4c54e4035965201144928b03009a17ac01a404d960617d42168a9c806b2c0c40d8277002f1b1417c40078d920e041bd86c50bd604f414e864e800b000410d8a37004e267c109838106ea0d8c0038a09002e00d4536803d06e6001453d8421150e012e21887d304e100d620b899f008a0fb45fc86b50d4a1ac454d8a99152e0c9c2ef865103da1da43cb86850d0613c437187331529005e1b1821b004e267c022821314961b2436380fd002e29b400f806b0e5a1cac5bf864b124a2a5401a8a7b0bd6169c2d485c7191a) (q (ReplayFast.packedGroup 6 0x26a20cbc6a5004f000451581f71536009c4d4819718c22b74542419783ee0004116802794ce0e0429a837b06fe14dc0138a5503ea015402c805b00ae277c14e8a41150a284419e827d063a065c55b851309ea24ea0fac1f503ef1b241bf85370cc107d60008a67004e29541ba837f153607dc1a28a850baa07d40008a2b05da1a6c55a41f58d3607d41848a91083e25520fbca9b000228ac533802706f60dfc55b86b918be29dc0fb81ff0682080c5928a85040b17cc5a84203800228ac16f82eb13f600b42748c2083ff317c53b8001145629541c086c706ea1b0c10189fb005a13a40ff82df0cf605442e18129155609b4508824f0642228a0ffc00103fe28aa101c00114560bac0ffcb2518c22a120fbc001004e08a20fac001145616c40a68001145613fc5e889c713f6044421f419780021a8c5a5402783ea088c54d82091482065c013811514ce0004515837b06fe10fc4fd8bd10eb6192c5748a110fe200340188a7708362a141a2850b067e05da0fac22315360824520819714ce0004515837506fe0044004805b00ae2a14508841b0b6629dc3b38c6f173e0c245e889fb03db139c0a8419783ea009c08a819704462a6a0cbca67000228ac2d885d70bfe1fdc3fa8b9f0c962f4457489fb142200b43f8402794ce000451581ed04462a6c2d88197156e174c2ff87f50c960824520802718b22a143b68a10832f065c0fac2091481065e0008a2b0b62175c2ff87f70fea2e7c3258bd115d227ec508812900ae0a440cb8a8483db2a441118a9b083e10945428a77068a317c35c41eb8d6e2a6a096c12d16aa0db40ce41e9849a2322054c09f0151079e05288088297287400a809b0295078e2e3880083c312ac4bc41df847205ea01ac56f0d7e130c29f85890fc620c43e686e90dca13dc1b3803483bb20c413c417b879e05ea0edc58100a107662bd86d883a71bec22641a1857e04ca0cac32f070906361e38b7680070004001824f1491054e1c081528083093c0204051819a01420c0c70716f5057e384858e82a70004136401f803e2fe209ec20f0d6a0a2a036c2bb00d904de388829882670e7c1f04127819a2b8207fcb5d039903f63cc87e681ef101424e40f18e021892074c45101860962070c3d30549036633b87110d4d03561d681a0816b0e6c05a40c18ac2167a05cc39316b2029a05ac2d306aa0c2a04cc569094e197204bc3c508d901fe2b5843680fb2ef42c4406f878a2862036c3c317d5019e14d80d680c31cfc5d8834c80a30f3c59f404d8e9a2bc2025c4d707e901260dd8888808b166c31940418b760bb41eb877f03a500de2aa8afc806b125439d402780a60ba2011c37506f60f82010c63f12f5007e199899b0836266200dc6dd107e214200ccbed133a108c53c401794f629b420c8a86800f0a0449640058d8e1b1402440018002005c20b8c61002e00140008205004e266c53d842b085229e40038a68802f006c00f8001040a001400b8a7b003200d43578a7e8037005c002800103fe291c07e8018802f007c00d8017003200040ff82050be600f42e381db03c20084011803701fa27fc02181330c0100de07e8a4a8047037c29c8531004603d407486df090226ec60e89d480471b7c52440218002081400c8017103e12ec543401f8036006400081ff040a29b45228c870c01006e00b80050002173401e800714f1005e00c8005000207fc10280170b9600f453d80b5148d005e00c800103fe08140118017004217cc01e8b030b52035400f85fd0fee1ff45bf8377006e006c522401f949629b45048101003e118c021879c8043005c30d80230032001400081ff040a29ec0108a46806f007c57b401780460064002800103fe00dc00b85cd007a291c54081011029005e01b8023003200040ff80170b8e2934010c0211805005e01b80230032001400086c90d8600f45408a690636007c3ff87f713722dfc5e9845d002e29f201ec6c90d8e2e8a01bc0050002081436486c714f62a4c2f9803c8047006400081ff040a1b2436385cf1606008c01b803d152500de000820503fe00642e78b030046174c05a8036807b171c2d34037800a00040ff86c90a720e0c29a8531148e294c52685c70555008e0118a6d016a2912011c591003e118c1f887b316fe1cd43fb86010036292a00cc0050002081401386c90d8e267c4cd85f300ce2c0c2d385a90b8e172c0ef89a50c021fdc5bf89a1133214e429886c3174a2674240846312b225fc33383ee800b00640008205004e00144cf85d5007a26642d78c690d8e1b240118027000207fc1008005040a267c00c803d0082263c01b89a7008a169c4cc87b90fea16bc2ea8995132e0dd41bd86c503e607d42f689a307c20f5c025804d12ba251c33f863d0e350136340863f126d012e4b9863f128901164ca89970d921b1c1ba837b0d8a169c0f983e107ae2ff44d1851b128218fc4b540378a1a00da020c0230032000401380050d921b1c59089a70be2169a011c001040a009c002899f007a26642d780190baa07fc4ca8201132e0dd41bd86c30b8e172c0f081df1342269460187f716fe03044c68023081613c4020898f1642269c34f83e313520f64413897480832dfc060898d181200dc09489a702a21944267866907de187440c40238baa01445cb8023131d00f60008027000a1b2436385cd17fa) (ReplayFast.packedGroup 6 0xec2738bbf02a2053c008862d087e08b200cc00106fe0dd41848a65141e04e40008a6514520bb455940178bee14d41bd86c30d8a0dfc05f8019002e00c434f833f003e015c34f80190bee005c01885390a621b0c362802300f6043c16587170a3e0ffc24383fa804700041bf8375003217dc00b8c5f0612004402a807301f2065c034803d083e03bc52c8a83063e219200fc5f7000208a2001c8f5004e011c00e8c610bee00041ba85350d861b141bf85370006082400c801f0d52163418487170d3e0f5407980010046108c52c8a1b173227b2011c0011322265c5cc898c800f000429c85350a6214dc50b841b1041000e0118059000e009c023801d18c217dc36485390a621b14354810b0b1a147c08080170c8e2f9c03580310b8a01ec1fd80df090e0104081841f0005042e1ba804706f60f840854023804e011c00e8c610d861b1400c858d00461c5a020c00114b2286c540804114f9001e0038209004e007463083750d861b14088801911e904462c68717027a12fa084c4c30a9210e2079c4e7176614940948512800f009c023801d03e207cc079838106f60a8c08485f7000208c41bf83750d520c2429883e1000e10fc081819f029e147c085400786f6011c1ba83e10d8e1b242d3800106fe009c3548309003a318429c8531007a042c28f81110b8a00c403d800707f504462fb801712a9042e01386c30d8a1c5a084c37506f61b0c362879281e71b1c36481f30b4e1b145b140eb83ba208a073c02d00ad01a65468a5b140e31cc4f7405395020bb452c404f864227f2021ca5705da29ca00ec01d0d66009a01ec001007a285451382ef13c500f65f482ed05e227a200ec047003a014c01e800106fe0dd41838a4b14ba0dec1f083d7118d00f6029803d000208a45258a5d07ae0dec1ba83e1005a01640008a25070201ec02780690222010a034ca6d149629741eb837b06ea0f840008a25070214e42988a8700d2040c4de826b09060934232893280d3297429a837b06fe275c47a8b3f002e2c14284850b15320d0450483210619013e5258a5d07ae0dec1ba83e1000228941bf806b0f020c24497804f049e054a029c00114ba00f4114805906ea0dec1f08a4b07ae000451282eb13e200b416f853506f601ec02781030222275c59f814b025228240d28894809f292c1eb8001144a0e041ba8043937a09ac12688a4807b0004118401d8002011c013804f045a23d452e899f00a6000451283750d861b141bf810b0be600745368427150e0c442c686a90e2e275c1848a970596039c1768846803b00f452e8a0900860004512801d06f60dfc2e48a970e7e1d8c1bb806901e62a1c07589d715ca0a3c5524053840a2974085810900a5042e0008a25133e007436186c5021616343548717152e0f541768b850e7d0426000837506fe058c08487810612065e01d81ec821300045128a5d06ea0dfc183810882c700045128a5d06ea0b54094810990ce27c2029c01f11e9013e0238027009e08240008a2514ba14d41bd86c30d8a0dfc51b8057001a00b401889f114da223c3ad864b02122e542868a99180a014c3b68a7a821328dc1bd837f06260cfc306829114f5015e02b807b02120b2c59f87170a3205d434f833e809f0004512804714ba009c1ba837f1412058c16f8309060e1e0453682090b7a00a451b804f03ae1d6c3258c050d322a620b1ca09000228940238a5d0a7214d41bd853106fe058c17682eb152e27c43c0802d14da082419e8a37063a065c03d81150212043c54389d7036a26f424181a508ca249a0cbc02d00222d7a0b1c0470412282452e837b06fe0cf451b8139863a2312079c0e701e6275c4de81390621054e2cc8a928273166c09c406580ca10ac212899880cb01944ce414d800216c42d68a26802f148400b410b80322a1c4cf842114f504065258a49083e291a07cc9d5083e274a05fca371466107c51a40078206121a001c2a700062a2c00389d48007000c544406b80020e041ba826b0b32054a023c6b5004d00860108948804f07a401386a501f22a142ea800114562adc08589a90846011c5088b210f361ff45a3404781f22a1408589a90846000451585b1020229046188423008e0004515801d0baa1fd43fe864b17ae0ddc40d880500d613c405f80df127e277a080c0f9150a009c19a8101040e2952080c423000228ac2d88c31084600045158047051a271c00e85d50fee1fd43fe8b9f17ae0ddc5dd880500d6091412784f101be0404555800f171e11f4548410b804e05340b1820d0215058e10f80268217295447a8a4100ae03e454285d5000228ac20d841f14ee2a440188c5f088a04443f88aab138e037c085825313be09f4159414d956e03e45428027000228ac1c083750a6a0dec1bf85371422144c27a814d14820d1c3d883270836107c53b8a91043e111452a826d1556093c498414d841a009a07cc02703d6065c55b8027000228ac2d885d301f227ec0a681f681f3000451585b101f2165427385c5177e2aac22e81f5138e094c2db875f0f1e32640b18ab083eb03e42738bbf0b2a166c47a847b152210ac0fa41f7800228ac55c86b1156907a60fb8a9a81f323d453b8027000228ac0fb8a9b085210944d48a9100b619ac5588111138e202c2f98a41043e295413f80f903d104460888b9a83ef1adc01341f59016)))) (q (q (ReplayFast.packedGroup 6 0x1bc05d8b3b10c621bc130c3bd04b1017e02e83c504da08c41d4805f0df20f94050825b04bb244c11dc6fb1221017e02e805f021e244a02fc05f04d902862c083c5036205a45d08185173a301c59c880317de14c417a405f967622fc10688fc80bb303402e86f910da1bfc070885680bb30341368b3b075205bc2c081851096211442688490a82028405d825d10ae1b141e9821118ee2e8442a805f108e017459c8569094e11440cc82f70476186c58388230f82128431d81d680bf0f4c02f884f0422098442a40a182de21241d48581167e06bc13d837902d205b442780a1002a1dec0588b9d10aa06644238667026a0b3c1a5824a84bb0ec459d825d10990286050808b0a5e07a213dc6cf049d09d610688e681fb03f43ab426d90a609ae0e2888884d31c44042426587560882012c3cf0049098e2038686849b09344b840238e06101c011855b161a1a2c254424d8dfe2602109c3b30425011e2ab804682bf209435e8b0717b2149c0af42138762252a106c3910f8a09e2105cac302671ad409941f1878e1c2c236419d8e16084a041c20b00ee155c0c186c50af62f04029846f010e0834248853a80eb18fc12640338aae01d40ce8033079607c40418806808316940208b6e84c3199c167834b049604d459c819883030f1c0c0412382461d5a12ec0bb04b318fc253827a803f0eac00f42558e2a0a62129c3cd0d2a1bda116c3c50b0208b403741b595b606b2059c5810eba06d2051c0a30166005205cc34b017101861e98060849f1604263855d030606bc59f803d0eba0dec65b424d846a06a2124c3a906d508ae2c0821f035e08ac01e40fd81fa1622122c4530d5200c2118c58100de0f145b785a5045b01040d8422b81361d72114c44d05522c2a112c4cb02d205044434223878a001a006c00d043f03243a2421d879e2dcc0d6421b84320f2c2ae81ad167e059c29981e703e6085210cc0c90dd9085e1048ae0842b2e2c3a1420981920822109c09704b5084663b8b6f0b4a0104570420d8b16155c44c807703061b145e0808709b908260628b8b0181081e38783ea808f0ea436d80a1033a02c4023420598ee053400786168407155c2be851f0d862dbc2d2877b0e1e10ec0a88453000a04b202dc05b00f507fe31d81fb8e1207320fbc3d1003d07d60be873683e7079c577808a83e315f456d81b0825b060c096853a83db0eb442041eb8c361be422941e98752067a0f1c2cf088d07861e085bf008a114a0eec0cd0541076638481d883af1a3459a41a9877a2d0a0d2c3a50c5904461d6811083432b8438b4197872e113430f82fa8203150c19280a681af0f4408040d38e1e0ce2017c22f005e08a2044cb3705c9017602e80d301ae06a404441958a9a11442954087810e11c430b4031875a2cca006c1af035a14b40184009801a00240bb41638276042209ec3570279006e2c1801a80b30f0c02c4161894e078204bc39b012d004e0068012803b1c2400e400588ea00120afc38f04a90556129824882a70a1c1da414d97422da20a5c56d093d04f61e48670827315bc1084121874a2aea08ac39909d904463818220821f0f1c38582a480c331d40308ae0803f1c1400f410b859e11da081c34b059e0bca080c57b09a903c62a180f081ab158c06a40fb8c7e030c23940f5846a2f72072c70901c1038e07280e301f62b0407a8ad281f32fcc42f40f3895e214a077c5850c3223f2073c3c50afa2e845f08aed030a1b0c1d084c90e262b141f2825d0329037e2be801680fb01f413c40bf879e03340d640738d16190c2544047879e011a035c57b02bd01a61548bda80cf03ac22640658d620fa2030c0c5055d015e1cf855700ea015c0ce405f967e2e84221405986ca0682009c013002221d202bcbe100822bb202ac239053a2d6c0f1826a80a715ec38683c70dad013e2be87a2809707743d240478afa201c15781b0803f15ec2aa86d7003e1352021c05f00cd01060418033055d00f659f803186da067a014c39b0515009e2d0835705a6168c2cd81fa804b15542be83ad033a01d43bd88070362020c15740238756156c2038b810c52169a00fc5e9170218440aa401d8d1e2bfa00dc6c507a62d5200cc4c30ace13e200bc553096e163a003c3a111250016309808708b5000e01386a9004e011c00e800311ea00640a680050b1a17dc000837b0d861b141bf822d0452045434f84c10e2e0cfc22e83d50036001c00f8a1514c627a452b802515722de402540078bee00041168005045204542c6869f0d861b1438b83d500360dfc1bd833f06ea0c2429a80e7087e005c02d88c5000e014c20d8042803f00041bf8375061214c429b84ef007a007c4f189e513ee27ac014831f00c1007e0008b991426285c513831f1299006e0008a651452199402d843f173227e200cc027008e007400188f5000a16342fb800106ea14d41bd85310d861b141bf8019006208a408a8057036217440cf801a80330004023801d000617dc116401782c2013c5174005802e1964354801706f60dfc19e80050bee00645178a3f146a27f421583211326016c00f4019802e0dec1bf833d000a17dc00c806500b6007c0b0812114c9007e000837f06ea0c2429a837b03620cf429888c5007a10fc114810f0596067c21e851f029d0066000837f06ea0c241bd833d000a00640b088c5007a) (q (ReplayFast.packedGroup 6 0x2e0426880450d36322c0ec40f78ada114425280f6809b05f40e784c300990636383818c83df22d434088bc82cb0f240f7835d0d12059204ec51901cd021e387809c8107014c2bd8bc10d8a060c2ab8077010611bc043850083a3130c0e842058e1207340728557040907f60fe88e68463244c114c8ef0dfa244210dc4d3120908162c183d30d8a0812107c3a50d8a0f4c2c1817318ee2e84570800f00122d5c32f8b7d0486073412d8b34804331dc10c8ae102ce079c010821e802b1c4404b4001800208fc00a41958986065426c418d878e0c040c64201873e083a052c21904360314221821517160dbc05281e715b610020cac1950f9506660828b6e82e70ea40558172831b0e7c1e381830d8a1c1c22985a516de0a5c22a81e11916097c0c683850662122a0b9cc7715c200240b98198835f158c36183a5035d07ce0668051043202fc296853302ce07cc09041e981560ea45ce81e9033208642988141180e2c4a0d7c677056a2c4c1ab8615168a0df20a8cc2105b2054209bc3a1026d066e1e280ab020e2fbc2968ba1175206c2036c0cd073a1bcc5e1806d16ca2d8c4008201175d045e0d78ac9022d050e1e58b3f035a14b40a14147894e01f20a2c6810069050e10c821b02ce079c3ea8117005a066a001c00311f9017e388823680830f0c161805e8007010437c814300060384050c9130dfe23ba001c0410006050c2c08051079e0514118826c8083050c0a380030082028442981c5012222243bd89108083010445642219086072445241fd90960244478414782861604028800280f301e408e41438286226a0a2c6f9054a09720a1c1c111de000c02c80488267244458388ee813b0eb42b18b6f0ef61694110809c8197051c0a180c70196005202fc1331705000e001810f00bd048e30f812280bf017c47e406f818606a202fc8bf000607f402f823100de097405d82611225017e489800303fa0e7c02f86f904760a642b180d91136025446f810711a205fc06188ad02e218fc3e1814480bf017c44d41fd9226000c0f6806f078a08a41d081fd0df2161c04b851707ce222413688d1029e24141648105021a04ec0498ad483fb07f4001422b838a214a114c25d03da244c0fec06f03e302ec13041ed901a22220d0c711032106563cc875682e30ef435f817082f30e74164831682c30e641474155915a1134488415385962cf20a4c6bd03290516253829a825b12bc13e40018606000207cc70304c503561cd81f0804f0f24013407b8d7a055202ec6bf02a5016e0c181488007000c28d81608097150429f88f880570aa4456400391de0704001889a800b070444d40038fc223bc0e4800501f2000c46088b9108a01ec459805d0a2e22ea001c00311de1f8400280f902de0724015884d1202236c47f807b04f2232c41a883d069620943d480a700d223e42a588a6805723bc0b78003075e1f8400280f9051a072402d816f0b0201ec06a802b011203240628443042a0db40528b74805701ec0b78581028a02ec59f81af06da0de40b4816d03ce00ac0cc875d005a00e408b82a70096037413c8835104a1134583861b04e6228c1a588a080970e340588bdb009604b20a2c14504b203720a2c0b104b204b647188d5121222c433382cf075202ac233824a81ab2384469891506960e1c167825904f202ec41b883d035e1e443d4815701a9000e47787e1000a03e40b780e103ae2b8400185170c7602ec03d88fd12222344482829b1722029a07cc6f90dfe1c040708914800b05bc2c086c30009038e0e3888881ab0c645ed4069871201a2058c38d0451027611b8b3702a102262ae8581049e029401e407b8b02089403d80a50136087c3ae81ae80f716041128021001a1d7410f802a8017027413840058ac62dbc3bd800b000608ac09680050489002e5b783ad0ac6002c11b822100820222010c3a5028a0662005c5810d86114c2b18b6f0ef60014096822a800701ec00180410016307432b8b6f004101ee00180410df2195c0e481ed114a239c45b84f311e1016e020885510ae210c20a884c80572cfc1bc80d50079000e28d80028043161425e82cd04fa03e2001c6570ae201040d083ad00f606843818003008200842c284bd059a038c5e486b50d660914117804503f9008606d81610b0a12f402082cd105a2b2c58c8b1f0d6600842118b1a800716040c286f9000605842c284bd00820b340bc80b10e2e0eb42b182870056038c0d78b410a1e32da015c02b00b50a1e06d8585097a0b344168ae3161e2c7c1438862816320cc0eb816d0bf101ee2b1877b033e2f2403d402b805602c20d0c585034103e631a882d01f22c7214dc569065108f6645823d0c910a4e2f2822e85231544369828f872624620c4c59b15f5061e0c38188851b150c2a088fe84ff09fc140c6ff0e02260a13fc9770df625d213ec4a710dd08f611e827084f709c41378039180d096e34c86a106150006000864c81bb238c1a588d481ab14bc04540b1805a0352050c581079e2cfc0d8816916e5010642980411831025660c885280bf0eec061825880bb15a42538100808306142c0816f04da0ea459d805d079e08e459f81b1019e01043ae80b1173a06640f480390a6209cc1c280dd0129017613683a900ba08c41e2805f04f61be41f280a104b621cc37d887084f709ec087887284f7) (ReplayFast.packedGroup 6 0x5540bc88de82b30354489415388be23f20a4c0ef0b11050608688488267226c095c1c111dd00fe01f88ee824b056c46f41139216046408981250006117c0244125837e214a08cc00d113504562c28c1b10b9044e006811312e2070449541138006003408981c1022603c40e389168227000c4948aa301e306942b8405d815e09ba006c00d117d00be385819080431e541f24015845e00bc3f8400d91a2005400680d511dd0056006802100ba003400a86f9012e003402e80a1002b23bc00a80f110fa23cc425827510962cec39c88a481e30e6c489888900ce214c2b5890b01e20a34089807c81e32cbc5958b3b01e203cc39c88a9028a228a033c067000503c61e2835512fa1bb2033c561113208b40cf405d801a08ac010c8ef078a054a006c8d1117e0414006812b00060084071403f8e022442010c021041d0036082800d007e0f04071403f87aa028448981c70cee00640018889035e00c45b7861b011a22b4317890b11be2afc3b740198b7e2222006c3d504fe244c0e38019020a0f542c281150e2e019c001888903d209240558b9d020e0504006852d043e2f140bb8b95022e00fc0318119054e0e342a1856b0d7e0ec42c280db0972105c13c863f106a20f45968acf162a2b7c5738aaf104a1ea424b841305061c6439b80f107be017439581250ca60b42033cb3b111100660828281038e00644588915111a069404c89008033071c2b581150a86006443b81a5028e229a00cc5430ad60e2415482350256000c0338b2f04f218fc41a8837107620f40d488250e4a1e7c3d4844d17b623ec47c834909861624247801909ee055c190867d09c6236a033c1c700ce2202095c1a501c504562b5888b074a2cbc3168627028e23fa089c4b111f9043634081d502b22c42082c1c910a503e61dd832281ef322c2cd8b6a8113082404440eb821a2b82074c2c70c69039e0828ae0811f0e3c11a808e81cb08cc14e40d785960c5a069c3cb0369030e0b285a6816f0b2c58b40918226094a047c63f0271021e081806f846a0aa43c687890ee61e9c12b81eb00d1014e1c6834b02be2d32023c3b30fdd00de1e682da80170f44381800a8047322c5dc400b804614b42f386d70c8203e2004c90f0016011c28c88fd0a3e00dc485871510a62414488854709861af400489130ade014c02b8097111223440b0817d011e199c09d81cb0e8e1d2c3a6873b0f9220bc26d84610da9014e2b784c310a61c54032889b073e05fc1df829911be056c05e806f0291002601b8911120a214c38a83c70af6014c041829501aa222403288d1029e023c5768be10cce0e5409d8009115a02dc1ce8ad70d3a0f92037c755034d00de073803700cb06dc42940378e2600dc043826700c9013607d88de808f002c0c7890e806708d4154871e803f187c00f844c804b2b44226401f966220aa005c8fd11de243c012804d0016214c0e18889008e0ea410188bf0066081448982310419002e4878025009a06ac1fc88bf11120ec40be854f0716114400f891301b61afc31f857300de237c0488231122209e441a88390e92209439b872702660ac430d80c312160b1c00580bb048e11a428f821b0325002e40381b310fe0de40b681690015030e26180f7120a147447a4091886610ec28c86b111a21a6c485834b0d022c9a037c9130ae606ac45f86bf07f222240be857d030a05bc1e5890b100e06c40628091046209e441a851f0e6e130c482401f87f222240be81850d8a2b8463b83d30e12007407280c9003e073457a851f05ba237c48589110d16241409786bd169e01bc4688787059e0d2c08a40918d8615541d584330e1e099423f86ad170101be2b6860a809b06f41fc81d911350096487806f004a1b2c02688fd11de214c0e1888901221be411883d3027e1a3c102409190a60244456404d921e01bc01286cb035623f447788bf00560134489823101d60552026c1ab117e0ec447e854d115a1b2c35e857d15c20f4c05d8451009a055437c813f09aa1a3c346863b0a3e081448584df120a22242b68777098607d2026cae101760ec445688230eea07fc26f402591fa23bc4568911009a214c0e18889004a084445f815d1225013645688fd0356034c48986bf040610ec44485190a3e234448589050ade0132037c8fd00de1b2c31a890f018622b444d88bf0c3e04ac37c823101ae146400e85230c86242c07488de8257226c0bf854d0d7a113441184510aea1cec28c81d1121503a60ba88f5081a101457940c38d961af401580c3077a08a447788ad113607640aa838d0c3e08d40cb80b102fe208c415878305c21dcc46886e70c5d030e44d891303b2155c00e806b0a46146446f84a311ea03a4485406f91fa243c037812b018506f660a88528257021c511406f9222243c0de86bf00de1b0c477889b03b222fc0bf857703060eb42d281350e1e10ec28c86751756078446882e51216241433186730cde04ac261824115e20f2439481cf8206237a0dec9111136244c0ec83ad03ee034a061c8f1113a06f442a406f839e2444015889b00de22b421d870f077a23bc0ec88d107b618fc0618b6f0b4a2eac22984df011a04d4331861b06d21dda015c02b11dd01be4568577046a18fc03741d991de06e444441cf922609dc48880d38e1215ec0e7836d0dea1b5c2f4869b1916034a0e7c5550e12))) (q (ReplayFast.packedGroup 6 0x962df8006803701a408c81bb10f5004e05d8209115223a445d80331211004647881c11139001e009802f0006242c0098031073e0044161806f062e0d841a480070052244a008c06911a223f401880271226006c003817f0d7e0efc4888393006a009446f88ad00220552012c89f004a22d201ac013073e035a013c0310036004c00381790a9602ac5f78135004e245408489088037004c00d818d00630124003402991a2042c46f401b8026001c00d8149157a244c013c8df02a6241200dc137002704ac003c0070596001c16087e10232004c00d889b15c231dc1088569013202ec0ab80d10422000c01880470006092409a890b003f0424482401b80261f84003889b15c2039c06280c90429004e08c87e1000e004c44d8003058e006c00f88fb11f223fc2b380990201007e45f804b0ad2026406c8028803723bc1c3804b00d20a9c5b7877b0332026c0698569013222fc2c487e30fda20c43d4827901ba2f6a009c1190fc2001c44d854b11de0a9c2c280a501aa014c009801b004e00d41d7871701d208d430f80b1003e2aa403d81968063000c2b4804b008a2432014c1471229009e45888a5004e228a00dc90111ce009c46d401380fe230a003c0410062004c44d819d078a001c04c80030ad20e7c02583170336027a009c89b00620104009800d00522342009c013024e088c049401380060f142c280b503022b8463b80bb018a03240ab8013008e0f140c2839d095a0cbc1f040138aca160c362818508b6004c0a6801b01221332018c89b008200c40938051019a02fc29681570fc2050c083800101e2000c46688cf11aa043446240318082000c08c87e100622b8463b8211017603240ab8037008f242c04c85690096034406c8044806f084412481730252011c01b40d191f2040447f404783ce09241d4823d031209ea01bc583006d0116022890680630464001890b006223f402380d11226050c0f888be808f000c12480ab020e04d429680470176050c08b4035806a245206cc1010cba22a2023c0470212242413088ba808f23041308914806301a41728b6f0b4a1dec1e0808d026a03d402388ef013215a402580d90b12186c3f280310f12198c0e740f5875a1b0c1e5818704be114c01886ab0d32054206cc569009603f2023c8b911ce236c02388a68083036407a889b00822af4093809380da23f448889130126048c456406d824e01b207ac0d91136049c05f81570fc22cbc05288d101e3000c077c90b11de244c02f88de81b3226c08c80d9078a082c06c802f016b22fc48980b50ad2026403e40d9800603643628ae10b060f4c06280c90fc215740528215029a138407f40d98fc2152c05280d501a3014c477891301a201fe03f88b881ab152c47780a500062dbc2d2808d026a035445e88ab008e237206ac54b11de029448988bf01a300ac01388de818f23ac0e38884816721e40e388b6806b22bc47088f1071200d203fc003116e230444f81ef00fe1132029c003117a23ac455890d0166084c46e82350c3e0aa402940c38a92078a059c00311f5019e1cf8066813303bc004404b80960022037c39f051501a616f811280c71d5c2ce80f880bf0b3c1a5832a804f0e1c0134047846a0aa41c3834b00de01a408187a70cc61dc42948030808b129c22885890fc61f043e684a109fa2c4201ac2a9004f0d2c0234011859e03d2000c0010a8a14fc2a0801111022cbc47c4011800215142a1853d00222cbc013805f1115009e0088b2f00021514071887c8023000429f8543004e069400880d9120d009e29f85451105000600080450ae2195c0088221025a15a4013821103fa0724426865d10a9009e00080450022000c48582df0226088432b8b2f006a072404c802703f900d600080450022000c48582df022615a409682210cae2cbc427884d10ae197401a88550d02009c42440118cae2cbc16f81130ae2016c3d580b30dd6160c00880d10dda242c10e815700c6026642588f311ae030c47440638392213c0a08856808b026444d82df0226000402281f30fc1011600088ef05be044c05f80c70006003c028852d01de15a409380e30242018c022809f8b12000c3f28825013e03c4489404585be044c028852d024e0ad40228b9305820772063c001034a1f82009c45b170d000616f81130052035416f8113018e0e6c1368067121604541b0818507860e6c1698bc7027a004c000411581e6244c2b4858901e31f8c4188132818f0b7c089839b018e0d8414540c781320452061c4af0289026606181c10346031c0ac80f1114a239c04c88f08247048c0e94159838206ec48d80c7837e0b7c1cd836102260a2c42940c381862d2406340c38382068c16f80c3018e03c4597811311e6000c474802711d6054c46b40c78186031a0a9c15b0219031e0e08aa2818706ec0df81a101b2216a04fc8fb121a113445540278cee00c40c183a707920b4c1ab8309178e171c01380c2811708fc0638459013e022a05ac5450a822202014c361005100061cd83cf030a0b4c0b580b506122f3400041498006242a099c1d511bd01fe5b0807e80ab03341e78185057a08e41d181df015e0b5c02a40b3879e08943758b7303f202ca089c113001a226c0dd88890266036404a80d504ba054c0ac845f0ace0a340a4415981aa036412e87e30fca20c4412815903aa) (q (ReplayFast.packedGroup 6 0x244405d8157094612cc377851f001600cc482814f11a21d4c333813b089e2bac4f6847e800b000c0028007001200dc44480650a32244428f800b121624140b188d0800f00144298003000223bc60a8bd5076615f44448b3b040622b401289110e7222fc02d83cf009e00c446881b102ae001c485805f11be059c0518603042a00a2003c0030afa000402d88d102de145446f80b91209001600180050596001c2bc857d1216226c00688df01f6008c45f400d8102000a003c00507aa000c000800d002d00160018001000a22242df80c10026244409a88d10a32242c28f801e800b000400288ad015e0b1c003400591de06e444d8027117e000c2be838b02fa00141d986bf046a09e431f8011106a20e441e80bb0e321de43d48b3f05122f6c1e5831511bd001e47781b91136009c45f8003000212dc002811b017609e40088835115a209401a89110aa2147c291861b000d0016477800300021b8415383d7002a22240dc889b01be009c45f802b015e006c28c86b5000a036c485863f00662c8a00ac8ef07ae0a9c0018001096e16fc59d862d018202b4009891100560dbc09a811d0236234445f802d0116032c157890501860d6446f400f9226003c0018015010600042bd8709002e06f200ac0010af61c2400b8064801f244c00183d30b062e840d88ae1005e1b140008553003a148c384806b03f605dc0a6800f01be04fc3608043026204bc22b86a5002900de04e818f00120192008c57300e900360068002800f0b1c0034009807200dc0088009113602f428c890b0d02056c1db87510e9e1c9c3928523029623d201cc077000202b442940378106244a008c01111bd009601288ee806b000c1038000800b21640024033880a23d2017c5190005009e0d5800280471c54010c2c31825006e25a8078802706940004011873e0952006c71511dd002e38a80968013015c0014007815e121408f805c800b10345828292800300040044003921e000600581c7111200040018013000e002c0e081a5000a046401a8890800b004c000800b038200bc00880030026001c000800500420034044890a801b000c00980070ac22cec056800d0ad6000400588bb120622a42c0801a80430034009800b07aa000c0538667104620a4418878b04f20082002c005001500460018013000e158459d80ad004600342b5800100160f54008890d115e076c2c088c1003700f405d80328003000c009800b0382000444d4013820a002e0058013000600e40008026801722fc01c80130016000c0008037121605bc006818b003605f413c883511be05c44564037802600dc01c8a1f05920f141ce86b507c100e6406800a806f1f7c00540138456002e444800b00b223ba005c03711de004c033800b001a22fc079890b0ace150c001807c806f244444488ef006e09a460c4037806e247401b80390342216a01cc91b006f00dc01c800b10e100e64ba8037806e09a40118094806f008c436403583b6233a00ac661002900c606781f8805f226c013c1db121500364898027001a1f82013c0030062001c05680c1004618b459d836d004e160c10b805118ee00045708ba100c203b4094802d007200ec16e890b03ae0a1407b802f0909009e002802680630414013402f8d6a03ac1134027801a23ba012c853055a22b2011c003004900860018001000e02cc45e80c102de04d408188b48027002c04a400d801a06740068003111207144298001021e242a005c0030015003638583c703da0e7c434400b88be001a001c0030142002c009800d0df216140428c1a801b0974001c003037e0724010800d004608444944023800607140e4800d1235000e01080030df2008c0e081c710ba0cdc42d4023801a000c4364021807e0036006819d002709ac005400d9832002e4298003801a028400586f90b0a0384152836d0026000a005c00b049a00fc010800b12e100860e080c70422225a009c62d0879002e005800d8df20642005c7e10df20644050800d0b7e0034088800b00d21be41e081e10b4a04d437c845316de023430d86a70cc60cdc011802111be0704490891f12460d2c009402192da24a44b78021024a018a010c1951285004e1c38b6f0b4a023409a8086801b097401f86f9078e0b2c5c1400b801a004c2df86f908a61a9c2e183ad07a21b140c18b4900e6002c337824100e212a45dc848b0b49004e37c8201007d003637c820101410006009800d11a2001c02a80008027001c0108013004e085c0608029826a007a013c013024e038c00983d30b061b1401084f1000e23bc4448163120a15645da814d08ae1c2c47640138042009c00380c1026a042422f84f1002600a405f40138042009c00380c1026a0424316836d1676117c2b384f1002606b4014c157120a0294077402781c600841c986cb0d7a159c003888902fa058c01380bf02ae03341e788ef12262414161802911be0b3c1dc81d50d020cb441a81e501ca1c62014c06d05860144299852d017e022c10c831702ce2b6c1b880a907ee05ec5b68488804f0084071888901b605f41c985430d7a0b7c00388ef122622fc31f83bd04f220d43a4882505221b4430d8027115a023c57c88df05ce0b8c1ad819304a202da013c39d059205e4057827111be08cc09c4021800e00842df891080431f841e28911000e157c38883a10041) (ReplayFast.packedGroup 2 0xf0002001400388ef0452000c44d8c15037200644294003800a001c11486f90006000406f820317be214a003c0030a32000c00480050df2242c003889b00ca008416588bf001a0132003c90b000600244448001000a1be42a981850afa02745768be10b1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23761 : (runProg 6 (evenMask 217) (s23761,get4 s23761 0) p23761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h76 h80 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have good : Claims4 f s23761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),Z6252,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1763 u97 97),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z218,(R (R Z4912 u12 12) u76 76),Z218,Z218⟩,⟨Z1158,Z6592,Z1158,Z1158⟩,Z1971,Z3018⟩,⟨⟨Z372,(R (R Z5028 u12 12) u76 76),Z372,Z372⟩,⟨Z1349,Z7540,Z1349,Z1349⟩,(R u108 Z2218 108),Z3280⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1497 93),(R u109 Z2421 109),Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1033 84),Z6371,(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1825,(R Z2755 u56 56)⟩,⟨⟨Z281,(R (R Z4953 u12 12) u76 76),Z281,Z281⟩,⟨Z1197,Z6681,Z1197,Z1197⟩,(R u39 Z2001 39),(R u124 Z3085 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5231 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z7680,Z1370,Z1370⟩,(R u124 (R u108 Z2282 108) 124),Z3325⟩,⟨⟨Z722,Z6012,Z722,Z722⟩,(R u93 Z1530 93),(R u113 Z2511 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4734 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z6448,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z1855 108),Z2828⟩,⟨⟨Z314,(R (R Z4977 u12 12) u76 76),Z314,Z314⟩,⟨(R u84 Z1233 84),Z6740,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R Z2082 u120 120),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z491,Z5532,Z491,Z491⟩,Z1409,(R u45 Z2331 45),Z3422⟩,⟨⟨(R u16 Z787 16),Z6088,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u93 Z1580 93),(R u113 Z2552 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4815,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z6520,Z1133,Z1133⟩,Z1930,Z2942⟩,⟨⟨Z354,(R (R Z5000 u12 12) u76 76),Z354,Z354⟩,⟨Z1309,Z7087,Z1309,Z1309⟩,(R u108 Z2173 108),Z3211⟩,⟨⟨(R Z535 u12 12),(R (R Z5676 u56 56) u120 120),(R Z535 u12 12),(R Z535 u12 12)⟩,(R u124 Z1452 124),(R u109 Z2364 109),Z3493⟩,⟨⟨(R u84 Z925 84),Z6172,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1653 u80 80),(R u49 Z2591 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1021 84),Z6272,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u39 Z1783 39),(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,Z6612,Z1170,Z1170⟩,Z1975,(R u124 Z3029 124)⟩,⟨⟨Z385,(R (R Z5041 u12 12) u76 76),Z385,Z385⟩,⟨Z1355,Z7544,Z1355,Z1355⟩,(R u108 Z2223 108),(R u124 Z3296 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5956,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1502 29),(R Z2456 u44 44),Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1037 84),Z6396,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1834,Z2769⟩,⟨⟨Z286,(R (R Z4959 u12 12) u76 76),Z286,Z286⟩,⟨Z1203,Z6685,Z1203,Z1203⟩,(R u39 Z2034 39),(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5264 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z7761,Z1381,Z1381⟩,(R u45 Z2306 45),Z3339⟩,⟨⟨Z767,Z6028,Z767,Z767⟩,(R u93 Z1534 93),Z2522,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4739 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,Z6464,Z1101,Z1101⟩,(R u108 Z1859 108),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z331,(R (R Z4981 u12 12) u76 76),Z331,Z331⟩,⟨Z1241,Z6809,Z1241,Z1241⟩,(R u109 Z2116 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z504,(R (R Z5547 u56 56) u120 120),Z504,Z504⟩,Z1413,(R u45 Z2335 45),Z3452⟩,⟨⟨(R u16 Z797 16),Z6108,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u93 Z1590 93),(R u113 Z2556 113),Z3710⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4849,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1140,Z6536,Z1140,Z1140⟩,Z1940,(R Z2967 u60 60)⟩,⟨⟨Z359,(R (R Z5005 u12 12) u76 76),Z359,Z359⟩,⟨Z1319,Z7207,Z1319,Z1319⟩,(R u108 Z2178 108),Z3234⟩,⟨⟨Z551,(R (R Z5713 u56 56) u120 120),Z551,Z551⟩,(R u29 Z1477 29),(R u45 (R u39 Z2384 39) 45),Z3503⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6192,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R Z1657 u80 80),(R u113 Z2612 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1025 84),Z6292,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2708 113)⟩,⟨⟨Z263,(R (R Z4924 u12 12) u76 76),Z263,Z263⟩,⟨Z1181,Z6628,Z1181,Z1181⟩,(R u39 Z1986 39),(R u124 Z3033 124)⟩,⟨⟨Z392,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z392,Z392⟩,⟨Z1359,Z7597,Z1359,Z1359⟩,Z2235,(R u124 Z3303 124)⟩,⟨⟨Z688,Z5976,Z688,Z688⟩,(R u29 Z1506 29),(R u49 Z2490 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1041 84),Z6412,(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1847,(R Z2782 u120 120)⟩,⟨⟨Z290,(R (R Z4965 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1223 u20 20) u56 56),Z6700,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,Z2045,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u65 Z447 65),Z5448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z7835,Z1390,Z1390⟩,(R u109 Z2316 109),Z3355⟩,⟨⟨(R Z773 u80 80),Z6052,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u29 Z1555 29),(R u49 Z2526 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4746 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,Z6484,Z1111,Z1111⟩,(R u45 (R u39 Z1873 39) 45),(R u49 Z2895 49)⟩,⟨⟨Z343,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z343,Z343⟩,⟨(R Z1278 u17 17),Z6889,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2145,Z3181⟩,⟨⟨(R Z509 u76 76),(R (R Z5594 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R (R Z1438 u12 12) u20 20) u60 60),(R u45 Z2339 45),Z3464⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6132,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u93 Z1594 93),(R u49 Z2576 49),Z3721⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4899 u56 56) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1145,Z6556,Z1145,Z1145⟩,Z1954,(R u124 Z2976 124)⟩,⟨⟨Z363,(R (R Z5010 u12 12) u76 76),Z363,Z363⟩,⟨Z1327,Z7323,Z1327,Z1327⟩,Z2189,Z3259⟩,⟨⟨(R Z559 u76 76),(R (R Z5739 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 Z1486 93),(R u45 Z2395 45),Z3528⟩,⟨⟨(R u84 Z968 84),Z6212,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1735 u33 33),(R u113 Z2616 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3856,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),Z6366,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1819,(R u113 Z2720 113)⟩,⟨⟨Z270,(R (R Z4932 u12 12) u76 76),Z270,Z270⟩,⟨Z1192,Z6668,Z1192,Z1192⟩,(R u39 Z1994 39),(R u124 Z3079 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z5123 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1365,Z7652,Z1365,Z1365⟩,(R u124 (R u108 Z2274 108) 124),Z3317⟩,⟨⟨(R Z718 u80 80),Z5992,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u29 Z1510 29),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z6432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1851,(R Z2786 u120 120)⟩,⟨⟨Z296,(R (R Z4970 u12 12) u76 76),Z296,Z296⟩,⟨(R u84 Z1228 84),Z6713,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R (R Z2077 u103 103) u120 120),(R u124 Z3100 124)⟩,⟨⟨Z469,Z5522,Z469,Z469⟩,Z1403,(R u109 Z2325 109),Z3373⟩,⟨⟨(R u16 Z780 16),Z6068,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u29 Z1566 29),(R u49 Z2530 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1120,Z6500,Z1120,Z1120⟩,(R u109 Z1906 109),(R u113 Z2927 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z4992 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1292 93),Z6951,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2159 u44 44),Z3206⟩,⟨⟨Z528,(R (R Z5621 u56 56) u120 120),Z528,Z528⟩,(R u84 Z1444 84),(R u109 Z2360 109),Z3471⟩,⟨⟨(R u84 Z920 84),Z6154,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1624,(R u49 Z2587 49),Z3737⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4907 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1149,Z6572,Z1149,Z1149⟩,Z1962,(R u124 Z2987 124)⟩,⟨⟨(R u16 Z367 16),(R (R Z5022 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1343,Z7504,Z1343,Z1343⟩,(R Z2211 u44 44),Z3264⟩,⟨⟨(R Z563 u76 76),(R (R Z5757 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1490 93),(R u109 Z2409 109),Z3540⟩,⟨⟨Z979,Z6228,Z979,Z979⟩,(R Z1759 u97 97),(R (R Z2649 u56 56) u60 60),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),Z6256,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1765,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4914 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z6596,Z1160,Z1160⟩,Z1972,(R Z3021 u60 60)⟩,⟨⟨Z380,(R (R Z5036 u12 12) u76 76),Z380,Z380⟩,⟨Z1350,Z7541,Z1350,Z1350⟩,(R u108 Z2219 108),(R u124 Z3291 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5871 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1498 93),(R u109 Z2424 109),Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1034 84),Z6372,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z1828,(R Z2757 u56 56)⟩,⟨⟨Z282,(R (R Z4954 u12 12) u76 76),Z282,Z282⟩,⟨Z1198,Z6682,Z1198,Z1198⟩,Z2030,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z5243 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1374,Z7701,Z1374,Z1374⟩,(R u124 (R u108 Z2285 108) 124),Z3326⟩,⟨⟨Z724,Z6016,Z724,Z724⟩,(R u93 Z1531 93),(R u113 Z2512 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4736 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u81 81),Z6452,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1856,Z2831⟩,⟨⟨(R u39 Z320 39),(R (R Z4978 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1235,Z6766,Z1235,Z1235⟩,(R u45 Z2084 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z492,Z5535,Z492,Z492⟩,Z1410,(R u45 Z2332 45),Z3427⟩,⟨⟨(R u16 Z791 16),Z6092,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u93 Z1581 93),(R u113 Z2553 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4822 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,Z6524,Z1134,Z1134⟩,Z1936,Z2946⟩,⟨⟨Z356,(R (R Z5001 u12 12) u76 76),Z356,Z356⟩,⟨Z1311,Z7110,Z1311,Z1311⟩,(R u108 Z2175 108),Z3216⟩,⟨⟨(R Z536 u12 12),Z5696,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u124 (R u84 Z1454 84) 124),(R u109 Z2365 109),Z3495⟩,⟨⟨(R Z934 u81 81),Z6180,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1654,(R u113 Z2602 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),Z6280,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z1789 u33 33),(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z244,(R (R Z4919 u12 12) u76 76),Z244,Z244⟩,⟨Z1172,Z6616,Z1172,Z1172⟩,Z1976,(R u124 Z3030 124)⟩,⟨⟨Z386,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z386,Z386⟩,⟨Z1356,Z7545,Z1356,Z1356⟩,(R u108 Z2224 108),(R u124 Z3297 124)⟩,⟨⟨Z671,Z5960,Z671,Z671⟩,(R u29 Z1503 29),(R u108 Z2466 108),Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1038 84),Z6400,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1837,Z2778⟩,⟨⟨Z287,(R (R Z4960 u12 12) u76 76),Z287,Z287⟩,⟨Z1204,Z6688,Z1204,Z1204⟩,(R u39 Z2035 39),(R u124 Z3091 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5299 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z7789,Z1383,Z1383⟩,(R u45 Z2312 45),Z3351⟩,⟨⟨Z768,Z6032,Z768,Z768⟩,(R u93 Z1535 93),(R u49 Z2523 49),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4740 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,Z6472,Z1106,Z1106⟩,(R u108 Z1862 108),(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z332,(R (R Z4982 u12 12) u76 76),Z332,Z332⟩,⟨(R u84 Z1244 84),Z6821,(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u109 Z2122 109),Z3158⟩,⟨⟨(R Z506 u76 76),Z5576,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1414,(R u45 Z2336 45),Z3454⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z6120,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,(R u93 Z1591 93),(R u113 Z2557 113),Z3712⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4853,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1142,Z6540,Z1142,Z1142⟩,Z1943,(R Z2968 u60 60)⟩,⟨⟨Z360,(R (R Z5006 u12 12) u76 76),Z360,Z360⟩,⟨Z1321,Z7262,Z1321,Z1321⟩,Z2180,Z3235⟩,⟨⟨Z555,Z5716,Z555,Z555⟩,(R u29 Z1483 29),(R u45 Z2385 45),Z3505⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6196,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R Z1658 u80 80),(R u113 Z2613 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1026 84),Z6352,(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R Z1815 u97 97),(R u113 Z2713 113)⟩,⟨⟨Z267,(R (R Z4925 u12 12) u76 76),Z267,Z267⟩,⟨Z1184,Z6656,Z1184,Z1184⟩,(R u39 Z1987 39),(R u124 Z3034 124)⟩,⟨⟨Z395,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z395,Z395⟩,⟨Z1360,Z7625,Z1360,Z1360⟩,Z2241,Z3306⟩,⟨⟨Z696,Z5980,Z696,Z696⟩,(R u29 Z1507 29),(R u49 Z2491 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z6416,Z1042,Z1042⟩,Z1848,(R Z2783 u120 120)⟩,⟨⟨Z291,(R (R Z4966 u12 12) u76 76),Z291,Z291⟩,⟨(R (R Z1224 u20 20) u56 56),Z6704,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2067,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z455,Z5455,Z455,Z455⟩,⟨Z1393,Z7844,Z1393,Z1393⟩,(R u109 Z2319 109),Z3357⟩,⟨⟨(R Z774 u80 80),Z6056,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u29 Z1557 29),(R u49 Z2527 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z6488,Z1114,Z1114⟩,(R u45 Z1880 45),(R u49 Z2902 49)⟩,⟨⟨Z347,(R (R Z4989 u12 12) u76 76),Z347,Z347⟩,⟨(R u93 Z1281 93),Z6893,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2146,Z3182⟩,⟨⟨Z510,(R (R Z5604 u56 56) u120 120),Z510,Z510⟩,(R (R (R Z1439 u12 12) u20 20) u60 60),(R u109 Z2357 109),Z3465⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6136,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R u93 Z1595 93),(R u49 Z2577 49),Z3722⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4900 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1146,Z6560,Z1146,Z1146⟩,Z1957,(R u124 Z2983 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z5011 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1330,Z7365,Z1330,Z1330⟩,Z2206,Z3260⟩,⟨⟨(R Z560 u76 76),Z5742,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u93 Z1487 93),(R u45 (R u39 Z2396 39) 45),Z3531⟩,⟨⟨(R u84 Z969 84),Z6216,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1736 u33 33),(R u113 Z2617 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),Z6368,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1821,Z2734⟩,⟨⟨Z275,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z275,Z275⟩,⟨Z1193,Z6672,Z1193,Z1193⟩,(R u39 Z1996 39),(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z403 u80 80),(R (R Z5144 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1367,Z7661,Z1367,Z1367⟩,(R u124 (R u108 Z2276 108) 124),Z3318⟩,⟨⟨(R Z719 u80 80),Z5996,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1527 93),(R u113 Z2506 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z6436,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u108 Z1852 108),Z2787⟩,⟨⟨Z300,(R (R Z4972 u12 12) u76 76),Z300,Z300⟩,⟨Z1229,Z6719,Z1229,Z1229⟩,(R (R Z2079 u103 103) u120 120),Z3105⟩,⟨⟨Z478,Z5526,Z478,Z478⟩,Z1406,(R u109 Z2328 109),Z3410⟩,⟨⟨(R u16 Z781 16),Z6072,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u29 Z1567 29),(R u49 Z2531 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4764 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1124,Z6504,Z1124,Z1124⟩,(R (R Z1920 u97 97) u103 103),(R u113 Z2928 113)⟩,⟨⟨(R Z351 u103 103),(R (R Z4993 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1293 93),Z6974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2161,Z3207⟩,⟨⟨Z531,(R (R Z5659 u56 56) u120 120),Z531,Z531⟩,(R u124 Z1446 124),(R u109 Z2361 109),Z3488⟩,⟨⟨(R u84 Z922 84),Z6156,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u16 Z1625 16),(R u49 Z2588 49),Z3738⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4908 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1153,Z6580,Z1153,Z1153⟩,Z1963,Z2997⟩,⟨⟨Z369,(R (R Z5023 u12 12) u76 76),Z369,Z369⟩,⟨Z1345,Z7514,Z1345,Z1345⟩,(R Z2212 u44 44),Z3267⟩,⟨⟨Z564,(R (R Z5785 u56 56) u120 120),Z564,Z564⟩,(R u93 Z1492 93),(R u109 Z2411 109),Z3543⟩,⟨⟨Z980,Z6232,Z980,Z980⟩,(R Z1760 u97 97),(R (R (R Z2650 u20 20) u56 56) u60 60),Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1019 84),Z6260,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u39 Z1770 39),(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z4915 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,Z6600,Z1165,Z1165⟩,Z1973,(R Z3023 u60 60)⟩,⟨⟨Z382,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z382,Z382⟩,⟨Z1353,Z7542,Z1353,Z1353⟩,(R u108 Z2220 108),Z3293⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5874,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1499 93),Z2435,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),Z6380,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1830,(R Z2758 u56 56)⟩,⟨⟨Z284,(R (R Z4955 u12 12) u76 76),Z284,Z284⟩,⟨Z1199,Z6683,Z1199,Z1199⟩,(R u39 Z2031 39),(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u1 Z426 1),Z5247,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,Z7725,Z1377,Z1377⟩,(R u108 (R Z2290 u76 76) 108),Z3333⟩,⟨⟨(R u16 Z729 16),Z6020,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u93 Z1532 93),(R u113 Z2515 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z6456,Z1095,Z1095⟩,Z1857,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z328,(R (R Z4979 u12 12) u76 76),Z328,Z328⟩,⟨(R u84 Z1238 84),Z6770,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 Z2095 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z502,Z5536,Z502,Z502⟩,Z1411,(R u45 Z2333 45),Z3430⟩,⟨⟨(R u16 Z792 16),Z6096,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u93 Z1582 93),(R u113 Z2554 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z6528,Z1135,Z1135⟩,Z1937,Z2953⟩,⟨⟨Z357,(R (R Z5002 u12 12) u76 76),Z357,Z357⟩,⟨Z1316,Z7165,Z1316,Z1316⟩,(R u108 Z2176 108),Z3232⟩,⟨⟨(R Z537 u12 12),(R (R Z5703 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,(R u124 (R u84 Z1457 84) 124),Z2381,Z3498⟩,⟨⟨Z936,Z6184,Z936,Z936⟩,(R Z1655 u80 80),(R u113 Z2604 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1023 84),Z6284,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R (R Z1812 u97 97) u103 103),Z2681⟩,⟨⟨Z247,(R (R Z4920 u12 12) u76 76),Z247,Z247⟩,⟨Z1177,Z6620,Z1177,Z1177⟩,(R u39 Z1983 39),(R u124 Z3031 124)⟩,⟨⟨Z389,(R (R Z5045 u12 12) u76 76),Z389,Z389⟩,⟨Z1357,Z7559,Z1357,Z1357⟩,(R u108 Z2225 108),Z3300⟩,⟨⟨(R u16 Z682 16),Z5964,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u29 Z1504 29),(R u108 Z2478 108),Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1039 84),Z6404,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1845,Z2780⟩,⟨⟨Z288,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z288,Z288⟩,⟨Z1215,Z6692,Z1215,Z1215⟩,(R u39 Z2037 39),(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5427 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1386,Z7793,Z1386,Z1386⟩,(R u109 Z2313 109),Z3352⟩,⟨⟨(R Z771 u80 80),Z6036,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u93 Z1536 93),(R u49 Z2524 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4742 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z6476,Z1107,Z1107⟩,(R u108 Z1864 108),(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z334,(R (R Z4984 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1251 u120 120),Z6876,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R Z2133 u97 97),Z3169⟩,⟨⟨(R Z507 u76 76),Z5591,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1435 u20 20) u60 60),(R u45 Z2337 45),Z3458⟩,⟨⟨(R u16 Z801 16),Z6124,(R u16 Z801 16),(R u16 Z801 16)⟩,(R u93 Z1592 93),(R u113 Z2558 113),Z3716⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4855 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1143,Z6548,Z1143,Z1143⟩,Z1948,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z361 16),(R (R Z5007 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1322,Z7285,Z1322,Z1322⟩,Z2182,Z3237⟩,⟨⟨Z556,Z5718,Z556,Z556⟩,(R u93 Z1484 93),(R u45 (R u39 Z2393 39) 45),Z3506⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6200,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1712,(R u113 Z2614 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3854,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1027 84),Z6360,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R (R Z1817 u97 97) u103 103),(R u113 Z2714 113)⟩,⟨⟨Z268,(R (R Z4926 u12 12) u76 76),Z268,Z268⟩,⟨Z1190,Z6660,Z1190,Z1190⟩,(R u39 Z1989 39),Z3038⟩,⟨⟨Z398,(R (R Z5056 u12 12) u76 76),Z398,Z398⟩,⟨Z1362,Z7629,Z1362,Z1362⟩,(R u108 Z2269 108),(R u124 Z3309 124)⟩,⟨⟨Z714,Z5984,Z714,Z714⟩,(R u29 Z1508 29),(R u49 Z2492 49),Z3582⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z6420,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z1849 108),(R Z2784 u120 120)⟩,⟨⟨Z293,(R (R Z4967 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1226 u20 20) u56 56),Z6708,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,Z2069,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z459,Z5510,Z459,Z459⟩,⟨Z1394,Z7846,Z1394,Z1394⟩,(R u109 Z2320 109),Z3359⟩,⟨⟨Z776,Z6060,Z776,Z776⟩,(R u29 Z1564 29),(R u49 Z2528 49),Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4749 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z6492,Z1117,Z1117⟩,(R u45 (R u39 Z1886 39) 45),Z2916⟩,⟨⟨(R Z348 u103 103),(R (R Z4990 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z6909,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2154,Z3183⟩,⟨⟨(R Z511 u76 76),(R (R Z5613 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1440,(R u109 Z2358 109),Z3467⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6140,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1606,(R u49 Z2578 49),Z3733⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4904 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1147,Z6564,Z1147,Z1147⟩,Z1960,(R u124 Z2984 124)⟩,⟨⟨Z365,(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),Z365,Z365⟩,⟨Z1336,Z7390,Z1336,Z1336⟩,Z2209,Z3261⟩,⟨⟨(R Z561 u76 76),(R (R Z5748 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 Z1488 93),(R u45 (R u39 Z2397 39) 45),Z3536⟩,⟨⟨(R u84 Z971 84),Z6220,(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z1737 u33 33),Z2626,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1031 84),Z6369,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1822,Z2742⟩,⟨⟨Z276,(R (R Z4935 u12 12) u76 76),Z276,Z276⟩,⟨Z1195,Z6676,Z1195,Z1195⟩,(R u39 Z1998 39),(R u124 Z3082 124)⟩,⟨⟨(R Z405 u80 80),(R (R Z5188 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1368,Z7662,Z1368,Z1368⟩,(R u108 Z2279 108),Z3319⟩,⟨⟨(R Z720 u80 80),Z6000,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1528 93),(R u113 Z2507 113),Z3594⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z6440,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z1853 108),(R u39 Z2803 39)⟩,⟨⟨(R u39 Z309 39),(R (R Z4973 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1230,Z6723,Z1230,Z1230⟩,(R (R Z2080 u103 103) u120 120),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z483 u12 12),(R (R Z5528 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1407,Z2329,Z3413⟩,⟨⟨(R u16 Z785 16),Z6080,(R u16 Z785 16),(R u16 Z785 16)⟩,(R u29 Z1568 29),(R u49 Z2532 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4780 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1125,Z6512,Z1125,Z1125⟩,Z1924,(R u113 Z2933 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4996 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1304 u81 81),Z7029,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u108 Z2166 108),Z3208⟩,⟨⟨(R Z533 u12 12),Z5662,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u124 (R u84 Z1448 84) 124),(R u109 Z2362 109),Z3489⟩,⟨⟨(R u84 Z923 84),Z6164,(R u84 Z923 84),(R u84 Z923 84)⟩,(R u16 Z1626 16),(R u49 Z2589 49),Z3739⟩⟩,⟨⟨⟨Z194,(R (R Z4910 u12 12) u76 76),Z194,Z194⟩,⟨Z1154,Z6584,Z1154,Z1154⟩,Z1966,Z2999⟩,⟨⟨(R u16 Z370 16),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1347,Z7523,Z1347,Z1347⟩,Z2215,Z3268⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5800,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1493 93),(R u109 Z2412 109),Z3545⟩,⟨⟨(R Z988 u81 81),Z6244,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1761 u97 97),(R (R Z2651 u20 20) u56 56),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3830,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1020 84),Z6264,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u39 Z1772 39),(R u84 Z2664 84)⟩,⟨⟨(R u65 Z227 65),(R (R Z4916 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6608,Z1167,Z1167⟩,Z1974,(R u124 Z3026 124)⟩,⟨⟨Z383,(R (R Z5040 u12 12) u76 76),Z383,Z383⟩,⟨Z1354,Z7543,Z1354,Z1354⟩,(R u108 Z2222 108),Z3294⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5890,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1501 29),(R u16 Z2455 16),Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1036 84),Z6392,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1831,(R Z2760 u56 56)⟩,⟨⟨Z285,(R (R Z4957 u12 12) u76 76),Z285,Z285⟩,⟨Z1201,Z6684,Z1201,Z1201⟩,(R u39 Z2032 39),(R u124 Z3089 124)⟩,⟨⟨Z429,Z5249,Z429,Z429⟩,⟨Z1380,Z7728,Z1380,Z1380⟩,(R u45 Z2301 45),Z3335⟩,⟨⟨Z750,Z6024,Z750,Z750⟩,(R u93 Z1533 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4738 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,Z6460,Z1096,Z1096⟩,(R u108 Z1858 108),(R Z2835 u120 120)⟩,⟨⟨Z329,(R (R Z4980 u12 12) u76 76),Z329,Z329⟩,⟨(R u84 Z1239 84),Z6798,(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2110 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z503,Z5541,Z503,Z503⟩,Z1412,(R u45 Z2334 45),Z3451⟩,⟨⟨(R u16 Z793 16),Z6100,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u93 Z1583 93),(R u113 Z2555 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4834 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z6532,Z1137,Z1137⟩,Z1939,Z2965⟩,⟨⟨(R u16 Z358 16),(R (R Z5003 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1317,Z7169,Z1317,Z1317⟩,(R u108 Z2177 108),Z3233⟩,⟨⟨Z550,(R (R Z5704 u56 56) u120 120),Z550,Z550⟩,(R u29 Z1475 29),(R u45 Z2383 45),Z3500⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6188,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R Z1656 u80 80),(R u113 Z2605 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1024 84),Z6288,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2682 49)⟩,⟨⟨Z262,(R (R Z4922 u12 12) u76 76),Z262,Z262⟩,⟨Z1180,Z6624,Z1180,Z1180⟩,(R u39 Z1984 39),(R u124 Z3032 124)⟩,⟨⟨Z391,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z391,Z391⟩,⟨Z1358,Z7570,Z1358,Z1358⟩,Z2230,(R u124 Z3302 124)⟩,⟨⟨(R u16 Z683 16),Z5968,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u29 Z1505 29),(R Z2485 u80 80),Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1040 84),Z6408,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u108 Z1846 108),(R Z2781 u120 120)⟩,⟨⟨Z289,(R (R Z4964 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1222 u20 20),Z6697,(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u39 Z2039 39),(R u124 Z3093 124)⟩,⟨⟨(R u65 Z446 65),Z5432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z7810,Z1389,Z1389⟩,(R u109 Z2315 109),Z3353⟩,⟨⟨(R Z772 u80 80),Z6040,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u29 Z1554 29),(R u49 Z2525 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4744 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1108,Z6480,Z1108,Z1108⟩,Z1871,(R Z2839 u103 103)⟩,⟨⟨Z340,(R (R Z4985 u12 12) u76 76),Z340,Z340⟩,⟨(R u29 Z1255 29),Z6880,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2136,Z3180⟩,⟨⟨(R Z508 u76 76),Z5592,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R (R Z1437 u12 12) u20 20) u60 60),(R u45 Z2338 45),Z3463⟩,⟨⟨Z883,Z6128,Z883,Z883⟩,(R u93 Z1593 93),Z2575,Z3719⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4872 u56 56) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1144,Z6552,Z1144,Z1144⟩,Z1951,(R u124 Z2973 124)⟩,⟨⟨(R u16 Z362 16),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1323,Z7312,Z1323,Z1323⟩,Z2187,Z3258⟩,⟨⟨Z557,(R (R Z5721 u56 56) u120 120),Z557,Z557⟩,(R u93 Z1485 93),(R u45 Z2394 45),Z3527⟩,⟨⟨(R u84 Z967 84),Z6204,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1733 u33 33),(R u113 Z2615 113),Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3855,Z35,Z35⟩,⟨(R u84 Z1028 84),Z6364,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1818,(R u113 Z2719 113)⟩,⟨⟨Z269,(R (R Z4931 u12 12) u76 76),Z269,Z269⟩,⟨Z1191,Z6664,Z1191,Z1191⟩,(R u39 Z1990 39),Z3051⟩,⟨⟨(R Z400 u80 80),(R (R Z5069 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1364,Z7639,Z1364,Z1364⟩,(R u124 (R u108 Z2271 108) 124),(R Z3314 u120 120)⟩,⟨⟨Z715,Z5988,Z715,Z715⟩,(R u29 Z1509 29),(R u49 Z2496 49),Z3585⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1062 29),Z6428,(R u29 Z1062 29),(R u29 Z1062 29)⟩,Z1850,Z2785⟩,⟨⟨Z295,(R (R Z4968 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1227 u20 20) u56 56),Z6712,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,Z2071,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z465,Z5521,Z465,Z465⟩,⟨Z1396,Z7848,Z1396,Z1396⟩,(R u109 Z2323 109),Z3366⟩,⟨⟨(R u16 Z779 16),Z6064,(R u16 Z779 16),(R u16 Z779 16)⟩,(R u29 Z1565 29),(R u49 Z2529 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4750 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z6496,Z1119,Z1119⟩,(R u109 Z1905 109),(R u113 Z2921 113)⟩,⟨⟨(R Z349 u103 103),(R (R Z4991 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),Z6914,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2156,Z3205⟩,⟨⟨Z512,Z5618,Z512,Z512⟩,(R u124 Z1443 124),(R u109 Z2359 109),Z3469⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6148,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u16 Z1623 16),(R u49 Z2579 49),Z3735⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4906 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1148,Z6568,Z1148,Z1148⟩,Z1961,(R u124 Z2985 124)⟩,⟨⟨Z366,(R (R Z5020 u12 12) u76 76),Z366,Z366⟩,⟨Z1341,Z7493,Z1341,Z1341⟩,(R Z2210 u44 44),Z3263⟩,⟨⟨(R Z562 u76 76),(R (R Z5749 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1489 93),(R u45 Z2398 45),Z3538⟩,⟨⟨(R u84 Z972 84),Z6224,(R u84 Z972 84),(R u84 Z972 84)⟩,Z1756,Z2628,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1032 84),Z6370,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1824,Z2754⟩,⟨⟨Z277,(R (R Z4952 u12 12) u76 76),Z277,Z277⟩,⟨Z1196,Z6680,Z1196,Z1196⟩,(R u39 Z1999 39),(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z406,(R (R Z5218 u56 56) u120 120),Z406,Z406⟩,⟨Z1369,Z7663,Z1369,Z1369⟩,(R u124 (R u108 Z2280 108) 124),Z3320⟩,⟨⟨(R Z721 u80 80),Z6008,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u93 Z1529 93),(R u113 Z2508 113),Z3595⟩⟩,⟨⟨⟨Z88,(R (R Z4733 u12 12) u76 76),Z88,Z88⟩,⟨(R u93 Z1082 93),Z6444,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1854,(R u39 Z2807 39)⟩,⟨⟨(R u39 Z310 39),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u84 Z1232 84),Z6736,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R (R Z2081 u103 103) u120 120),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z485 u12 12),Z5531,(R Z485 u12 12),(R Z485 u12 12)⟩,Z1408,(R u45 Z2330 45),Z3417⟩,⟨⟨(R u16 Z786 16),Z6084,(R u16 Z786 16),(R u16 Z786 16)⟩,(R u29 Z1569 29),(R u113 Z2551 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4809 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z6516,Z1131,Z1131⟩,Z1928,(R u113 Z2934 113)⟩,⟨⟨Z353,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z353,Z353⟩,⟨Z1307,Z7033,Z1307,Z1307⟩,Z2171,Z3209⟩,⟨⟨(R Z534 u12 12),(R (R Z5668 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,(R u84 Z1450 84),(R u109 Z2363 109),Z3491⟩,⟨⟨(R u84 Z924 84),Z6168,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1628,(R u49 Z2590 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4911 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,Z6588,Z1155,Z1155⟩,Z1969,Z3015⟩,⟨⟨(R u16 Z371 16),(R (R Z5027 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1348,Z7531,Z1348,Z1348⟩,(R u108 Z2217 108),Z3274⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5812 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1495 93),(R u109 Z2420 109),Z3546⟩,⟨⟨(R u84 Z1016 84),Z6248,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R Z1762 u97 97),(R (R Z2652 u20 20) u60 60),Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23761 ok23761)
