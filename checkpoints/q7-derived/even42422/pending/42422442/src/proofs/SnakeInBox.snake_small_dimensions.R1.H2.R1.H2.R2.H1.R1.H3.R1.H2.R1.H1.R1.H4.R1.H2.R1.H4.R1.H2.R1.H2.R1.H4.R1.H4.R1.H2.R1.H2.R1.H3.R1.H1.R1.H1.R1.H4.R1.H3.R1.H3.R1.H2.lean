import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s40827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 7969930278730879074340) (lf 57349)) (node (lf 10847144907794593103878) (lf 12214255632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 9298077834343338311710) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 1130538756333289492) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1188989884648439812) (lf 3293523) (lf 9076843033735778336848) (lf 1188989884648439812)) (node (lf 3154436111) (lf 1008906378532012048) (lf 3154436111) (lf 3154436111)) (node (lf 1663051) (lf 9371756731943835041836) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1130522267014070342) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 548880) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262711230546) (lf 7896125297933001785398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1958097) (lf 8707529810309797806088) (lf 1958097) (lf 1958097))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 15033172046) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1130537656016338952) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 9076536752677232869390) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1335431) (lf 3195173) (lf 7969930279830390702118) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1144000075715018768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 900814494748966956) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 1130494776941264932) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 138546787237904) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832771277) (lf 9372080991117006307372) (lf 14832771277) (lf 14832771277)) (node (lf 15906726091) (lf 1130533262801600592) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 11677581358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 1135017065582280776) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566579) (lf 9076689871766028861448) (lf 8389566579) (lf 8389566579))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 7822194192156302082076) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1130517865075179532) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 8781587005880947834894) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 7969930289725995352120) (lf 10000375941)) (node (lf 1044936279962468488) (lf 105564391079952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126458200121478) (lf 900818892795478068) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047258149) (lf 1107975678689460260) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3195245) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 7822338317239982850094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 1130534363923857512) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516339626117) (lf 13423108168) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1135030259721961550) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 9002650696090946486284) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123158188507292) (lf 918839882200670272) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091037) (lf 9371864809538799108124) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 2089185) (lf 9002947938064399990804) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 9002947965552190685254) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 819750793317302288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013063) (lf 954875282463555660) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986815079) (lf 1130537658029604902) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025331) (lf 138549069316126) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 8265006135112823734324) (lf 15101206733) (lf 15101206733)) (node (lf 13503516619794991923246) (lf 1130538762775740532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256777044239291965446) (lf 92369916755996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288703145) (lf 139650862661696) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 738675560167014408) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 7674737324360576057356) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 116553870327875) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9297933719155262193694) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1130537656418992142) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3277079) (lf 9002947946860493013028) (lf 548869)) (node (lf 96218610196615) (lf 638992) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758963845) (lf 1134993975838097438) (lf 13758963845) (lf 13758963845)) (node (lf 1843421) (lf 1130504671606538262) (lf 1843421) (lf 1843421))) (node (node (lf 110512261111941) (lf 3539285) (lf 9003056061838852423768) (lf 110512261111941)) (node (lf 61026049810447) (lf 105558351282192) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 8265006130714777223212) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1130533262130511942) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 98959536447504) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796951) (lf 112161729380396) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416787) (lf 1144014369366589494) (lf 16443416787) (lf 16443416787)) (node (lf 1908945) (lf 8707601867903835865096) (lf 1908945) (lf 1908945))) (node (node (lf 1286173) (lf 900814494413422636) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 123159530176596) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 698139315498287116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338057388088) (lf 7305739393590442262542) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 729663413244969092) (lf 3162407) (lf 9076734924254977064998) (lf 729663413244969092)) (node (lf 128104447402149) (lf 819741997224149008) (lf 128104447402149) (lf 128104447402149)) (node (lf 47833655336967) (lf 1008900885806055468) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990885) (lf 936838892849070116) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 1144052852273938448) (lf 4362461229) (lf 4362461229)) (node (lf 14832738445) (lf 7084369475098456277038) (lf 14832738445) (lf 14832738445)) (node (lf 15772246187) (lf 1130538760359821392) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 1376323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 138550143057966) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 954875276826361932) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 9076734907762302648328) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 918833290969448500) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 6641611578635998052380) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8781623034677966864398) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3359031) (lf 9076734934150581715000) (lf 1220741)) (node (lf 11611234443) (lf 117659019165712) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 1135006073419169844) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 11275583518) (lf 16308920467) (lf 16308920467)) (node (lf 44535523155985) (lf 9298113871936450363438) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484269) (lf 1130538761970434152) (lf 16980484269) (lf 16980484269))) (node (node (lf 810733704834072708) (lf 13690830915) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 9372081013107238862932) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7305649320498383061004) (lf 8523800663) (lf 8523800663))) (node (node (lf 303139) (lf 109962102161480) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9298113862040845713436) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1130512367651176462) (lf 14832803997) (lf 14832803997)) (node (lf 2072769) (lf 9003056024455457079316) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 8781623065464292442182) (lf 13355786375)) (node (lf 103915460010125) (lf 1135002771930857488) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 1008922876038611028) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 1130517868027969592) (lf 7449927751) (lf 7449927751))) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916265447589) (lf 12080971828) (lf 103916265447589) (lf 103916265447589)) (node (lf 102158438002440724053245970) (lf 918833285265195060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 7305541231908302716936) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897448) (lf 117661166649416) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 891797947497889800) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280234678) (lf 7969930265536739541004) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229469349) (lf 139646433083459) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 7379481342685233922078) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 738675560972320788) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 9076734915458884042774) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 8707908128071660404772) (lf 286739)) (node (lf 127004935774343) (lf 16912449552) (lf 127004935774343) (lf 127004935774343)) (node (lf 15369674957) (lf 9298122870339612098590) (lf 15369674957) (lf 15369674957)) (node (lf 1843409) (lf 1130522263792844822) (lf 1843409) (lf 1843409))) (node (node (lf 900812293645844612) (lf 3490135) (lf 9076897081329353392216) (lf 900812293645844612)) (node (lf 131403384971431) (lf 109956397858832) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504266) (lf 9371846803936382615596) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 128108608430249) (lf 1130538759688732742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957261) (lf 116553869975568) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443449557) (lf 9298167919530025418806) (lf 16443449557) (lf 16443449557)) (node (lf 16577896691) (lf 7969822176946659196936) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312397) (lf 963864889196724268) (lf 10537312397) (lf 10537312397)) (node (lf 1466523) (lf 138552827412566) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8781478919489890746382) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8707908129171172032550) (lf 2483101701)) (node (lf 101716168319113) (lf 86866653331472) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 864786797241565230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 167130062766124) (lf 95667980976156) (lf 167130062766124) (lf 167130062766124)) (node (lf 52232238784583) (lf 7896026214343152943150) (lf 52232238784583) (lf 52232238784583)) (node (lf 68726792233005) (lf 1130533263338471512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 11678277678) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 109963242962996) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 9298113888429124780108) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461525) (lf 8707908112678497615880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014031999119) (lf 1008905283517022260) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 9371729701549977747484) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 1130534357749841932) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 9003056021156922195982) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 9003056044246666379320) (lf 1543577607)) (node (lf 15771984011) (lf 783720896249823248) (lf 15771984011) (lf 15771984011)) (node (lf 57730333810761) (lf 1008906383364194358) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 7527091336166825705524) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1108015258624950299) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519248516) (lf 14362001475) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 139650191573046) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 698134917183275016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 9076536751577721241612) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 1144024267454660680) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 810740302507048990) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 1130522263255973902) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 9076861042636729712710) (lf 11208417415)) (node (lf 1062952877763674276) (lf 918833285130780688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027399305) (lf 6641611587432091074604) (lf 14027399305) (lf 14027399305)) (node (lf 6912794663) (lf 1062950677531951160) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 13691584588) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 9372080995515052818484) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 9076428662987640897544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 94569275613228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 13690847308) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 972862740790706184) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986913385) (lf 8707908114877520871436) (lf 7986913385) (lf 7986913385))) (node (node (lf 6641602578041397330052) (lf 1135030262339436640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592313) (lf 7822230222052832739358) (lf 4362592313) (lf 4362592313)) (node (lf 14967038111) (lf 1130512368053829652) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 9076626837863919976486) (lf 1204357)) (node (lf 127005875298439) (lf 864776894657298448) (lf 127005875298439) (lf 127005875298439)) (node (lf 116561924391044) (lf 9372080983420424912926) (lf 116561924391044) (lf 116561924391044)) (node (lf 827459) (lf 1130534358420930582) (lf 827459) (lf 827459))) (node (node (lf 1006739467) (lf 3490139) (lf 9076870070726705397868) (lf 1006739467)) (node (lf 131403384938639) (lf 112155421147152) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9371900847131911159852) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 1130522267685158992) (lf 15638012073) (lf 15638012073))) (node (node (lf 1543675923) (lf 138549404860432) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803989) (lf 918839882334961728) (lf 14832803989) (lf 14832803989)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 810743601377476654) (lf 14832345229) (lf 14832345229)) (node (lf 2056347) (lf 139654889193596) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 8781541969884674048014) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 828755251310133384) (lf 1144001175226662928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200129735) (lf 1008901985317683246) (lf 126458200129735) (lf 126458200129735)) (node (lf 1089999768121016482) (lf 1071946881670430756) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 9298023799943902789678) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 1130538760896692312) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981059645083369476) (lf 12214362166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418967) (lf 117659824472116) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 9372081008709192351820) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 9076861008551869251592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15101075615) (lf 100060793167926) (lf 15101075615) (lf 15101075615)) (node (lf 12685058205) (lf 8265042150715703230492) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130538755796418572) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 7674674278363839266836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 9076897063737167347768) (lf 2617368583)) (node (lf 7315234853) (lf 94563234840592) (lf 7315234853) (lf 7315234853)) (node (lf 14027399367) (lf 109962437705800) (lf 14027399367) (lf 14027399367)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 10603839518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396576851988690042896) (lf 9297978767246163886132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438324271) (lf 1099009161364930670) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331252) (lf 116561118134336) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1777753) (lf 698139315229851656) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 8560117989505461846028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 1008918473160097859) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 6420241643651337650206) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 1130533258372415502) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 7305739397988488773654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359055) (lf 9002983999846767853648) (lf 1122313)) (node (lf 1062952877763625100) (lf 900819985864507408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668971721) (lf 9297942734051098345516) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1130537659237564472) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3473791) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 15033761888) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 900819986267308086) (lf 1744981) (lf 1744981)) (node (lf 1958125) (lf 8559928836122088685576) (lf 1958125) (lf 1958125))) (node (node (lf 963870386419851398) (lf 112161461657676) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 138552156323916) (lf 1007679) (lf 1007679)) (node (lf 119311374647496) (lf 1062934733338279944) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986815033) (lf 7305649321597894688782) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368103) (lf 1376272) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 819741998834958366) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 1062934734143586324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 7969885242734605287460) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8560226089090658467876) (lf 90117)) (node (lf 10847144912192639614982) (lf 12885426192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 9371864810638310735902) (lf 680003) (lf 680003)) (node (lf 15101321433) (lf 738675561106538518) (lf 15101321433) (lf 15101321433))) (node (node (lf 1188989885118226438) (lf 3342675) (lf 9003074071839315427408) (lf 1188989885118226438)) (node (lf 7449468967) (lf 1135007169977434128) (lf 7449468967) (lf 7449468967)) (node (lf 5302231115) (lf 8264961094718503436332) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1044943975603830854) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973581) (lf 11275624464) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 100067101294636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544200349672429731860) (lf 8265060179407863906358) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941737) (lf 7969669054559328321544) (lf 1941737) (lf 1941737))) (node (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 16912449614) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1130538755527983112) (lf 761931) (lf 761931)) (node (lf 7047159865) (lf 7674593210272011567118) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1204363) (lf 3227941) (lf 8707800042780114944038) (lf 1204363)) (node (lf 8486322024707295297670) (lf 774706000279355408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 918828893258481708) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 1130504672546062372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 139646433083408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906513101) (lf 6715425586424339398702) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 1071971070926241872) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 116559910174766) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1144024264971239496) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 7969930263337716285448) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 8264916049926136627228) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 972862741059141644) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 9076734911060837531662) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 8560226100085774745656) (lf 11074117765)) (node (lf 1044936279962452104) (lf 109962437656592) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 918833291304992820) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1130538757407031332) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 3244397) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 8265060175009817395246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 1099005862830047336) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1144037459110920270) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 6789077436038792790028) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 123158188507292) (lf 105558351306816) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 1134992876326469660) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989)) (node (lf 2089153) (lf 8707836061681529323540) (lf 2089153) (lf 2089153)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9076734941847163109446) (lf 9597689991)) (node (lf 95119232770189) (lf 864786790262095888) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 1008918477992099916) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 1107976778201088038) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 9298023803242437673012) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503584176538449985582) (lf 5239505895649074839560) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992488) (lf 112163608428616) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288983) (lf 1130493675550572552) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 7969885229540465754124) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95119098552453) (lf 117658683621454) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 6641611579735509680158) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1107970730014720014) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 7969930271034297679894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 9076734923155465437220) (lf 90119)) (node (lf 127005338443943) (lf 14227767312) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369674953) (lf 1144001175227056158) (lf 15369674953) (lf 15369674953)) (node (lf 15101272273) (lf 891797948437413910) (lf 15101272273) (lf 15101272273))) (node (node (lf 92368171745412) (lf 3359063) (lf 9076843038133824847960) (lf 92368171745412)) (node (lf 61026049777679) (lf 954868679756480528) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656552321162) (lf 9371810775139363586092) (lf 128656552321162) (lf 128656552321162)) (node (lf 1621353597059760200) (lf 1071965573368102982) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5435957263) (lf 100066497314832) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 11543363628) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916693) (lf 8265096208204882935862) (lf 14295916693) (lf 14295916693)) (node (lf 130857723298000) (lf 8707610875103090622472) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10478020865789331144716) (lf 918828892922937388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 138552693194836) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 1693417238545760312) (lf 7674674275065304383502) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8707836071577133973542) (lf 1089541)) (node (lf 101716168335497) (lf 864777994168942608) (lf 101716168335497) (lf 101716168335497)) (node (lf 98530627489893313900199942) (lf 1135001675372658732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1130517866685792292) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 86871887822876) (lf 3154485265) (lf 3154485265)) (node (lf 15906480269) (lf 7379517380278345973806) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234301610) (lf 1044953871208480856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 139649654702126) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 963882476215320652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 8560262102494514708488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966579351) (lf 918833285130903604) (lf 14966579351) (lf 14966579351)) (node (lf 4094009373) (lf 6715398554930970476572) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1062934733606715404) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 9002983963562884136974) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3424567) (lf 8560262128882793775160) (lf 1351813)) (node (lf 15772000427) (lf 123156577386512) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 1144013272673927220) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 936839992360697894) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 8265105211006091182126) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 1130534364192292972) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848892909928580) (lf 639043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9298167937122211463254) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7674584201973245181964) (lf 8523800631) (lf 8523800631))) (node (node (lf 319523) (lf 109956397858883) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 936833944174329870) (lf 16980353229) (lf 16980353229)) (node (lf 1843393) (lf 9076861015148939018260) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 9076770970644182138950) (lf 10134610055)) (node (lf 130304812884133) (lf 1144009971319816208) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 1008923975550238806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1130522266074546232) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 12215189558) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 8265096207105371308084) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 7674476113383164837896) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532881064) (lf 123158724870216) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973385289) (lf 1130512367248523272) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 8707800028486463782924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 1008922871206674499) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 7822203200455068467230) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 1130493676355878932) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 8707836062781040951318) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 8781713118765142343716) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 17046683664) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295867525) (lf 9371909846634584522782) (lf 14295867525) (lf 14295867525)) (node (lf 843877) (lf 1044920335768289302) (lf 843877) (lf 843877))) (node (node (lf 109962438189190) (lf 3359067) (lf 9003074085033454960744) (lf 109962438189190)) (node (lf 131403384971407) (lf 963880277192015888) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052440094493458444) (lf 1008900880974069804) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638241481) (lf 972891874627551259) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957257) (lf 116553870237712) (lf 5435957257) (lf 5435957257)) (node (lf 65424633258007) (lf 138550008840236) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368533) (lf 9371954895824997842998) (lf 14564368533) (lf 14564368533)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684861589) (lf 1008900885470511148) (lf 12684861589) (lf 12684861589)) (node (lf 2056371) (lf 139652339056726) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9002839848374808018958) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 9076861025044543668262) (lf 1409392645)) (node (lf 128105521160357) (lf 954849988058529808) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 900815594260594734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932933) (lf 3309923) (lf 42333143932933) (lf 42333143932933)) (node (lf 167128854790160) (lf 98966515908636) (lf 167128854790160) (lf 167128854790160)) (node (lf 61028331806791) (lf 8264961095818015064110) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429720636300764741676) (lf 1071975468972752984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182836931262867980292) (lf 11677491246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 112162266251316) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 8265105227498765598796) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 9076842994153359736840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 1144013272338382900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 8264961085922410414108) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1098963530625744908) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 9076843020541638803512) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 819749693805658128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 963875884648546368) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 1044926383417786406) (lf 1941733) (lf 1941733))) (node (node (lf 918828891447050372) (lf 3277175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 819754093462863924) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 1108015261108060268) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 109964048269376) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1130480481410842632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 6789149493632830849036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 1144024264971190339) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 900812295054622750) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1044920335231418382) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7969732112650693017622) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 8560262142076933308496) (lf 13355901063)) (node (lf 1062944631225090188) (lf 98961281417232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638143177) (lf 7379481350381815316524) (lf 15638143177) (lf 15638143177)) (node (lf 16040927463) (lf 1130533261190987832) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 1376334) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 864791189248278582) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 6789041405042750504968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191810515078) (lf 95668787241006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 116561923440716) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 1130522262853320712) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 9076842996352382992396) (lf 7986913369) (lf 7986913369))) (node (node (lf 8412490009117514285188) (lf 1144052854756982908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575929) (lf 9371756724247253647390) (lf 4362575929) (lf 4362575929)) (node (lf 17114587295) (lf 1130522263658627092) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 7674674287159932289060) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 7969885243834116915238) (lf 1335429)) (node (lf 6715398561535624495238) (lf 900805692213133328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125358017413252) (lf 783720904437121068) (lf 125358017413252) (lf 125358017413252)) (node (lf 876647) (lf 1130537656955863062) (lf 876647) (lf 876647))) (node (node (lf 2885804043) (lf 3539291) (lf 9076897092324469669996) (lf 2885804043)) (node (lf 131404458745999) (lf 954875276826345488) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480331) (lf 9298122878036193493036) (lf 15906480331) (lf 15906480331)) (node (lf 1049465172316979368) (lf 1044949473161969744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5570207763) (lf 138546787147792) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416725) (lf 9298113881832055013440) (lf 16443416725) (lf 16443416725)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 900815593925050414) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 900812294920405020) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 891797947766325260) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347548) (lf 9076689875064563744782) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 8781541992974418231352) (lf 10000343173)) (node (lf 1044936279962468516) (lf 94569274638352) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117661167575174) (lf 1135002774884286510) (lf 117661167575174) (lf 117661167575174)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 9371810776238875213870) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 1062977065811017832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1135023662652096590) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 6789041407241773760524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15101075613) (lf 963870386754863158) (lf 15101075613) (lf 15101075613)) (node (lf 16980091061) (lf 9298059818845317169180) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130485979371716622) (lf 6241755165) (lf 6241755165)) (node (lf 2089213) (lf 9002839851673342902292) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 7969930297422576746566) (lf 4764852231)) (node (lf 7315365933) (lf 1135001672419213328) (lf 7315365933) (lf 7315365933)) (node (lf 14564270279) (lf 1008916278968844360) (lf 14564270279) (lf 14564270279)) (node (lf 1876133) (lf 1071947981182058534) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 116558836432926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632502292496) (lf 7527136372163099492404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438291503) (lf 1130537662861443182) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256632915856606773254) (lf 16912449603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 1130484879457419272) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805995245751) (lf 8707691942095406694412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773132750418740527108) (lf 1135019267223158860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 7084324430306089467934) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 7969822184643240591382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188959098322862084) (lf 3457359) (lf 9076770976141740277840) (lf 1188959098322862084)) (node (lf 1433647) (lf 918834384642424848) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 9371729710346070769708) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 1130538758749208632) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3506559) (lf 95668115988618) (lf 95668115988618)) (node (lf 6936804533563976614036) (lf 16912810108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158293) (lf 8265042165009354391606) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040960209) (lf 8707502788712033533960) (lf 16040960209) (lf 16040960209))) (node (node (lf 7896026205551422750854) (lf 11275624526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687688) (lf 1130533257969762312) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986683961) (lf 7674584203072756809742) (lf 7986683961) (lf 7986683961))) (node (node (lf 30239724199943) (lf 11543085072) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 8264961087021922041886) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 1130533258775068692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326223) (lf 8707755005684329529380) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 8707800041680603316260) (lf 155653)) (node (lf 88859811120685952352403462) (lf 13422362640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867593) (lf 954849988058923038) (lf 14295867593) (lf 14295867593)) (node (lf 1843423) (lf 1130493676490096662) (lf 1843423) (lf 1843423))) (node (node (lf 1188989885118226436) (lf 3391829) (lf 9076861048134287851600) (lf 1188989885118226436)) (node (lf 4228243471) (lf 1144014369366392848) (lf 4228243471) (lf 4228243471)) (node (lf 15772262603) (lf 9297978762848117375020) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130531063107223622) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 94568939094032) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 105564659515436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1008906378532208694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906709713) (lf 8707538817509052563464) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269907) (lf 810742495423397932) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 17046683726) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 698136016963354636) (lf 761883) (lf 761883)) (node (lf 1693418338862825560) (lf 7969741115451901263886) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8781587019075087368230) (lf 1335435)) (node (lf 101716168335525) (lf 783713199668314128) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435608825863) (lf 94569274916908) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892581) (lf 891802896575283236) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1135023662652096528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432077) (lf 7084360467899201519662) (lf 14027432077) (lf 14027432077)) (node (lf 16040943819) (lf 1130534362313244752) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 117659421818926) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 8265105225299742343240) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 8560226073697495678984) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777399822) (lf 1144009973803499566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9297933718055750565916) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1130522263121756172) (lf 1663131) (lf 1663131)) (node (lf 16980549869) (lf 8560262105793049591822) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1155205) (lf 3391797) (lf 8781587028970692018232) (lf 1155205)) (node (lf 1400875) (lf 11274928144) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 98967321428020) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 3162479) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 138548935098396) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9298077843139431333934) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1130537662458789992) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 13690830883) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1144052852273938510) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 8707538819708075819020) (lf 2023543) (lf 2023543))) (node (node (lf 15033958558) (lf 954868679756505152) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 1144000075715428380) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1130504671069667342) (lf 14832804045) (lf 14832804045)) (node (lf 17114603713) (lf 9002983966861419020308) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 8560262136579375169606) (lf 10134560903)) (node (lf 130303739125925) (lf 900815587817930768) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 123156577386574) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1130538757541249062) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322573477) (lf 11544100908) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 7822320306140008218676) (lf 1728595) (lf 1728595)) (node (lf 13503584176538181550126) (lf 6051162634893771505672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 118208171532435) (lf 810737553593761820) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 13422411848) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 1130494775062216712) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365782) (lf 8707754992490189996044) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125905692598437) (lf 117653516173379) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 6715398556030482104350) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1130538755930636302) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 8707800033984021921814) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 8707836070477622345764) (lf 155659)) (node (lf 100616656707719) (lf 14362001424) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295834757) (lf 9298113863140357341214) (lf 14295834757) (lf 14295834757)) (node (lf 15101272273) (lf 1130512368188047382) (lf 15101272273) (lf 15101272273))) (node (node (lf 109960357789828) (lf 3408215) (lf 8781713147352444665944) (lf 109960357789828)) (node (lf 91277957943849737030778894) (lf 1135012667535654928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1130534361642156102) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957193) (lf 112161125400592) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319253) (lf 9298113876334496874550) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 7305739390291907379208) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 94568939372588) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 139652204838996) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 7969822180245194080270) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3227943) (lf 8781623047872106397734) (lf 872488965)) (node (lf 128105521160359) (lf 900806791724777488) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 810743601713020974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 972867689868099620) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3162467) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461201) (lf 11275567132) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132620) (lf 7527091332868290822190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1130531064315183192) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505339063) (lf 100067638165556) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 1135019264605536332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576181) (lf 8707836055084459556872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095695) (lf 954862087988478004) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 8264925057125391384604) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 1130533258238197772) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 8707908115977032499214) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3506487) (lf 9002983986652628320312) (lf 1105927)) (node (lf 11745452171) (lf 138549740404752) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 900819992307105846) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 1130517866820010022) (lf 1908965) (lf 1908965))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 9371909855430677545006) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519248530) (lf 14228414548) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 9371954913417183887446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7969732107153134878732) (lf 7986667575) (lf 7986667575))) (node (node (lf 352291) (lf 963880282359513160) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 9371954881531346681884) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130517865209397262) (lf 14832738461) (lf 14832738461)) (node (lf 139654889996480) (lf 9076897043945958047764) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 8781695123058330501190) (lf 11208351879)) (node (lf 130303739076749) (lf 819754091852234768) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335817) (lf 1135030262674980960) (lf 14564335817) (lf 14564335817)) (node (lf 7986798663) (lf 1044936279022436408) (lf 7986798663) (lf 7986798663))) (node (node (lf 81605370723245044590043146) (lf 3506557) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 134702859493557) (lf 12886278208) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 8265105214304626065460) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 7969624018563054534664) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 138551887888456) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 936833943771676680) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 9076734909961325903884) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 9297942726354516951070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 1130494775867523092) (lf 15101321375) (lf 15101321375)) (node (lf 3260681) (lf 8707908120375079010326) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9076861023945032040484) (lf 1106053)) (node (lf 127005875364007) (lf 774704900767711248) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609349) (lf 9298167906335885885470) (lf 15369609349) (lf 15369609349)) (node (lf 876645) (lf 1130531059885998102) (lf 876645) (lf 876645))) (node (node (lf 109962438189188) (lf 3391835) (lf 9076861061328427384936) (lf 109962438189188)) (node (lf 105015105872015) (lf 1008916274136809488) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1135001672419491884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241449) (lf 972891879123910736) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389073414974177288) (lf 117658683621392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 9372080996614564446262) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345237) (lf 1135001675037114412) (lf 14832345237) (lf 14832345237)) (node (lf 1400987) (lf 138553498501216) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9076626824669780443150) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 7674737348549831868472) (lf 2483134469)) (node (lf 128104447385737) (lf 1008893184392282128) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 95668786544686) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062766096) (lf 100066027552796) (lf 167130062766096) (lf 167130062766096)) (node (lf 44535523106831) (lf 9297978763947629002798) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484331) (lf 1130534362850115672) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046450943836164) (lf 12080930868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 12080234548) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 9298122895628379537484) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664330421) (lf 8781713103371979554824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12953313437) (lf 918834390481076278) (lf 12953313437) (lf 12953313437)) (node (lf 12953559197) (lf 9297978754052024352796) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 1130537656284774412) (lf 8389369941) (lf 8389369941)) (node (lf 17114783983) (lf 7674584206371291693076) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 9076861034940148318264) (lf 4764803079)) (node (lf 1417261) (lf 900814488306286608) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1008911880922333248) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 3375481) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 7822239241346715402292) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 1108015258960576620) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 698136016694919176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113039213249465437307715638) (lf 7674674273965792755724) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1400995) (lf 112155421147203) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 1008898686111711262) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130531059349127182) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 9076536757075279380502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 8707836094666878156880) (lf 13356032135)) (node (lf 1062952877763674252) (lf 954862082686615568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564270217) (lf 783720898397323308) (lf 14564270217) (lf 14564270217)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 14228455508) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 8265006136212335362102) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 7674485120582419595272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 98967322124340) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 117661435084876) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 1044920334828765192) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986913337) (lf 8781713105571002810380) (lf 7986913337) (lf 7986913337))) (node (node (lf 8412526037914533249156) (lf 10469212176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 7379517371482252951582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8707691955289546227748) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 8781541983078813581350) (lf 1138823)) (node (lf 8486322024707362447522) (lf 954848888546885648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125358554284164) (lf 810742502201393196) (lf 125358554284164) (lf 125358554284164)) (node (lf 843843) (lf 1130538756467507222) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 1135019264605519888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980237) (lf 9298167914032467279916) (lf 13758980237) (lf 13758980237)) (node (lf 7449976939) (lf 1130531063778312272) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570224147) (lf 139648916504592) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 109962840309806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 954873077803106376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414155484147122316) (lf 918829992434565166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 1008898685977493532) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1130512367516958732) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 7969930266636251168782) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 9002902921859335503928) (lf 11074084997)) (node (lf 1044928033423917192) (lf 95668786282512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 126457260597382) (lf 1144009974139043886) (lf 126457260597382) (lf 126457260597382)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92487031301390908245950482) (lf 10469621788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 900815588220796974) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1008923970718318670) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 7674485122781442850828) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12886196380) (lf 1008906383028650038) (lf 12886196380) (lf 12886196380)) (node (lf 12684992669) (lf 7822338307344378200092) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 17114833121) (lf 7969930269934786052116) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 8560226107782356140102) (lf 2617434119)) (node (lf 7315234829) (lf 1144008871808172048) (lf 7315234829) (lf 7315234829)) (node (lf 15638012103) (lf 1135017068535447624) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455))) (node (node (lf 43431850270727) (lf 3506553) (lf 43431850270727) (lf 43431850270727)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502259728) (lf 864790089736650804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438094895) (lf 1108016360619688046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10256777031044682629126) (lf 17046986878) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107974313) (lf 123158187999296) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603593) (lf 698140414741495816) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323415) (lf 9002839847275296391180) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348923200854310916) (lf 1135019264605519939) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 774706002561171486) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 1130534357884059662) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 9002839852772854530070) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 8707908152260916215888) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 100060793061392) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906121) (lf 810742496161595436) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 936857584546742342) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 3539327) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759972) (lf 17047027838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 9371846809433940754486) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958121) (lf 9076437670186895654920) (lf 1958121) (lf 1958121))) (node (node (lf 237595) (lf 138549740724348) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 14227767374) (lf 1564861) (lf 1564861)) (node (lf 123159866671304) (lf 1071941932593037320) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852597337) (lf 8781388847497343172622) (lf 7852597337) (lf 7852597337))) (node (node (lf 10846928735012479320070) (lf 11677319184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581241) (lf 9297978755151535980574) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348688) (lf 1130534358286712852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 8781541981979301953572) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 8781587017975575740452) (lf 286725)) (node (lf 100617059377319) (lf 13690830864) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609417) (lf 1008893184392675358) (lf 15369609417) (lf 15369609417)) (node (lf 15101305041) (lf 1130494776001740822) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261111943) (lf 3424597) (lf 8707908156658962727000) (lf 110512261111943)) (node (lf 7449468943) (lf 918839882200645648) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 864785691690139692) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1062958374113345606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973577) (lf 95668450738192) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 1135007169977630774) (lf 14564368595) (lf 14564368595)) (node (lf 1941713) (lf 7674584199774221926408) (lf 1941713) (lf 1941713))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 117661971955796) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1130481581190922252) (lf 778323) (lf 778323)) (node (lf 1693418338862694456) (lf 8781397854696597929998) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1335443) (lf 3309861) (lf 9002947947960004640806) (lf 1335443)) (node (lf 92919941079177) (lf 810734797835190288) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 963864889532268588) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 1130512369127571492) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1144037459110920208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611405) (lf 7896017207143898185774) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 1130537660848177232) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 1376419) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 123156980039726) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 9372081006510169096264) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852433461) (lf 8707800026287440527368) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546511) (lf 864790088998453300) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 9371720694350722990108) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 1044920335097200652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549821) (lf 8707836058382994440206) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 9002947957855609290808) (lf 11074183301)) (node (lf 11745468587) (lf 116559507521552) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 1008905283852566580) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 891803996086911014) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 139648446742556) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 8265096203806836424750) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 1108013062084804712) (lf 16980484301) (lf 16980484301))) (node (node (lf 117110136283269) (lf 13691543628) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 12214452278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 9298167936022699835476) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 6789140486433576091660) (lf 8523800679) (lf 8523800679))) (node (node (lf 15033958556) (lf 918844280247222339) (lf 15033958556) (lf 15033958556)) (node (lf 4362592303) (lf 8265096193911231774748) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 891797947900542990) (lf 16980353237) (lf 16980353237)) (node (lf 2072801) (lf 8707908119275567382548) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8707836089169320017990) (lf 11208302727)) (node (lf 130303739125901) (lf 95662746484752) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 139649252048974) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 1130512370469748792) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 11678318638) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 8265042163909842763828) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 6789032397843495747592) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 1134996726765027356) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857256) (lf 116561655005256) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 1130504670667014152) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 8781541968785162420236) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517145063557) (lf 138546787237955) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 9002947939163911618582) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3473693) (lf 9076770951952484466724) (lf 286731)) (node (lf 127005875314855) (lf 15033171984) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369576581) (lf 8265105202209998159902) (lf 15369576581) (lf 15369576581)) (node (lf 1843417) (lf 936833944711200790) (lf 1843417) (lf 1843417))) (node (node (lf 900812293645844612) (lf 3424599) (lf 9076861052532334362712) (lf 900812293645844612)) (node (lf 96218744414351) (lf 1144019866924613648) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 900814488709169196) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1130537660177088582) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361882121) (lf 112155286855696) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508503) (lf 117659287601196) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832836821) (lf 8265105215404137693238) (lf 14832836821) (lf 14832836821)) (node (lf 7986913395) (lf 7674674271766769500168) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 954857684640227372) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 738675560435449868) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 8560117990604973473806) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 9076770953051996094502) (lf 1409359877)) (node (lf 128104447402121) (lf 918821190502694928) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 819750800967778350) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130522264732368932) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3195235) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444817) (lf 94568469331996) (lf 4362444817) (lf 4362444817)) (node (lf 44535523139655) (lf 7822239238048180518958) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 1062968269717995608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190509587) (lf 11677319203) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 105565196386356) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1144026463994495052) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 9076770936559321677832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14966579343) (lf 963869287243235380) (lf 14966579343) (lf 14966579343)) (node (lf 8389107741) (lf 9297942725255005323292) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1071941932861472780) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 8781695092272004923406) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 9076770962947600744504) (lf 1006706695)) (node (lf 15772016811) (lf 139649252048912) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 100066833055798) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 98966650126366) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412305) (lf 9372080992216517935150) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 1130537662727225452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 14227767363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 9372081019704308629600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260759) (lf 8781388846397831544844) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 417827) (lf 1135017065582231619) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 9372080982320913285148) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 972862741193359374) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 9076843028238220197958) (lf 13355835527)) (node (lf 846771849111306380) (lf 864790088797028368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638077641) (lf 1144037461929738336) (lf 15638077641) (lf 15638077641)) (node (lf 7986798631) (lf 1130531062167699512) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723245044590043142) (lf 3539325) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973625493) (lf 13423149128) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 9298167918430513791028) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 8707493781512778776584) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145159) (lf 1144001175226966046) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 139651399532616) (lf 499763) (lf 499763)) (node (lf 123709622509781) (lf 1130517864806744072) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 8707836057283482812428) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229436549) (lf 1135024762163740739) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 810734799580200990) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 9076861016248450646038) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 9002839861568947552294) (lf 1138821)) (node (lf 127005338427527) (lf 819740897712504848) (lf 127005338427527) (lf 127005338427527)) (node (lf 125358554317000) (lf 9371954882630858309662) (lf 125358554317000) (lf 125358554317000)) (node (lf 942181) (lf 1062934734277804054) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3440987) (lf 9076897090125446414440) (lf 1138699)) (node (lf 131404458746023) (lf 1144024264971190288) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432139) (lf 9298113870836938735660) (lf 14027432139) (lf 14027432139)) (node (lf 128108474212521) (lf 972891876976427088) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 123156241842192) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 98967723868206) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 8265042170506912530496) (lf 16443482325) (lf 16443482325)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861581) (lf 1144008874291871788) (lf 12684861581) (lf 12684861581)) (node (lf 2056363) (lf 139653010145376) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 7969885230639977381902) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 7969885253729721565240) (lf 2483200005)) (node (lf 128105521160329) (lf 1134993975837704208) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 963865989043896366) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 1130533259848810532) (lf 1990819) (lf 1990819))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167130062749712) (lf 105563585773596) (lf 167130062749712) (lf 167130062749712)) (node (lf 61028331806735) (lf 9371765740242601426990) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 1130537661385048152) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981059645553156114) (lf 12080144436) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135801968418983) (lf 116560312827956) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653084887) (lf 9371909871923351961676) (lf 135804653084887) (lf 135804653084887)) (node (lf 134705544077493) (lf 9003074032256896827400) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15100797085) (lf 918834384642531382) (lf 15100797085) (lf 15100797085)) (node (lf 12685058221) (lf 7822320292945868685340) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1107970729880502284) (lf 6241820701) (lf 6241820701)) (node (lf 17114718399) (lf 7305739396888977145876) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 9003083065844430651448) (lf 1543626759)) (node (lf 3020201997) (lf 918828887084204048) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745161) (lf 1144019869743693888) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007269) (lf 1062940781927301158) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 7896026217641687826484) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324303) (lf 1130538762238869612) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543157) (lf 12885540928) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130481580922486792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 7969822179145682452492) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 954875276826345539) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 1144006674933071902) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 1062934733740933134) (lf 6510338127) (lf 6510338127)) (node (lf 3260675) (lf 7969741119849947774998) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 8781623070961850581072) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1135006070465789968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012041) (lf 8264925065921484406828) (lf 15638012041) (lf 15638012041)) (node (lf 15638257863) (lf 1098979474550980664) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 3441023) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702859460773) (lf 14362673238) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771796639890) (lf 9371810780636921724982) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040960233) (lf 7969633025762309292040) (lf 16040960233) (lf 16040960233))) (node (node (lf 963870385950048390) (lf 100066833752118) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 123158993305676) (lf 516123) (lf 516123)) (node (lf 123159866687700) (lf 1130531058946473992) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986815065) (lf 9076861010750892507148) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526040113556504708) (lf 10603446288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 7527091324072197799966) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 9076689888258703278118) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1134992876326060048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554316932) (lf 864785697729937452) (lf 125358554316932) (lf 125358554316932)) (node (lf 843811) (lf 747687708499165220) (lf 843811) (lf 843811))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 117653516173328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1062963871671484496) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 112161863598126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 963880277192065096) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 95662746656814) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 6715389547731715719196) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 936833944040112140) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 8560226076996030562318) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1122437) (lf 3244337) (lf 9076689898154307928120) (lf 1122437)) (node (lf 8560118005452542083208) (lf 98967321214992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789254) (lf 819754099502661684) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852597349) (lf 1130537657895387172) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3342697) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282405043) (lf 116558702215196) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 9371846805035894243374) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1071984265065775208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 13422362659) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 139650057355316) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1144031961552699470) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 7969633027961332547596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15033680028) (lf 1144014371850010678) (lf 15033680028) (lf 15033680028)) (node (lf 16980091053) (lf 9298077833243826683932) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1130493675953225742) (lf 15101305045) (lf 15101305045)) (node (lf 17114833089) (lf 8707800032884510294036) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 8707800060372300988486) (lf 4764917767)) (node (lf 59926403915789) (lf 810743593928343568) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1144024267790205000) (lf 13490512009) (lf 13490512009)) (node (lf 7449944167) (lf 1098969578946330662) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740181) (lf 123155906297886) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 7822284277342989189172) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538450182190) (lf 1130538762373087342) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401685) (lf 1130485978969063432) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 9076626823570268815372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348927598900822020) (lf 1144026466477916236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 7895981169550786134046) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 1098963530759962638) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9076626829067826954262) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 9003056057440805912656) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 954863182198259728) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769480) (lf 8264952087519248678956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1130517868967493702) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 1335312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 95669054717996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045589) (lf 918834384776822838) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040927441) (lf 6789068426640514777096) (lf 16040927441) (lf 16040927441))) (node (node (lf 253979) (lf 139649252352126) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 14362001486) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130534357481406472) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 9002749776382260445198) (lf 7852597305) (lf 7852597305))) (node (node (lf 10847144912193109418018) (lf 12080021520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 1130537656821645332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 9076689887159191650340) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p40827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2e3408069087d0d261a483870695486e01c91d4a433192c34d521780ae026400952158e720b0c39e521383964812908c1cb05020804074920f905a483646887f8a41714f421f5209803200540b85207839608048d18080a40b199402e8202a407072c08c830b040648060af91ff905e47f64648808a3f708dc23e8094a3f301bc21e430583ce051c180c30506fe0c028fbc17f0f1e17641eb87af214a068a876c07521d905e629d843882eb05e400f81748e87047c0a4473d8e8618a439e483791d6233c41b51f58e4a1c9c68d51f3905221a410080e3235947c632d81f6a3df0d04199823aa3db027406751eb8e221cea8f4c71123cf195c39d51e582c604941818364a3bf0f8c1f38222a0ff196c0fb813b028a00a4061841e9f4b0f841a14f8f9f4a3e3a7d8d1df1f6241fc83951e3823e05ca7c7cf8d1f1e1df47c94fb1a3be410a7d2cfa50f061dfc7d54fa59f4a1e047d8507f8f0241fa8f0c85b117d07760e4803504be07728efd1df20f21dfc82051df8f061df482351dd8e2247128edc11f029d47660a282fea3af027407a51d5813a034a8e9c11f013a00a23b6c7930f221f323b4c7690c5e1db28e8c1d3239f1a0c11151cd87b643ea8e5c0f90492027413b51c98b7e170420f485991fa0dec43388589097236c42551c78e9a1d245a851c58cf61ed43b351c384e209e412480d0a3831d9c3b283410a9d46fe04e80d0a37b061c0c080d0a37713b438e51b9813a03da8dbc1d5049200a28dad199010546ce02a919ca3630c3410151af804218e28d6c671085b0ffc2165091a1221dfc3be904ea12341643c19090a3570ffc030842ea3530afc1cd504b8eea1dcc82551a78092052a8d2c1d30cfe18e28d1c0fd0fcd461e224918694ef0a045334a75a34629dc3918a74a3471c943938aa4904301fc41088e10fd120fe468883ea3431a2c100919f81fa22d28cbc8df1075461e8c3919700fd46761ff842d233701fc8ccc869232f237c3f3514d803e45328cac455088e35aa8c9c2470539464673c82d11bfd463e28088e9110f236c443518d88ea462e01f841ca31318e43ca87170b4d461e1ff81cb105221a4101874d085d23961aa8b4e8fb723943ed88a10bf5236647487870fbb1f7446c51858b5e1e6a8c1c8df10d146061868c4ca2ff07240ee479d8f1a1e728bec065011945ee11d8243041202328bcc7950e26169a8bbc247014603d28bac11f0295036624185ad0925035606a801701b145ce0bf83d301ce06928b8c7310e5618e28b7c78f0e921eb28b6c3ad0d621e8227ec8a71152218a0a8c17d0bf613f40c6414d829a00640a8516b83a200f432c82f1046207d204ac095002a024a8b4c0490831459e011801f0be203da3eac0130faa1f4a8b2c6a50915457e039915ea2c717f43d8916191e2227a8afc54b21f145761f487b8a2b7193420b515983a60cbc1168220a2af19040ee51558a12145c2d3515381460a3c07a5151834e453e0b9914d804603da8a5c2c7073545262e284aca28f0afc1a251458092053a8a1d1432082410c3bb9048a287450c839877b2101450e3c1877920f5450629e8440a22f060488b513f823e05da3dcc7930f7121464648850a27b07440258028a27713ac2d3513985ca0bdc1cd46078c0e1284271513788ba447289ac24704dd44ce4708800918b237c4624ddb9bba376c2d351318cb6012c20d512f8cfa1102896c1a7225705c4894c02301e9449e4708820a24b069c07d51238e221daa890c53d08c210ea88fc463223b19dc21e511b8a7a118421f48f9808e0be40a74805834e23e23ecc7d9100902a60c380a8a233029407b51178b4e0e140ce51158cfa444e342829ea1ff078c0144815a1fe2052888c6d50545443e26087df10311f963f288148f371e343cd48f981ee008c0b8487b91f221ea886c793044619fc34187b8a2171a1421e51098d060882883c1d3044544160928170a207047c0b8510195a606dc55b50ff91e6227a87ec143027a00a287dc247054543e63408440a1ef06e40dd8aaaa1eb1a1422050f383a61a1411150f1848e1b2413a47f591a21fd243cc8f310f1200e46488029187234446150ef8e221ce2876c6850441222e479888aa1d7203445047df8fbe21ea41ac8e710691f963f2889f0bf943a685588a0912322a444850e78fba223a872cae321c72d840da8ac6a1c30ecc86450df8306061c07b50dd8e4a0ea43cf4847908e236c47450db848e0a7a86cc2470d9e079413850d78c4a1d9a86ac7e111d9434e05586ad2191434633d8766a19f23c447150c3874e430a866c34d071e0a9a865c1d503ae0e6a864c24704e9431e24385a6a18b1e441df86d10f5122b63c688aca1871e342de87250f3d430685783f4a17f217c406c8e7101942f60f083b704dd211642f88e7108942ee24c85a6a17304ac38f851ca16f01cc21e50b5857e42ce12383b7073542c60be85bd031942be855885e95230d5c5984a2d9522039c51648ad8b7a1e7a432c657083903f646f882881f703ec00e80fc8fc71f8c43247d18fa222b431148f9919e23e241cc8cf107142b6275851ca157239c47250a990ba429e4798814a14b23ec40dc8a9103523c647988f0a14702ac13a50a1876e09c2408c8f111e621723f0c7e11021427e2eb85fc8c0305fc2ed83c9034517fe300857f0bfd427635583950b4d) (ReplayFast.packedGroup 6 0x8dc04952e984ba4012973c5130af14836075920d10d549369268204a5cb16742cb854ca5c74a2480252cda59a10ba970cfa507c20e3c14e52dfa30610ba96ec201056a465e8cb8828a5b711dc50252d987020a7296bc03901194b5633c822f259311dc94951b591be201a008d003236a44dc00852c58616080a960c04525814a9e1b081bca4770ccc1b4523985d60b7c1cd51f3a4c24566965808480233fdc02a80110c26041c0868f7b1e960274962900124763fcc8f98ff103a619e48ac9238a3e704347a581071ef6027402a863b0c2647cc040802f257e3ed4802864325924024805871105e548ee0088ff7020e3dec0868f4b258a400404e80550c261dec805867524763fc40e992a704420d0491ccfd1008a148c91c8029033e045c91352a78c7638ac71492a6a58b027402a861324ee02043f887e723e6216c46f8ff110e2233440381d3258a402c07b80f9033e069c13d82991fa24b54183815b022e04647da804100514b5680386190c2610bc28f86150ed21eac36f408583960212921c10d24863d2a969c69d0d654b460c880d0a58f147c3b452ad8232057a955c1910379482e33b8467241519b60d380f680234ab402a801120164b1c7f892cf1fa219b4015802f245249dc7da9001032245d428d8773201147ce0e587ef113a20c4955466d8022402c02a92c71fe24b3c7e881cb0cda47cc7a581011ef6069c8a7886f113a20c493e8201060e09ec896514f87fe10bc28f914ea59f0ffc18b9221259b49f4965d24d10dd47ce008900b00aa47cc04052c9839619b496451f38cda1fc43f3885b11be21c48f992c51ef54b26962886f113a20c493e8201060e0c5c13d912d1fa14b1e008900b03a601547158e29020e04347bd8f4b013a4b1443488df0fce4b1c015802f1f6a48b401484a9093a048c2d381af24714b1e02a8080a58b0ffc9108fd12587069c8dc52c18956106a95fc10d1e9600bc7da84ab245900463818010a57b12a495dc49d0b4d4ace2a085a680230044956d1371fed00460088ff1255a40040298107021a3dec7a5923b25663fca95cd1670b4d48ee0868f4b020e3dec91d867100a64ac413d9206a477001491d92b71fa148ee33880530616148c0af92271012232491d52b7805e3ed49148191005645d495ac51b0f024022959d2af0ce20ffc02981cb256209ec100883310b621c42178523100a3f42958c09d01f14abe33883ff060e0ccc93e8fd11066148c42d8871085d4ab60868f4b1c5638a443652ab84024aa613d80f890db1934239804508361074254849d0a0e169c29b86038c0615ea008c0111fee38ac7148107021a3dec7a5864d08ba4a8a008c1d3200a19d41ff80552552087c110830706823f440088081000a49dc800852302be2024464886d085e19a4083900705323dea008c27b00aa0ffc33a87e90fe21f9c470885b11be22bc43888cd100e041c0868f7b1e960a64803869d0cd21b7c21787ab0a3e46e43b2819f0e1a056c0088622a45b0104083922d1ef54aa67158e29020e04347bd8f4b0d2a4a9e34c92a2a54b064402080d0a54702740e980450836107401484a9093a13bc2d381af01ed4a863819004a3334664041529f80aa498219ec337067a0e6a94ec2cd06b14a6e28f8578a36319b48d8529991c222bc311529783a6088294ac67708ba4a4e326869a919721bc370889d11950bce28d82f30e7d46c602a83ff0a4610bc434886d11be23243f3880900fa00140af40858cde46c2041c08300020212948c33104414a3e28f928d860e05da945c53f227d4a2638887a50e7146d6801913723694a1e335926ea50b117490c5283849e0e6a938c1cb0cde0c5c10151b5a0063fdc8da900324e20154801927700fe1fc442d887107fe10bc28f860f250311cc2bd527f809249aa93ec1cb0ce2080a93dc67922b149e633c81d3068214fc111876904f61eac3da90070d3a19a436f5277805600bc7da85130c9a49ae239841ca4cf072c185820324ce20a28dacff700aa40049358ff324ee3fc40e98679045a088419891b4a4ef3fdc33881cb00aa020c93ac7ef113a20c4100828324dd49ce1408200a4d701541ff877b0f02020c80590090fe21fbc33a871110b62274438883124d63fc493683411fa2148c21792718cd249be37e9006a4db0ffc3b591c50a3e401c334842ea4d70ffc0e58671040610bc183851f0ed549a613d80fea36b402c8da9260a4cf237c3f38082a4cb21bc9268200a4c706440209174a4c30ffc3368521085d497e08c815aa3e7072c8f9525d802a195c288841ca4b721a446f92598fce020292bc23f15dd49563078576a4a714fc928c60f0af5493e28a82f3029d493644e8830a49719ec3b792498c661bd2923c5390a66169a004d1831169001e0388ff100e63fdc338806b1ef6000c000800700120a049088201033e20cc42d8871085e147c29081750666402a922c2830401490e0838f7b034e48e2920c2d5027148fe3da8768a47b1d9c3788638a473041c91c523b87fe067c43687ed0856020404180e1245248e68dc8f7a8aab117c8c545538aa616542aa523780ea442a91ac4eb0aa148ce38886570c7148c632b8511231948be020922d832246fa915c317242548a6018802d1e95489e1ff842f02ba48968fe886ca447148c5b452218cda14a4217521f913a1fba90ec0650121)) (q (ReplayFast.packedGroup 6 0x3c1a212c8df0fed0b7e001844320064bac7839003000631f47da82df0cf23fc433a900b24023f4432e8055039619cc8038283040220b446887f90c9a110c21280451e960434908819f034e3dec04c80e8a423000c2218f072006193416f86791fe231f47da8675201648047e88425003218b47158e2902e614cc94380170a1e104c2458602884b38ac714841b083a17142838603093a3d2c0868424a403015408c920085bf3c1c16f92431e0e0b7c80180030886193434d822d1fe219c493b8055084a00640228f4b24de3dec14082eb013249fc415921107de23840cf81c50fe605cc0de856f0312456c24680b8a4df005c7f881a724120c1c93e882911be20ec93780fe884b19c402a8e2b1c52106c20e85c50a0e180c24e849b1e96401412e84251ef60a0417592a1a32e0aca212c1a7084a20a446f883b014a49d607f912b84f60aca301d2470c06169a212c671039649f4100830704f644aa16fd0030006110c326869b045a3fc463e8fb500aa38ac7148fd10232480480582df0849480618b8529240249f2212c0550006400c221864d0d3608b47f88671039649dc93a807a80233fdc0088424a537110c04644258006110c800844d084949fe0e592dca4f319c4030852324064ad47da401180223fda920c03b012115e62888578a42f20cc42d88cc98fb19349504911849a0a72403c1a702e51f4e00b866c8023000c22180110442109697a8f068443000c221900300f208e4326869b0cea490480540119fe6000c221900303a619e411090010022015402f805b084a3c1c7e88f7b045e487434d821f243200ec01c8649051e40247da83011e96401413982d504ba31f2110c003200611343e9401180223dec403929b200619e40e98341044208bc7839277020e49e2403c011200619e40e98ff31fa2201c80592731e0e08bc10f822107c20d1c1c789098dfa0a8a403cfd10022400c23587d3a5aa3c1a235cf7b200619e40e98ff307fe000c2219277020e01ec32687e911c21f4c3f9880108d610748ad927f008a12347da8f4b0232026490b80bb0172244412e8131200a242435b923306010046403801125374a6c80552a18a2649fa94dc0030886490692092878c1e15f2429c8f310a60dea920d2411fe50046801867903a6000c221853f06821dac1108629045e3c1c93b801124f301ec3f8885b119a49e49505273861e14a40018443200649dc3269241083a49fc0228fb51e960464086815f00f61fb640488c90fd9490628887752011201e80192d51fa2400c33c81d31fe6000c2218f0724ee1934008807b0fd21fbc3f388e1113a237c4008841100e11ac20e927f008a3d2c9208307044649be13d870325d20aca920cfd11f6a046400184432536057a235c4f90a2614447da900902324902008ce2b1c5204349518f4a8007400c008800300de3dec0348f0700ea3fc4026810701061fbc44e8831250e0baa001c01120063fdc235800300ce3fc40318f7b050201340328fd10ce2072c11b83ff23f64004291842f10de22744188205062e402c33a92c8a3630c1c072c3fd06d1001e31d85132319000e801801101ca01ac7bd8ff700063fc43388f0708d601348d8900100d63dec0268107000e4bda8d8d2fb1fed0bae0e5927281cb000c7e88ff71fe219c4783846b07fe013400a801f01ca4004291842f10de21a444e88df10621f9c1758ff70ce2072c7838aef01020804041802f24520aac7da922d15ca1014066814a85d70ffc217886911be1f9c0408005005e48a49138fb5033e0644953814881cb01347fb8f0700063fc47e882eb01c921b6388876485d738ac71492cf20160b7e086886d1e9503964fc86991409000e78380711fa24adc800806d1ef611ac11686791fee013401081070a4638ac714926f01ca000c7da91b106ce0da410e82df05d60f6c13d839b0522401c25f920d0c3d46c618383312362402a95bc46b24ee01b47bd80711fa208b433c8ff7009a0084083926f87fe38ac714807d0fe2216c43892210c3e402c803833106ce0da410e83b107b60a441cd82df05863ed43b5851f01cb00bc08c80e500f911ae7fb846b00ce3fc43388ff300ca3f441ff804d24de400429192cca4df019c031806508fa3fc47f98fd106163dec5a1828125c22c72235cff724de01347f98f0725da40047f8846b1fa201ac7bd92b725f111ae291846aa4df3c1c0368f7b020e3fdc78392ed20023fcc00a801f24de00bc9148fb503224ad40a5526f9fee3c1c0368f7b009a01f43f8885b10e2187c93752ed809a4bb4038806b1fe23dec97dd27725f319c497bc281240d4bb693b8ff3009a3f4496d8ff100da3dec08384731409187e33484bf085903963f388df100e1fc442d88710fd223843e983ff085e0574215861f01ca004a235c3ff08d54b6e04091a3012511ae33892cc81270c2c93e4011a0060044783846b0125453e01d808c81270044783900325b64bb47fb80931fe64bdc7e8822f1fe2453c926c6990119453e33880610396005c00c80391e96040c7bd81a701ea05c48a7827b060e493443752f7a5ee024e23b8092a5ef017c1ff822f1fe219c4185927d1066216c438842f0a46400423e92f5807e0232235c67708d610f2979c1d321d94bc601d808aa3e701848f952ef807e0242966c30b25994b6e801801125b63c1a976c47725d7) (q (ReplayFast.packedGroup 6 0x49521fcc06f088103a6074900085e7043403f40e99e0e3fdc02a8003089e198c1ff801101d23fc41fc8ff305e6147c217886f113a20c48d8927c85e70fe47f9800300220bcc7e8880120161dc4804851124a920061fe923a85e70fe47f980e91fe23fdc78380110006113c02a92cf201620047da851315ea15dc17990090e462a4e3e38afa85e71c4432b82f29003000c57b844f00aa00bc08c80810fd21fbc470889d100220c493e830702b20d9c1b48ac9059a04e40dc84f90aed0fe60748ff11e0e3fdc02a8003089e198c1ff83f91fa22a4c29f851f201645642174a9380061dfc3bc900920161c4432b85110e721f1c2bb43f980aa000c2278663259e4b6c049900b005e20cc7da885b0a2622fc1fc40e980063fdc33183ff1e0e113c02a914101d10586341929081d32a4c7f98ff71e0e05840748fd082c32a4c7f98ff71e0e0154001844f07fe0044801922120161a0c198836706d21da4891876b0762402431487190e2e0c0c31f816095273fdc78380550006113c33183ff1526450628f8f4ba00610ba549cff71e0e2a4c7e880550006113c801877f0ef2402480587110d060d049364a9380aa000c22783ff200648843bf900b20121a0c38886570a221d943dd87388fef1a0c19891230d1618fc80443f980061a2c3bf863b0c7a4b8c804419b8d42169a008c0030d1208f40088fd100e2066c111c6852281066e0018689048600447e8823d00e2074c7838e2b1c523fdc1ff8663089e015454980e90a3e15c4217886911be1f9c9058fb5023e01248cc9175005201fc914819b0142491a074c0550006113c197807103a638ac714817702ea008c00c811f024a067c7da920b0fe21f9c0d481a710b6237c7bd88710fee041c30f90070cfe088c13d829101d20e6c04c83f91e960d940cb90b3019d4846202857695270154001844f0cc60ffc1978a930a3e10bc43488df0fce482c2f58fb4a4170154001844f065e01c47158e29005e01fc083810d1ef63d2c0d3912d220a454c14a839b032e0fe40de4a9382ea069c7bd8107152629e43a692532015480e03a90f4a33301240e98e2b1c52041c0868f7b1e9601b404e922d005212a424e8123257117ae28992868023004422d801108863c1c02880030d12090c11e8ff707fe198c8019221085e402c28f868306621dac89187690c521c5c804863f23320586001866307fe400c217851f1c5638a428980490aee107c2f591c90b4e1274914916280233c1c0018689048608f40088307240605828f0d1e10fe1480e028800307fe198c2279003244210bc805851f0d06448c804863f25ce46667da802f22c7020485bc7f110b6401645f868aa007000c227866310de21a444e88df117a23063f3808101064afc80282218c7a1a2a008c01102c348dc7fb401180a2000c1ff844f16860cc41af820720162d4c58e9221055a4662001d003002219dc001844302c20d647834161a006004433b8003088605844604205a34601ea0b0c161040a014c80180110cee000c2218e2b1c520c5c805864d04420054037841d08363dec2e28107050242dc21c85478a8e4aca85bc49d09363d2c914900500f60974457c7ef0566227442047f980e6482a0b0d003002219dc00184430ff2402c457900102c2230685b8fd082c308140e580530cde080c41788c9101220a446f87e7002214940b0815f033e001403d8107021a3dec7a5806f237122be10281cb00a61fe4805866f040620a446f87e72006004493b822100de3dec427c10700f51fe600184432006004433b820500a6072c41d8fd1044201bc7bd828103fa20a441788df11921f9c40487f8907701cc2a5843e8ff3000c10280532006004433b8443044201bc7bd810700f600140af851f0871081680180110cee000c22182051fe1180e3708623118e2384457453780ba480a283c5c50a3911ae2e485a686b301a421e42df888610f2110c0110006110c88e9002840b01d421e41378bb2458a008c011009a3fdc1ff900304423c1c032806700c63f447f88f7b039619c409b86730cea401c805828b097e14a418b8204826f08847838137200608dc964413784423c1c7f982df026e400216fc01100ce3fc40328fd1002a3fdc00184432006193493c841c826f00440268ff704423c1c0328fd100ce3fc47f9830b012620bc46488091052237c427882b11c22004801864d2462463463e900909f23ed408c82d502b604dc1ac819f03120fbc0de42218022013400a8ff70006110c8018e2b1c521134800864d18fa106c20e8fb50b8a141c110865d0cf219cc33a8ff1200e402c0e58283240208047e8882d00d623447bd87f9020e12fc07580991e96127430142219fee000c226900100220054801864d08861074283841b0b8a31f47da804d1c5638a434d8221045a3fc433882df201648047e8806b1ef60a0408382eb1052237c41d82b30c06127424d92e91e950b7e008804d00063fdc22690012006110c326869b044208b47f88671002a1074283841b0b8a4974804802107fe072c246864d1c561bf43819007200a0a0c34e8643040220ac41988e110b6230445788cd0d66188c36f825d0e1a1eac7a587650c72127429b909c84433fcc0018ff7089a4004008804d044201c40368fd124e611ac8054205840a4b2c21840119fee000c221900300220b7c800844d25d6) (ReplayFast.packedGroup 6 0x80e2e590c48023129420d4007871e0e241a2400380063fdc00380110406019445f805b1ef61f4c04548bf80063fdc00380611fe2016c7bd80110406019445f880502da081c07d48bf8022000c7fb800700b63dec8a882028aab13ac2a64003917e00441018065087610f42a185490c4a19f400888bf00061a247148e2b007e155420d85c50b4e126c38542798666448a101c0111e96019c7e8820300be3fdc342843d00223f44101805f08be3fda101cfb500223d2c033800704061a1416f427384e60e0413c4fb59fa23ed47a5801100ce017c7fb868520093ed67a580110456001c22f8fb4a00b117c21e4f4b9fa23fc402e80070022117c7a546df8b120dec36f8898a00301740e592ad23fe48127f9c68108793d2e02e80071e9640040088069087a000c34092549f6b001c008806925dd3d2e008800300ba001c1a592732015080e1018f4a917f117c00842038022001c00182030696402c3308fb5200e22fc8d08ff09f6b11a403488cd8cfa10f245fc46900d2442a434c7350f990d2e234853b0695215e01f808a867f0cfc0d481709067194c960480187c242d236fc8a910ad17ae08f88be8863069c07a42038022000c31f9222800f3fdc0088003000e400422587830eee1df47f9900b2012080c3888ff1255e1b7a003c4310bd6001a101c06704560582003c431000e3fdc4008ff10406237c45a80030cc61a2a414c85b1065080e00182031fe623347e892cf2016001c33183ff105221a4217851f000646849099007060e48fa466c0110076000c032811f249e40243b8900b06664a2a101c0070006198c1018fd1233e400a101c0070022000c3318065023e080c46f88b50d152006008843100ce20047f9822b08ea4902400c431000e000c7fb86630012000c33183ff085e147c400420383960ffc414886904064a3c21748bf868205da2f5c4430bd5202624384ac800f001c008443180063fdc7da922d24ee3fc4218844b0eee1df480590090e221b7c001844b0cc60ffc18383331fa2148c9569225085d1b7e00191c5200e072c33183ff0506468410086151066216c43888cd085e22fc36f4431a4ee3fc49168ff7200240142218003002248c4804877120163ed49298fd1023210c41839213105e2324404815f0a3e4942218c0030cc64a8c419882f10b6232443888cd10124a447da8119002200fc001866307fe02340318f7b254e401c25f84310dca22fe28f88bea54f00443da91c50ed218a428f918d02ba15bc0cf83fd03894a8e0e58201252309ec14190070cf61ed492491c4a51300fc943c06301194016916900124ee3fc47fb9287200a3f42932c01701f1236e33d88daa00b000c33183ff259e402c93290090c7e468480387b5200a216c4199213060e1da4345851f25be22d2802c0030cc640128d0c1cb23414a1e80081cb0006198c94390090c7e1dc480583330a7e1da43da900723430a0c8d0519fa33e1a2a943c0112462400293cc03f08ea487293bd22d00060044033822b02c2402c93b8777200149de008922d0456019c0b0900b000649ce3b89222a4cb48c4008522da45a3d2e7a59000a45b000c7f9801124621dfc804510983a60d04884515180ca4542004c0090d15488e918900882c3074c0b041798d0205e2905c50123bb2284442c8e71109473e32b92890f4a13e48f482cd027146661ff9272a27f45e42d3812709ed43b60e58202a007072c33292c49e0f072c30f828b24c9236e3da87649183040403f48bf8f561da23fbc07103a60d048e747ef8ca24a22008cf07000600443fb851f11823fdc91188bf0fde3f442a592548fdf000c28f88c11fee400c7f888db08ae1a247158e290fde020c040926f020e00ac91492bf1f6a3dec04e8191245a01bc8f68aef124e1014014870b01f20534090829b21651fbe001866503961fbc44e88312426080491583070506402c803877d23ba4022801c1d3200643b245fd2231e0e00443fb851f11823fdc0018689047a22fc7e8854b24aa000a45fc00308ae014445f808324de46647da48bf8006495428f88c11fee01d400184570fe2216c80190f304f6233445f868500061df48048711238a1d9c80387ab0cbe1b7c30a868aa007000c19892549e97400c00147ed80a249bc3f692ac9183000c22b83ff0cc601547a547f780063c1c00884570fee488c93b88db11823f4403991b11fe2482c41488df0fce49bc7da913f066649563bb900aa363074c8d848c191b6000c22b92791fe2199490588331052216c46f88bf1181482e001866524164954220527983a643b4198900b0a4a2bda93bc7f700061a24901823ca4df00bc040522380060044801c7831fe51fde0018f07002215643448ff708fe49bc3fb823d0006115c57747f780aa000c331845724463ed4017808120061fc4930885b201622fc3fb52238006115c9118fd100e20cbc89f52738a4610ba937cf07000600442ac868908fe115c936c24315dd4956342867d1fe2401c922c1cb248903a633e843e802303a480080110886495429d900b00061dc4804860f0a2215f292ad0010022110c928520b800601d40378ff122b23dea46dc0532416074c7f8401181d24004008845b15dd223e2958589111e236c44b524388b610f2905c05300a23fc47e891b1865e43b28acc66505d5450605085a69003000c3bf90090a2a)))) (q (q (ReplayFast.packedGroup 6 0x4c061858aeaa5ff1c2497bca49212a1dfc97b4009801210b23fdc0590ff54bf601a825722fd4ace0308065011a005c015803d007240547bb825722fe4acc40f52fb80ba0c2c87652f9949218fc97b47fb8132040c3fd52f7a462426a976c65903e94bae23a8a48a5d3162c2a852df8c4a10f2946c03d0121442631281f2a1ef0edc8644a49807e423c52490f720e24b7c884928d21294b9e030867124894a3603284770119442680a803f22121904225866300ca49cc046822b206601842389085221a4a3434552df9492423c01e92df212a1e0c82a823124e54a367d988b523064a3428f842ea5bf00f4524823524e543de01f8a4908be45f2134c26903e1292687b907100d229247bb803908be0232954c4c714114a262529084a1ef3fbc9448fb314923ddc01c908f0842154c95490f72066019c903808f212a08ac884c78320a943de291805700720a0433890f7212a442492792c5a10a193400850f78ce2112c87b842ea5534b7c7f785231f6612d40858a9ea51329247bb803900c6022c5248f771fde423c94492a9206608ac11790550f064252954c443258a017404e80630a4619c4217887110524aa2944ca491eee018c96b524f8a4611142174a49a49e3ecc5249288a59f00f40464a4994924b1622f90709493423c7f7924f1f66018c96792c50842148c2a98a48a58b04449629084a59f4b3c08892df88e24212967c4431fde4b3c81992df20aa08c411b9015212a4b8e01a82570c82199444e92e1a24e22dc34552df869e0c2c1a48a00a59f02ac11392cea5bb19e432792cda52e087c0fa880103e5493e96681031fde423c22f90710aa6493a96dc65b03e94b3608192cca59f4054139825713f54b3684792cd1fde47949279070a59b154c965c06925e94b261c48274a58b00fc238808ea583196c0f94825807a022a401c80310494afe011814ea573014c937528d81fa4ad4805802325194ade338806103960ffc07e9183256a402c217809702ae1f3a7fec67100c20a0c2598ffca56b19c403092b381fa4aa69548200a55f1b2c385500f8cc6111c216886b230621f445a900ea1bb0a6433f91069fab0a6486e4fd39fa6148c7ea52a787c60d1a8ccc4f50e3204a27ffc2cd02991a8e02f919884cf099c3518ffea54717ec42188a0a41b016c30f828724194a7e15f82faa5231a0c10f528f85220e6a077c24f0c7103b6077800b01d9461e8c3842ca5170a1c370527d8a36107a93dc6a71fff027c1294fcf9ffe3f3a93bc3e5073549ce032808aa3c701948f1500380ba400a92ac8811015443602c910ca4a716fc2d3524f8a462832920c563141948fe0c8814ca47b05543ea522d861e14945a55227827e04a2912d0ed259610ba911c5130839403e26c868b091a403a26dc4db01d5488601f887f8c9a106a3fdc2812201136e26d87fb10fd403e31d841a9fab14a48074fd39fa614847ea520f858204a2903c22f240b019c04751ff8cea21b27ffc5230a4a3ffa40ec81d0b1147c628d8864a3cb01a421d51df948a132c52551c18be606ca8ddc487015146b67128e270b4d43361f090cca3430e3c1a6518790d621f426c517381fa402a8b7c0a1093a45928b6c56316d14566331842ca2af01648ac51538cca0802896cfd12596402a890c4b5050202643389100a2371c4446d4ffda1ee3f427bec65308353de67be8f79096e3ff2886d0f30ce2442614090f69efb12d42598f7ca20303ac9078200a1ef21c44148200a1bb19fc10f40139006004a21fc685087d427608f91e4a0ff19bc8c341518b620542825c67b24793c1e34191c091e7017c91348e780a6481a470c1d120fd237e3348f0691a701ac896480580d62012468c1d32219233e3cb909c8bd701c42f548c9809e4562459c05305d522c603092ce91530ffc910409380c2024a453c771209522760e4915691371e348b648998bbe45ba06cc4c701b1225e87b9100831b05f40c641a582fe06923d1c78d0f45076e0e481da83bf07240ef418f82fa063a0c5c17d0315068e0bf81a2834305fc0d041fd839607f2217c3ff085d08060e5820083ff072c0ff47b38f1e1eca3d7c78f0f5d1eb63c787ac90cf1e3486e479f8f1a1e7a215c3ff08551e863c687a08f631e3c3d8481d90ce2072409c86710251ffe43387fe90ab22a442a48779152229a42dc8a910ed1fee42d87fa8fe3216c3f847d7913a1f5a437c89d10dd21d646788748ffb233c3fe484391ce210a1bdc8e706f521ce4738872910323cc440484991e6212244ac8c911a521f6468887c857b238415e47f391c21fca3e7c8df0f9d188e4598622912722c4311458991361622441c8970b112206449858890ab22642c44843912a1622274c88309d11f5e44084e886f721541bd42bd90860af2009c7d700251f3e3e78012a1e719c403090c5896a10b285ac67d0871187e02d861ea017018493e5009889a4a7a803c1d323bd3fde0e891f09fe31e548dd41dd8c8a07727e8c06123593ed62f291729ef701cc8904f4b80e6446a715c06d22a504a60c281288e3b1e5438e425383aa094a10fc1d3043d08760e9821c833b06040ce41f783a207da0fac1d103e907ce0e881f28437074c10d46ab8f2e1aaa165c1d7059507c60e881f08367060c0d947a98f221ea2456c3af115938a6038910890771a0441d48bf80e249ea3e9c07521e5) (q (ReplayFast.packedGroup 6 0x181a371c0371e72003484a844f20e2110c21d4607a06649bc7d945358a6a14bc2d34463806e3ce476b8ed302023ecc037860d0876181c27185350a5e125c2d3415d801a425401b8f3902ba110c22a844f08ae4214838908f008a129488f9131083218ec3128657202a13e42898f4b213600c47e58fef05ae046440181de82bb00dc79c815d009a01440278fef25863eca0aec00d212a057480a864124b6426432f803722c63ce20aed25b006e3ce40ae8fb3009e02040ae8fb308c641c484c800d212a197c3f3921f118a22f434586150c764a2c88f84b72109057602181d124b6118c838800d212a00dc79c809d00de00a408b91b9033e43d404087e701fa46d4371851f02ca05747f750f5806e3ce402880531fde40cc0b290f48dc701bc07c844104f61a14371526f8516454a92dc46320e2003401b8f390062405432d911f0e15491601b81131e71490e131839aa433490c847511f88b2004241ac8bd243e020a231c04508c51b8e8a9903288c700dc79c80552132118c7d9861f10e21fc4040800d0e16003484a80371e7200c401790151f96196c2528011083e11b423ec51b211e1df484d4463813a00dc79c80552132003484a865f08c600bc7e592d1091a129484284b30226461a231c09d006e3ce402a9099001a425432f847d210a129423192d1211e3f2c93787e723064c2435190331fde01b4336447d806e3ce402a9099001a425432f84b324b610b2231c46d0c1a129427140098cbe12cc004400d806e3ce40068113021a42147bb83f18c9a11bc008400d801a426401b8f391dae3b4c1f8907100aa1b8c221847d089a3ddc847802d18fa3f2c41a87e90fce449c07e80eb206619e403686e5202a095c97e81db0c8e0b4484d846320a920d601b8f391eee00b403d46e3a1320fc48388669006e3ce402a864d0dc640cc1418ffd04024214418846f243e004403f802d1eed1b8e84c83f120e219a401b8f3900aa003476b8ed300da1b9480a86e300624c1c84246e5809603b2371c64d08de00447bb80371e724054018807f0fd2449c139825725fa076c6108647045a426c82a82d11f96186e02491f0802301140084463845a4862212c0371e72114c63e908e87e30034037913681db08a496e40eb8cd6491204dc19123d9003684c80371e723ecc0278287020e003482a83f101fa460c212809b206619e4116846301d6025c04c8f7701da41c403a92f3043e0ca415182470c36064402080ce8c373ecc0069055006e3ce484c83f101fa026c819822d230610940278107050e118c07580991eee03b483892f3060e19e403a88bf1fde46d47e581190c2f057c28f844088c712dc25f908520e201d488f43f1801a415418480371e72041c02787e700f50c2601b8f39005600c401790151f960b3e119864f057b0bbc0fa400d806e3ce4083909925fe3ddc006802b006200bc80a8fcb0c9e31f484782bd0fce020c22184530022421215ec0371e7203f48c1809b01da40cc8388075226d003697f8f77006e3ce40839099009e4c543f3918301da003483840ed88fa187a04dc66b1165003e169930a801b426476a8ed1050e00dc79c810725fe013c98a87e90fce23143f5883f08c6109407680eb001e003404d912705660ad430d839f07e2179c3d788f511f620d41bd881b04c20b3c0d181df0612185c15e461b8dc6186c3724463a13212dc989846321094bfe01b8f39020e4264143804f005a026498a87e7084a03ac25b84bf26264bfc8425315806e01ec79c5313806e3ce4083804f213212fc838911d00ea01ec81987e70cd64c4607e88b2a61f487c03d530d80e64472902c67724094c2e32381dea61303f48c182010d4609ec8928feea60f12cc8d95305890a1aaa981c2bf068d4bfe2319070a5f301ac95a4803900604e223ec04508f94bae0358430a5ab01ac8dc52858cee4a12962c07f256f468c100520588c647e28fdc07125b9467622e841aa2431a1410f50b58cd2292602a802d0966043c8ce447d806e3ce42218449258909a61748268806f292485a803720e201a423492d6806f42d401c8a4925aa415401b86630ce24254819847d046e481201bca4925aa415401b91fb212900de85a803914924b5482a92f922420074033806320663ecc8ab882b01fa449c45a92b3210a11ec04a8231202a129420c80d30a2609547e580371139448685a803925d6023285ad2d520aa29247bb90b51fde448411882370456405484a903304ae00d4332805d113a207c07e82eb1f66018c97f844308d24adc83852ffa2424b5482a822b206642d47f7805d046e42543328231202a3ddc01a8257113a207c07e82eb1f66018c100827b25ef499404652b3888e1a2a890ca492242421423d8094a2433ddc5249121007e11d4048512182220134034806700c641c481991211f6542d67bb8a4924f24b5482a8a49046208dc1159015212a40cc32082570cca4bf440f8823224e03f441f88b722ae3ecc959908502221a2c1598443088e0a0c83890990a7a42d2959ca4908f64acc7bd9070a5ab292497b847d25aa4bfc7f7803f22f94bfe0a992ff210a4c0c7bb811125ee0d3c11a822f202a09cc819834904ae0c2c529530394924bdc23e834f0072481c81992d5046a45f47f78349061648c463e909b1f960c0416a8b2ca5ab4bdc1a78a4925aa49e481983491fde) (ReplayFast.packedGroup 6 0xdc0838f3891931f9c07e88c88a17035c81992cd00921094847851301723ddc7d9865b1e9607c420e84a520e2110c8869084884b02e47bb92cd1f6600dc79c90f3212a0fc48428109084a142a879c0371e723ecc22b81070a17142c8d850c5a1360be428d8fff83ee107c28cc0cd0299142e06b9033006e3ce47d987e701fa49bc464909481734b34024850b212a14648f8909b01721df484740b98a16425496680490a3247c484d863f01ae40cc33280371e723ecc08080990a26107420c865b091a405405c882b116502e601b8f39005a1fcc89380b903be06247ff45198886035c81980371e723ecc28590950cca200c98887e68a173ecc01b8f39020200b496680d72066013c63e908f0a1641c4338844d0a3211bc842919b21891466966864d001a02ac024841d0836146497f864d259a012420d8c7d211e00dc79c850b20e211347d98101005a035c819804f092e42148cd90f28a1719349668c7d001a19cc024845d083a142c8ce8597223a10e40398550a33b4b34326804908ba107428c919d001a02ac97fc6ff09594b7602181f2a1eb1dfc3c1909b211e144487a52d185a2076a966cfcb24de4b3484a450f8cb6143a966c0d7206600dc79c802f1f66013c083820522ad4a3e37f9084a5030fbc1b2526f8dfa00323d3c64705ae1e9a92dc047059d490e11481f4a4470e6c90cc7150595431601b8f39009e110c22e90c520e1461e32d804b2599459610f8801252d22be038832f252d1e9e0ef8517a61e209a215c0470cb20be40fa4329808a10620f8c45b2445035e01b8f391f66041c02781f10652035c8389099202a089482a88af006e3ce40279099202a012c32d8663089e10ac2468517083a11b484284b5230d145e28885098efe426a215c0371e7244c47a5846d0a2642147e584b5005e46ca06bc00d0cfe01d490c842b22ca3ddc022800d0cfe01d416f81d3006e3ce476b8ed323621fa490f9127117a1e0c3be90552136089432b9015083e07240188641113a13e428b85090a361a2c12a8fcb0c3a035c08b811900523fbc05085a7026b152422040d7a2661f5409a80970312035a215c00d0cfe01d416f80371e723b5c769842b080a101c22d908f23621fa489387830efa415484d8225202a00c432081df059a1cf439f87bb0f4e18cc38a86f5052e4a3a8d8c03701063ce28b2c00d0cfe01d416f80371e7200b403f87e9224e458c80a822520aa1e0c90c51638c824bf27a5c65b0096107a26ec0a122c910ae03a800d0cfe10f2194c269001907c67d9800d03e209a637e9094843b00dc79c8449061201fc3f387eb230621f421584dd0a3e148c2fa9281211d07c601b8f39020e003433f804f043a0ca410f827b03e240540188641213241c421e844300fe1fa43f59127107e077c1ab82b483e3012c006867f043e0a5c13d9297069e07c41bf8347006e3ce413490711493110429e88af8f06423a194c0371e72013c006807520e2113c33180830fce460c21684b50e0242120f8c00d1dae3b4c13d829705220e6c01b8f39001a19fc134907100ea4bcc21e82bf088607c4457808284d3113c33180830fd6487c41f88bd05661a2c12a863b03e5087601b8f39020e003433f804f1dae3b4c82a8269043a4bcc94b8297052241c400f801500e242647f790151e960e6c16e82cb0c5207d2134d055006e3ce4083800d0cfe013c76b8ed3065e0ca41918fef149209ec1488213073609a48b1804b2029458e01580371e72190484c9071087a110c8b14269a0aa00dc79c8107009e3d2c838843d088609a480a80310c82458e03f87e90fd6449c41f81df056a0b341f7836a84d300dc79c810704d20ba47bb81f1100622be12a88ae9e9700dc79c804f2132405413482e91eee07c412a8f4aa133198c227909894930cbc7f783230652003433f80371e72013c10f801d002a01d4838844f0cc6292480a9099806219042504a499dae3b4c52482551e963ddc13492429e97198c01b8f39089e00b404c880323661fa43f3921f096a1fcc8c188bd210a02ec351868b091a423c31d846d083529260f881f305d2189c129839a8c0f1a9c1294463824613da0aec6330c4e1cfa006d099001a42540ae8f7708c6181c80a88c18c82197c97092fc900700b402788c08c0f3d2c8478803243e22f4231815d1eee426400690950cbe00dc79c868b0c0e18ec31f90850096426c524851120e243d622d841c9e97200c3f380fd213200dc79c8f4b20663dee02980ea9e97200c90f88bd08c6426400690950cbe1a2c31d863f0f06012c84d905505e208940fa48c5844a46c2401c46302ba3ddc01b8f390dc70434041460788c6426400690950cbe1a2c31d863f213611b4288850f80961072250d0b700fd118e00690950dc63fbc23190150c82143a231c0371e721b8c7f7805102ba3ddc221800d212a1154842844f20e2115c8478463005a3b5c7699131092e128429a807b08761f9c07e86068dc7003484a80371e721154842844f20e2115c7bd908e8a1f05747bb8443001a425401b8f3908aa4214227907108ae423c231802d00a201ec01b8f39001a425422b908f089e41c422a9085088605747bb802d1dae3b4c3f487e7224e03f40ef86070dc6143c29a8497087a1894316841b002e122a287c4a10a1e105c8b486571f960b5c84d4607801a425484c807500de))) (q (ReplayFast.packedGroup 6 0x9541839281056d056e00680b908b204ca0abc0b9012e41c40068133212a055c82a878308b6423a0abc09720e2055c90f800d0cfa02e403782df026600dc79c8459210a49140414157a12a00140d89015044a40cc33282ef008e025c838800d017204cc418884121da0c1c1b283ef08b23fdc8428255248a0ada090c1210595025e01b8f39012e00ac017802d1f963ddc0d890150cb642540ab82ef1ffe144c23e41578362405432d909520aa1dfc86241558a3207da04bc0371e724254227866307fe06c480a80050172003416787e90fce03f48c191b5085e10c4351908f02aa454c819806d053208941469055060e1dfc84d80b9012e067c0ad4097925e03fc56680972479055601b8f39212a113c16787e72306198c21880fd085e0ffc05c800d04f605541838157051a40cc0e580930f9e415404b80fb03624054002800d017209ec76b8ed3035a11e40f082dd05d2181c1cd447987fa0d92146c06d21b905560d89015006e3ce484a844f059e1f9c8c1866308621a8c84780fd085e10b48da87e907fe001405c800d0daa402c819806d044a41543bf909b02aa056e92f815b1f96045c28a88f882ab09ec06d819f1f6a05541e980ff1032025c41c87d5039a0a32218d0950cc600dc79c844f059e1f9c8c1842f0a3e03f405c8fef086240cc8059153060e09ec0bdc1a700d644a40bd4431817201ac01b8f39212a113c16787e70cc6460c217851f001a437414c84310046058c07f4431817201ac40342cf806e020479c41b1800a02e401b81d903620876036823c836300dc79c9095036241c42278055043a3ddc134c031021a20848b1421d806e076400280b9043a00320d8c1d9000a02e4006803700de06c47bb821d813a08f414c80f883634254006867d017201bc16f80371e7200c40ec8005021a458c121823d104e437490f832f00fe01447f740d7904e487c371400581ae00dc79c800d017210948198053000a4054018821d00fe1fa489381b102660b3c7bb916304d10b3e16780b9036201bc95843098c821a2a167c0d7006e3ce400680b9084a40cc0298005202a00c410e807f0fce03f40d8813304f6454c134c45d2129087600680b9036204cc9228459210906c6167826920e206c400680b9084a40cc3388309210a11e410e9094861300dc79c8113059f09a483881b1001a02e42129033006e3ce4002901500a64264239909484d3423c838800d0172035c01b8f39000a405401884252066014c92c800d01721094819867101ae00dc79c8053261106c60068269001a02e421290330ce206c410ec005202a190406b80371e7200c400680b9084a40cc029868b116e22d489380fd22fe0aac8a941b19486035e05c800d006e3ce4221813320e2113c06b9094826701bc46640d7801a00dc79c8449251d001600680371e7200140998443119a41c4227844901ad04ce002813320e20034466804b0cb6117422d81f5212a423c3be909b05e243d482a4133800a02e476b8ed302664254327821d08620b3c7f7830905ba0ba402581f3236e0e6c0d8832b02e10c2609990950c9e0c22167c431006e3ce41678fcb005e003405c842520660ffc00280530396046404087e90faa025c89e4431843a00dc79c82cf1f9600bc09990950c9e003433980b9084a40cc338800503a2014c76b8ed3003207d416e82f105d210c47f7812909de02043f391830d4649ac84744318046049c38e86390d4e0e6c14d81b101fd087601b8f39059e3f2c017800d017210948198671000a0874473827b095e008c21844af801a02e421290330ce200dc79c8053059e3f2c01780810fce460c217851f01fa402c183821d000a0c560d3817a859f04cc84a800d000a02e42129033008e0b3c10e811f0ce200dc79c80530172069c40391030a3e0c1c912413382660c547e5804705de4b6a18ac133001a02e421290330ce200dc79c8053005e020490f88bd06220bc484d863f0d150c4632d8309809607d2099c00d017210948198671000a00dc79c80531dae3b4c82a821d02663f2c017808111ce1f9c13d80fd2306196c805842f060e147c3bf909b0622008c18481b102f50c4621880b88613005c051913903e904ce2158508800b02e4035806f20e204cc84a821d001a10948198005210a0c2400a92da861300dc79c844f0ce2014c17782f11f96426c017863f0102487c45e92b2800b003405c8425206601bc8388671006e3ce4029806b1fde04cc84a844f061220c4100827b01f6067c18884af000a23cc2918314895f00dc79c844f0ce2014c04087e723061a8c18ac46d211d0c4605c806f20e200dc79c8133212a113c5774309806e3ce490f886f01021a8c016908f1eee09f632d846d0021087600680b9084a40cc7f7905506924c02099c00d01721094819806f20e219c40358fef006e3ce402986730c9e04cc82a869b0dfe110c842811324cd04ce00a864f03e6095405c806b1fde07d4166800d0ce61094819806f20e219c401b8f3900a63b4476a830924b60bc47e5909b02321a6c37f8443210a0204089821d0fd21f9c3f584b1095e44cc07e883f027204cc8058201056e13fc27d83a106220c5413e86de884b01b47ea40d7a10a1bfc84a40b9a59a035c81980371e723ecc02780b91eee10948478c7d0a264254285901500622324879807f088611549449168a1e7) (q (ReplayFast.packedGroup 6 0x4d2c2478e9b0096000c8b18823104e20fc90f82b304f64cf40ab8dcaa69716942c984ad021a09741c1839504ea295a06bc0d722c54d2602a807aa68b1bf40e14d89830e060c14c80fe98e300fc6a84985a24e20f2467c04b007e35820e1c1c3072a0e2c3e8d0df05451c361979208838726349a18e5b268a4d2438681c31ac204343e893371c3d1f469a1934903861c346b0810d07060e5413a898d268a396c01581870306233c4c2910718e236243f5883f268e1f42934c5af1b2f176c9804d89821a396c01585a50b36164c2d0815700f636f402a91ad240a12b40018c81891e2c22638c02b1ac204344c282431c620cbc701805100f6197c31e85a50b36164c2d087eb243e20fc45e93470d1636f4221844f23f246b24c2c65d0d0a19e47128e3100aa18f422784a0919f061c0c18c1b050e1f4607f8dbc83871c349a4898d26864d1472d818703060774411883f268e070c07a8d5483871c344c69343268a1a7472d864503ba208c46186b3091e20fc9a3810d056e061c0c181c301fe372a0e1c3ef0302060c30881c28e1b4d241c1839504ea26349a193451cb6164c2cd85a50b42233c0158d8f1aa219148bf881f01fa49a43868f7b1b251c3634e8d8f0c8a00ac8bf9127116e207c8da934b1b4e19e411691071b2e363c0e4801b07060e44024864d1b120bec31c82d10e1a261463887d10cce1b6c6db875919014d2e32f868b0886113c22b8d9b1b460124111843f0fa636246c6851f060e4ab602892aca4d30e0c1ca8275030e060c9348c1aa69300fc4c65347850e040c15953459c7236bc01581dd104e487c01f8d7d0b4a166c2c985a1030e060c0ab80ff1bb54d0e0c2818722794ce61418c1aa66f0a0c33580530566465c100498d830a061c89e898ca4d30a1c07f8d849cb7396c99b8daa931b26341c1839504ea06141c581870052074c14f933d1b824ce472d92691b55396e12b825d1c6937066e082870502396a6e0c5a50b36164c2d08dc126830a0c6ed533d830e060c07f52699b2636146c7828104b24ce24c6d269030a061c4c6825904ba44f46c7533b87920fd24c6c383072a09d499e85a5030a06042c98187227a00a44c6896326764d04256898b120a13240578d9ea68311bc238823d12e14cee0c38185005218ac2d2859308361c04256526987060e5413a933d0b4a06142c981871b56395c01481d10c5618c471a825712e24d047439343083612b4934882b224e458c99d534383a236ac1c1839504ea16942c99343131612b4237847104794d0e0c08963015e24129a0c43d267f117c22e823ca4d3061c0c1867100c20bac10092691bad4cf60c2818703a600a299dc6ff1d754ce60c28187130200a299bc2591b1d4cd60c3818302ae03dc6c25333810e083412051878d0a01d48c35331816a063a997c6b70d8618e2996c5af21821e8218cc3c506320fd4430c84b10c14cae3cb86a50b4d4ca60ea81d305394c9e0b2816b00514c962ec878f02fa16c442153238aa6155c275857ca6430be4152531f849a0a8a35ac6c10d6a18e298ec72d0e6618e298dc5d9095e45842fd53198c5e189439f53178b624bf2257c3d1095d4c562d892fd21d617ea989c4cf0bae4c462d892fd261f43ac2fe530b81c2133c0d288150bfd1ffe3ff88aaa61303240ce53078b3a165c2a85301834a4bfe40a85faa5fb0eac056818ea59b081c150528f841a0d22944c6a10915137626e85a6a50301bc2ab42a58cb207da150c2a507120a8244dc5ad125e226a937c207069149ae1039267800e0a7a92fc5af10cd496e2798128a4b301b410d5245907610fc1a2523d87ae179c3d84ed182563b4242cc78f0e960aec42c87aea44b1c5c27b51f18e320482888c0db222146c647884b0a33b16ac2b485f6a2d3196432a87a8895f176425747a38d6216e43d151398b72226a24ac483092944a61098fa4a1eb1b1435c8638a1e70f2c7d9c5df1f6543161e587ae8e530ea4394879ea137078416082faa12b091c1f482a2a11f078417d5085857e0bfa838c597095941561068342a067179c25850158b3a12b27ffc1f906350b6e1d482db0f3d3fbe32b841a9fab1bbc1f4829f00da0a8a7e5c8f10f61222640988889f671d243d74f7784de19540fa4f39875e16f435687a09daf078417e4ed589d6153a768c71f05fd3396036802894931c8c3928ce4925f23b443b85f691e7158c2ff48e787ae1ebc464d0a50349231634084389123178c241883890b71ab413a48478dba1ec216dc84705b5213e47a8841a156219a41cc7b110f6130a407c38f04e1201e2da87230f3d1f562f184b08dbf1c8c4564519a19e1e7a285c7870fba23da284c8870a0113fe1ed82a289f71d4c3d744b187a212be3a587ae88fb124c43a880e88f3224447d43598d020d62218c85b11d90b7e24585a6859f054c3a283468397081c14e41b180e610ea0adc7fd1031039e50489fd01ce27da0abc04f109d001693780048173044c04140978ce2080201bd2fd021a2082006c27b060e147c0bd4005801a00dc79c909503624054002804d00a2014c02a8fef206641c4462867f14924152002c09720e2003405c813308b6425404b907102ae3f2c0ad9085248a06c480a800d0cfa02e403782df006e3ce401782cf0fd620fc3f380fd000a423c3be87830096426c82a822505e240cc7fb866521da) (ReplayFast.packedGroup 6 0x372c0818e4b1b3e00dc1ca818507060e2c0c3829d1b960a044838029007a09bc001825714a102ee1698c1c80fb1fcc05d403780fa035c134840f006d02fe25984d8806f369c6ba8e9b1d06233c02a8449005a06140c38183227a38c412b807f006e1fac309883f236612d493a8dd280fb09a406b80b7072a06141c1818704f2074c014802b081e369c6ba8e9b119e194c89e804904de38c46fa825700fa02fc1118eab0cda1fa43f59127107e4b441598e6d04f61f4c183832f0662384c76385250fd9088e22d8b06817f12340c3818503a600a40248df5227a38c41c183910886114c268843f082e3aac288856f1d860c0c16b8c7e80fb369c0c38185227a38c412b81d3005201246fa88cf1d3600ac03e84531d56088c709805103ba1e9c3f48ec30fe6449c28880bf03b604c4586407d9b4e061c0c2913d1c62095c0e98029009237d4467802b030601f4709866d0fd2449c968870d1cd901f6342807d03ba0c1c3f59107107e44aa03ec051023201f43f391b50c2d103e38180b6840b014c10280ea84f344dc06b8395030a0e0c0c38da71aea043489e826f1c6208f412b8a3a84d309a406b87051b4e164c75f8395030a0e0c1c5818708b2103c1518dd3050e44f41378e3104ae09e460d426981ae1c142c9839507163a0c3e880d70e0a35d42c98ebf131a074c6d380b7030a061c0c18653227a128c014804918e209a4755844d0dfe03fc6e9426988da09a2638cdf51c620154086802d0f4e3b0a4c6c59301ae1c1475f8da7072a06141c181871ca644f41378e31047a095c99c47058e0a02da3fcc67526451b8e0c08183037d19a633491b28b271bec05b4157808e4c82074c0552336402206bc0b70b261bec05b85930d3e035c2218395030a0e0c1c885a1030e194c89e826f02ae35446b08d6d04ae00d48b1844708a204444118d691ae21fd433e813301d2355429d81c9120a123431c84170da61cac38e4157830e061406b913d0b26110c22a844f1b3e48a40018e7d22c604cc4138dcb243e055a2c9c185030e44f440180d70302060c2c98d511ac235b412b916308a204444118d71107e0adc1f7860f0381164e22b8455089e233c74a8d9f24523a8c0018e7d04ae458c4118827107e487c15982831c96088c0ee8e0e881f0e541c58187030603fc88991f884f3442c11e42698a22105a06bc6e301ae200c4678279005a103c9a182690cc61f3c8d98003096a437c6de42698d1216942cd85930b4246b413488c100a6013c0288e8b1c8e371c705842521ba0cbc121440f8dc6035c4018279030a061c20787f9227a38b23fcc2691182014c0278eb31c9e36246e7440f8d1206040c1934308b6183c0e083fd24d909e64678da30ff24d0c6c786410062103c90f88bd0d16197c330845b1b5e09e429d80e8881f01fc028840f1b191fe60c28187227a1fe2467c113021a367a401c707016d1fe66c78d9b0f9f015484c46ff8132040c25f920c8dc7354405b8185030e1b8a06bc0b7030a061c06b8d510dc744f46b088c10df235f206bc0b7030a061c3c1877d0eee44f413c80d71b6639dc71e82691182014c0278ed91cbe377c19890dc84f336dc72082691182014c0278edd1cc636246f140d78fde146c3888187030a44f4329838307221e9439d82fb0df21c1c06b82790cdb020c37181131b3d09e632f85a50b36164c2d087e9243e44cc45e868b0c82363c0018de9005a42d48e791ad02321a04701854b04f1035e6d780d71c71191e02a842e8a2f1a7c8d2440f830a060c29e8172881b194c23681c38946106a097c62d0da504b61868c3e816f26341c1839504ea02dc6d5802b009600fc0248e5b1c6a35e46fc810d025a04bc0e18eaf03ba385c2068ebb0dc601ec22780531d0e088c72b440d8056077470b87f926923a1a0eec05100f5070e3718157089a114c22b8dd71d0e3a7c9028eba825f36ac08687e90fce1fac89380fd107e45fc8b192d10c2618ec3238ebb1ce23b340e18eaf025e3a1c942822d1cae0acc02982eb04f64cf46eb41c38b4a164c28884170e1212b2097c44d160d04b601f8d79021a012c71a802b081e103409687e90fce449c8c1917f03b6458c32382cd1d763b3422e84731d0e3abc804873f0e223b4a096c443010502de4c6803f016e26340e1851718e235c4096812f119a35a4467864503ba449c45b86ff1aea198c225868a8393026408180ba825f263428b8c71025a110c467864508de11646ba8d690cc64b840ee412d84ba0e0c1ca82750b4a164c09640b787060e5413a898d0a2e31c412e85a50b2600fc05b812d895a32046b640b787060e5413a898d0386145c01f8c7104ba00ac46781d9039201240ee846d119a35a41ff812d21be355404c8103016d04b60c3805b00be35543368d5c816f35641c18391103e208c3e787f5016e04bc0968b0d160214441814517931a00ac28b93451b4e18f49a18803104e487c99a48039cb645fc6c7451783862634015810d268a4d2c9a680550a2e12846e9933d04f60a647298671040220ac89381dd009638c2250c0550c7a113c33184a08a2f0154086802b1006012c718851703b9200e31e844f0cc642dc401534d80564d34086825d269e1fa441e82b304f64cf40ab8dc6a69f16940c2859b0b2616840c3912703ba44f48d6534d8cfa116421e534ba68a043412e898d0056))))) (q (q (q (ReplayFast.packedGroup 6 0x47661dc91d89d7f16e43588ebea4870edc1c782e304dd48ee0f68638a45305140e348d18fee23440368d60a443078411d8243010e2342906c28d11a201c40d95205871e0e041ca80eea3f70e3c1c082fca39f03c401451c185861c728dac5b5171146ce17e82ff008e07ca8cfc46d0959466e1608028a2db0b8c0ce5153876e42cc86582c30c7105860b08b5c8cdb0eb42de866d1cad44de2e6819ca2672084181512b8e3e0c0a890c24d0051444e10480f30541442e14f9095054544061dc8181057e1d661f487930ebe1d64077d0cb01de0e6a86fcd0501c22fea63bc2ad055e31da86ec04323d911ae1e3846a82c32e5c59d8161213b0abc588509580da4a5a763c2af185105860b08b5c8fdf0da416ec1e1047905860b082dc88d70f1465941618df207141c186cb0d720edc3c985f307d61ee486587070e0605846b09095066648ec8af87f703c2071c11e80871d8e1d740bb8023213a049c245846b0fdd3b1e0f083b7220214fc885876a82c31c0c38383b707061e4c1f590cb0be61ee436281611d8e0da40e381e121ba1a0c86f50dd83c21b1435c83b721ba440431c910b85861c443ab8303028a15da880c6cb0d8a1ae423f80892466107c87a81450b921c5c28e4ec78ebe3b1a0b0c3b70706432c36286b921b603cc6d78160a1bf08f404380f90146027485e50dda1ea01bc3ab8440a16b0b0c1cd4bad81be06923dbc6290c4a1daa16ec2dd0f6e2eb434986990d1a42d285bc39b2196092c31c50b5838a060c2f983eb0f7248ec0d983691d8f0edc3c982bf0eb20e6c124824b235e03e25d6c2dd069e1c2c26f8ec706ba078413980ab175942a603888d09d8f0b747fb4cc7813a09d2661c1ed04e51ede3da87b7038a0b741a78cc306ba078413980ab038e3b1c5d6c2ad1759330e0c183b70f260da415f839b0492071c6618d6102d2058c89e8273018e46da661c425224a0d325d6c3a31966330c1e285b907ea217c40690ab1b1e364c3cf8bad198e1c7c190c1451cc50b761db879307d21bbc12390db1faa09c416e83212166166c3dc5099808a107a848c02302ed3fde1568c389dbb1c5c31c4ed980c6358276bc0e10bca0692769c2dd07353b462f983eb0f713b360a2819c9d8f0edc2e680cd033a0bbc1394ec38de618e275fc0b1092b132424a4ebb84964c12759c3c521813abe3f183f49d471bbc34c870a9d3f17840d24e8ba14e0f240d24e87877a033413a4e838de24c1273ec3e3073539de0f08d9b05f539c612586aa9cdb05642f081a29cc70edc0f08d9b0605397e1db8145019a067272dc1e90485395e2de92fc9ca7078412390a09c9f064417d4e4b857e4a9a723c1e1048539061db81ed1c7b091c1384e398dd21bb431c41558082055209bc78f026d0a2e02c828a844319941104e3587464cb2718c5d7261503a622680e88013111c0044e2d8cc64aca712c22923f5238602488e083bb00bc0ee48e78bce239a70fc3b71dad385e22b92b89c27017c9274e0f8ada45b2175c05905d51f5e20187d689d3100c2744ddf8756377a6e3c5e71b8d13ee1e884fa9b1f0ebc6c7409780c2025a394c5b50e5104d633e81348f470eb43d141f1809207c2705c64f248522a602f88a89c0742443b887790eee41326aec6551ab9354632b8d509bf3012c9604df588ee488221fc075087d37a60258ff69bc70f5c85388f10bce371c0d1874502a615426efc5bb2661375e898883304dd374e10680630479373e0a1819c9b97179c47190a711e20694143923c9b8f0f5c3d74dc1875e16f440690ab031a3b444564dbd840e3e9227dc5df09f536de2db92fc9afb16ec6be4db38bb217ea6d7cdab0c721e5416190b29b57082c37690da9b4717542d885fa806736946d185a68027026401980129b4f17ec6cfd1610f5d072e1f081ca9b370e3c1bf81e104e1339614f82a3013a3392407c3b7101e0bf26c9c3a3100d363e2de818e9b1b1b2c13a4d8980da47426c2c5f5038935f6057818e9af30bec6b4c13b236d35861f591c09abb010c13681f69ab3126c25385a6864308940b0431f86420dd418f4d5580a6454a6a8c04924f9320629d876898e3005421e4a77a33e0802207c10b081d237e03088de94cb1b2c0684669896619a2516c9ff026227d24c6c1d1008600a24c2c1130f9d241622c88cf894644c2410c0430caa09b40f94803830a061c0e9807500511fce410917e8fdb0114067428b851619ac25b91008fd3179c0d240ff80da03fa3e8c5bd075e1e823d3d0a907e91c3603a91208e0b16f43d046ff8302060c0de466d902623bc3d04617a2c6261415946138502306a2c9c4492169136614192a101d5134618b8cb08027004c09c440f896a299a1c8c6710a6d0e0e0c0818304f306fc134c7cb037900de4018036844728b453241c38ca600fc23881c2816f0ff40de4037806e02dc0e98268816f437c05b40d788be04ca05bc383072a4d0c13780d7006e088c05b827904ae0444482826884f3387c1408dbc816f088c1c58395053a02dc1c1934304de00dc13c86311302095c8028e2484f300dc134c185030e00fc014422387160e5414e80d7006e364c6c2810b050206140c3803f120e00a205bc0d7072a0e2c86f829d016e364c6c2810b096a29da05bd0df01ae00dc05b838b072a0a740888185030e00fc01489070df2370206bcd9f21be) (ReplayFast.packedGroup 6 0x17341dc916ca7eb393c5ce53f38e22435c39c522187d605b491053f188f214aa9f7c4f30b4d4fb61dc814126954fae39a91d8a7d34f8c96e82fa859f179c1eb82cea7cf238c40353e58f2a0e6a167d0a711e20b3a9f1c2fb0cb20bfa9f0c7450d0d4f7e1f18344a7bb01cc0bb505587c6415273ec2bf1cf94f6e99381b2a7b30bf432a91b2a7af0eb440347b391f61eca9eac23b0486019c88353d38b961b1c3d453d182da4e729e7c3ef038d4f3602291eca79717c40d94db79cae36da9e4d0af11594f1e0b08b2705562c429e2c16116214f0e2f8816d03654f063408766a77b1a0c3b353b78fc223ea727ce4f1cad043e0878ef288d70f548538bac82c30edc0b093b70b9e11ac9ddc6c90f5111ae23581e102c20edc9dd87a51c794e6e339939aa7774d9c9de53b7a76e071a9dcd0bf07e94d5602091c288d711ac9db8161038e173c9aa93baa7671a3438553a18992224241cc5e3107111ae9db81610f224ecc37181c70b9e11ac9d053b3a7764edc9d9446b8f4a0edc9dc846b277f0e3c1728270a7730edc13982f903394e862e78791076e1ea49df838f27724e8418053b9876e0b8c9dc53bf876e0e6c13282fca77b4edc5ae53bba76e3fde7fb8c54a77309b40ce536d876e07ac9b6537b876e07ac9bd53b78f9205829dac5e707ae0afc1a2939d26671d140a99332a7670f9c0e253b1875e35f29d7c6d524794e9e3a488e69af30ebc858416182c22d741fb8d789a1f1d2468753a1832209ba8b2c3d722c94e7615f83429af305846bc8b5c9db3019476c536f8322398a9aec3af26b935e61fe8d78a6170ebc2de930aa6d3393c6c74a6594ca09ba990c039011535e60b08b5d27422be499081e1076e35e412181bf274e07846bc939d048535e60f081d3076e019c9b481bf26de42f41c78d78a6432e5457c9321275b06d456153ab8e720bf29d0caf903c208ec9d493a1037d4c860f083b7075e4c8470f82fb0e3e04ac45690d521614c862de83af071e366c85e86ad26414ea60f083b7273a4e9e17d8191274b1c0c13953a380ca05c29d0caf903c208e49b4823b076e060c0da939d1c3e0bec97e864b249a007c010814b0e5e4e7e3478638a73b1c0c6cd539b8cea1ee29ccd17723ae09d29cbc74b11cd4e561c7826ea6d307841db803b00724da272fc5c91cbd4e4e2f88768a7230e6c2d180a8a71f1a0c036821ea71b19d43b3538b802e03d29c4c81b11f6371a998c5e107ae13ec0ac9330a70f0f547d9538585c60e6a9c1c7af1b8223d29c0c3b703d6050417d536f818e4dba9bfc06502ed4df6425831ea6f700e41375165848e0a7486d80db0daa45943f4537983da203a9bbc06524e64dd600c8176a6e7085414f537180ce4a5a9b7c3b7032203048cd82faa69f090c11d806723a14596852923ca0ab05a482a416187de0582720c3e9269d05860b08b949a071b147204161a6ce091c1db8af903c209c435681c7217a03349af83a322ca05841e583f510ba217c47890ab0f4215fc2dc87af0e96340a0b0d36715f2071c12390bd019a0edc0f08271059a05846eb536d818e09ba9b5c3e70dde48348855369a17a0e3c17d5367855a2c9a9b2c0cd26a13b362e48ecca6c7117c2a753618b72123c3d0535f87c2091c1db81e106ba081c13890db0dee08ea9aed0b1115a44ae095912a91a317cc1f588d0a6b70b0408f82faa6b30e8c3cf53578ec21ee29aac24707761b243d482f104e111ae0c0846b0735324e2f18c92a6a7178c3d74db79b6e351a9a8c1e104e51bce379915ca69f1bcc3789152a69b1b2c139534b83ce0bea906c3e90de60a7c3418ed091a323449068ed0a6930e846be53458daa1d1476848478bc6211a628cc510faa319299ec4b117f54ce61e48ed6a66b3abc47e53339b8e4cc685281a2859f371c16781a2a65b075c8cd5111a47a44443f4532181564c2e3d090d51b1d41c62c59070a5fb1e5c125839aa5c313ec6074bad8bce2eb289bc0cd226d4b4616182faa583113c82152b9899a108c26052b380c608e2953c0ab22914a861e981a4a4eb42ac3d050b3830a0b04859523b8b7a0ebc727818ca39f03cc8e752218ec20d1a218d13908623afa8b6c14126113a7e06f83d31d3d3f5603680f89c9f43544564c778b1e067218ec4df255d05860e28b97167605847ea9275063a31da42dc51d0e3e1e7a18ec1c707d6060c3c983b721960c741cd824b08d6393c768916d2566216a8b6c7111c3e3fda727c6fd2441216e31c86c5198511ae1db82631c9d0c768b283b708d60e8c1c783f510be42ac18e826f05c606742d4885b0f4132ce35582770b1e45b218ec3a308d6459415c923b1da21d141fa885d10920b04161838f076e031c060819119660c740a98d61254e1b149504cb3855a32ca953c3eb03061e4c1db90cb0be600a4768880500de4a9c959c68d24414a9e3b590f5235e1aac2ce854f0ae21ce47318ff6a4770b0c1c783eb03061e4c1db90cb0dce1bac37c923b04e14a860f6827089bb066406684dca4430fac2f992211fed4a16038821ea4eb071493a909ca4fb1ce417f527583060f9415f8793076e432c1cd8249038e0edc15f8ff70d32078499982fb24db04ec0a080289fab2e5c59d81c5055e3f528b2c35516993f5658886ef1da2060c1f48793076e091c85990db21963f54161868322ca43d46cd524f8e3e)) (q (ReplayFast.packedGroup 6 0xa82077c0ef02c3058458882af16b9098699a87b081df2e54077826117960ee415f82fd03a20bfc8ec93c707b606d40b087c3278a2fec37e8bd5040e36f40f48345048238e43ad91e297ab0eb45ea4bfb857e0bf44648c171bf12f2e9e380ef03020ee41ed826117f62f2c15f8c15036a05843e186fd18ca38e439c91a503a208ec3284c65a78a4f1c32c873718ca081c11d4c65875a0afc5ea4bcb857e1c445e58c2897ab31a45ea93e697f74f1c1ed8bfb18c707540e9829e97f703bc9e38261057e23241ed81b502c2305c3288bfa982f081c966829f049a03da5fdc0ef278e0f6c13093c5057e23240b08c1722da2fea60bc3b9030220dc09d8029049a30a4603c6570e712fee632843118c52f5663782cf17a92326109912900d60a82130c261172919461dc8ecd028a4fa2130d3c707b603bc0da81610f862c44130865111922ddc8b68bfb03ae0b0c7c08af897f706d41dc87c3278e0f6c0b08b110ca223245bb916d0b9a1bf438086f90302476417f82fd15f204ec0c881d103d212b47c0841d090e30a40148291010e0902328c1b507721f0c0b08b11278e0f6c32881d7071e0b0c151829f00da2be410580f72372446400b8ecd11922ddc2e6932f095a137c384850f22f523261d691390862238c6828c9f180d19461dc93c707b606048ec8c1505fe0bf40a0813b03a22be40f48c6d049a00a410482a100c6090434c841c84c303bc0da83b90f86058458883ad278e0f6c38f82610daa1bb437488c90ca23b3439b872f1c7246bc8dc93289193344c5fd90df247a0f5c2f388c88ca32b7c64f8d0a84c303bc0da83b90f86058458893c707b609841c782c305ce0a8c14f8c9300da441457c820b0ece305c6888ecd242a19447ad8f4518d60012688c2a3053e01b48dc4c17871e0a8c14f806d0582075c35686b116ee45b49828d1084c303bc0da83b902c24f1c1ed8181182a2be49f682610276055c60b8d11004a03dc9944d118052093432b8c6c982f082495982a0906f0bec9f181f284c303bc1dc81611622324c17d81d903a24f8c9e383db0302305438f83ad18da305c122879d106e0982649c0ab016206742e68b76982f4f1c07783db0772060460a93e305f60744636824d072e4fb438f8161036a1f0c58883ad0d5a1ac45bb85cd033a324c31c872f182e342e47191b50f3d305e389871103a223c4685802901ee04a415081531c4a1c2c24c91790ba6344499e8c169a23429c64f90df0341342e478820905422014031806f04821a642be85531a16305c9708bfa9a172d3464fd0a705ca062c6a14c938d1e082c150824100c646e2636c3b9030230a414f820b0c7131ae1878b4c98a3082c1504c158f2e4a0a5e5c29106892f1e1478fa497670f5c91e90a51dad062e47893af0f1e0f3c0bf90a711e21fa40c580db10a609141514ba3898a1c2a5cec16902c600a2189d3f900e20a72077c1c701de0afc1d893c707b61f0c9e2831313e231b46a782071b7a4ed460a8bb320aa069c0b182ff05fa072c023912086270ec49e383db0f860afc37181bf17660bfc17e804703a22f1c5d186d5173a41546de81a722ea072c1cb8312973b0afc6378b9d193e370409f88f5239e22649e18c6a97470afc5d18c9f027e473c150931f042600a25e3c3b1057e0bf40e882ff008e06fc37193c727ea41546de8ba303d245d471c879506252ece38f93f5040e36f45d1834502da446a5d1cdbd034e4b32189c3db0762432c17f839b027e4482172c3cf1dad062e1e885e71b8e0c4c0d140ef85ca0e0c1d893c707b61f0c5d193c5031603bc37e81bf19262ecc3b491c50be20b0c61482ff05fa0934023863705264f6a5d9cbb31ee63d7a5d9c7750ee23d620c5c0ad158503be9e28ba307624f1c3e182e5070606fc64980ef034e2ecc6a089f11a2231b45e58d4f0bc60eac1e8874b0f5e23d44068db703160c1409591cf05820bfa5d9d3c7070603bc1d88c5117660e3c0ea91fb051e0bfc0f387231a162f1c7a887751ea60c5c7a14bc7a3622f1a685cd0b236304fc8e74f51972e2e041e885e327052ece9e383db053e3d445d987750ee219b47ac825904523d1a7a8cf51158531466378b9d18a242d69db8e5681df0f6c1d8932905460a8498f838f072e47ec17f804715f2444c10581e9005203bc08f812303664e4c38e4f5187060ec49e383db18520a7c10587671ebe19b412c8f5104523dce3bf8f72993f1c8c6344c9d91c6178c8d84ba38e3e1f0c5d18c93972a393c5614ba382c2327464f8c83174622b447188f1192612c2172c7c302c203541d893c707b60b945e691ed019e4fec9948187049a4c7c6148f818dfa38e40f4840722f530a63ca90b4979b0104021830085cb02ac1d893c707b6058438f8c2926d22f349a582e525a200e48f680cf0dc64ca4151801d00461c0437c808d27ca0b0c8e2800504b2000c0858f80a7cb0f6c1d8839b05f61e540a5840b1c714d2e1c7824d019e01049a552d181aa0ec41ed82e5048608e4381868f0d2a1bf40e982a3260a47b402092d10c710b961ed83b103a20b9432c81e723da033c151818727ca38e25e6cbb31c9e34443a58d4e97672ecc3a58bcca6d332749b48ba29853058461493f5a7ea31b29fcd3f905454fee8f680cf003a093498f93f9853a19fc94b513b8b8a44ea303c0a30c0d4fde76c808ca2db) (q (ReplayFast.packedGroup 6 0xf2c09b548d80da52325ddc5af0b622eeaa4fc7d3048104fe00c82c1027e20da766c3b91d99230622a88c0a8cf15b4502522789de489a54bc2c328cd29e654b931b14f139f60c18e7ca93b1b242e3549b82960c02a4cd22f05f549fe141927ea92f011420e54958ece155aa49c1d504e133062d685ab19815246a1a8aec979b2f348ea543d877249b4996943ca91f1a14997548da4b24a449814a9b8b5a16ac54d548b87ae365a170c3bb0f2206042e7839b05c21ea27b5c25904ae3daaa44ce03114e42226d2ce811b4a35cc75894451d59521e3479106a90b13545b1c4d716c5520e325864f05f952060888eeca4ff19ac93f547f8c9a1072a3ec3610f99346e2d785ab1a352f861d1839f17c12a3e5c5855b172129ae874879e94bb297453582a9151d51ee1ec83db0fa52ef62d885ad0b562ef25d5cdc117554efe1db93bea8f316b498d547787fa1f32a3ac3bb263a1ea26d3c5d91b4d51ce1dc932d05fe0bf40e8926ca8e306043e6876d0b9e169aa37c7f70a99518e0e894628343176c3f281a0a8db0afc1f28342a44f0b0491346358c5618d4369412f8c4a04baa35ce29054151a639b82fc977f16bc2d885ad177d519e3978ff0953b16bc2d68a9ca8cb194c38550b7876e42da5e4c5af0b6216ac5e4546383a608e2a30c80d1bbd517e82d9073089e3c8a84cc653213151761c3837d0605516e01d8302a8b30d3c1fa4ba587420e7c1d18ba4a51b01a49465457902a068a97fc5db25fe068a769c569157d2e1e2b18569170d0ba61748ed2a4ef1e4c15f9276a8ab17542fd545395d60d545764bdb834e04a2511ca2317b551461c78381060550fe2fa81c6983f16bc2d68c00947728ec60f5431877206048cdd0cb23360e6a618c8770bf92f9e083810b1e452f6e5ed8be7055628aa60fcc31287e307a816c287050240b251dd4311475513e31786250e714eae0e881d7275551362b48ada843b018c10e544b871e50da9d5c6370c564eaaa24cd9307464302511d44917b20ab4511544985520abc51254478bfa20540d25445805a04342505443878a0c6a3d3c7a7034951061e98d96a87f0aac5204d318b5e16b42d58d30a87b0674014858d025150ee2b48b58a873158c58753018bb60f24980543785fe1c4493ed3e324f950d61568ae6a86721dc2ff48d591aa222c2954a3b947628f2a18c2af055a306aa17c355140150b61cf83a314b5508e1568f8d855e2bfa7abc5d50a553c467c68f1102023d5a848c01d212128ee1548a3a9a8f060ca1181b28e0b0ebc40690ab1b1e1c14055940099df196439d4ceb99d6351c6774ceb8e4a33aaa15ce2b06794e2e031938b011950a632a81f6a8470e6c19cc3392845485600b9214a84f005c00a80f6a84b07d400f862905953b7676e85a6a8470494a10c7190595503e2f180e3281d44de1de91369b9f17241de80c71b9d2eb61ea8baca83f17c491a512187c24482675c72319d55076023826e854f069c153541b87461e82a0cd2b30e223e02a0bc4f10b4d505627981290726169a8c4c6812311504e0b6834ca6eb18949ba54118d963a1aa07c6dd098550363179248a57f005c95f4fff81b63ffa999c3e1040e0f5c2f38dbd26660d12a05c2bb078a434c430831aa8130efc1cd540783ca08ea9cfc695273d03d6012802101e95016052848aa807008c00f80f8a577171495d4d478e4e351aa00c6ad04e51c5638a873aa7ff1c6c27982caa7fb0b1c1a253fb840e0f848b242d985760b629fac20707c2436a130c3cb04c14f9e27a871c86330aec18c53e586ca08ea18cc35106314f6e3ca82c907354f1e011801901a14f1601180d0a787078c11e50b1a14e23c485853b58bc62e029d7c39d25c14e4e86f90d50e513d661d788f511fa3d64757538383a2074c11d53758c4e1bd29b4c24b0de9130e24184c909854d5e0f180cb04e54d2e07c81b2a67b00e40685329858a0d1a970c3cb25a30d5c1fa50cd90ba23c47d948598e962162152c23b054a09027ffc1530e8a1b54866485987a20d4c15d817f0bce371c473885911ee036c122884b1ffe0a72959c7110ecd4a0e1f29356a4cf19dc31c5215802a03e28f1c3e3278546d61f0820706be46d440d88fb1b8e48f43a286d524cd46d61af83d70bce1fa40d180db02a646c60e5838f1b793d661d78f588c0f0a4c30342a5807a0a92003c207000e49bc0d381caa2f7010c32781f4a253429c3f45121a14e23c4167838f2161444686190cf1f65327664e90c2a12b19e484a50df874e16dc098818ca1a70f141fa4f5f875e16f440690ab1ebd42c61eb91109cdb0f3c73650438e4a393a7c0c6250e753dce47188669ebf363c86987a09eb3203485590b105aa22b27a9c64b0e75022e00c801f0115353613a827100864bb2689c04300820bea687cd4d1a1e344a6a6c74b0e9a35327a8d0470ee2410a7a2cf551e1e04047c54ec38de23b0a0b0cd0b26ea034a077c0ef02c13d0e47890c49b6f00540a54d4fa2ea20da6a1c2ff008e0bf26a0c19127d1342e00e801501a534162f383d70345171e1dd87350b8e1ea23f4c3d70fd103be3e480ee993f20dc01e82fa9927238c4564c6f886611fa636c24d018646ea077c0ef02c131ae1e585e307ea204425840ef87fa03ba634c6d501b60a82632c6330c5a1daa60bc16922512fee0f7830097ab1a0c3b54bcb80e2) (ReplayFast.packedGroup 6 0x8c41138797071a1e4c1c981fb0686017c3329157195610b43ca85990f26167c7048dbb00c6454470e91251c1a153c030876f01d619ec70c51519c2216642cf8745061a47cc2a881ff1c1a0a0c8978e189957455c3328cab1c1236ec8a88e1d061a402c0ff8e0d050611a40998e18a2a31e4c1a58e0d00c2025c8d580eb04f6147c9258e18995719943cb8793085b017497d922b040203ac73a8e7b04f6546202fc22707260e3411881fb068605d48c1803d0f2a1e4c7038cab2a263924351805f11523944217842d1cca147c3b7867b2a0239746e184b300c6393423d808c995707ec1138e07046239141c9838d068600f42cc859f2a2e1a047328cab1ca215449164cab80d211a404641fb83f61974a8b41fb82ea03f43ca879303f632ac8ab820121da09ec183808522a21a042a5876ea2a3460c07e80eb21da0c1c100827b22ae168c3ca85990b221e4c2cf91510ede19ec4698ddaa2a3147c21788d31b9102161838231010a234c6e2408582ea03f404288d31bc932ae0fd822702ea460c6558e49085e147c8a8950f0f2e0e5c1c687930cf6547437a5151aa0245446e1550f844e08c4a874cab844e08c472291252a1907ee0fd8cab224b1a04a8b4cab83f6089c0ba80fd0f2e1e4c65580612a364494a8f82832a323a32a8fc1ff060e234a892c397071a4492655c22703f60e5c1c68cab224b548414f4cab9c92016c8928dc283f7089c118817501fa07ec655951b1c92016c6e1551ba2ae01846e44cab87260e3465541fb83f60e4c1c68227046232ae1a2880483f732ac113823102ea03f401e8397071a0a740fd951b22ae37941868dc4aa37370ca8d8e4d08ca45f2a8dc10b13f907ee0fd951e99570e4c1c6822704620d140ba80fd0f2e0e5c3c9951b053a32aca8f91570506540c6ee551f8f2e1e4c6e182872a063972655c1ff1956370c2328e4d02162982a8dc393071a089c1188345072e234c06b829eaa0719f437a512d8ef21ddc7354175916a08c41138235007a0e341c995031cde3954a828e8500c2546c3a291f311620c3404283451d5a3854896883110de46ac28f8175034e375425a8e9d08f645f2a8dc235044e08c445a95032a0a3a14764951b2a3e548633d9516aa3f39543388061040220c443791ab1cde0e5c1c68393053e3b0446f8ffd1baa3a7407d81a706863854291830b1d5a11ec655551da2a20a72a8dc2351d92089c72a87970f2609ec1418ec12a3319ec37a55178f2e1e540e8865b0c71541611a822704625412a8ac27b0de954461418b18aa0b39547378797072e168c3ca83990b320e342c8839303a2196c22f91890c723b241a2867d061a0a7c76082831955540e3cb85a3073216642c881d12a06196c8c49504aa0700f4a889502aa27198c3328e48aa231e5c3ca81d10cb618e433d9504aa1f3914a86c7791cc95416a82950b8f061ddc73d5505aa0a39ac73d92312a131dc473c55058efe5414a83c7791d71541691887791dc1540ea818e670efe1e0c74792311d01540ea818e750efe3b6c91887831d69540e331868b0c7618f431f950300c23ff4075883110de46ac28f81c30f06541423a923108363a9c270857a838739cc0e18e68aa0b3ac40e18e98aa073914730878324623942a80d18301fa455c72e861f1c9153fe72891571ba1023e033822b011d53f60308a76a9f701641408a769e9b09647a654f980ce00f4113808e82430b8c0904a778cca29da3d9c5e707aa3ed436e881b0f6553ae1e585af29d539063c98e40a9ef0ecc7af528b86aa434a416c2272641072617581c90fea20b290bd2172515465e030828301d6465c1585173860e45ca179c02d05e553d6018807ea9e7014c03f51ab8ce246aa99ad335218930c62ec8c31218953c686790c4a9df17a476a4d9f8bb2367a6dbc01f1b6d53b62e1819ca15b16fc2b790ac83371e5c0cd54eb874636cc6d388a1115642ac3f194e9a6b21dd41fa54e791b24d62905c5690e4616e427385d524164672a72c5b113e9538e1f7943ea9c3108426054df8cee10e2a6ec5ff09fa4b82a6dc6bb260953661eb8fb2a5a30e7496854d78baa158c2fd452d8e9214b2a6ac3d51b4d001e1af80069d07093c741484787aa211a9f3c2c927cd04d60398134a9a700c40014ce598c6339283fc06120fd49160399244a9a30ee4936932d0605533e1e88ca8a7730e849dc53db830a4f6a9bcc64b26f1372e1e38dca9f9717647e585faa99b0f2c1e383c5196d523e0e9948ea9970bf430d82faa9932ed498d8bcea98f0eb43cf54c58756063aa61c37d068d4ee69dc818ea92f1934a4b4c138bb2176c2ea8c12a983144417f544181be5102a5fc5d90bb628e286ad0d5227152f64068d8f01560edc13a838f1b81428e6e08d8f071e428a950c0df254152eea31869aa973041c081810b1dd552de6a891fa9dc7044c0888ee2a96b007400a80cea8af515c2fe54b38d0a18e2a58c51d0e6e52ae022841a9e7f15b45b74ef7a9563bdc0868f3ea13312ac84c4c618b5a16ac63054af84a21aaa5f3cbe7295a044c77b54ad97ce3e72a55c103020e3bb2a54c59d0b1e1472618cc3111f5367e6cf85fc9f973f2c44f4c8b8556322aa53c5d9218931ee15682af18f50e1e1c3837d05f9034e011801901a5048e091814a901f3d2c407549383a2524aa52c5cf0f51528e2038638a943)))) (q (q (ReplayFast.packedGroup 6 0x36d4216cd5d1d9d0c567508d5d1b41081604180fd116a003433281c30f2a1e442168205062a1a8e32d87970b460e642cc859103a2072431f8e8f1d6e46243bb8ee0840b1e543c88315040a2414747877d1d010816102844308b2088474442058cb60e5c1c285910b3e143c008851d04ea0812216c08301fa22d4418921f001a19940e181d10a6e196c35181c91ba211b41b0842c8d47014c31e863f0d463a3c767845505e6116c4198db48393072422a868a83931e5c2d183990b32164473f8ea723121dc4754408380a600340e180830886115422b844f039237f41b08053085a36968ab80eb1b4910b621691309bfb455c0758da51ba335546f44da59d4a39fc0998dcc9aab012c1cb838524951a8e31e863f1d9e3a9c4828e8e8a6f1e543c88314839303ac29b40b980de03e2041c053001a19940e180eb039202e4752811301060bc41778edb1bfa18fc01781fd8d164784a79408380a603ac32d866521da0c1c3cb85a3073216642c8879303a207f476f91891d1a020c206c7e723064b1c8d541fd80a603ac3ca87910ee207f205cc1c9001a545c332805321da070c3ca87910cf6103433782f301721a8c1108771116635546ae8cef1b6935563ca879119de3b3a459c65b0f2e1e4417881e11d9e36d425586d28d4700340e1866500a643b40e495170cf6103433780b9116a460c3a691aa817302e4754466f8cca1e543c887e7243e460c45e91ab0d161d3431f83151dc11036a8b867b0cfa1e543c88e910ee23a3c18ac2f119dd072602980eb001a455ca8b8d5504f619940e488b5117a487c179840d0cfa19ec18a8dc91d223674915809d25d6383218ad517001a19948ab805301d6072445a88bd243e0bcc206867b0cfa460c8768307038608cc02f91ab0df60c54337827d0e9a36e2337d1571d7236946e8922b013a4be47084315a356147c33286a31c2e402470e8e01062a3792206d1830cb637746d8827d223e027475a8e8d256a1a8c0358e188393014c07595170cb6012c00681c30466017c3cb87950f2208840e4867b1d9610342518eb50da61df416e81fd99de3b6a0e4c22100a603aca8b81fd0cfa07220fed5170d0e241476541c9aa2e1c04343400d838608cc02f8d771caa0724006910d2a2e197433e867b1d0a3b244588e150cde20c445981fd1ba919be029921f10de0bcc8048da904fa3ab20fec05303fa3b2433790ed060e20120fec7970f2a1e4c33d90d10dea0c1c13d81fca21b00340e481c30466017c46fcd7706b339540298ec101d620c490f82f31b5221bc335865b04fa447c7568e850d46237c70a400d8392070c119805f1aee39540298e9d0226003476080eb1062136490f825500fe00bc6fb820585de37a2006c1c304663a740e48e55040a0d64006467187fa1db2006d51704663a14338805f1aee3a74089805303a219ec76488b11c2a012c88694f3001a1f9a886c06b005a00bc6d491d31bed081672a8797072e0e343c9829d1baa1bd4886867d1d09072622181c30466017c6bb8e55072e0e1432d95170a1e44c432e848d040a499c742844d08923ab474e85130022233c6d48d8b1d7a09d412e81c91bd237541ae8804a4cf143c0e182331caa017c6bb85910b3e44946f482f105de214428e4205aa2e196c0e182331caa1e5c1cb85a3073216641c685910726074470a82051d0a462433e834d1d920a7c76083172a210816221850f009608cc02f8d77072e1e541c28793089a11247568e9d04fa10342898da904ea37dc6c5810d1bd248041ae82051d924344760524b84fa103413a48df9caa014c1cb838d053e3b0407588df1062375490f806b05e64ac46d4512584aa545c32d80530cfa3b048928da9223e3a748a8c11309b14496a8b867d1d820954029810d09b10c56035811f0629386e3cb879524cd362e016802f1b15080632d87950f2232aa006c0fd2306402c100800d085d37fe3c88771225a39e4288944e996353042874cab8a221ce229bce811d6a0d6633e951683f73ab42278d728387017c120868f2a2d05d61cb838d053e1e4c7248e8d061a0a0c042ccb10e9232da02fc2270462017c221808502ea07ec1ac81c307260e341a185990f26167c1a5c54f0ed1070e221803d070a0e4c1a5865b0a1e48c428982ff03ee070c6558e6683870d2c28992312a260e4c1c6834308860e5c1c28793088e1da428f8537038639a435680928a6f1dfc7308dff0a6e386a175c5150e7107ee042805f046207ec17592311c27384c73d877f1dc1384e3bc950899571dfc74742eb85d6542c7404bab81320a2a428c53d036110b6270876c85d7112ca838e6a8127004413a408580be021411a82271caa07ec7428671046239bc70a8093106221bc17583ef0eda18443078e9d1c263ab2175c235044e39541188e6f1c2a0c2c1c68397007a017c22181fb1d0a0e4c1a18093105e2144943829d0f2637541408cb70b3206cc5f285e707ae1e4465a838505d63b1439287750e46328c3d78caf23b22eac47a42eb8f2a1e4494e8cee83f7017c0348443259d05d602f8085888600f48be405f846a017c042842d1d09021602f823502ea03f41188e6f044e39540fd8e1523061e4c0308671012e402c8d580eb05d609ec18380850a3e492c760442d80be54120fdc7970f26017497d830b01d619740fe95151d81017e0ba918301fa) (q (ReplayFast.packedGroup 6 0xe4c2cf81b30aae0d346278fd1081e042c1408a31153e05647034fd19b8636ec18b8de497471ab46ee8ba29dc3003422f928c9bbb00345cd95170cba05d421686730cf21a7423b8094919712d42598ddc8d3b35ac6bf8d650d3a12cc14188cb1fa135762cc838d0f260e4c2cf927306860d2a5cdc6ad1aba2e6a6cccda91b721de46cc4b9b898a545c5cd842d1db719f43854b9b801a545c0ba8b9b0d1a044c5214b9b801a37e41cb838504ea02ac03c84c52a2e05d43c8879308fe1c2c89886ed1d0e2e6c62c8c3318ba317c2de83af031e4edc4234e6180a6454270ac1f30a3935763078e151aba48440068311070a0e4c7a585110a2619c417f4e19872e0e1413a4e158c1e15ec6aec6ad098a545c0068df90096168c2cc859103a2385425680c5019a357428785130a2242b470c8edb0cf6398276dce15001a37e42d185910d5a131425680c51aba143c70c85110a2642b406695171db619d43854edb809616640e88e619db64c8a70cd517001a0c4421b853d244e44f26aec00d1bf238542d185910d5a131425680c52a2e012c2cc859f03a211cc22d8e191aba19ec2ab932725a9386670a857308b611cc0068df90b46164435684c5095a03340629517009616642cf81d11c32398433d85571db74c9c0df4e618b320e34343853f036606fa70cd5170cb600343cb83970f2a16641c6859f234a1a0c151855700e244f40b3821a9c2b44c42b88f4a83fb199408981fc9bff0a0c6774dfda46e39626f6c6fd1d19374625b8dc89b1b1dc43be8d83010635ca6aec6ad174507ee733838d072619d433c8e9103f639226aac77d0f0639e2230c46109c533be0868053258930be33f86f4920b018c006882491670f542d78da680b7016c25a915890d71a3431c4537801a3b3c4108db489733ff476544a18972220215ec7950f261a0c198876683f70d148c041f3808e0af20bac4432262110c287817503f60034023864f03e621ac2508443072e0e1463e83f1119e129413a43f1915235ac73f84531d0105d60fd800d070a16443c887930726167c29b917b07e205d428e82ff0c1e51da0bac1fb08860034327869b0ce619d433c886b094216641c683930b3e0bc428883450a9a22a474881751ccd22a64548d6f088a35ca454c449089a3a6229bc00d1bf20e5c1c28d8c83f722a443584a11aee3a14226844903f614dc74e48a9894221ac43e88a91ad6112c29b8d7291531284435887d089e115c29b8e8090fb46546b7844f1cfd21ae22187f1801a025229bc00d1aaa37e2250c4430a6e1284006928c8a6f14dc3bbc42d03a2196c1028e55001a44946fc453788aa115c0068df92a2e1ddc3bc87711bfe14dc7538d551d6d1dde2cc81d10b221e5c2d183990cb646240068df91d723554754476f8f2e168c1cc85990b22074432d850f2312144437dcedf0ee23b6a250c1d10cb616642c887970b460e648c48d83088610b46bb86fb094235ba37dc4430a1e11446b985110c8f1dc46c044a1801a37e432d8397070a2414049405f9afe35941cb838d00bd10b60e8864f1c35017e14f8283185d003602f800d044a08a40e8865b08590d063418e6706823a12216c2051cce3a14a8b868306831de4748427da34a1c2a102c7970f2a52ca0e1c53f038502fe33f87970f2612d437a82991aad017e006822900be02fc6bb82251ace545c34187791b0505ee2878513298102fe006822504520e141c98205017e110c22684490a1e3ab474e85110a260bfc6e840bf801a08a410282251cde01543cb87950cb6545c8d286831d823b240bd886b10e221f43f88081005a00bc6d48df7017e1dec75640bf84fa144c74e8f4b0226123405f417b840a003411495170d063b243cb87950cb64694760820f04161974323861f1152147c6ea817b1c29081600695170d0608143bf87830ef23ae41008ee0840b0034a8b8683044a37fc73d41c38f2a1e4c34183410edd04be3ca87930d061d92041c7950f260812006c083038600340978e49062b16640e8865b0b221e5c2d183992312399429b87711cc104bea8b804b00be020c6b281c3001a08cc2108055060e3944097847f1c9a044c80784b31cba19ec3bb8e64825f020c0e1800d00be35941838e51025e00b40178d951bda12946a8877d1cc104be04181c3001a017c6b28307009608cc3ca85910f22167c097810d020e36546e184a523aa48bc7a582dd19de1472097c0830386003402f8d65060e3944a8b82330f2a1e442508e5909461df40978e6105ba33ba183c65b060e39342368011119e3654a228e58860f14dc730863f089e0154a8b804b001238b40898e5d116a22f433d9183243e3994454807f1c0e00bc6f682ef0a26476a179c7950f264f02041c2f3116a03f402f81c30106003429b8d810ee21df46c18d73062a0c1c19992131abd0c563ca8793190243446b592e71afd0bce02f81c30106003433287970b460e642cc85910f221e4c0e8865b0a6e360431f87710efa1a2c6c18d73231246546b7860b28fa3742110cd6f08a235ca102c6810a761d92041c1c3001a020c418921f01fa22d4102844f0a6e21bc8d5851f00a60bcc11083150efa36d4459842c862b00342d185990b22167c37d83151d62357401946fbaa2e108400681c304661e4c1ae88b30ed218fc3b886871c5a001437d8ea8862b374418a8e2d0c7e) (ReplayFast.packedGroup 6 0x1dbe85f818c8d470afc1ad82fe8d3b0afc1ad83d9068519c6263889a8cdf08ac94b46478796369a30ac8a121561ca229bc4d50bf912e68b085f6846b08d40fa44a3894612fc2598f828947409425a8f8688fb40dc2928fd888e717a42a64471a19e364a237c5e90a9d11b61ed9192885b095c7b7440da86623b21bdd1dd0a050d662ed83cf28ad0c5615f83b7211d073e86a8dde839b07340e7837a840303843f441f3815e11f20e4c3cb07e905ee38f812b247505d632f94fb22ae12dc30a921680f7040403d405580aa00c43f940e9807e2192049cfef0a3902063208e2c805f012c0068803230d00360bd80e9005e3a64a8b800d0622024c73482f11d4e1df43b9808081271dec3c180819d5219d474e402f801a196c6fc8397070a024c0e4802f001a0c44178842b2a2e05d4238846f08b202042378471005e545c0ba877b0f061c047648d770d060d62040c7931bde39bc6b38e672a161a0c722840d1c2d00be0068df9040200340e4842b02f637cca8b865d02ea44c4238846f08b235cc7568e81005e0154040921f117a1a2c31e87071d6107260068df902f6072432d81f30b22167c28e8f4b040312942518e18839305ec0e4846f040239bc735877d1cf10806a8b82010d0619ec0e4846f08e205d446f817b0efe355475b4201839211bc0bd83991d8a1e0475641c9801a0e1432d8df9072e024e467809282f70034188838507260c1c0e4846d02f5072610080e903923a72100c307001a0c441c2839308e631f465841c981d20804753830701d239a4a8b800d062237e41c283930e3e0bfc289850f1e960724752867b04fb1de475441c98d121b5418e40e9801a0c441c2839301d209f40e492310a260c1c17f41c9862a545c0e486830d0203a4006804b1ab9072618a81c9073344b4a858eb886830ebc86087d0862b09f4074865b001a16442cf916b1c290c367468edf0a423ad213ecf4b0cb603a48c6827d001a37e418686cb1d610c3632d8f4b039209f40068df90f2a1e4439c877d0d963b3a0e4c0e904fa003432d8df90b22167c0e4847708ea3af4186916b03e614743658f4a861b03a40e4847708ea3ab47708e852a2e05d4737830d1caa1a0c3bd8ec8861b47cc7fe8ec90cf63b020e4c7f101d309f432d800d01d20c340f9834103921ddca8b865d02ea00347448e851be220843398679005e36747468dff1c9107261a0800d0cb60c340f9831105e203a413e84c52a2e19746fc825502ea1e5c3ca81d1062a3a247478df1104218fc0178d9d022607f40e48e49117222f48d2883f243e3a34159934703ba09ec6e48e0d065e496218ac1d10cb6081418683152a2e19f400683110682074432d81130b3216443cb85a30732462418682f101d209f4262865d1bf209540ba80530fd601fc90f88bd0d46116c26c876e86830034188830d05e203a46b58d81085a36346bb430d81d2545c32d800d0f2e168c1cc8599071a16441c981d1068235ac6b38205231219f46b2834500bf360c186805e868303a4a8b84b90cf21a141a044b9822603a40068df904aa545c25c87771d0a3924339805309b23a3225cc11301d209f4a8b865d02ea003425c88210a6e36747338e49005a33bc3bc82831d2219ec74645378d12044ca8b865d001a37e412a865b02ea1e5c2d183990b3216440e891890cfa366434e85371cea37fc7224537aa1a014c3bc84d91dbd12e60068df904aa545c7448e590cfa014c26c8eca81d3108426295170cb61e5c3ca80e90cf2469425c847f001a37e426292af226112e625c951701d21a0c3cb87950cb6469433c83070c8e14dc334cedf0ef239d229bc647022613140ba800d0a6e19a421585111b164264385464784fa003475e8ec11042164c6d4453780aa09f42c980090c7e14da25cc421098a03a4a8b867904fa00341888df9070a1e443c983931af61b2c8988f4b08fe15d428885130f9a0ff417f43078c1e19c2074c1752a2e03a425c811304fa003418386730cf63af472a8ec910421a7483f430784fa0034183827d0cb600346fc81750f2e1e540e88ffd1d963b0443586cb226112e61cb838d1aca35dc339829f1afe12cc141868d197903a60ba80e9097235947fe8d7e89731a2421095170d0e09f400681750f260154323840d022601fc016866f104212e2206c7e722e61032337cffd1b61191e13e800d060f396472e88210b263652074c68904fa545c006867b0c8e19bc72c8e651042044c34e80e91ca20c1c3bc8e448cdf545c33d827d0fd605d4089866f29e51fae344865b001a00bc34e8821000a37ec3bc81f31ce519bea8b867b001a37e412a81750fce1fac07e9183107e402c8d582b706aa1d343378e7a8d3b196c006802d1b1607cc6cc4647aa2e19ec00683111b061de46b382f10c8d09f626295170d5a2e6c6ee89051db635ac0068df90d5a0e5c1c2827502ea196ca8b8b9b1bba24146bb863d1462027432e842104fa359434e94fd0cf609ec6c188b125d6357a13ecddd0d5a131432d87970f2a09f2518cd77098a1e5c3ca8d5729f609f46b249059bba545c0ba8ee1174619fc4828a311b923a14724863d29f528c65d1800d120a545c33d867f1bba19740ba8a31096a370c6f28dd500c218f434588b1116a36ec07e918324f24984a7f4a31aa2e2e8c33d867f001a3b84025890524e60e341cb829d0b32))) (q (ReplayFast.packedGroup 6 0x3a74726864129f502fe1868001001227241cb8599071a0244033806900ca018c02d81b3053a02fc14082b700fe09642078e88856f31d452880e117b102fe0408dd481234bd400040819b9a111c6e4405b9caa39242238e4c80ab393422883071ca1014e2d185990b22167c1409340801300fc4e4800d0b4616642c8859f000638cc00491ad00a6114471780832462390c3b88e3e80a7167c2d1800d0b3216447198009235a01a471b863d012208ac15b4009801a000c2238e370c7a38b445a918300b636fc03180090cd6027404792b51c410026031800d1c6e000c2d1859125ae12b46c8848f191900064e4830d001a014c33285930002000c7198e371ac6389c22a863d1c5a308438588b5047a460c02d86171b7d0006006879300aa21f43208c91184208f404088b7116a449c8c1889d000200c46b78d6b0012456405f8d7e8103020473f86630611020604083090e8e0af474840559d3a3af46bb8e850226191422480548b2719944e487970f22194c41986d30df2209c74e8d771b523a142c98ec0904f209c00687950f2621f44c48c911842323c997823d0cba082c1848c73116e1b7489391631b61209e00688348ccb003433288330df2209c41ac0031ac6389c6c885931c75209e12b8da91b42354c4c28d9c8ccb003403f86130226199471b8ebd0f9e3a22332c6130226003412c8e331c4e115431e88351c59185e3cb879303fb19fc14c86f480a70c34006861700a6184c0fe8e3304b23af2309c00d1ac609646bd41fd861a185c029807f001a11543098e370c8200c40fe8dfc8c2701fc22a800d0c7a096491b82b79c4253ec38581331b7d01fe54f8ea080a71084006807f056e000c6b7803100a6227215bc617056e04cc38542b780fe272415b92371aae00341cb838d047a0a743098d64856f003422a8c21246e08f203fc6650c2e00343cb87931c663a7475e8d770c8a044c018917f1046209c461883f243e0adc15983ef04f601fc24692d32a063b0203fc0451392106403f91d51ba901fe0068e330062044c027828100fe3954229843f1d5a15bc3b646658c2e27242d18591095a19ac3328e9d1d7a35dc6d4848f0226295a332c6170cd616442d184ad1392003433288c11af6354c24788a91846262c32b82050479230622a811314a922a6335811114aa11546c68d808cd70034454866b1c6d22a612c82571b591996210800d000635bc6d0916300a7207c07e80531c9a074c102865711521dc4753405380a6369230bc9c9001a1e5c3ca87910ca620cc36986f9291e08f44e68665000635bc6d08ea51c9a043414186168ccb0e5c1c6829f0cca00346b28e211cba23046ca4665801a19944e889811ac638ec6c88455050600b467749818c82095c4c08d5293a3308460d8455050635fa4e6c00d1c663a746bb8da91d8239540898257266d27260068397070a09bc41988ce93370c1c717498188aa00c40fe48a99d520af4726430d8f2e1e5418681d30cf2193431c466b84ba3642199cbd318be30cc70b8c58861b0c3437e8709252a0c1c0068397070a0e3411b8703053e09c41998d7f1d6a3a946138453131222a2199c00d130219ac7178e511ae60ccc7584981801a000c72689811d4119ae006866b1aca358c6bd8981850609644c088a88cd7003422981131336396471b82830cd6014c95b94f4933722a40068989133609641418e2091531a5470d433384b23982186c3070dfa0ccc6f68c25046e0e5c1c6829f0b3e16642a687970f2a1e4c384868f0d2a22a431c89cd13a227244cd86dd061930962cf85990a9a00341cb8385071a1bf43818709053e09c46128e4d1ca2399472e84450966148468f4c25984a309c1418c33186a108c61b4c27801a38ec12c8eca984b30946108423184d37b60068397070a0e347138e491bda1bf4381829f1d1a09c4744828304b2306a6f6c00d1c4e08dc6b5803100a61c0c744864504b245fc40f80fd01d637b2199c5990b3e3f448048333060e153a804c7950f2619d43b24ffd80d24b5a7f7c1030c2d0bae0068795070a1e441c9864b05d63d4a7e8c7950f264e327c3c03b22f93c4e31287649e1b133c84f4ee1833a14740228657093a106a76dc27504e2027487f4e8f8706200273cc38f07020bea73ac04b1bf243dc96d461784ae185a739cf0d1e26111c7874e6795da38661ab8ae88a2f195428b47118e224ff21b7c36f07e9385e42390a51f6938561ce94dc9c1b0d3c890488b87424a2a273c749218912862ef878f09ce16ac2fb889f11e2222c3d787ad0a560ddc2504e07874207226eec3d91bb937fe1ad91469bf70f6c86d4df18ad24c6a29bc5d90a6d379625c84ae9bbb0d6c9814dd18e46531a6ccc5af298d362e1fe82429abb45848ce4d5581be49a2658c5af29152e8e1ea86dd01c620e25cdc7db0f412a7e00682590005233e1cb88ce9197232c75284bf1b9928c67468dd11cfd24160a7819c85d70bac17d48df87a204da467c00d04e10eae1d5825d031d22e60068397070a09c22fcc5f910ea22923f9c3e90fe513f627e83f49113131c2fe486b90822282432c0e30985208640a85f88a0b14540ce4375a1be222428242db86ae1c941d1886705b623bc1ba8eae8fe71bbc15147f18d9238f23f5d0af26751dfe1e5877e8fcf0f040ce46a387621a8a3bfc39d219a4b823bbcd9b1c3d) (q (ReplayFast.packedGroup 6 0x3202029c0530106000403e800f0d12003411d805500b6025443e813300be115413e8e6880bf0034344823b07260e341a2805f1acd016e7268455012a359202ac001001a003c03e86890476131404740538106003c005807d0d12000400683970f2a0e3411d829d00aa05d40298dc3050e397438088db0a76016a029c7950502014c38088db0a7602020bac7450002002c2ac800d070a1e443c98393187a30ec0ba82fd185a1c94096860f187104b62d785d91b4e17ec1b68a6a80ab0154709409b8b5e4c6a041c00f00fa1a24000800d04762bba03fc5af0bb22e6a008c0410135003e096807d0d1200040068011048601fc00780830f26069c199412d80fa1a24000800d0022090c03f800f250a19fc041879318be30cc91b85a30b3216442cf8c590dba3a3471d8d7f1bb6041c3e7400f80fa1a24000800d0022090c041807f0b320e343c98393001e01b40d983328023019c041807f000201f400585a30b320e342c8859f00224b5c307914f222e02340df8017269500460fd81c300ce48dc00881a7271500460088669001a07fc45b812d224e389c8b192d71b3907fe00683091c861de4711412d801a22dc45a91272306187c6df916325ae361a041c083025907ee3cb8793185d04b6000807d246e1a240068243017f21f48ca808f9392002c3058559000200341c287910f260e4c02a870705fa02fc0488c4918963074623866b0bb2129444d8c4280ff000403e800b246e1564344800d072e0e141c683930106090c047887d0c161c04383805513921db415182fd01b601fc04880bf8a2615f203fc7910f26307403f866b036a129406a408f800201f40058689001a020c12181d30ab21e5c3ca83850f221e4c1c98c5d18be183c62d85af0bb24c6c2fd8c4d11420854855863910ce3104a34857c8107019c97a407f9892312c5e88cb1188d00ce01f84188023198432f8ede801f4a441a3821a8017002c03e8001001e1e542cc87930b3e3c1c1cc400fa46e002e03e8689000200341cb8385072602fc11f812d001601fc041800f0066358c6c086570c361c1c00882fb1ab635ec6a98277011d00ce00683970b460e142cc85910726167c22b8e2f1d6e195c30d870700220bec6f98eb104ee00cc047c2d104be3072041ce6b08ae359a03fcd6508ae3942007c00d07260e1438f82fd0d1208fc1c6800f1ac635cc169844b00fe35ac41d83431abe0c2c61f400f801a0e4c1c2871f05fa115c2278e2f1d0200c4047800f0106207c41d80fd200638420bac61b05f647a2096c00100fa1a2400680bf24ad03ae1a890d2817f0004006807d0d1208ec05f806525dd02fe1c6839306860e642cc87930b3e0bcc1a540bb8f2a1e448f3408f9cd60b4c75b408387260e341a28e6b1ca204b475c407f9b06359c1c68393011e359203ec07d000200343cb83970f2a0e143c8808301d63d4c05f87090e0609c40ac80bb00fe31f4048407f801a0e5c1c282711882307403f844902ea096494a8e2682eb4a547444159a8c64e7a05dc00d1ace358c30980bb1b0102fe000864d0f2e1e5405f40eb801a1e5c3ca838507260bf4a4182eb017f02fc70d86390cf219d438483f10d1e30940fd40bf8c6252ea048c00d0122388c71f82d51bd502468c882d305ae37ba041c07d0002020c2d185910e12024205ec679045e4dc2048cdf50e0612b2041c599071a0e4c2cf8039240e0234034806500c60d0c0d980830a9e3f44048819104f102461c6859903660e4c1a1800d012202f47048e0505a2379a05ec00d017a02fc9168df305a238ba05fc00d1c860b4470040bd872e0e3414e8e7b1b8a39ac722852505021342048c00d07260e1417d838d0686024473d8e6b1c8a3824292831719ad02460488b2d159e056459c40919c221dec70e40838b3249443078fd1264501f6000800d070a0e4c041807d0476019c04880bd05f64b5c0068e33072e0e146d4826f04ae2c0205ec083001a01f411d8067229d02460488e6e80fb0034737838507260244a65807c8123003471982d305a23b1430d8df6811f0d140964083801a38cc73783850726090c04182fd1d8a0b4c03ec00d1c66272460e825904ae01f2041c00d0f2a0e143c883930c36195c17d873a80fb36a44198ebc800300041fe86110ed901563ca87910cae32aa005c22108aa115c74c400990fa3a746bb84491d09000618689c9000200fc00486ad10663df424686f90122023c2d185990b22167c0058da91b4202fc2288033010648c46dc87711b69002e1cb838d053e00340ba800b000638cc228899a801700d412b80551d3a3954088828309b20acc005807d107901561a7879100aa458c411883f0fea207c07e865f04ae00d414180eb18f207fc158800b078a0d0405e41759d823a9422884471d6a3a3404192310df502fe6d48da1088e3672048c0090f2e272432986f91066000401f830d072e1e542cc838d0f26023c14f80bf012201a40328063235e1a1c0d9817504461d145f48c73197e32f44738257096e368215bc5bd2771088e14380531b8505d600680031c6638840ba8dbe817f00347608e3b1b624b8c72e400980024bd405f830d000200244e483970b320e343c9806700d2019403181b3053a0af41118dd91b9236ec1fe82591162288c4738c908447088c15b42bd872e0e3414e8dc31c9a088e0858222856f) (ReplayFast.packedGroup 6 0x9e01381c68f3b074c0ea891f077a524c3ce86f9053d1e7601b891f077a524c0ea81d104de033426886ad07ce248c3ce83a312b100de01b88fe8f3b074c99d87eb10be277c4f990ab0b72506a1dac3e7076a25ea1ccc1d703a21e74a0d871f0b720bf41cc47eb8fd64cea3fac5d9261d13460e981d509a11fc61df87f0806f00dc1df86c9292519b61d38d7c8c6b0e7431a465587960f1c4d2460b86ae24d2268c3e90cd909960eb81d1076e0bea0b9c8f1294d009e01384d1124d05261f193d0804f05cc48f862b0036009c31b82650e760524856860b12b1099648f8173069e0e84132895912460f2499d94490df6217c4a6871f0ca9099648f834f04c919160b6941e84cb256447f82af12560edc132864512b9199638f86648cd316dc1114655901a19a20b9c7c102e5182e32a860b247518c617e817b05f509961e583a103ae07442de86fb2256088a0b9c91f0fea18dc318876503a609941a78173069109964ae83cb102a09944f6481592ba0f2c1d081d703a216f440a86fb04461c7c392812b135e0c0c1db8991055e245240ac3cb04c91fd648f83a103ae074440a89f3137e1fd41e2888b0df6217c38f8725101a26cc6bc812b06060edc4cb8e57123920561e588151c0e21744788fb313761f544f14815869e0d5426889768feb0d544df47eb90ba429c47886f68fcf0d443edc3a31d661e7a3e7c85f2515157e2da87230abe539a3d4c3a306ae1fac433476fa1d2535a3a3c6ad28351d062d793588df74f241fa46458306191237bc7e918d248f233fc569011d19b6377829e8cd716bc2fd46699af2199609590ac8cc700dc47f4661878a512232fc3b929d900de01b82af125519163c983eb219500de01b893a8c17182c4a6463590224b82268c4d127061a644a045558b9e1f9a268d4630036008494d403787ee00da1c5c38d071613ac2f48d5887331c944d440378cc200dc1cc865f0aaa18ac31b87910e76006c012800109a2033c33586ad0c6a19b426f89650c8a3a9c0888db489a300dc1cc879109a2197c1cc862b0c6e00dc3c8873b03a238fc12b825907fa36d476781910e0602449c189748cc3198401b455580020ff42aa89028cc31e444ac465f8f960e6401b879112e226543c989970002260c4c985af0bb21a64433938311c60d7c47884b1130d0e661cc8037070a1e440eb81d10cc20d8417e82fb27561c0c38f812b028a197c33589952476258a330c037070a1e441fe8662873300dc1c287910cc2198c1ad83988cc725f40eb81d105fa0bec9d5871f0256051491d89608cc30d849c143998f2625fc1c287910c6218dc0eb81d10ece25dc3a583fd1d920bf417d93ab0a2a0e6201bc3fb03aa00840eb839b030200dc32fc01b004a033a32ac7250e4626b2322c72512cd187e7fa82571eb5185e92693828c2726c439289f08c1724d4098891e8b530ecc00d81d503a20094532949282e7074c010802703ae05cc9ef81768b43217c70345939fa63f3c7fc45558d324e0a28bc5af29ad134649a872512b10dd60c08374876b074c0ea93830dee0a7a1bac3d9076a432a1b6c6ef0f710d0633b83f8866752e47718ef5021a3cf204dc38301350b8e2cd85a10a9a183c371409b86660f6c85982470762432c614809b05c642840f680431c723392171c09b07b60ccc12390b30df20114672409b866620041ed82470762432c17190b321ee42f413786ad03d60d049fc80db239e13441ba85590c1e1f0c3e486cb013603bc51a8aa7272e2a0204dc09b0bb6145c6cb85fb06da0f5c1e788a124ea345228bc5a9033a2efa04dc09b0a2e3064600947917f9145e2d785170b5e2fe45fb84cf1e1a120c45088730921145e98d8bd6813728e4514809b146d1366a7b88a089a307ac32a83db01da37ec34f867322a50dd61d8824704de42f41a0882506e90fc653e84c714f50dd619983b1048e09bc0f590bd100243dc32a837525e61c1c23f83f0881f03bc54a43f18d96106a1bac33307b60ec4865824704de07ac85990bd10020d049fc91cf21ee19546fd8e4106e90d0687b86f9239a01b46fd42e3848e0ccc1d883db05c6490c1f842e3848e0d0485083b107b60ccc17183f187060e6a1a0c3db0666091c02090b306810dd61ed8ac922ca2bf21a5c2a318c6473a199c3b10726003417d82fd0a360cca1a2c00d072e233c13783418df23392199c3b106660e4c00682fd0f2a1e4439c43338726003432b82fc861b007400a80d08613089c9b843078b7602bc9dc42eb8846159483542d78da23a1a16ac24f29b50b4e0cf81c485a3192c87742bd8402205478642b38baa023a13ec4f302ca154213cc75d0eae18e2132cfb31022381a12fd37f003245f211fc5db2541050e1e085cf02864c2211ac5d90b561f6c394422f848e0a74864851704dd088e1d0876f1c0d08867a1880a843720348558d7921721e7a0ffc72506ae539a0fdc5b702620dd20e1c26504d60e6a0bac6750e3218e205fc06f087501ee8bc91550e81013e027802d00f5023e2d585fa802735e40098d8e810717a42aa4081808a426420f86570f5101f635080a10915017e21e862d0915016e245915480ab01547d484b520d1015625984b71f2d014e0349004801f00f411a400b8a264512000c3930f260e34000800b001e014c02a808300fa1a24006823b012a02fa02ac83b0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b22bac3a3267514ae2ba87c112b614ac3e283c90746257c4808929214e206c42e88fb26761dec86247c5903a24f43e2895e903b0f5c2f3893d0f1a05fc201840103762484480894b0b7a207476b45758bca252a295c52b12a2256c3e5893d111a15d44a7488d88061c8c2da918f1b2515d62f4857509d622343de49299dae252a446c95b127a0e8c6f1885d26764a2c9d7834f127224dc49482bf266624cc15689008a570ffc4ad852b0bc21ef63e0895e8bc324d423c94d88a5705fc2f0878d08060ffc200884310aa217c44688ed0a561d244af87c5127a0e8c1e494e88aeb05fc2ac85730aea25444a785e10f7a256c284c5b50a111ef62f0840307fe25e429590e711ee1ef4a6c895e92f31d244bc48838e4616d42804509880610043c687230a12220a4bcc7bd12bd25ce2f88ed492cb0ec48d4475f832250740a7421983ca1a54121409f87c60afc1dc8181028a3b340db81b512ca25cc04f8a3b244e4bf406380c100521d7c0368219036616644bc475f87c60afc51d92fd069a1d7c3b689799cfa25e439b872f0c711d7e15f89670ebd25ce0db81b512ca0ee415f81451d9a259c1f18181182a1db473e880112f21cdc39786390ebe25cc3e649818e3e531a4bfc89d036525f64918b1a8ebf1d7c3e6497b9d9a05141dc865104c60bea4bcc2bf0606098c6fc4977833e25d60c490e492e73b44454927a92e3133c5c1496b8e3e1e2a04fcecd013e22c40638965036a28ea04fc9651d9a0ee415f814512ce06d40db8181013e49dc3e649659d9a051415f83b906ba4fb417d800d1cfa027c4b288b1244d259e2e387352265259615f835d27da41540144963857e4214181835d25b9258689b848a92bb091c1bf82c504e226348644959865e0cc498345839246160c5d14955a1d619b24a6d36f26a1251e0f0934e928316e429b493b8802100c42149358b0215fc3a4852a8d771aec31c493186aa0d4c597492f853202747ea492b8e461c9c66c484f8b5e213c257492788b6155a28cc3cb074653ac2d783f50ef61e0428c94a692470f54267891f8dba04da48ec6cb21c124662d68536922f0b14672491587fa026a486c4fd2439242e29285211fb1103e2078ce684f33f647ef85211fb5006e00d8278920f006c76d49038036386a47fc01b29a1236e00d947491b3006ca5148cf803650f2460c01b1db922de00d926c916b006c8c448b180362e72454c01b1d85227600d91ce8857006c215489b803643d243ec01b1c7120f600d93268d6b006c35a483580364cba416c01b2639209e00d90fc904b006c8254815803648ca3f5c01b22e118e600d86388053006c014479d80ba49c2174c48305d1198e2f484408037198c12a801a8e3b16bc2b685d7099624bc43346e5877a071a32ac5af1e19193e275856f0aa118de0f28e3c8c57090401e823a843f0cec19a839a83a30744014824d236e442410f4617858a496a309c07501d9182e28d88f88b5316bc39288d910cd14b61e094a489fb006400a817686230c4413940f58da203d410144e78bbe14b21ccc39d0731070e00681c289bb176427344d180ce20b224fc00d0dc9075e0068e2481db0034076417583ae05d2041c56f010509f62f8827c86db0fa41b6426587b237fa102c38904c901f624f807c801f193c00741d383a6081224ac6bf1d7510ae6818dae876b060426e439986a2502a1bac3b91a810586848816086330e7418c42e98bba4ae2142c64926f109fe00682e884cb0e5c90241d5858e1c7207ac42b04e500de479916129b1009e2d78afa804b091ca08402189fa17ea00dc92b03aa075c01b801b070600841fb83f280430ecca4986ad070600840ea81d104de009c0668265004a268c4cc89a5120e26741d485b90f4223b443b81bb0a6e2682012c3b506ea18ac1c1802103a618dc01281bb036a4a9407a873b04fe0e6448b896b0c26037c6f0427f84fe0a146e143998c5618dc39d88ff073225e424a89a88733074c1cc89b312fe12561af8090876b0e0c01081d3037606d407a8931076a242c4df89b5137a0f541cc43b5879a0ed40e989f31232276c4f883998b5a0e621dac3cd03a623fc4a3895512ba16e41cc4265804e07540e883b304de033401292a507fa0992013c3b329261ab40ea81d104de02ac24a402183aa075c3c983df0735006e01b892b03aa074400d949304e642841df83bd127624d40558021055a0f1c48f89190b7a0d5c9dc4021923e268c2de8d8f102623bc433401b806e24ac49d80270786074435681d30036008436486cb076a268c4ce83a30b721e8447789730fc60fd41a7861704710ed60e9801b004207441568919121a240c1d185b90f420ed447787e307ea0d3c0468238892b247c985895887e71e44a0440278d5a1b243658027133a0ab44864027870607540eb83f307360ef401343f38f26000432a83b513460e8c2dc87a112e623bc34c87e328b24e0a1dac2ad1232240c1d185b90d321e849c188ef069e3aba1ccc4d5026e0a0c14387071f0500de49581d303aa00840e88037076611b413791b9036a16a201bc93b1256074c0ea81d10f3a0d3c1f9860b006e247c1de949304de1ab405580cd09a225641cc88e311d6429c478887511fe251c4ae85b9092a1bdc1da89228c171e7400d81d503a200940c4860b076e2994850479d83a21fc43ce818907de) (ReplayFast.packedGroup 6 0x123e1b989570b62176c200840302fa1624409818f01561564a54893b114217f4262885511da06948a4848f0fa22774443c88913cd123e1b989570b62176c200840302fa1624409818f127622842fe848f1291220e3aa895e9067195c20b41c18922255a0d2c19f0eaa0dcc0c481a503821efe3df895e8a0314044ab481d875e256a3aac37312ae16c420184010f1e05f42ec92a3264a2284248856d128610144a58889129119c6220915f00de3582332c35b0135192e1b9817d0806100433246499a8622c231ac4f12381188676884eb0be635843aa85508c331d841b645e18ee61e7a2d9c0a100510dce1b989568a3717c441e81b286ef092c12482de86e724841b983770921032606180c90051142632586490a590dde1bb895b06e60ddc280861d0ce2156449b8509124a06d449e83cb0c6a24942ec87af095e1d1449c8621283d14261b9856d128617643c78403080205fc20289490b5a220444f8889129514062b18950892315a44a7437786e6124449281b5127a24044a583a30b5e1e3420184010bae3c3444f88a11156220485587e306ee4d643c083f48923176c3c685af02fe10042018881113e240432a894a87ff10d44b94373924214044ab83730b5e100c200878f0bb24a8c1bb8fcb0daa17ec44f8879110a240449281b5127a0ab41578933125a0f9c01290fb1296252406d881c86f71724275861886e70ffc1b9895086f31f240e2437386e61f2449083730a02255c0da896d07ae17821b9c95b0a02255c2ec892106e604ac1bc837b129e0f0428d93d286f317642008379129216b42fb88a110e612443568d510a590de64a484d512010dce490850112ae069449e8379010218741b985ad13560e749d794dd10ba23c4a5384af0e8a26dc0e2890f0be205b426b92350ae2271a1b9c50112ae1764284837286f324f42aa85d90f1e069406480c3038a20f441985b32636191c1b98745069e14241bc89388b6716ac2d94833927a1874480894b126e133c70a45e18bc2246a2d9c9130b6644dc157898e86f7100c2d5837b011d187630e85c710663b323b7c5ef09d60fac41e8ed10366507c3aac5570ae204ca280c3ff12421404338c88f12b518762e784eb0e6a051430cc5710a3914261ab89368a0314044a845038bae19c2280c95f12ae140448089570c3224942d7850310ce23b443b81b50caa270a281c509036a17bc3c98181134e27142758ecd138602ac2eb850325762702284c883110e23a440383710a12175c0da89c28c33255c30c861d069e0d5449c876107ca188498189368c4305b4492461d911a1dbc2eb861d10c621dc2ff84d509ae27544f08405139518761d185ef25160ab430e8761137118761b6899e8c3316bc310861d0c321c940ff835710ce1f6c3aa88e911da22543ee887711761e2c2ff84d70d15255e0d2895692df175c4f24885880610040bf85db2545210e27981650276483a280c5db0a011c9e1d1928a8b67069439389eb0b662762393c5ab0b5a275a2f0c9e7099e2652280c17f0802100c3c685af1086228433543ff924206944ab85010b5e256c1ff851f110a1c9c44743ff924a06944ab85010b5e256c1ff85e1111f1eec4af4885836a24f2280c1a512ae0ffc20185011eae439c45194548a0306944ab85d5110a256c447895f0e9a24e43df893d034a255c1b98501069e0d5c4a78937057e4faa442c78d034a255c2ea8403080222143c681a512ae100c20081b50bf64a8c49e88a106e21dbc85587750f3d0de615f81a512ae0d1c1f18925080610041bc4885924a0de60bf92a286e7100c20085fb06f2227c1b9837111011dbe2d783a306f117e62d7876f10cd0de6201840100420ddc1bc92a28a0710042d684d50a0502061e085cf010215540248d51083e194c29645038bf2124a280c5ab0782173c27c8403011e228444285030a0204ac38f819d213214b2447c88f06ee260a447c78f08060ffc20085df0e92223a441c403110506963e581a5127924a618b90008f7b121431c46659af216f492a452b911624e2269d0ab101a35e433288ac834b14ac4a184030802252c4b781b7034a261c4c8892102fa1f044af87c70f1e178c4ad89290b7a1e044408c92834b26242df896f0bda060c4a5852b0c1e264c3de84eb0002169c48081a50a56252427084d3093a265e0868f688f7b1c9c3de4993899a24024c4c7c7131125be492894b12de2402327c5e90c9d26264c4894e930f15ac4a7496f899a264a269c3ff09a525a600085a6925316f449444d39e464b2c82d41f3887210ec3128015083506963e0890103e614ac26989d312d2272c1e580e109920692269c1f309a625bc1e58925130e252a4cac96d130e279a4b7c96f13d2264e1e48986932315944a8498d8d0247e24c5c419082e005496f4989911a256a4c3c0e1034916ee313848a83e724044c381f30b75261e29584d3128514ae3e3852b12b526160b68761283d1c9e1e5898312a107ee39381fa9307100c1ff85df0e924fc47d945bb836e2482295c7bd0a5624940db89210b7a16ec2f1894a92f30d54a2445bb8b7605f41e583a30f1a100c20088811086217447188f507ea1e7c49ac775218924a61e583a30446199437d45bb927a06e4295892483e710049a485bb03e506961ff84010bca443c0d2452b8f8e14aa40ec3ff0802132426047c5828a)) (q (ReplayFast.packedGroup 6 0x135468c49958b5616b45ff46158c2a17f24c9cc4b185a23a46224991944e213c514450b895e1d2c1a9850a931f131c6ae88469313336c652887b19b9261e49a87c90109256e105823c9277007c00a814e927312bc5a549139ed2040c7ce4755970e2e3a042c9350f8e0212249c755053902165c78a0d16b624e45068935010a124c0e347ab892a18e2249c7bb004a2e4c5bf88e9164902160428b5b12722832042c1c7038a2d6c4c383cb0bb2283449a8913131e227c47887b10daa529c45088730d9214b40c083bf0f561e4404287f1048e43241f3892500864bb432c834b015636ac1cd93f5059224ec31c85ad0d5612042494085931e227c47894a711561f8c3d593af055a256c4c48084931f24645ba498992da329a4c3c9350f762e4a4c2c0c70051260e09393dc92db0d740f082bf12da39f24b7c18306ba078415f927712db39e482a93811ad10b6e09582da92bf16f49a4830710261dd4477935892b7314c1568c368e330cf438c8bd489ef190c27b4941a76243ac4a04957a6fa23da1d3c3a7031d13de27b92d292a3091c3808707221609c431281f4929f21ac786494b8b5e17f48749138929320348514085999a1d2c042493b9a6e1d2c68047e58bb61f9411f493597222834235893b126a2dd41d187c117260f2c1568b2512922b744a5880b10ba0fd457b89390d9600949fd8ac11696363c1a880ab21ee2ce24a5d0a704022dfa4a4c939079624d45ba81b715822bdc4808b7f1672178c7ac87b10daa4fd43ea8b4a926b24d456e82af161e0ab459287c11726179c57b93fb08022d2a49ac7c117260f2c0db8ac126920c1c405881311e223bc4568b7f0bc624d24a1c5e304c1230e3ca914a824306041de80cd226e0e6c09082769127078485046b38d6613de4618892834b13dc20e4013834a004a449c1a51125188e0d28622927b069494c493b96b61f2c235493787ce06ca480c3e703061b2c1db82471a0643dc61488b9019621f4859834a89b30edc73181e1028e470a0adc7e902b60452235cb8f09b211ac5068901172216bc5ad83a3055a2c945bf85d7099e195444f88ab11e21f8c49b8939855e2c3a49bc3e7077a24944968b3917260f2c09b83f50f5e1b541a783510e8a2bdc9358b4a92670b1444e492d848e0f9c0c187930be60db4377920d0736436c38c833d0ed5249612383bd07ce060c6818c2926da21f4151834b027642cc160859f17b5248672382dd06ba234248dc0cd269924060e384d989b22e3a43dd40f10f6211a448c5d716fd13664488b9108d628344808b7f2626195426c8b0e9227133c26a8d2a91231f0c4488b90921f10147074891941a2c944488b92920306d456048918b5e2242474c4cf0b0522ee143811488d711ac0e24603834a0eb41eb85af0bfa04dc44f88a1214e23c485582011b8e531c3d0870f0cce190c3578602911f3d7c450488d8daa37ea3cdd1fb1cf21c7c0c894010f3511ae23587c3172511ae0df8a0d111a11ac6a580ef19da303c4478ccb048e0f6c0128d330b7222568588f72911f223c607446b911a06fc506846b048e0f6c012889515ba42c444f89410caa34aa44ac02507b6091c6088d352162227c48c489192462dfa446c88d171d223e70b8d3c88d728345c88add164a11ac447488d941a22341ed8b9115ba2c3c1d6888f2162062c1c78b4b07fa0b3a447c89f0caa2dfa446cb25141a0f544468b9115ba16bc5d680df1b2e205c473877321563662446cc9b287235545ef488791362572442c6dd098e224227bc01909ed18c61db81e1057e18c23aac1250ea9220e1b583488a0316bc280481d900e43a433f475580e205da338c87d0545192e26386dd294114ae42e889f11c60fd433587810e81140689c8491a1d22222247c2bf06ba4cca200c3a30962204494543ab848e0f844009165185222e410a889a86e716f440588e307561f4216bc24705ad070640b88f51b8e34143a281531bb9069620085010802156444181a5091e26144ab81c106e616c44a585d7092217f445587e30a5624f2248c9571296131c247840112ae15b44a484051285123e4ab84910801100e340867088031d541b989570b6205f42018401091e2074951448f8eaa220c0d281c106e6255c2d885d7091e279c4e183af111a278432589b925160d541e2885f10c638d49dc90ab10ee1ab405585ff098a4d844ea914910ab10442098485090e006c3b747bf81564ee23aac7bb1105192e44181a50ec205b431089e0891f123c4ab45899016227c4718d8f26c217f2247c5d512dd06960d289248383123c4ad878d06e6255c2d8817d1296175c49d88a11112123c4ad8373075e255c2d8817d0802100c3c6894b0bae215447687a10d5a1d540e085891026363c055864b02561564456871f295224ec45085fd098a452432a890e8eab255c1b985b108061004247895b0f1a05f495189570bae252a247c7550f7d06961b989570b620694247881d1109123e24781c0903b1e344ad448f891e1e34443448f86e605f4200840312ae16c42ed885511da2074247871f115a221e0d2895a903b255c2ed81a50256192c4ad448f86e6069440e855906e605f4200840312ae16c42ed885511da069424786ad0fa2221c4ee84050a0e273c275856113dd221e1b9817d0802100c4ab85b10bb6215447686ad0fa224ec45081a5110d) (q (ReplayFast.packedGroup 6 0x397c89b88f9924e080c47c891a84ef45b489b80cd077a060403791b712fe1b2c13b49b7a26e0334921478ba636313a040c9270f1602024d9c7630d0d268698386aa933f0204493499b93422d824bfc00d270925f63838274924f17d43e6491787960f54a674905818226e23c5c5f502ba18743e645058b5e16b45bc43ff89d60ffca58415d8a0a057239fc4d7099e348a395c58d09e62412368c4cf09aa34ba0aec5f502ba1f3230ac3e712fd0fce30a85d71709053e1de819d029e011c01d91350a6e0cca1c4c3bd04e908761de818102ca05ac0d481a7107a0ce48db80c1272105ce6e783bd02ca05ac41e91b7018209d20aec6d10ab205cc39585f5038a087439f85ff11561f8c0c085f10f22173c4d1815d0a120dac2dd83f3077a1e943c5819d0182122c2d385311a9a0e3c1c4834718ae312ca6692d08f170ef40c8814f008e14dc13b838903651cfe2678c668e5717d40e286d107e615642e787910be20ef40c084eb1b9e15c42d389a309c61454395819d018201f41da848b0c5a521439f802900be04a416294948e7f17fc45187dd0e3e05cc2fa81c50be21cfc2ab87450e161a243c2473f80de478c39f86890e151cfe2ff88a316c22d4459f87dd06a21e2a1f9c5cf0f220ef40c0816d02ca05ac0d4924707e61cfc00b848b0c660b2c97e46d18b9e05cc2fa81c5077a1b440ce89a30e62087457e47318182031c41e85cf0f2217c41de818109d6507c4b987310e5602e41da86810c721d9c1f38247122e4bf2368c5cf02e617d40e283bd0302064436889a321e202e449d821d135e14dc1b592f1124d02e63c885f109d6507c4b9872b0b4e1a043b387eb23c6122405c46d1832205cc2fa81c502da05940b581a70da21cfc4cf821d06ca26bc493ce671e21210602f85a68da317d40e281a902d605940b683f38302373c8db884107e514de49d94030a6d1af6023891a8d231a44883823882e705cc282c5f505be1f32230d32b092910de0b581a7107a0fd68db91ba85bf44dc06685cd038a17c4368820305be0fd423084370afa467c2ce892688c34c640ae8814886f09f48a243f5a26e071416f82030da203340b288f904e50b7e1018791226e17342f8818109d6373c28a85a7090e121441e88270fd610dc4b9417385be16b42d78b790bea07144be82df0b5a16bc5bc85f5038a17c40b981b323c606041fa85c909d61e442d382df0b5a0ef44d18461256618b4340848b12e6030428244618786507c2ac857116c617fc45587e316aa4b44599417383020fd42e485f5038a17c427587910b4e0b7c2d68dcf077a06b4052848b0c5a1af412592fd265614b423080f900de25cc2ab85590ae21d145b185ff113e05cc5aa42df87ea373c2fa81c50be20ef40c082df02da05940b581a9034e20f48db80c10152168c6a3839b059618bc2fa84eb1336153421e805308b20cca4cdc57122fa2626271833292fb05940b6818107ea373c0b591b703520ef40d3883d018202a42d1839b108348644d1465989d617c44b985570ab21d146d342df8cb20fd42fa81c50be20b7c0d983e70786478c2ec8841133226242fe889f114223c485589b71246219c65c484189d621042a88745294e23ec43b8919133519661fa85f5038a17c416f81b307ce0f0c8f185d913461cac32c89990bfa227c47887af136e1d14491941f1952156498d465989d6196442093c10aa121062ec85590bf6227c45588f10fc626cc49192d1162d0b7e2fa81c5035a0fd427585d90be225f416f89bf12e6155c32c85590e8a26242fd94d51142210465c49bf8b9213ac1de818100de03e405285a70f2a003400091cb0866226a16fcdcf0b9213ac2f883bd0302091c07980f1113a209c9ed812907260b1416f86270c5a06042e484eb0726169c41387670e2a155c1bd805e92fb17d40e281ad07ea373c2e484eb0be20ef40c087910b4e0294245862d0d7a092c97e932b0a5a118407c806f0cb225f2230c4eb0be203cc44e87f1058a0a7c07692b30e16507c230855687eb0fd44dec5ab0b5a2dca4d8c16b02ca46dc4d849b9818e20f24d8c165077a20f40a780c1033a163c05449aba46e04cc86d46598aae19642a742df8be203c416f889c933f031c4c9c03b0aa91cfe0a780290182155229bd265029d0fd62fa87cd07ea17d40e285bb12f90fd62fa81c513620fd429b899e87eb17d40e289b10e7e399c2ec89ab07960fd41ce89928e7f17d410e81c48cb315643a28646843b268c0ae85cf0f2217c40c0821d0a13008c16fc4f305bd08764d185cf0be2060436489b90712092c124848b22f21cfc4dd80290a12196410e851a9377031c0f1827293730ef40c0827104ea0794060873f0c66122c8bc49b18bea16ec3e649ab90c621dc78689aa934f133c4d345bb848e0f9c2f881810f22173c4d189b107e64864164802309e61cfc2dd85a6936f12bc67949b5895e341a4d9c3cb25a212bc66940eb873a03aa4c2c0c1130926c61de8181048e0f8446186c90fe214b432c873e935f15a45c649ad8ad22df24d5c9190bf615a469446159a622e645bd8b3f171a135430a49a9891618cc3168766934f13545b849a59a622e2c6f88b4e93471b2429649a1855a2caa4cfc2ad162d14de6988537133b0ab459145378a6e266e5b88923163d14de29b88a1055a42ac3948b2892fb25f45ab4999899e) (ReplayFast.packedGroup 6 0x1cf40b98d6107d617bc3c983bd06da3b44a0185370dd61b9c38086fd226e0fc40f28349068e01b4212838f120d0fc6090836511a2411c80b8fdd20b20c5c1f8461d8f761cf44938761120a1872493c12106ca4132482cd610bde0ef41b685530aa209f490a8435130a1caa424d42f140516a62d48a4c8e6302042fa81c5077a0594482816b02e61cc43c4c27504e6011c8db4731920a44dc0b98f4b04e51af62ed94468c3b154c76881331ac110de164925a817302043dd80b8843b1a94a0240b98bea02e40e24121824208720aec5ef03021e4c27585c90b4e373c2dd80a5034e1dbc4b9875d00de272c21e40b9877a02042f780b907d605740c0879309d617242d38dcf086e16ec052876f09161d8431392fd23d647c41bd841a8b7705cc1f583bd1ac2146c482824904e912061de84eb030226fca0180a5034e155ca1092fd091510de04080b902ba06043c985ef09d617242d38dcf004a118424384050ede4fdc3b0801b06ca0864a48421d92622d020aec18101021e4c2f784eb0b92169c6e785f51cbe48a476681c501820ffc4b08571029f189c20d40c78bb615a460240b98bea07140ae80b928761e24040817307d6057405c943b029e34c42ac85ef0f260ef40c089ad0bae133c786889f10f2087421b824721921bbc1b687f30736031c482928301b622748f8819909e650542a7848129c110de4d682ad099e1cf421b90470ad21cc466444378bde1c2438092830c3a3b4210ec17307d617bc3c9836525061d848f1816d0dce1bac37e827d03c9057605c943b0bea071449285691339053e01291370172156404085f5038a04ec29b814f1ac21af410e413b838a0fac3659137019a1e4c8b6813b086e35840ae85530eae1d742dd412192621e6a080c16f02ce00a205cc5f5038a02e4090878902011e6e1ab8b2c8f130d5c59a8b3705ba2cf2398c7250e462cda080c12101020fac2f78793077a05cc08092830ec2478c0b686e70dd61bf4377940303ca48841a4838f125e09d20f2c3bd06d6191c4c283b51ba613c40f286388c8f09cc13a82252341040605c81210e7a02041b281011da21c0437e814f134e3d44824414f9da21c042f7836d0b9a033489b814f0a6e05946b0410187d61e4c1de81810e8a040469889a70bfe227c45088a31156212485587dd0fc61e1c3c486890f6a187412390db073607e415c8647288624ac686464790ce0e8c391928b19a918760b983eb0bde1e4c4689435280e090400d8ed904961aac24480f91a8d04063ae875707d61e4c0669137004a040429b82491ac2146c29f803b1e2116ee0c089b7198642da16ec3a30bae2072090c081024209de1f585ef077a4a0c3b091e312de05b421286ce824302e40408173124a210c1f585ef077a23440908ed10dce1bac37e81eb130a3b6416e943483d709d4139824903da07ac31c883d236e146c27892808243020405c892511a205cc42183eb0bea1ed409080c1018e24144c2851b03223b640378277286904863ae87570f260ef40c08cc3003642dc1258cb282031afc09040b9810202e42f783bd02020d3c4988b4125061d848f1922102da0d241c7892f02e609d2080c0b909861cf404083eb0bde1e4c08080ab0182033406389051332146c2ff80db0322229445187fd0fba04543c387451da21c0449783b520f23f047f390270a5e48048304101810205cc1f583bd2192040489b89990bfe228c3ee87870e8a3b44380904704ea09cc1b2836b071e0894a0941018a6e35848f189b106ca00ec7ae8f9302023c52261d1f519c61c8c66f42d18e462d6205cc0b91a6202044cc85ff114242ac168834f02e62d7c57681e10f364282168c0b9133217fc45187dd113e21e4040892516be2d5c5aa8b591636175c071872309864d143c3427782e617bc4e18e6312420b4499141738d721b1400d86f91da102e606686cb26a22bb2040c0811426249c2dd85f5134609dc0e28559077a173c0c086c90e6205cc86480b884ef249c2dd861d1b9e275c13b80811346191c2ec89c10b5a29c454c8a2f275e0e7470a835710ba098425b912893830f2c6d98fcb138a22ac36a87e313b2276c36e89c127ea4bb43f8464784ee020432385ad140d191e2dd89270c3a373c27589d704ee02046d9864711561b243f18a070e9627644ed864b23c605b44e080f101e62274413895d02512776165862f252d16ee04089c70b7527669d78a72938b1d2c32345bb8bea07140408277153636cc45587e3113e23c449389d90b7627124edd3af14d927664eb808104ee249c3c888431536191c3a283bd03024c6c4ec91e307c605b44008e7d0d9e485403691b693b3176453d8a7f14fa263c4928a6093af02045014729946e29a470b8aa0892329ec53f8a6d14fa124439449d5a552281a4e9c3bd03020e6c97e82470de927465458a8d0e5229ba1ffc5c9108648a4766890507fe26124e7c58d25d127363558638939717c403781a71b9e15c44df923501e21854413884323d20dea4e2c9c51382211c50449c9946628ac6c98a36938f15a450549c58bb22a2c5438a89131e298a4e1c69905b91b3e15f834c8d7f1b3c35f863887eb0fd401449c1a75e297a16fc5af0b562a9213bc5f504ee0b7c49349b9804a03ea47cc7630eb646ba13bd1371cbe04ec47c415da26e04ec13b40818bea07140ae88430102)))) (q (q (ReplayFast.packedGroup 6 0x10361a48347044e4e521ffc9f306650d668f181bf076605bc0b381a113e602248db90bd0ebe31dc39c409182b617d42be869901021f243e1855913620ecc048899d036a08d41ac80ab032206840438985213601e469889a711ba24144e2439188d2527a1acc5f50afa15641998469010e02241ac88cf049242f21accd310e56155c2e985fb134e228446e89e321562084571830b0e96497c5fe42359a621d144a389e309aa2dec98d94d5195902460ad85f50afa1a6404087c90f861b8c2ac83f713620ecc29c85330a7e06840438089046a498c1ac85d10726003417d873d04ee024426784d519d10d6693183b3036a06644c2910521364bf439e89a70a1239a475487751d4d08d60ad85f50afa020434c81a101121f2469887c30ab226c411a8961049242f436882779a6217fc44f88a111e22034855839124be103413b90df07fd08d604381531a620ecc0da91032746426c4d388dd06b22084571830b263608d45fe43f1959a03845904391977a2cfc98d8cd119a621ec65141a19e96362a0adc081136217d40ad86cb26ae0fdc1d989ef066609cc13a81a1044e0e3c2d4834283431b2c9ab88b90f860fdc1d9833326a209cc13a9071001e0e3c124850f063a146c4b0808713a644dc395867b220615420adc1a1136217d40ad89f3002a083433f841e82b7068405580810f921f0c4d885f507e200e44d2899d036a06440ad8699010e248a0adc0790a3e5214046806900ce056c1c849a581020fc401c83b324c601940468699124642647a591c292470ecc4c2909b0e7a1a5e4d38fb087e302ac1f88699293e1a5a1f8cd31290a52b44d785670bb226943f285fd289a22840da880d1b1e0fc20d0c08106660fdc4d883b31246021c04481a1146a0e3c8db8167068e0d0c3ad8763044e226c1394a359e9609ba0d0c0810f9234c43e185f5034226740da89a7018e244c44f90a713c90686040833312460224043869907061f2469887c307ee26c41d985f5034206fc514896102ca10cc12493d504ea42f40e19219146a244c368c4cf09aa1b4498d8cfe946b26b42678fb08343269c48981a11359248e04087c91a621f0ca428913135e159c49189ac9467032c4f74a2f9a8e167c2a64a2987ee0ecc4b081bf049202a42f890bd0b46351c97241a182a606d4a26910301c2155469881a08d2f11fc0228697083d27ce8f181bf13e326140c8861782ce185a4f7c0c5019a25824ccc333019a26621c8d04120b640847f183911f7907563ad81d493db1bf412049eba36e241a1acc5ff114242ac1ac882117e2219c60649e9a3d214724efd209061a277a0add44d135a26bc070815a93cf154c27891c48ba3174406891bd228127964d7944d040226b24f1c8dd0fca535457141eda1c207b413849e180460064a01851a932f265c79149dfa78a05c24edc7950d7e22e24ecc06d00c609024ebc1e30475274612383b31eee43824e5c00d1b15271608a87fd114a17f478685d917090d2e86c82470482090c14c820b03c60d2c24a93db0c71270659f88df165926fe5738afd12462bca4dbc1a7037d26c61fe808086b32fac1ac8cae933b06fc1fb93ca93330ccc06580c512c306fc1fb851a929b07848fd90bc926306fc0d3941e925f1f4c8e88552924f17c40d9816b124e0904495c23b03c60232493c5f10fee48dc2a6492180c64bda482c0df01c62b62410c5db104208fa46ecb23162e2cac11a8b288acf2c8c2b38b1c91af092c01484890e71203e46186be8edf4f6c35f459f8b3e4ffc1cd47398052261405447318b5e16b466246eba5fa18e2373c167236e087a33fc695280d187621083ea8c3343ac9d845bb807e11fa076c2a101da1c2a2d4c16f02ce053a2c3c3b703c20d749a893550981160e12586388a6f27f470b89f68a630784044949a89830edc73b448189d615340399234884b161c33f40c7818e17fa206cd49095e34321ffd31b17690fd62e588da87e315b42b48bb687d7175c24184c709810ed636f856908190c462f7861886172fbc5f9858317c5031e78680c70bf909de6788d4921be2f3a0f6c043237d07ae1d183a1179d07965bd8b3f0cda2b1a0cac0cb26ae0c420b9c18527dd057627886be81030204a1f414f87ea0314014413b945a282a05cd02106164102040c5f5038a17d4040813b03021e4c2f784eb0b92169c6e780b91cbe3b341ff80c10ae2053c24540b9810204ec2fa81950ec21d142f783eb02e61eec0c0879309d617242d38dcf017216ec0ae812106ca15642b893f703ca118400d82190b5228fa0f2cdcf077a0604240821d09c6091c079829f0e1603b413841958bde06043c984eb0b92169c6e7876f014a16ea09dc5f5038a02042fa81e503d604ec2be8531032a17bc0c085cd08c2101c00d419581021cc40f281eb027614c42fa857d0eae09dc49288d102e635843dd85ef0f260ef40c083b50e72189c0f691cb003a3b6424589c30b4e0da40ca93bf27c50ed604081e502e602e44a689f8827702040f281eb0eae1eec2fa813b180e09dc0b9894d06d2203a0f5c925108609dc0b983eb0bde1e4c1de8ed10dd61b9c37e81eb03220ed44c284f11db218e449081ed06d239e485041e58172271c04087bb0e621cf453a861d03ca1d143b0853b02420d9481e87870f6a235c46e9057215621dc4e887410bfe12cc55041e58f76) (q (ReplayFast.packedGroup 6 0x17d4371807700c602041fb89b107662484044940301f246dc4f5809d04de42f42cf81c3284215441c8855680ef01a407d85f5010226c403480770dc60ecc0da81a702b615c434c893113b2362c1209403242a46dc006833d125d056e03481a7010206d42f889b10bea01dc10c87c90f861b8c27583b302b61714365846126ae500c4f5806d00de08e476a932303c215643a288f902ea135c5dd850882eb17fc44f88a111e242ac0ba85d90f5a12bc58c86dd168d05d65638b9921862cfa0adc069034e02040da89b10bea086437183f7076605d4a019215237e056a0bac081036a17d44d8806900ee1f245df81a70be208643e180c7290a46fc0488ed5264615643a281910bfe253444f88a111e220340f294d5095e2c62048c06f0fa64474120407780d202044d885f500ee02444dc81be81230ecc36588b90dc6095404893570432500c4f5806d13b241544f68349092a05d212ac2550afa1a6418e828d0481095646986cb26ae1f0c1d980fb0be2500c4f5806f13b2092e2a9854f0d1e05be278876680ef020403b8699034101de0008069136202042fa86e300ee03ec10c83b3012248541fb81b5237e500c0adc0df13b209048db820f120e230c44d40df8e061a3c05dc24b04e9024603581a722ee4e6410f8703048101de04087c90f8601a44d880c701f606d48df9403029601dc0f08e79217901dea42827707e6159c47489ac80d3024405d8405010202ec36593570f921f0c048807707ee0fbc12a85f51466023400e89610a3644dc289806900ce01940ad85530ba641c43a284c50e02037c0b7902d1f2e3ea48cb8f84827b00fc0ad808c817701dc048808107ee26c41d985f50176478c131808701121a6437181bf13e617240ce8827027a1e2412488d70df21b14461826f0c72089c171c4331365098e8f181bf1b9e02341068514817701dc0488081136217d402d8571017626746e7808d00ce19fc6e7841a83234acc8f5868f128d02ee04885f5010226c403b805b0ae215643e487c3076601947c3917d25ae373c0f1826f290a39e42ff889f114223c443c880d215602ec3828191136a12bc4748cb4832334e43368cf081772efc368869080b71f241fb83b30dc60ffc043869900b6162c2cb85990be206fc05d892f0cfe08ec0f0826303220c2a131c19d06f6261438a925a8177022404393a32206441484d819d0736102c13182e30475016e1ff805b08be3b5202dc4eb07fe1a6429c80890dc60fdc1d9805b037e25840b282490e8602ec28e453983c2251c11d87d30a9902ee05d92228a3b1a64275851d0b22117c51789470a99016e04383b3036a4e8c88191050046426c1bd92fd0176016a1ffc3f707fe023403385158cfe106a1ffc4eb1b9e078c01c81bf04e61c0c493430b904e084612480a882b701940348ed480ef02041fb89b10bea01dc0ad91e30d9608649ab85a90a721d8c1258e87037d056e03b80810bea28cc03b85f5010226c4048815b0e0212543848e470482137c26286cb1172031c10c87c90f860fdc1d98275071e092428d83ff0ab217fc0df889f114244dc41390a72156145410891af1fe21d14185816f0bb61dd2185c23f0616497c60488e918310ffe3e9808107ee0ecc77b82e31daa154c2e9874501bf037c0b7c75f0b5e2ca206fc73b0fca037c2d788e70ada349a0adc0810bea266403bc09101020fdc4d883b30bea056c10c80770ae21a646c58241001a078c107820d26861b9c0b787070e02092c461833d134218e20b7c5f507fd01de4c4816f0b0627cc10683490a7601da2c1c0010432208410792371daa154c2cd875b0b060cf2410d13104711cfe107868682df05bc4f9415b812202041fb89b107661cfc2b8815b0f861f2410c86991b160904723800d0fa611fc26282e31daa154c4b985d30e8a2084398875f8bfa227c478875e90431cec3f280df0b5e16b44738d388e772b8c233c8e915b10b8e3e984eb0fee01c4171854d220e119c2c5862f22061cec28e477597da497c5f1475f959a371c595473f810226c410c872b818e106a368cabd1576503c56340c7802a078c6c594870471024604085f50122031c36891e30e5606fc89b84df14661b2c9a8893b229d1b46063809109be1cac0638091010226c42fa8a330afa1b2c384935726a21b440468a29127644da0adc01503c6056a395c0c70122137c06380810f8602042fa8a330afa3bdc2b389ad11d226ba348cbaf10ce2ea2063c091010226c42fa80c707ee0ecc34884e3010e02244f98707146a09cc1c791b7044e059c1a14691a3c606fc37183f707661c1c3848219117226ec120820f041a1b9c4f9897d04970e3c1258347046b1d6c31c41d589e20752063c0910bea1a44063847b0af9031e04089b101221c2434886d10e0e22e43e48d310f8617d437184c507ee0ecc27180870112031c4ce8553036a08d44d689af057a5132063c0c726a2498c26040c79a621cf423380c7113e429c4f282352912278a233c5f108cd1b4623280690fa624aa348c08101221c240d0453f8fee153a233c165236e28ba0adc6911b15024604085f502b6119c048453986920d1c162820d029d142626b84cf0e7e4c6c67c44678afa28cc23a83328723119c1c8409182b602041fb89b1076617d42be87c30d3202441ac81a1010e27cc206875b0ec6226c13a93690e15) (ReplayFast.packedGroup 6 0x2a841d48a72859729a492f8a5e8433289c92f8a36825b016c04087c30f92009c4fe8a11142606844c8405b80ce02041d983dd00b605b48f1812d0ae225cca0f89e1242a10cc21a875b01f246dc44d8cc6825b17d404083b300ce0f742f881b500b60ff406f91e302da009c3e487c314265394a33825506921d14a6a812d14d21c9452f40dfa3c605b403685710d3225cca0f89d913c24854219875b113627aa036d1e302da17c40c180011242278490a80df246e01b499191b70679037e10c83490a3a09044f6876302b2226c06f8495061a27aa05dc067004e02ec063c40513a902ee0408027036a539409b8091947a1b74522405b8176009c04080670f8617c40da8a1304c6539427585f513620b7c7e58da70daa1d1404885710d3224c42a8831d00b502464d880270102019c3e181b51426098ca7280c7034e19643e9809100de11a2063c08107ba17c44d883b3000227840c181b302d61034883862f05960e6c8db803f018d103623480c7029e1032234d2d7011a078c9d289d6881b19fc39543598be213ac49884810a9a447449342df810226c401380670f8617c40da8a1304c6539427585f50ab2519c34c840513aa367c3a289310aa2016e02d85990481098e1e8859a841b27dc0d0ce171411052e1d7881c8177009c4fc4067804e27e40a580810f920ecc2fa83fd037e02ec9d481e1037e391c11d806709a20684a2793d5057e27cc17d90bd049222da0d0c1e11c8e00ec11d806728e603044a640bb8bea052c0df80bb0e061a5434c89bb083902ee01380810f920b7c4e3814b04c652fc2fd889f11e2284c29886d514ea04b43a284af0e7a17d40df86e307ee0ff445090ab076613042be831d01f611a4248820d13e602ec1ac840c8177083410783f707fa0ecc10c8d8b001a078c23d81a10e0e1b9c05d449185be1244541447b8fa601d4342853d0ace0d1c163863888d302041fb83fd0f92009c120846908f61a1c385889b0d5a14748c28a828a633f2c91e83d514491306701908882970204131802707ba27843e483b30bea0ff40da85310e061a642be863726a213046cd8d13029514c60da83fd0f920ecc2fa86910afa1a5c0f08e470a6200eca27814b253e4f5234bc9c705be284c39e813b029a29d47dd8fc90ef204b6a6a812d14d11a460da83fd07ba060c3e483b30d2218dc0f08e4700ce00ec046814b236e14c42608c29289e226a01dc03b1cf24dea31bc9c70c6d1a464e383fd036a08ec0f086378e7a04ec0a68a751f89174e01f841e8ba33ce44a4459b87aa29822ccc7d328dd160e04680652645159e97e82c511ad14763ad93fc834306842b8847e864f1d6c3b1832682df05bc2a945158d2a18e2268d17723ae09ba230d0d10cf649221c8c3611c8d0d2e5a384af170907d6109839126860e6a013c081004e091c2fa81f50d96438445c8e870696108606583db048e0ecc3718a33037e24cc1cd434b83ea020401385f50d96438406582471d0e0ecc13883db07fa28cc0df809b08420a642688e0b255e0d2c4a8442183ea020401382470bea098c3658e8707b60ecc87080cb07fa1b8c519809b037e17c42cf88b9113a4f6c3e492bb179237ec868887d04fa43642ac83eb099e0fce3c58c6687d717fc45090ab06a507d604080270706091c1d983db03ea230c2fa83fd01360a34117942707d60a641038d1113a10fae040802703ea0e0c12383b307b6230c6fd86f910fa196c138422f87b60ecc8e6846d045e084c4f9428d87fa06d48f1816d03da226c0bac21502e907d604080270706098c1ed824707660ff404d846103ea47346fd8d1101b6509c8a6880521c209bc4e881c30452089c90c94210f921c1c6eb828d0aa615c40d0428d934e0a3421083eb07e6141415e43f39f6215c41f943eb983e3c3444f88f110f20fac60187d517ed0a361468b8507ae1af42d785ad1a590a365f78c0b1812213c5fc41f588c2009c04083fd01360e0c12383b307fe0a34a13914d059618a437c86fd21c209c48dc89d903e90a362fa8081004e098c36a8461134e06fc1fe809b07b6091c1d9846d0f921be438086e921c209c4268815b0a0a27041468509848e082431b898527b64692230c0810766009c1c1824707b60ff404d859f04c617c40da8461239a37ec07980f1034e074c0f686c50d721c0c136c509237e4cf413680191b162772284c0f307b6091c1d991350a1222744e893db1b5618e2284c01903c627720f6c247076607b20e9c3db048e0ecc1cd879511721b149de81d30aad118604081b50766009c12384610df207b2230c081036a17c41d980270706091c1ed83fd0136167c2fa81b302ca0ffc1c982cb243218a43e486f90e021bf487082710086174423085710d2d118604080270766091c37c827121c2010c20d43ff87b6091c1d9839b0df222e21c8c2c7042a221a1bdc21308d90c9e19386ea86a72ab457d86df15e90c2e7c581031ea90a361a98aea84ef13c46ac42759e9652da131c7c301010956386938f2645079631490d680d3133c26b8c58804f02043e487c300d2009c4df419195f62bf4556894115e1056e7c581071e1d01de79281071f3d01a603480fb0bea1b8c034807700c602041fb89b10766069c0ad89210112500c07c91b713d60274461889b0ec6103208ac5ff0ffe04520bac7630691056e03481a70be2))) (q (ReplayFast.packedGroup 6 0x30c415781c90e8a0d3c93789f88c3b0abc504437182da009c1f385ad13f62c5458589190f1e17646188483113e22ac3a288790fc61874272888106e207241a7926f15c91b060408311004e1b045018b6116ae2c1448c80b1114221cc06c46c18cfe02041888027036a159c2eb86a90d231f2434846a98bae1254450880d13f62abc9d887c91625159e2d68b850fea159a30ec5f10366155c06d861c8d3b060c8f1816d0d2f1224147869c8c431be446d421d843a1884245467f8cfe1a5c569802713ee0abc56546978f8619fc57185d9004e27dc56586970f922b8233fc0810cfe176c3e183110f76009c0e9811b8b5a17f408d88ab0fc61aa44a5839f25162d3a354cb130e4e2c0a33fcd850f92009c2ed867f14262e6458a869789aa252a33fc0270102176c2d6867f03a6252c50882bd170519fe1eb85ad13f62c4c26a89191b3e227c450874b21562c0c433867f22411a462d685fd12962284a308ac48cff0d6c58046658dda314232cc3e12351192e9788c9e8c6f085c1504621849e0a7a309c96b0a59084e3c8818107820f8415f839b049a30542e782150426236c41680c7116e1b044b145f78d6a14b22c4c3af0b5a16222e8c56d0bed14e62ec84b90f5902060408539163d167e0b68ddc8a73009c0408a0705562c22257c3ad103909b636e84cb026d020604081d389aa2752059c5691619020629c8081004e074a040c081016606d4013826d0bae125444f90a711e23ed442387c30e7628e2136c5ad15b209b41e980e70d7909b62d687e505562f72059c0270a72020428f826d095e038c50880b313e912be5858abd039e2e0a136c7c30b3612bc136459b96160aac5044599a2722c2a2c7cae122722b2a298c8f106950a1e2b68ad4850714c414382831f0515562aa848a8b071cdc0a38bfa8ae315b458e453f8a7e15322b3cabd1bbe2c2a2aac6a9073514e63e480808a6340941408fa08a3b15b42b48b668a1346dc39c44e9877a25b2268c3b712dd131e0c29414895f0f5444244a18776259a24ac5ad11110e462ce839085eb0bd44bf42b38ab60aca248c38f12f512261ec896488f7009c4c3446988be4b2a210c0632641103612381ca87ff200c30943dd80d64b0a1c6c3610e7901ee32b807a868b0e341a243bf87421bea1dac55b09410e462c78ee086b30efc9dd433d902212ba0f6c5af07460082040c1ed01020b7e5b884cf140d07b604084c709aa0b7c01381ec861b44e458242df81020b2e5aa84c716ad0ae65638ddf16290a363f586f90a5904e6855874682372d545af894b16090206040811b163d020604081390236074e57f8b2103a62ca208dc08102360a2615482ad13f504e63dd811b010204e458f8b7b16e20aa44748a56827304e4040811b04ff508c4fe413981021eec09c811a84db284c1558b14827304e42d6864b05522c5209cc2a91615046e5aa826d16be2d5c2eb894b01022c12059c78d02fa120c2eb85ad076a222444f88a1110220348558d8f1af2219c45680b3023604e439087d909d109b65aa85ad16ae2c6c3dd8b6107aa247a117c22f1405098e2ec8de484ab1d2c5a0422f85562c1210cc355163108361578b0a83eb1d2c61841ed94ce0aa452c41d38bae252a096c489295d037e6458cba818f22dc2aa40bba8462c141558b1a808f07dc02380430aa9024601c899280db08ec96782408077091c0fa4027810200ec2fa806d004a247436588b90842020401d89150bea0204013803b00da024412386cb1172247401287c90f860f6c50980bb018e3444508829922ca2642063c4eb030617c495d40bba9ca271c09d931b14ea2a0c91d8a16812328cc48e406d81021f0c01d80270bea0e0c0368091018e199405d40c787060f6c1d9824711860a3205dc3db1426509c4fb9165236a084c8dc89d081230f6c1d98247118608ba036c081007624540408027007601b406d83830f921f0c1ed82470766167c04885f101e203cc0da81ed0df21c0c36286b91bf6201413681d281232a745088a1313220f5c4ea86bc80db0e0c3e487c307b6091c1d991cd08da1ba437c83ff21c209c4036827f013501b6123827100861b540368509284a4fe2036ca9d142617644ea85fd11be22845418f5f142d019e2b8923480b705b43b086208077020401387c3007627f41068a128077016c0408067076617d41ee81b507fa037c033803b0ae202041d980270f921f0c02d85f1036a02ec1fe812d29ca13ac063826301223f2a01dc08100b60ff42f881b507ba0ecc2fa803b029205b48f1806d04a900ee04083b3004e019c3e487c300b606d405d83fd025a53941318fcb0076069c90a865900de44740468391012100ee01380810be2019c0da94e501760ecc3e487c300b60ff409682631b4e1d147e583dd0bea06cc048816b0be207841ac853d0432441c3478e470076160a10cc469047104b6a728aa914422a8c2eb85fb114242ac2e840bb8102019c0da83dd00b60ecc2fa83fd0176037e06f814902da52348f140bb804e02043e18a1304c6019c02d855928ce17c427583fd0176031e34c853880b7016c033802701021f243e18a13043204b44fb83d701ce031c35e42198b5e1ca2096c0270102519c3e487c300b6284c09694bf0bf6227c45088f1215614c410c83d71b2e0b2c70b828907ae05fc3c783d90f920ff416782b910a6) (q (ReplayFast.packedGroup 6 0xb62190c3570f4d0c6e00d8634860f24141f842fd875e0eb455742e5879611c47d942558e962d2a110c4712065046608c87cb0cd9073e5908b1905ca27f20bdc749161d05263a48ac082731d245c841198cda052408c813916aa0e0c50187c116c21f1c5af817b15a606dc55b8b57015e4ec42f1930b1016204c35688f111de22e425890c316822004597417b8f8e2d7c3e08b61140616e40bd825511ce03845ab417b848e0f8444a831b165d04e609c83830f822dec1e587c716f205ec56b81b715762dc437185e3166610045a2935f15e105ee2f38401168a4fec190413987060bf41d5813902f627e40e7817b07060bf41d58139079627e41108aad015e0c1c9858e190d5a22e4747422180762b220bdc38305fa0eac09c817b06de073e1e581cf036e088420083550bc60c1c55e422187962d1c55a85e32692257c11041cf839e2b421b7c3cb048e4d7c9fa81cb0daa036c9d08ad9166a06dc3718abc8273179c09c836f0643091c1f090b110ba0c842ba41398b724fec2f383a3048e1ea420086f7165a2d1c99c88930272205a1d5c2fd0b721f045098b8507562b8c0db8ac726922034409885f11de222c8618b5115fa4d7c59f43aba6721ea440b90a7167e42ac42e9359283615d438f86ad069e1ddc57e42fd8f821f1c5088b99170613241e5848305fa2b840db8ac5060e0d541ab8b4f15f64d7c59e42fd97320f2c50882fd01c21b5441c436f88022baa190ce1906370edc1d541cf8b720f2c4fb840106aa1f6c2ef9449060e1c7c3928085039e2aaa17ecb9905fa2d3c9fd8afa85fb179c1e4874b06aa239c86280db11ee23f4150884b0fc607e41b7831a8233046458f8a07055a2d5208cc66d0232280c58d8b570f8221ec5b0421b8e522d82106c3af04350466336814902321b4457341cf959e1f1456d4119841a0f2c3e381cf05fa2ca456689fd036e2ac405786e3060e4c2c58b849502310bf636082ad02f70e8c1e589f7036e27d437189ff076e078438288f510be3ecc9458e07010a28041a791e3057e52640bd41cf8796179c0e78b2913fa16e43d48401162e2c641db81e1057e0d7417e871f26b2238c8538ed71641073e0e785b907460ab46e588671b261e843cf89ff14161ab438f832109b11b4615689f88d831f1c0e7420d841a1f04595420d8f821c820e7c2ad142105ee0f090bd129a05ec73c41c98e562ad20a4c66d0e7205241068b548293052458287c7039105263e087c7039e2c544fd8b13079616e43608aaf26921d1c18386e310162b2c1a78355160223c45728b031f66081c0a480848d8316e457286c10da11cae2f184008d83179c3d484010e562c020e7c7c70f821b7c36082af13ea073c50846c1873e0abc4fc86c10def1bdc42e93af251627fc2478a008def429c4788dc70dee1d2c1038a008ebf3834471470d8e1a10e23a3c5e70f5210045808b03091e2b923a1c77f16791ce639c827f16351ce6144822e8e6f0aac4fa466d96ee19b439c87370f922e5450787430f862e5c5c080ef167616e443388e311da23c43f087d527622d3401d8ac28e8719b439c87370f922e545bb85b9141e03bc59d824707b62b7c3e18895172d1cde3368b770e6e2e543a18a0f01de2cec2dc886711da1f849d893ac8e872ddc593866d15be283c3e18b97175a20643ef940f17011ce639c8b3b01de283a39ccb770e6e2c445ca8a0f0e4a1e8c47588751d7e2e0239bc7c90cdb2d745bb8a0f01de2cec39b8739172a16e43d4872510ce0abc56f87e711da2c445a687e1007619b456147398e6e2d745bb8a0f01de2cec1ab81c50f762e5c1e593af060e217456188f10e722d343a593b521891ce601d909c8e6f2d749b38a0e8e57123c58147299636385c5ab472796c21c861568a128e2b106c00b801500bd1c3605f867c8df7280c509877f13fd1bae5ac8131165d19f633e86e7a46e0a8210ccb4706aa2d5a08cc219163502d605a80b1015e2aba05ac9f5016a27ea009c11900251b8e3928357077d1b460db8aca8d8306dc4fb46a997324cc45a746918b5e506a309c6890e06184a33fc24d0051187645b819c80770f8c1de8183048e00ea301c8b10c2917861ae939c8b0f0afc29545678102261a250c2bf028a3b349f5835d094114ae855880d26b914661268658851b081c0e582a10cca093c14644958d5a161a218c38f07020bfa060c2bf06ba4fb44588dbc807700ec46186c5113621f49b9403b848e0f8c1de8181219209c445c80c100760e6c14e80f312b90dc644f88a111e242ac27d8a5322722a0a19ec4fb270e2f9216fc5d50bae34fa08dc74929a9020608d808116aa009c106ca07055e2c220fac3a307961764a7585190a56217c47890ab0bc2529a0e9c33d2515020608d82df0f86046c5bd8081036a1764013811b1612281c9888aba81031f0c08d8b7b0236009c3e4808104f617644a28ad716f22c243018a068337066c369411b83a6046a0e4cb57140610c45af411b804e0dc40e487bb0f86046c2eb8a09041a2d5a0e4c3710ace07d430e85d7092a22ac3f186df073e0abca1781c883eb159c1b880270b5a2c0c0fa8b148acf0dc42d6856716822d841e882551b3d159e33f80270d5206d42b385d70d211aa65828b0b036a1aa21b8c67f0b5a0204188816d0d820dc430e85d7092a22ac3f186d10dbf0abc50946d1873e) (ReplayFast.packedGroup 6 0xb3c44f82650722075c235826687231414a6b430795c20e4457142cfa14e0b3c74f8a1281cf0c1c073433d95c23704555425381c600dc04780f505f2094c44f87c9067a145c354433d8a2e2b82129d0a711e2094c19e8ae2856725c450842678baa147c48785fa84cb0acc2ea851f170e17ec2d78b8a84a739b411f8a0083af397c3e1835b057e0ec40c08ecd028a45b48ec80c3253e0034244927b04ce094c316886d1bba09940eb84a50e151b6e36d8b590f760edc5b08b550e5316b42cc46db8b5616643dd8b608d472d149988b7a811f023c4c3466d8bea243c3aa44b989724c6c6424507973e37c45d0414b99422e9c0a58c9887a7287c50e84af1429023e04786da859710142b68b64811f03d407180370f8602043e4808f07a619b42d782cb080a519a1e9c7c907a616bc2b843d38bb64a84853889f102e42ac04087c9004e17d43f294411e1a135c2ac86a309d610142838d211302323a047c0370f86023c0d08a1285970f4c0738d96811f1f243e1808f0bb64a84853889f0596510237bd3050c711b6e36d80f48dbb0204a268405050d1b6e01b80e30db505265658ae115b6052457146db8f861cec4fb46a3828a06fa29fc7d30a7d19b65508e17155115c65c18e171731023e2d785ab011e385c6a444b98ad2325a235c5af0b622b120c6c5af0b562e2a047c5af0b5634ea02bc08f16f9004e02b8013031900de58b80e3006e03d217cc7c301e9073e25c94d8806f2b340e7856713fa2c7c26a80370f862caa0e7c5f5037e1f2459489fd159a17d40e78aff004e397c4dc91370eee246c2bb8b23060e0be43918faa839f1f2459485db075a207459181450ae216bc2ed85fb113e228485390ab298e1c7c35181ce81eb3614071c0e30f8603d2071c0e301ea2c5c2358b1f13fa2cac0da8ab112821f24594446b8f922ca42fa87c90cda11ac2ea85af16561ddc0da8ab10db61b2c6d1931b11422c641ad94bc8cdb06d4013866c82930eb40a446db93fa2ac498a8afe8cdb27f45588aff26262c8207ac0e301ea2c6a174c62f1f01038e07180f505d21f0c59744e9a6262cd21c8c5630e9222ca174c0e30cda27fa0f4c5d50b5e17f445090ab101a07a49d888ad0e462dca0f4cabb24162afa08dc1e928d1038e08d87c301c50b2e78689ac81c7046c07a87930f7617d40e3839116ae1754576822f0d8213a428282cb11a2280c5af8b5529ae038c905889f114a2d6443c87fd1d9a219417480ab11762d4c03c89c28723060c3c985f30bea071c3dd846b0722020423d86dd16ae1eec68d85d70db51b762f981830ded1b6e2fd88a121561b665af8b591ba22c121c8c08107721564a1d8145080a0e4489d46198e9a2a122ccc5630ee916262cc8b708293176440e411b823603d42c487c9029117462d582628b1305245018b610b121764501808116aa02142d684d50ac612e49c3458996c217641db943b16b22d5c2d58847099e12e20a4c14916c2280c4748b568293438c0a48027036a1cdc5574149836a2b140a48735116505f62eb84cb0ba105464038b0c826f13ec5a0411b81ea046c09b81510f92280a0a8c13711d21f245b04137826e05440be8a1282a316c44748f0d16f618645cc41378b62162450983d50dba211c47a88fb101a42ac43b8a11075e1e7c1d785d70b62054409b8a0b0996166e2028a048b1316c415588e91e1a228458a8b6117321b2ca5e836115f9046e08d80810b622dc45048b8516fe13541ea87491b3d05f62ec8081126a05f45038a110b1223c49c3417d8ac60f5404085b11f96535436c86db0e9e04e42ec85b10bf622844069315276205f208dc5b101ea2e142ec811b0d8e1f242e38a8928764c54a6a8c870e9211ea08dcb85091a046c394847b0b351ca62b0855b14121ce427bc40516c9046e1ea85b11f96535436c86db023611ec50485d90b6217ec45090ab101a062498a8729075e1e7c387817c823716c408d417d8bb216c42fd88a121563f2c3c7817d075e01fc3cf81cd09ed1e2649a85d5151e4c5450846b38c861aca29cc5630e9214e21dbc3bb076d1dde2b18b248ae310142b847358ac62b02398cddf161d19ae1f782188b0f175444844dd82c6489a0f6c5f30f26060c42a913a81eb07b407a8b16876f1cd49e940f581ea07b44fe40f583da0edc3dd8f8d08f6538c4d1873501ea2c7c6608b2b09aa1d2461843b783da3e3423d85d50ac60edc3c994e316520e8c33588ab0fc64a2c57384e916310ede1db87771656158c1e5874929d6369c39885ab1cbe33221dbc563076e368c44f88a1115623c43f184dd1116333c61e8cb703c2161a3bbcbaf05122ec2336cb3511d22cfa0f6c1ed0cd90a262d781f483db0ab40f683ef0512009c04285d529c61eeca4e80f5140e2824509898f14151dd63a48da681eb1b24066913726a203d23a3c03923d91ce65be88e9171913466d98b8483db0ab4a718289004e24d42ea83c7142216bc013924103ea07b450989f906aa13445004729992a4c5c5e146f789d63b34202800125751b461cf8b128d831b2c9b2467d88f6508a336c2ad13fd18d635692a68b73452420887bc88973c94a2f844b1e311366024841a8993047c8d344b18cfa10f224acde90485120e2568413090e00a2238c72d0c690fc636683f4808f0f042e79169008d0eae3d293d886df19d411e42d986a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4428f85f507ce060c0d3802b077245b40da88cf265a1db460a943107e60a3c02e86cf094a02e43e687590d86193438540b98f761b1c9e991ff0e150176166803702ee0f9c07980f1005645b42fa81b50eda50c4147818307724cb460a83f3113a069c45b812909ea233c2e681af0022147c480826700ba02e43e6836d0ed64e6c25284ab0e1502e63dd86c727a6236c3b482f10d1e1a1c385823d08ca1c3202ed16d265a22dc1dc947324fa1e94416868f0e16137c036402b82ee069c16680370022147c0c185f5038e0ff401582bf0d2e3e940978e4a80570b3401b81770bea071c1fe87c90f860ec41f781a7002224041f3818307d600ac158805d051e082c61488350e164c1405e815880bb175428f8b87179217ec16788a1059a00dc14f838f00ba133c1e98dc106a5017628f85d5170e2f242fd88a10bea15dc7f190770172408402e927f02962ad2158c0f307ce060c37e8293053230a40368217880e21f2015c2cd006e0f9c008890102ee03cc0d385f5038e0ec43e187c907fa0fac28f87690baa2e1c5e485fb11420fbc2bb818304f6137c38387090e021c340368103051e089c105808d229e30a498283010b2600ac31c871f0c76077c411883f056a0ac498a817482ef05dc16680370022147c2fa80ed98da45b41dc890107ce06d40768d610f9a4f4c399872d10fa0a8c150838f040a084c332821706d222dc41b40ed836a1db4636916d0b9a0ee41f38183035622c41258c1505f20fcc1508071116e00a40ce81270b4e01f438580ed117e0bea1f9c6ef0dda1be41fa87cc85f331b48b685cd07721c041508071116e124c0144177859a00dc48080110a3e0f9c2fa81c707621f0c1fe81770366162c2cb82f907e60afc8d884e51f490fce28f85d50bea071c3e48517170e2f242fd83fd0aee1da416783f3099e141a28bcb87179217ec45090ab101a0f4c2c880ab095a1ab43e883528a0f147c8208fe320f614a482d870d0d321de483943f38bea071c3e483eb87e6147c5c383ea85f30b3401b85f5038e0ff43e483b10022147c5c384c509be1c2438084ff071e0be41f544e59c9608543b2886d0c5246ca17cd1130a1e090c8a782fa82ef00442ea851f170e17d40e387c9179217ec45090ab07fa0b3401b87c3076215dc48083e702ee0be4003824b09fa42441679175019e0bfc38f84d1099e244a268c3d3115a284217cc0110baa147c5c38bc90bf6228485585f5038e0ec42bb82cd006e0f9c17c82bf02d2353c3258d131a863bdc38f83d3115a0d4e3c48a5a82ef00442ea851f170e17d40e387c9179217ec45090ab07fa0ec4166803709be1c04150807106a6001c0bb850f26b512ee8b6943089732ab45788ddf15c906460c889f88927067409390ba88eb0d748d8430f81aa17d42bb8b8720823da483d8fe3016a0c3c5a2439181aa17d42bb8b8707210f662e7913f0a590e464898f69016a281a184c38f058622a414f400786c20ec415f8007040e072c150824d2236192217cc4fd1a9e092e1c784928023261c0408011059a00dc12581a7244e075e209889c80d317d4034851681bb03740eb424b8102004416680370be20f9c0c18405000244ec24384130a35075e5568dc1149905d685594c9298e2e7c98d8ba681bb203455693171b8230aa008c2cd006e02040eb80270be21f0c2fa817506c214c406e80f3034e004417c857d06124474125430981e60f6217cc2cd006e075c01380810f8617d40ba853101ba00440d383610d32040c23a846905f1052e4068bc9262e370425c410386c20ec44e5830681bb0b3401b81d70102009c0da83910f922f243e183e723c613442eb85fb1142203406e84cf09960f4c2c880ab04a6146c2048a7881bb075c16680370f8602041d881b5004e478c26885d707ce4f2c0b581750cca17d4298836107221f245e485f1030603742be843d1d263a5c7ce905b097612fc951907709ca1bf42a6806d0ece0a4461440dd8f922f242eb85fb1142203433291e307ce4f2c1b080270f8609ec22186990a0e3e7483980dd07a616440558fef04a6000c0f3851a81bb3e742eb8913295a040c06e814b24c61c7c31f830114ee0c2481045078d320f9c9e585f1030614cc23a84091b16146c00692bd04a5052e5e485fb114242ac406859f2992531c283814a8b3f2f2498b8d8f097312e40a5453186c217c43e183b107ce137c38487010afa0004889869d00da48dc105816f034e059498f84ff00520e3c0f382fb229e362a0bac2cd006e075c01380810f9206d40ba87c30a6218b400883f28b23363ca628a5a89a30e443e48bc9059e13421f9c39117920fcc26789f882eb075c01381b507221f241f540118f920ec415f835b0b3e05b434e81750eb650dc2c885a3106a0044256462d83ae009c0da83910f9213141f54531859a00dc0eb8027076206d404083910f920f9c2fa93cb23c60ff40b593f9071e353c6898d430c96513c94b82a10e020ccc20483eb0a2f477c52143d985f248dc036430781e603c41f3818304860c1c1204391938e02cc4d693131da50c1e14781e723350be62f8854f0aa613c427993bd0c5622720b7c16f0a9d0b3e298889e84cf0da441b4253849a46ea0ebc2cd006e17d40428081038e03d61f3884322da2274636851a806f03d4047803701c6094c17c835b057e0f6428f87c9060e) (ReplayFast.packedGroup 6 0x4be28e84df059a00dc1dd93d30d8e04bc396887d05aa4ecc41641398bea001c0e287c30bea001c0e2814902720edc0bb817b859a00dc15f835b02f616bc2358b99236a19420bdc35b057e0b3401b83b10bb617ec44f88a1224242ac5cc8b15298e370438f91d9158d05de1db813702ee16bc5088e31170505de09b81ef142638c45c241498bea04e41db800702922b8c3e181c48293001c5658ae1075a16bc2ec931b02ee17ec56883b111420afc1ad90ab067a493c3cf41398356098c0038d85023b001c166803704f61f0c03fc18d0292304c0bf85fb041222843c783d721563f2c6d392ff1b2e199c09c817b075a01fc3cf81cd0d5e190c3878623127a231c37084bd2546047429388070fad098e0d5818d000e0b3401b82630f860c4413285db0bf6228445590ab0fc607a636c85db03d20d5494585750da109965698ae115b60b7456c4263800e17d40e281ab000e05242ed8209031a07ba104cb99162a12bc5c641ef8bb617ec44f88f1214e0f5c68287e91b8e48f40a987451bba0d2c71884b704c628020f4cb4f169212bc58141d7800e2b4c5ad86db07ae2d820d5c007032317d41bc4177800e36120bac9c7057a26b209bc3d7026d058604086a316e905665a28b0322722d3a0a5c58f15ad051e0408b750e622b020a0cad71556377c565409b87d21ed43ab809a826f0f3c5a8412f8c4a189c1f841038b6216b455d40ed8bb20b7a06cc24711261ae421540c7855e2802061c38f070201a2060c9f9017b2b941578aec8173112483240b59e5e3c0c2948f1a813f163480a409b840a442a034c03d28b50176150829d0ce6081201cc38f0702350a015c13716c100462c48b82800f00e415f802b0022147c166803707ce060c2fa8007124a0ee404f81b5182a2e1c3b68659049a030402e80f3035e069c14788b7027e122c36785ff114242ac03485050f9a1b64880809b03de040a04dc3030e3e1d0457d40698f76031ca3880d3244901761dc81830eda196412680c107ce0afc60a892500ba03b43e6405d8b9e084c15086ed0c41001e01c82bf0022147c0c182cd006e17d40e383fd000e069c34b8fa5025e3772003c5f5038e0ff401c82bf0022147c166803700ba001c6de40398056004428f82cd006e0f9c0c185f5007202f40348925036a1724766876d02c2026c07881af23aa486c0f380b506da31943db848b11824e6c4ad40b58f9a1da42e38a970e06256c35a409b8cca358404d40698bea01a40e3409b8f9a1da42e38a970d6901a605e80390056004428f82cd006e0f9c3e187c907fa1da404d8a9700d2069c09f922711e6227444f88a1060a23c443990ab0e3e0d2c05a8abb115a2de205ac0b501b101a61d88665017201a414e82a3041221f472d85830816023205ec03900560b3401b83e70bea017449281b51d9a0da4685849127f24dac4348bcc80bb17d40e3802b0f861f240c840438cfe4fe201cc02b0022147c16680370bea15dc5c3805d0eda030c05e89250772050407880f3035e069c45b813f00721eec1b687b721de010c18181e702074754467404387ce060c1c78719061100e607980f1077224943b6851f07ce060c3e68769018e475401c804302060c1c11e828f041630a435a82e08207147c38483410205050628f83e70cca267c2f986ef06da358488982a1263e448c27e9473044a23fa09fc9a713a9046e12782a2820741ec06ecfe30a52416a061c05d0022147c5c3802b059a00dc1b480bd0772030c07880f3035e22dc06e87bb06da512c9b540c3859a00dc06180ed8be61bbc1b6946b1ac1030e1dc82cd006e24941b485f50eda004428f83e70f9a173c06180ed0206342c0ce811b027e0b0c17385f6827f0f9c0c18c150756236a08dc6ed0c6d040e9fc838f049a0dd446740ed87720f9c0c181ab0496424460a83ab09160f6206ecc6115d64c6c57e40c38772005c00a814127f2031c1c793e8817b50fc02ec02b0022147c16680370bea0ec40da87c30f920ff43b482650136227c47880c3017a03c407981a706960174187870909c6040c044932d01ba281c1b88a1281bb09944508bbd0a3e2e1c2ea814b03d2532205ec0c3002200ac3e48265113e23c445082cd006e0ff404d81b5177a1f0c1d885d50a3e0f9c06e80ed069602f4166803707ce06cc2ca802b0e02444c98f84ff00524cb413a812881db42ac5c382cd006e092c8ba82ff0e3e13440a5817481bb0ff404d87c3036a17d40f3834b017a1c2427180891b15030e008802b0f920994450880d059a00dc1fe809b036a12e205ec39100bb133c4ea402b8056017404f85f5038e00ac02e84dd057e0b3401b818307fa305c1668037080a0004244824d082600a202ec02b059a00dc008851f0bea017405e81c722da3b34076889d07ba489a05ec3e70f860ff43b48a97017a069c913889d028e160c0f3887d1cf20a7c10588350ded02f61d8866500d20a7415186e908224692034c38f0236081202ec02b0022147c166803707ce17d402e81b51d9a03b43b68369018603cc24884ba80bb17d40e3802b059a00dc48080110a3e0ec43e183fd027e075c3b48a9707fa0b3401b85f500ba10142bd806901730ec437e84ff05420e3c1278679290618e2034c069228501763e483b1059a00dc26284df0e02383c27f85ff071e0374450402b859a00dc0bb80f301e2)) (q (ReplayFast.packedGroup 6 0x23c443b89f70fd248f42fe84b7141100860108274828b1dfc5ac40218f9200840bb8145141a280c5048081080a2814a338146804305dc5018a0b138e0e741ab85ab004105160d0817681c71b241ac824727ea3532047c145011e038c0eb8b21164a02040be81b515621f2459493931646101438e8b1c82fb05140eb8b1b0cfa05f20ebc145011e038c28f81d70f9208220ebc08f01c6051401381fa82fb05144fe4149a23a1c2a0a2c145011e038c0eb817d029223a455e87c91706098c23d87251c9e2c2a0a4c1d7028a08fca728a090292166c12a423f82fa075c04780e313ea282c9c987c9142105f60a2823f02f909561ea808104fe28320ebc08f036a05140eb823f91d20ab45ab41d7811e06d40bec1d708f605f20ebc145011e038c0d0c77f140505f64fd82a91405051601381d7028a06845638027011e038c9c98b8d0b5e1e6416682b911da101443b8b8502fa2dba0ebc1a1004e05140eb823f16c20f1c0138b61158e16c404780e325a22e1443184050bae21dc79f85fa847f009c3e48b9883af009c0d08ac7011e038c09c8b8c828b068404780e303ae009c0408ac716f6284c076814483af009c2d885ad1781068604780270e4206240cf802721c904be0138ac6811f023c566808f025e119c04781d6825f27dc047c191011e27f409783d7165216bc03f8b20825f04bc047c255011e068411f88172156064415c8e17004e2cd492f85708573009c5cc925f167d09560038191057208fc40d88fb29b2001c01382548427009c10942b983220ae213fc729140d075e0138ae2834306840bbc027142504be5958027800e075c0bb8027025e07a61578b0082ef05dc01382e101c61f0c13f417783d216bc097802705c2038c3e18081166627fc04282af0baa2c040bb892d077a2aca13fc5f5004a071a0f4c7bb004e2cf20ebc02713fd04be3e18027165d031e2d68b32804f1eec06380270bf211ea013c0c7025e2ca412387c316be0e742fa80270fe6036c0f48ae10dca24b2097c0c70f862d7c1e392d110c621dc23d82bd11e5031e09785af0bf21c944c382e703ae1f9c1e3827f0622031c58142e7825e497c47688770f86280c32a8b5685c31f0c6c2412f8f8604ba16fc86125150b76162860285b32c4c9898b8285ab091c1d990e10706203a15cc2b913fd0b3e562813917150af62fc82b2857317e450842b588d627d4562894f15790ac641a84df095909d600389fe84db12ac8dd426786fe530a10dc21b15a509962028b5284c717e45c14255967e084e2fc8b9884132c942fc8b2883f72c6c3bf8b2a83df245c65d83cd19ed07a62ed83c90641075e96890af24bd07468bc93e682071d4c08141cf8b8a120a06fcc7b01bd07361ce82d8838318a418d413f827e04620d5c5050231023e166808e83170ef489b819d0b9228d20bfc32d064d05ee1c2834482ef135498793b082eb3dac00141618bb6158c0e7415982b209747a64159885a4032010c5d9004105460a9834f2361052e10382a480430f2c010414589aa05120a4c3d504d9051e2658e14828b25542fe41419fd241ec29190628273437c40688a10ad210940fd413789f62044075411d840a1aaa081c95709f5026e2f7836d0dde3a8c3858693013501fe26780e10d7901ae97992970cf211fa01cc06b179500de0c38518802717cc1b6401184aa2e4a003c0070bea071400882cd122a00da008c01302061eec08e801300fe040c3dd850501020b3401b85870dde001c2fd8011113e228445582bf0f86429c85587e3029604dc09c85750e821804980834f0e3e054c06d87f323622324a36922723f600e40e84139861a2d5209bc7bb025f2d7c58982af142104762b18081023a2e42081c1030ac6004c2b34103802602040038c1300fe17d409781030a0a17ec45090ab029605ec0e24103825e01fc2508102825f004c0408007182617d41bc85050bf6227c45090a72156052c0ac81371cda05045c9411d8102161c5ba8b0f0a022dfa008c0810b0e17ec44f88a1214e42ac0a5801102b239b40a2407f80260204166803700fe161c37789bd000e2e1c2fd88a1215604bc08e81390f761b6498080db259a2bec1d1869102a21ac4578414581022dd45c88503161d04e608e8007002601fc09780810b0e26f45c385fb11561f8c45090ab0f7607a208ec01301022e1c3e4811c825f02042c389bd170e17ec45090ab0f76052a03fc0130102001c60989bd059a00dc13d8b8700fe04bc0eb85fb113e429c09c8ae317260f2498092ff1cda036c0a98b5108ea2bf209cc013059a00dc13d800701022e1c03f812f03ae040c60989bd079604e40a082131f96369c6cb8fff25fd050604081610b5a17ec6d3889f238e23c449c413981022b744ca8598825f004c0408b87059a00dc13d80070f9201fa081c0130102001c60981030bf62284406814702821f240eb83c90b320ae45bd40138bea001c0e287c30272158c33680070272158c0a4856d059a00dc1ed83b1025e0edc2e2855909d6101479f8b6d160e0eb40098b43057e123c1ad81c11bf219442958ab8802716bc49f84f9059a00dc009818b1572238c0a2885a82931b7456e412f82720b3401b8b870a3a137c09786ef0bde45743ab875d106a3a0c3858693003504be09c812f031a001ca268175135d004e1d7874b031647dc473880b0025) (q (ReplayFast.packedGroup 6 0x111c7954311861e02e422884451e3902e622a845301710c3e225945f08ae113482e430d8d9e220a184c44925810c1e80d902f0a523f5a182c90b207d0aee7a583030ca60aea17fc39506ed0bee23c84e685f31d24173c3cb26690b86458932900510b762a289a90b4d0b6602b818c82ab0bd40aa42d5825e169a167c393001a0bea155c2a505560a9a165c275031a0d5c15ec05704a90aee024841e857311dc8c54007800e33aa15bc007081d0ad60038ff68567001c26d42a9800e2b7a153c00716210a960038b26851b001c67d4289800e33d2143c007171109fe0038d2484eb001c5ae4265800e345a131c00718fd09560038b3a848b001c670423f800e254a10ac007171d084e0038b4c8413001c5cb41fb800e2b0a0fac007172907a60038b6a83af001c64141d3800e32220d5c00715f1067e0038bb88323001c525418d800e283a0bec007170105860038a9482b7001c673414b835e494c0e341478cf6466430b88a90ec905161e582b68287416c0d88fe2827f153c7f9855082731d74379413790fa0814151412f8f2a1e5c31c4119800e046208ac37d259103be365935681db187c12c825d1e8d038e9c48d048197032c2608e0320a21dec84b40cb8e3e229c701908b0f02414a063c4a5065102ce0038ec6816347e437340af800e3152048c15b0216044c779408f877a46dc4c2826e80ff39c431c4057800e03ba013c7490c3100866878007800e0084048802700ae13a4580402780fe015c23d8021004e02bc047855b0ac209d459b8b311282101459940af80ae01fc3e48b3c815b22e4058409180ae09d2010c05700422aca013c02700ae2cfa040c4051415015e0488057015a020409c85630ada11ec05780b3080a1c94a338e4f160d02ce16c8a10815f00841678a0b20862c32040c0810ac624d2056c0210569015e04880ad00ae176405985b10bf6228485588670bb216c42fd889f11e228445a7931509f611ec58940578122015c05780ca815b024403f80ad0165023e047847b0766223c6d140ad8b6202b406380af842611ec0138a1320862c52056c5b1011e0f8406585d90bf6227c45088f1101a0e9c50880ab015a02bc5898b7908f60b5444c82151119032e0138b98816702cc2d78057018f176443585fa816702440108ac48163060c1f08247076643841cd80cb018a0b1444e837b005102463e4807f804250fa02bc021025d011e0788c6c8043023c010800700ae01fc5978047004a07a2023c0ed008e001c02b8b3d0b5e01fc5978021011e0204599898709aa0abca508c3116021b543a98ae927ea2cb203fc047000e015c59e85af01da00840da8acf07ae01fc59a405781da024414480470566024407685d900ae011c5a780eb10ba23c48628745004204dc1ce835104c21b544318877214e24d404082bb07961e3c04785fd0bfe16140c6855910a613ac20282451706080457083e70be2507c2a69237054d024601080570162133c04880ed109e2d1a058c0b30123011c5af82b3008e015c0da8ae1011e0f6c5a780ed01222c4c1d28858812303b41e88047011e11ec01287530356367a02bc0ed00ae0244144804700420abc589409181da008404880c7036a02c42678ad901da0244058802101da497c47190a702161fa2058c5af0161031e01080c7099e2d5a063c091016716bc07680b18bb217f445090ab24bd024602380ed011e2d7c0da8ae1236a2bea02bc08f07c2011c07685d9048e009401d81ab027e17f444f88a1216242ac92f8ae0808f03b42ec80070042023c013804701220b5c05880b310ba218c85388f110ee43143a291c7130e015c0a184050696080426785ff0ab20a1ca0f827d113a31b441e4057800e02cc4318877018e133c02b40c78bb217f40be85ab073e074c5a440b1811e008404882d7008e03b400380b30162133c26b84f70042001c0768047011e024416b80b30162133c431887700af17644d6805681670abc9d78b0081630244058804701da1764010885d10c6429c4788877218a17fc3a28559080a383c16582010c8a0a1a058c08f0042024416b8047000e07a4048808f00420b5c02380ed055e02cc70a4091808e03b404089870796001c3bf80c70b31011e1e080ed000e02c43e493d3165e1c7c0238b410122142a023c0b10f92011c048d43b0ada0992023c08f0322008407680b105ae1f241e093d316ae133c071898723c603c40b685f1000e17fc45187dd15da1c7c023820701221d143c38785069e1a241524091840e0f841a6834905ba0d3c04886130479038e38f8007011e158c3a488f311461f743c38785069e1a240a58aec81631f2401080ed16aa13542d68081130e051c0038b2f0782173c04785630a72058436a8ad301c6011c58280b1033e0514576808f07c202042e787910302009c1468207053e036c07881a7035e0e3c12781150916169c1a6807909da0dbc3b2419f8e920ed45ab417d960602cc2e88b0c828f009c015814716a903b6010808f004e03b40cf8025034103b6013817d15c625dc0138b7b0b5a008404080ed09aa17f445587e302fa2b8c0038b3f011e03ac5a8803b03430abc58a419f804e25d40bec02102fa009c0038b99057223b443b8655170905f60cf819082ef0d7c8d84147a2c22462010c021004e284c13a8a110bb2497c2d781f511c623b450181b5214e) (ReplayFast.packedGroup 6 0x424404287c1004e1da40db84e108861c34246827b009a01940388041053a0da41b28381048e033c09d825f049f0a34229824e851b3c8477884b501320aca12fd06320523db421184270ff5093e221844908aa41bc83582330af231f4181413b9f363e8c2248efc81eb002422183e7030603d409d836501b2015c111c5ed09c206dc0d9909109fa033c8be83328277002422183e7027617b427081b304be024209dc00901ea19940c181d90f321db43e685f30dde35843f9836d0542444c0e38381049e1edc2f5828d0b9a230424c819c81eb110c04a8369012213840d540ef9cea09ca020c00908860f9c0c687c10bda13843b480270366412478b81b1089240fa00dc109020a3b9a004c3e7279605940b585f1001201040db81b5008e06340cf82cb00520a343e6870706da3a0c20a801a8083002409d83e7279605ac22182230372010442492f50b8219941f393cb02d6110c25881650be2060c07a8695057a04bc27885a7090e00a407792bd0826143c6ac80ed13f501061f385f12796088c27085c10372002409d866502d6110c258816503060a3409082d7066603d434a82bd025e13c42d384870052079c0208e7912110b5e1f393cb02d60ade22192f4851b110c04892d704ff0c2c08581111e75088e11181c6801300241b281b904c900261a7813b07ce4f2c0b584430962060c06c836105b21f0427087c70012280c5048a13140250b463540f589c2183c05c400987ce4f2c0b5844325ea0f9c07a82d90b824f2c0c1833304fe033c243824d053a22fc05b8009248d09fe0228332827704ec1b4836703720b6209dc3e727960c4c123813b09c206340578265836a088e3e1826282770f9c9e58313048e0e041c78443012a05940b58043096206ac3e081b9036e1f1c1118121012204ea111cdf9299504ee09d808328320cf20f4c47f0172046a0e0c1830b4e02940d9419f831a046413a819f054a0b5c0d1c2af054d067e13a82ad031906660128118832f0ee430e418f87ee0fec1cd416188aa112481c41398b8a16f41d7880d215608340c787d10b3a18d2095c16d23c625cc4c6941e8237046c5a987cb03d1046e0f487c116de281408d82af160d046e095811b16d904ae09c8161168616f41d183cb03d20fbc1aa8401077e088ca248c6b0bbe1c7c0958085215a34720b0caef02b605845488e0682c30f2c0f483ef10ba217c47890ab1f6622b404284d31491056e1ae863082732ae45028119004a0ab458e4131882620f208dc7c703d103962f383d7214e23c468287af29b2054c3a2864f0109038e0fd825502620a1a05bc26501c602dc16f812e816f0cbc03881612206056c45f80e501c611fc09c81030a86152405b92bd07fa06f432f8364816f22fc07280e308fe040c0b0832f00e205c48a6910302b615241329297044a441c0cb80b70046170ca76817306fa046a0cbc9df0332034c0cb817300fa38f20b0c32f0206038c07288bf08fe15242a1813902b6046420485c1257a3564404883c82b70cbc45f80e501c611fc09c81030a8615240388265220e046420492bd02b6059441e889d04a5056e197807102e24534199818c8273060c90488028237122c352811a81c7039445f828d246e0cbc09c815b01c6062413140e38206038c0ad832f01ca04e41a781610106069c0dc8b4316de28145b38b5307a20ccc2db87be82c304e40fc8153069e1d140b0831f109623dc5b783d126a62d920b0c32f1685038e19780710272040c0fc815303821d140b08bf501c633f20b0c34f063e213440d8ad5079e34140d185e51a45056e197807104ca4a5c11281390206056c90481710382008c0f48ab903760d9495988fe82b7056c0b081b71435056e19781f902a6067c13f805702b509fe0db8ab8833f06d40cf426581ca04e408188bf065e01c41a78c6f0d0a1a0c05c81c107fa09920cfc1b9033d09960f481b716862dbc5a98ab916ca0e8463541c182e2049c2a685e903d10396197822b01c904e6081832f00e217bc13281390cde0702132c5ef00e2234429f812702e1070608182650bde22fc1f4827f03060adc23f854b0f720a4437881c1234a0b7e2038118856f22fc16f8265059a1f0415b42df88860a3691b80b8838307041768c2884ff0994081827f0f82071213fc5ef065e0f7c1b090a9027222ba132c3fd065e0d920adc28d04ca0c640ad4103a406040c45f834b08fe0c6c19781f902a60d3c3e0827f051a07643e1874d04ca0c7c1d182de820722fc1a5847f06360cbc0fc8153069e2da45a1810316dd0d2e197822b26ed0c6e45f832f088602e4115890c857b0f9c332813684c7084c0c682bd041207ec3a583d102fa178c3d788f52156430c0ec420380de44ba0ecc18d03ea073602b81190f9209d41098255055e0ab415382a504061fc438f81d9039a21140754245848a0abc131428987ce146a0ebc0a7073502ce14482af03ad02be05980ae861f0e3c5e342c587c20d7c103830f071e0b1414f81bf113a0c4637e862a861f26dc1af8dbc81730c3c18880b906363c6a1a4d11508790d163148f12807700ec0e3434188360cf602490ac865b08f412183311b110ca63478514864f0c9c22784471e510c9e84084491e6504ee39e814d027629d47dd42b589e217c441e80292332155a0c8c2b503210c8636686ba862b0d7418a431b8622)))) (q (q (ReplayFast.packedGroup 6 0x2e48b380f91ab2081c8708120817311641fc833280ef012c401868500ea196c0068077013a00a408c80b921ba030c95e91670881030e27984f504061eaa05cc04b00ee046424e84ab00ea027401486850cb603344708de9265a0f7402b925b025206dc10184f51c56273205ac68500ea198a059c4c7088102b691b809b880a046203bc02f044a012c3428053246e1164048845b17ce0ffc03b810702261e0c7cf4077805e0894025868500a648dc22c809108b62f9c1ff809b0f0601da04dc02f044a012c3428053246e1164048845b17ce0ffc08587831df1006e7a2801b021e3cea039d319087901b62ce84f3042200a2035c4230235016636580ac808f0b140e54041831a06d401280ae80730f9c10393f5081a046407980f1034e1b2c9ab895d069a185492d8345028d009e46681488013009c506400784ca071c004811b0812002408d826500b217cc1b687b703b21e6416c91eb06ca010437782cb000e358401c80090236099402c81d90f320b2c02085f305b20d941b687b723d6010c02380071ac21734014811f033a0e043f94007926a069c2028577000e40f482685231fb9010e255804280d31b0c03488348087002408d84df004201ac901806d036a010c037846d296901b6010806b2406002408d83e700da17b404d80730366080c86d840923d901ce1f380b900e6201489790fa813706dc036c02100d6010402c406b8012046c010806b013602cc0368058816710cc2f881830b8215cc13e80450c2a101c24e854305a9026e01085f103060bcc2a092bc80d710cc26f809a80b301643e64043a25e4ecc22040418be6100c1b640218042010402183e700d617b40db80b9279a06ca035c0210355010e012824726d6098c12380430012046c26f83e70bda06cc07984210c1e07a403586fd21b5010e1f38805062501060108009023610241f38041100a05ac0b280428083046c2f8861509e6153c2b981aa8043002408d84df0d323a8c38586ed004202d402080c307fa02ca061c5f10ae6069c0b740b58be2002408d83e7030606cc0b581650192098c2e08407093a0af4034c12f282d01062f880f1053218ac41e889d080a05bc27985730aae063402b81e5104a48fc8cc40218012046c26f86990e1601a401080410bda1bb434c84df07ce060c0d981b70c1e030c20381e913b64af415e84f526fd0106004811b09be01a401081b90bda1a64751870b130e1da413d80f301e20a64149862b047600340208121016a033c29085290c1e069c7ed40cf834e183c23e40b5800a414c80c863d29fa40fa020c3e7120250c4061402182361a64751870b0ed209ec0c680410042412481f9053000a042c31e8f9529fa0a6480c406980d2002408d84df0d321c2c37686e91d4602d41b2890107ea51f42f681b701870f9c05c81b305321d1c86e823c8173424427e80ce816b1da40dc81b50f920d841c68021029a001c0718fcc80d30024202811a807b00f47a482591ec900f612b825d1ff500c613b8834801303d430780f5007a13840dc83e706ca1f1c1b485ed0f8200240798443034e00c405a911d246e47e41a48681071e0e04327827d289e22740f38069047902d61f3855302de3b542a786ed0cea082ca2784f3053e02e4061889c8063002407a81a709c206dc01e81b907ce0d943e382cd03060da406c87c101e6110c13d843b126a1da40818237045a08cc38186fd0b26159405a830700624f340ac81db103e03f47bd809720d1040e22192f5017103d601e80f50f8602ca07ac03d00da02ce16c8364807b00f41f3818300821f040dc812128a603643e381b7109208640598ac5158e072455b40b381660d541578b0281672d7c5828b61168242d43ea404184ca0b2a01ec03d001203cc15b403d807a00240d780b30f8206e40db80410f8e28445098a0314121cac500404181ea044c0818e69008103d66b38f0f02223b9c020c0f101e6110c1f38183008a4af49e68029135613cc27784f5008219340d240b3801206bc01e844307ce060c0c681d900ae1e6405980410c9a03d43c9836d27361c0c34d8e8306521c5c95e813b82063c3c0888ee68207044c0868f5481eb00f40c680f50ed2008482481131e2d03d600480f3007a06bc0c6844300ae07643cc80b3008219340d380f1030603d433c812f02de31f42be84eb08264af46ac82b50b7103d6326818d00ae0f9c07a868f047205bc6f4913d18fa436c21b887c81eb1fe434d40b381e60f9c0c18133223a1c348fc83490e161a0417483970936129c29a80ca807b00f438484e103b202cc3e1818d00ae071c0128495015d02ce3cc80b2807b13840ec8799007a02ce3e6806d836a098a01ec4e1031a015c221800901e606bc38387090e021f0c1b6874525ae03d404a808d00da00f40fc80ed016609141cc81d281eb0f9c86d94f904e501663cc81d8809b293c5238a4d05ca2902020ce730612058481a40098012110c02081b90f921f0c49a870d00421da40be84430af60baa020c00908860f9c0c1804105960484424945301b2088a020c00908861c34042848d07ce060c13d80f5031a1f042f684e1036e1da401381b32122092c27e804d011a010409d836906ca0364067825f02060a741c0824f0852016480f410388864944081425fa0c60c9c45f825e809b00241f380f5031a17b40d984fd0496) (q (ReplayFast.packedGroup 6 0x206c45681fb036a0aa4100818c80b306b40c68057042a1f0c104825502fa080c0da81fb00b2084c1e8911080b306d40fd811900b2076c1524203831a0aa407093a683df4cc415441e78bc60f2c42e885f11e2203485590c50f621d4433386d7115a1f4472b86b2834307bc5cc81a1142608240fc8ae30bda079c5b08119055e00ec1568b15165606dc4808ac7167e16f416d8038834308240d087c7173106860fc8ae30416079c5b08a130232080c59f89010341080e1018ac703ce2d845a883c50dc5082e50981e71335080e0fc8ae3036e08220fcc1e703f22c545b083c90412046436587c71732080c5958247004a2b1c3718b3f2142078457e420383ce1c9a0fcc1e70dbe2d820f7c7c70411079e3e5820883230df496c4141896612d47c841338e023b4203fc89b00fd03de27580fc81bb455460340af824e4e8a01dc0dd004302bca48803b004103765499491023206ac57687c1055e2bf457283cb036e240455686e315d102f609c88f4804300840d540418282037429285211fc1008601081190f8e514c2028aed15d62bec3308af4804f027401380f8804304640108191038a01040e34091819a06f2013c04301ed008605e9453012a13840998363027603343658091004201bc0134133812a138404881e7255e04cc30781e883cf514c04a84e106d204ec06686cb050a1a6c33b8021837a0084a48409186d2514c04841db87aa44420e9c5e92275072626f81188387005420e40e581ca21720dfc279037e40dc294904e837f148c1824011a38e00420d7c7490f6506b63e481f4828718443078142812716fc049415982ea0564087803c834b177c17c419d88861a2a0c7c443085d046e266811a82c315ac08d415d88a6046a0aac565023505262ae811a828f113408d41358892046a087c4450235042e22b811a820f115408d40ff88a2046a07ec39705fd03d61f182e081bf037c52e40cfa99a07ba061c7c705b102e61c282ce816b193415c40ad822a191a053c5bd0419028e052821c80ef07a42b9856f082d01d62aa85a680a718440f4404b8fde0d92017c6850cb6012c1ff8803001a48dc22c805301461c2c03a8077031a472405a845b005e1f4c061841f015a1a8431c8441091607543ad80a70e5e4c1c05c81f6815b02b42d340c3a39211040598639090a05cc014825104da04b2059c1d50eb645e498384870201028e34280b300a6063401780a2816702cc029818d016a196c02591c9001a200c91b8459005e1f4c03b868500ea121434f86a7265612b422084f323c6053c0648de9091206f2059c053031a02d432d804b2392200c017868500ea107c051932b015b13ac22040a38f821bd2017c0530096003403b802f02321a1403a84ab0936129c129818d014600a2017c65b00960ffc401923700a601dc05682970522030c017818d239202d43e581b3037a033c1c481f6805f0464061865b00960ffc4019237005e014c03b80ad052e0a443428075080a055407a80b30b2a04a416486708167127425480b281eb081c03a80c9031a1f2c02181bc8187003402583ff100648dc0178207015a04d408c80c3257a150c4c140c3809648dc202865b07fe014c03b80ad052e0a4403a91bb031a00a43e3867122be4f6c9f382f70e7902b622c870a80ef012c91b845907fe01dc14c870b0d0a0fe40568f4b094e01dc147829500a6003402588030cb61a1407e80f50b2a030c07f81f704d61dba07fc2c105ea496a07ac00d0061028e22080b502e501de0568f4b005e0894006804b100648dc34283ff0cb61f4c03b80f5020e126c0858547014617c472585a702ba07da051c00d0096200c91b810b015a3d2c083865b07fe01dc07a80ff01461b2c017800d0096200c7a5849b0a8e1f4c11286851bd2122498183e5021e1a1403480b50f99043e238832082171a141fc4107801a196c02583ff100648dc0568f4b00ee03d422c845b0d0a0fe43e9868500ea4ac4081c09f20e212b42a88485046903d63e9845908b61a142e084a70b960fe44e787610eb60cdc31c870b0d4e063c3e640778fa61a1403b816707f101de0258803015a1f4c03b83350fee3d2c029800d246e116422d802f044a01d41ff80290146087c07a8de905ee032a07ec5430a92356207ac09d038620242e0818c8187200c03a8029014a063405a85a680a7014c08c40b984d6087a03bc29506761f4a029c00d0096200c3428053246e116403b833308b600bc112807507fe030c2e680b9032e0ee402b8023014606740db80cf0c160a543e9942b019502e6061800d009648dc202865b0d0a014c22c802f044a01dc09d81f701724afc89b40cf87720bd40ce40c3801a196c02588030d0a014c91b845900ee0ccc03a80c31bd2015c8e480b5019e169c2208485090e446431c802901f206b40d38437051e0bd2067c00d009648dc22c865b0d0a014c03b80c31bd2015c8e480b506661674067817307f1033e0618de900961a14029923708b201dc199802f044a01d401480cf035a069c07884410fa6150498140cf818637a41348056818700340258803246e196c342805308b200bc112807702760ccc03a81e10172008c05180a50186027c35f826b0e360e6ca3d90070379030e22c833300ea030c0d780b5037d030e6ac85a7120e17041d981c68173200c342805308b20ccc03a80290186) (ReplayFast.packedGroup 6 0x3c7c793810f001704cc0eb40058232002c01a801d009e48dc818838300a221440bc8fed000a0c5c3ce882b105e449c8fe805f0a3e07ec29781f5255a4af42878fc71ee240440f8802d0c7618940ef843d059a24ea02fc05102f2001491b903110a23fb43ce8831243e03ac83e81c3017e144c7d68fc702120772028d237206207041c1908702ba41f424b8051000a017c0d889870a4a3fb202fc3830a3e07ec2d385431fda0c5c3ce882f23fa4ab43b98fc70c36424a027d2370232002c01a801d070619dca6f911d23f20054a3f81f503a6125c24e86fd01620ccc02f804f2055017e0ae828313f9013e7d3908d20ea2eac7b740359d7a1934481401d80163cc43268677003a31c420d401d8cee19346bd838329be447491b91f9002a3c2c77d841d03a6125c24e8f271dde041437e809905163cd2005c383001635ec00e8f2d01fe3c9c01a8f370c363c0402f81c1092e014491b80051e16013c28f81fb0b4e150c4948f0480bf195c419841b002e00540f9805f046901460e0849703d9013e4c381b10a4a3c1201ac01d0efa3cb200ec01d03ea262c00e81f50a1e3c24320853d1e0a14ec002852f03f635ec1c192bd1dde48dc01a8f0b0f3a20ac89381df059a1dc479b925d00e500760e18511049e3cda005c1070216002c83a801d087e40ac0d888c503e602fc7f58005094a3e9c3ce81c91edd00760858107001641d4758838303f6013c0f384eb0b4e125c00e8714809f262c91b902b018e3dbc0fd851f1d620e0c0e084970b4e151c2a180051fd60c5c3ce882f106247f490f92ad009e3f0c7d38049031a47e2005c10701d6094428f81f50a7614f428780051fca000ca69923700a2190481183170f3a20ac417912723fa077c956815f059a3efc08b800a84a303ac0e185112106093e0bc87710009070e21d84390c4a070a125c24b2102042c794424b81fe0574799424587420982121c36b0d9e0da2091c4eb024505b64c6821481270a047f74033869e08eca2940138066004c88e4033806607cc00084eb03f6079c0b685a7003a106c26c8015012500ce8ad8417006610643128c7103d104f60fd813c8483279c10f411d8c7221f408e423f8aa619d40fd81d902dd024e0f3809302da005c42041878382061c863402f848200bc12142399f3e042c77a423583f645520cfc681289e032a003c19f000d016e02d800683f307e40034047808e001a111d4ef000d050e0a18006843f11bc00340938126001a0e9c1d3000d01de03b8006843b0d04003421989a6001a10ac64f000d084e32f800684230e2c00340838106001a105d0ad000d0826a76800683ff225c00341fb8bd2001a0fac56f000d07be2b9800683cf16fc00341db8f8e001a0ecc7c1000d07462f68006836f06dc00341cd8f96001a0dcc1b9000d071e3048006838b170c00341c18b82001a0ddc611000d06d60038101033d06b645a81d08357181400340b18cee02c20d1c473000d0636312841c82fb001c2f485c3030211bc0d585a68267183c00340eb8c1a001a029c0070c1e014c00340598376001a02bc23d0fa607a2009c01510fd001e0c6805704aa016415480eb036a07ec0be8007039a004c10481d9193a084a075c27503460164154800703b20734009820904ea084c08c848d047e07bc02b81fb04aa05f40f380ea80b301643dd81f500ae09541d4817d01c206b40998274835b1f0c02cc2d3041206b4109817d1c2e016415241ada72e03840be41ab80de44620cfc4f308dd05de06f88e7144504b637e8703025a0ca20b6c16d02ee3a6c0858d6c82ef057407f8d7482db076c6b841639b6e453a072c27313f5038e1e2897880b703949d7404780ca07fa010c25d1dc9001e010804700b6001c0e38047833e06d40d5835f01c60b141038047259a05dc126816902c60c4401440e38232067c0d5835f0042001c2e283e309d605b48f189e1242a101449080e307261e543cb800d068e0ca419640e3a3c605b42f883e30306169c0e0848501c600a43ad832913b1067e13a87cd033e4f3a071d28f01e9008616c80e303f606b4010828681c706d407141ad835a038e16c825504ea0b6410581c5050e07d4104819f059607ec0718668838b0a1c0e2818d272604640fd82af03de0a9a105c7c3038a082c0e3c013033e071a106cdf528ca174a105c7c90025080e286846280eb058403a41ef831a06d413a802503dd07fe04684fd0ade04f20fcc5c1101107b62a388c482670d5c99d87a910ba15fc745401d8c4a04cc00e843c83b73a540838eaa83af3cb409a90668393468c027416183ae169a099c6270822122a02cc1f9236a06aa010d39304a9004e08c813303da063414387c30042004c0e4816080430a1c0c687c304ea076c009802102c1004e02c87230b6a0b2c13a94e70e8a004c0f7c2ad054904ce0c6817d00b2001c10a82cb04ea015c12a81ef0e4a177409981c90e8a01ac0aa81ff0f0e160446a41ef80b2063402b82550e4a08540be81ef0af6046c035815520f2416c174843883df063400381db04ea008601082ad1d460a920edc27502321b2c0d140598f8207d2003c7cb03b601643e18209000e0aac0c640078426085408c800703dd076e16c81db0f8606820edc2150f9207d412a817d03b6211ca6c8899054a0aa436a81b503560b1496641db8e4a05f447a88fb2156))) (q (ReplayFast.packedGroup 6 0x13e400f947f0092525c05a800f037600fc5168fb71dfe04d47dc403f837604ea00fc1ab001e13e40c081630a1e03a4234803f22fa107404692870c4a189c0e6801f037a051c30a803d0dea0f8ca2e8365024203aa0c0c053246e004c27c850f047905d60f389e8806f0f8401b413189d604c20b6c16d014d05be017801282d706ec106416983820ac2075c1bb01d5058601181b4825707d4095415183de31ba08ec01b0639036606c801282071b0400940f39126004a077d35f002503169a8801281831c4c10140a783ea088a04ac6650025024634a801281171a3c00940598652004a01dc6cb26ae004a01bc207077217841ae82bf006e4fb4080400f807601640db81db03b2068400789f71416280c50883d728920e8c403834f1092238c6e5912113f9003e08c8059036e003c56982af055a2b2c0128acc801f00ec0ed805903b206840538817103623ec91e86d5001e01c68558070801f046402c81b7002606ec48d80250d824abc007809080e30174037cb5f160a4f5c5ac405d855e2c4c6c98b0c80a30abc02885e71595016e02c818903fe4e5c5a04051855e2c0c2008b12807706ac08c8059038a06040dd803b03ea044427581d912d206842088413093612740818ecd02420d9409d8059036e27dc501805b13fd00ee04d81db00b206dc4c3806b00a2046c4fb8a0314220e8c09f815500264cc40d793a70076069450089fd01b60542028c06b130e06dc0dd813300a2055482d4051802606eca6f80bf0872479433280e704723e72026c11d002500ee17d90f280371a64009c1cd018206f40e881830076004c0d181330036046418e86cb01de24040ca86ed1172010c06288b1080e4af408b804c8037006c08c404d83460f9c02e401b809a04cc0d183e703b6006c028805d807a03cc02e920321f20c32028c1330346069c0b4805d2406014202ec03b0376215c0f4405182d244bc150401b802602140d1836928a6010c02881a726ee101400d40518346004c0ec876928a60da404283e7007600f40df83f9080a067a026c1a303a201340458051007e1852028c03f24e5013608c803b037604cc6fc801318de07440c181a3080e02f42048031022e4af4081836928a6063201dc01308ba03040de81bb0136004c37e8703009a0dac0d181830d261a340978369100237e40608051279a00ec4fd802d02ea12cc02e8f7504b23d3a02ec25d04ae404a026c1330232004c349868d0e061bf40d1805100ba0a3c9828639212a069c0c183e71186099c3ad8085080a076c0ec803b0099017637e805103460f9c0e880130d261a340ec90db053e37e4102805d034e0c3c0b78769037e021202ec1a31cce514c388816080a3068c1f3803d0306014403888bf093e38a40d183e7007a004c349868d026e017454b8e67035901760d180c109921bf40d682a31cf2399a028c6fd0542068a009c0c1034606f41f380130c9a4a4c317867900ba068c0998013018206f41f3806f034e03cc02880850cea19e40dc830d28a606fa028c64d0e0601442a98675022d01be986911d00de00f2009c133037603040de81db03460f9c04a81e9246e06c400991f9034e1a04a0f81b9033d004e06081bd03460f9c0dd8095026607a40d880130002076c01e91e302d6150c0988369033e10f20d8c1b1017e00f2060c0c10231045e2ce81168183068c01280c080073de4001401b83b206ec00d804c832f07140cb41b986d20f8c12141a3834606e4a4889f8826307440c38130835b06ec37e929501d5068e04d81d9034614dc52741a3839a0764a1a821a831b03b409d89fa830b168c2d2859d257a034c02285b282f3022404380288207070440484ad0202040c3b1930682c30e1c8fd829e8283061444d86c50d7206b208fc123043d02e627581db03b2008c08f8167080a27a405c82dc820b2c8c4038b2881d7026c082903501d64112082c141020a40ea0afc32502c1051e01f93f680d7261c035809a804300140ba813504b2008209fc1d90341024607d8091066504f617e8ba516bd04e60e08639090a0ac2071c1bb0e1502f609784070001029e100809b839a2d5c04d81bb026607340ed81d9014e261c0db811917062e140718abd017a43ca053c085014e2d5c5be8b8305ca2e12053c98714122d5c56c8b852662016c1568b47166a2c842478af2813707640e6813d027e026c0de8a0902322b645c2805b166a0abc72f8b0a813704fc04d81bb026606dc0e3813f09d604f40ec81db025619ac0538119157a2e0c09c85a0814f35140f58bc51a12029c3e7413f827a076c0e6813f036e038e5be8a09157a2e0c071872327262d1c7278b350076056c585413f9412076c5c1813d03b22b645be8b85079208841568d9328922d1c3af8b20827b07345ab411da26208f208bc4f1023904460fa813c8027004c0f4410f8246068a085c08703d104267a082571bd23dfa082c4b71f1103ae25984bf1f15031e0638b1281cb356420f40c7960a157c58640b19ec6044482d409982b20392039c07301323d840a38eea813305740878ee880e73da47b181351dd9017e0e084ac80a307ec09f404f945653c44e4403d83a206ca01ac2bf087e49149ce401d8d421b4a005c36b06ca1d6c1944005800a06ec00e8135028e04cc83a4005800a06ec00e905f02ba002a016c273007a27ea00ec0050376) (q (ReplayFast.packedGroup 6 0xef40e686ff0266117c9728339002a3d2c03a80b9067d00560d58005039a1bfc06685a91ab20052007c1ab0002004c0438089000a04cc0e3800f001a00842ce9362804306ac0b98508801f06ac1de80010026021c0448133038e246c047802309e6001c07e843304e24a240a040098356001409981c70002006c00981bb02a207a421a802f001e0ef4010802d123608f402b8331064625644f89235015a05040048208805b06ac00283bd0042004c000801b026606ec0f4802f086a073437f81e3044a196c02589f102fe01b42a840218356004c000801b026606ec0f4802f039a1bfc0e38543016e08f49e1804b001a0cac0af8100801f00140db80130002006c09981bb03d200bc1a781db001e04fc4a1942d17662f82007c1cd03b2086a002c1cd0266000400d81d9002606ec0de91e3001e011404d800503d200bc1a783650042015c06781e1005a101400884ab01c61b5409f85e30f62250c00fc8f52156076c0e6806e800b06ac00081cd037a04cc00d800f008a1bfc0e381db003e035406893c7014200d41f38005004205ec06c85a700f6151406540358356003c0dd8001008a007c06880a108be07340de809b23c61bfc0e381d9006613ac04185a708c2232c518403383b2107c9ba816a803f0004009808708be07340de81330036003c022809b23c6076c0ec8043080a12ac06780e304821184a068165180e053c06580110002006c07186d503b607340ec834f01be007c2f187b1128627ec4788a1906e62d7a00fc1cd0175003e0e681bd001e478c09981cd0002006c00981bb03d200bc1b2801f005a08f405b800500ad00b617882ef04163d2a010c13303760f9c002851b016e244200fc1ab0376000400d8151039a1bfc0ec8409007e02f420380310c72038c0fc82892819003e0d581cd037a478c37f8133038e076c00080130112021c007811908be101400a86f9093601a4a27801f23a200840758365046200b48ba811e805b5174a2880a90a3500860d58001002602240e681bd23c61bfc0e3801b069e0484019800d0b4e05cc0918179086246ea00fc001002602240e681bd23c604cc00d827d021e1a1c0bc822b044e46ec0758e79024100560998001003607640dd80e300be1184972401183b6073409e400f8002004c04481cd037a0f9c28d82530231002e0e689fb109203b2004cd5105764512002c1ab126d00060e6800f037a004c008800b03b200241a7884907c604ac04286fb006a0afc82a92f500a600440048849026600142ce81bb0016004c1a7800f037a076437f80010256021437d82bf20aa13743818119090e00540e740098266003c0de800907c60084016801f00a500b60d58009004200142ce81bb00161bfc00781bd00020f8c00880130e0604640c3848508264af402c88b101320b1c119822906850086005800f037a04ac1f181b0800b002c00781bd02560f8c0d881ab0016079c37f896909da003c0de83e30022001400fd2f500c6019401e4005802606ec029809101161c0c37e812d000a01fc3f689fb04ba01ca004c1ab03b2002c0088001001e06f40dd8133001207943b48111003e3b5402981310e0644c4a558098803f06ac00086ff0016079c0ec80090ed213ac2d3811103ca1d1400881db001e06f441d868102da4acc01e821d042212741e183e7022a001406f89fb0136096c2f1935305ce23d450c821916bd00260d5800b0266000400781bd0012020c2408215223a044400981bb026200bc05b804c801306ec00881d90266004c0358085001200840168041207e41ac00f80ff046e41ba016d1e50376537c1258f2f20f6041c845402183560764008800900d606ec0058133001e06f40d480470362007e831906b02ba3c82005c0110016282a008c1db003e02ac00781d90342002c009802d035604cc008811900f2007c00086ff0042026c08d81bb00d602140aa8be7017e416a00fc00f03b200440d080790266002c0dd8055011a02140aa8113132d004600781d9001606840088055011a02140aa806b026606ec00f84690161023600781bd0376044419981a702d9015608c8b5917162afc1e586e3055e2cdc58686cb0189004600781d90342002c00980ab002200b65ac8b8b157e0f2c0a286e3055e0d5459b8b0d02b62d22008c1ab0232000437f8011004313ac95e4011801e06f409981d903760214008809b023605547914011835601ac0dd92d71ffa018c03281b301360f8c08d87690022418a00fd4811e4500560d58045257a0342005c01f09f251fc00a911d003e003c0058153039a06f40d3809b004204cc035898702921bf402a8142804306ac005800f09f2007c8ad947f292e07340de81a70dfe00ec05a850f0116024409781bb00620ccc4fd80210059002e0e684f9003e456ca4b800b007f06ec24286b700bd002e0d586ff09f2007ca3f8049292e02d4287915b0116024409781bb00b2002c01f8301102a1c4c6ac8557026601ac0468986807f002c0618013069e0d740ec84f9003e456ca3f803b292e143c0dd8703026608fc0ac89870022031a005c1ab003e016400781bd0dfe13e4a4b80b50a1e456c0458091025e004c0dd803f045a0d941f182c7069a002c38b813300d6261c6ac808d80e6052404c810d1e3500fe0d5800f037a13e400f947f002600fc09083e3058e06cc6de9214807f) (ReplayFast.packedGroup 6 0x40ec8003130e0014004811903420b940408005000207640d08003130e43cc47a90ab00120e8c08c81db055a001c2028104800f002c00081d903420014001898721e623d4855811903b6001c202805c80170014001898700120e8c0ec81a1055a0abc0d285df080204640098b0316321e6c3658e52801300240028003130e076c0ec8743034100260028003130e076c0e6800103b204640d08a110bbe0abc589811d02061b540de8ac5048a23940d58013057e0d7482a80030002387c18a811d0d9600ec060911b1172061c07a400583b607345af800504f607340ec8009036e086a004c0090006261c0e681d90026002c0f0800d02b61c1447a802a801b073455b400b839a2adc08c81db039a000420284c30dd648ea004c005039a08ba002c1cd1406073458d800503b607340ec811903422c145af80250d96091c003809b156e03cc5a08c9d165d001e0d581cd00020764009811901de00940de8405029a00e2002c09b000a06dc0ed81cd16be04640e68001156e393c20282d0800b07340de818903fe0384001898703b24e9c0d040038006001440281ab001206dc00384eb000a000c0998001014e019c179817c801306ac00384eb000a000c0e686ff000207640de81a7014e019c21982f30ece052c20286332809001e000800b08be0004009800b01120024001800f000a201404d80db0266001c2a980290e8a004409f809b03b60734006401183b607340ec81b701e2033c09f9353002223d40388848802300440ec81cd019e178c9a982e7003d00362f188e7009e07340de81db03b20684028805a801706ac0048003001e001408c8027100a073437f81330002006c0ec8013037605440f4802f081202f42038365006204e407181f9013e5034161829b0c0e00a491c812880130464001800f000a009c01f880502660734000801b03b204740fe824101ae012c0b7400580060014005801700120274009800d041e04640d581cd0dfe04cc0e38001016605a2006c003000a03ec001800500160274004800d09e20464000801b037607e40b486f905c500360d58003000a002c0d3809d0012073437f8133038e00042d3854f0f2a10cc0b481188017003c07c4009801e029407c40058006003c00982070012029400580050051002e0d580090b3a004c10383e1000604cc000801902c2059c219855101461d6c24288d8801306ac00982070266071c0008009003205840b9800d267d0026009820707c2003c0028029049a0a7c37c8003013a06ec0fc8118800b000400d8013002e022489e823c8007000c04a80090df2001400582df0001002e0d581cd0dfe071c08b82d4800b0014007800b023100160d585a30b3a000c0048005039a1bfc0e381db0002004c01b83e1040e072c0c8838f00ea101439e81d5042d003e09980010036004c0dd84350215002e001800518da0094004800b039a000400d801322de1024203819703ee4f92005cc6d004a168c37c81cd03760a5c14884bb06ca04848b78de904fe002a004c003000a000400d80e3035602540e686ff038e194c09780310012169c27584f1083e426409b804906fa0822004c1db03320072001c09b0356000c36a80010036038c3298005036e039c0078009039a1bfc0e381db03760084018801508be008c2d384eb09e24264603889b04260ccc53a810913f5008e329807d25120074124818a802b06ac00186d50002006c0718653000a06dc073800f039a1bfc018800903b2004c0dd80770ba6082c01680a701064acc00a91ee804306ac00186d50002006c0718653000a06dc073800f0012073437f813303b606ec21985bb00421674972807d01ca084c0ba402183560004009801b037605440438133086616ec31780030daa038c3298005036e039c00781cd0dfe071c0ed80dd00423e3c019822b27c1003e00081bb025e232c2198dc8801306ac000801b00061b540718653000a06dc0e686ff0266071c0dd92ab0092064c004800f005a107c24d80690866054401185530e8a039c019c1cd03b205da016c1ab0ca6073437f81c703b6000420284eb0335003e0d580010036038c32981c7023a09bc07b841e8013000400d80030daa038c0028009002a00b2004c0490266000400d815728520bbc0194003800a04cc000801b00260024043800f000608c46f480350426055c019c0331f1d00d60d5800d039a1bfc0e3818502e6169c06484eb1e9500ce0db80e680070004004845f0356003c00080130012021c04480050a3e04cc00d81bb0046153c0538553000e16742788033019205a432e867b0d06000c01a84a300c2063c438886f105222f404b8283096a3ebc320819c806b000400d906d1f3240740498f66804706ac000801b026606ec00980870112073437f81c7006a1014203802302ce04048f780b3019207e409c86f90e7d008e0d580010026021c04481b70266076c0e6801b03b205c4057853f0046153411d93f311fe0d9201ac0010036004c0438089036e0734019808323de4d3c0b8910306ca034c109400f835600040098009010e022400281b7039a1bfc0e381d903760ef400780351236023c093812502ce03f41f6827100ea1be4465845f1d1900d600480158356071c002800100260224043800d004216740f08231001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40827 : (runProg 6 (evenMask 217) (s40827,get4 s40827 0) p40827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h60 h64 h72 h76 h80 h88 h98 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7539,(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4739 u12 12) u72 72) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5283,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6228,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3704,Z7806,(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1154 24),(R Z4844 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1871,Z5442,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6576,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,(R (R (R Z3975 u12 12) u72 72) u76 76),Z354,Z354⟩,⟨Z1357,(R (R Z4953 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2157 u34 34),Z5674,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6759,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6020,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),Z7093,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,Z7605,(R u65 Z26 65)⟩,⟨Z986,(R Z4767 u72 72),Z986,Z986⟩,⟨Z1765,(R Z5317 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z6352,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z4881 u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z1961 98),Z5508,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2713 113),Z6612,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4051 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1385,Z1385⟩,⟨Z2197,(R Z5766 u103 103),Z2197,Z2197⟩,⟨(R u60 Z2947 60),Z6854,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),Z5095,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),Z7148,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7705,(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R (R Z4788 u20 20) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5342 u20 20),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2526 49),Z6394,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3811,Z281,Z281⟩,⟨(R u93 Z1286 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5552,Z1999,Z1999⟩,⟨(R u120 Z2771 120),Z6660,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z502,(R (R Z4082 u12 12) u76 76),Z502,Z502⟩,⟨Z1406,(R (R Z4991 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2229,(R Z5830 u103 103),Z2229,Z2229⟩,⟨Z2997,Z6898,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4519,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z5164,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7269,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7773,(R u1 Z104 1)⟩,⟨Z1120,(R Z4814 u72 72),Z1120,Z1120⟩,⟨Z1849,(R Z5383 u20 20),Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z6440,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1337,(R (R Z4935 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u120 Z2070 120),Z5603,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2810 u56 56),Z6704,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4126 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1450,(R (R Z5011 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2247,Z5974,Z2247,Z2247⟩,⟨Z3044,Z7001,Z3044,Z3044⟩⟩,⟨⟨Z920,(R Z4623 u103 103),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5220,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6160,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z7362,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7543,(R u1 Z7 1)⟩,⟨Z968,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z968,Z968⟩,⟨(R u98 Z1751 98),(R Z5290 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6252,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z183,Z3715,Z7820,Z183⟩,⟨Z1164,(R (R Z4851 u72 72) u103 103),Z1164,Z1164⟩,⟨(R u109 Z1917 109),Z5459,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z6584,Z2628,Z2628⟩⟩,⟨⟨Z360,(R Z3997 u72 72),Z360,Z360⟩,⟨Z1363,(R (R Z4957 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u98 Z2170 98),(R Z5686 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6801,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z671,Z4330,Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7119,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3498,Z7610,(R (R u65 Z34 65) u97 97)⟩,⟨Z1019,(R Z4772 u72 72),Z1019,Z1019⟩,⟨Z1774,(R Z5322 u20 20),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R u24 Z1203 24),(R Z4903 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u98 Z1968 98),Z5521,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2726 113),Z6624,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R (R (R Z4059 u12 12) u20 20) u76 76),Z455,Z455⟩,⟨Z1391,(R (R Z4977 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2209,(R Z5789 u103 103),Z2209,Z2209⟩,⟨Z2965,Z6861,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z756 80),Z4434,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),Z5102,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3209,Z7154,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3572,Z7710,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1076 93),(R (R Z4793 u20 20) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z5350 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨(R u93 Z1299 93),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2034,Z5570,Z2034,Z2034⟩,⟨(R u120 Z2775 120),Z6668,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4087 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z4995 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨(R u60 Z3005 60),Z6950,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5176,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6136,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7280,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z7778,(R u65 Z118 65)⟩,⟨Z1138,(R Z4824 u72 72),Z1138,Z1138⟩,⟨Z1853,(R Z5398 u20 20),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6504,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z321,Z3876,Z321,Z321⟩,⟨Z1344,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1344,Z1344⟩,⟨Z2107,(R Z5617 u103 103),Z2107,Z2107⟩,⟨(R u120 Z2817 120),Z6722,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z555,Z4215,Z555,Z555⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5015 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u60 Z2254 60),Z5994,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3048 u124 124),Z7009,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z924,(R Z4647 u103 103),Z924,Z924⟩,⟨(R u93 Z1594 93),Z5225,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7552,(R u1 Z15 1)⟩,⟨Z972,(R (R (R Z4749 u12 12) u72 72) u76 76),Z972,Z972⟩,⟨(R u98 Z1755 98),Z5301,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6268,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z191 u76 76),Z3722,Z7830,(R Z191 u76 76)⟩,⟨Z1187,(R (R Z4860 u72 72) u103 103),Z1187,Z1187⟩,⟨(R Z1945 u34 34),Z5472,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2664,Z6596,Z2664,Z2664⟩⟩,⟨⟨(R u24 Z369 24),(R Z4021 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1374,(R (R Z4961 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u98 Z2176 98),Z5700,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2921 113),Z6832,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4346,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7124,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7618,(R u1 Z38 1)⟩,⟨Z1029,(R (R Z4776 u72 72) u103 103),Z1029,Z1029⟩,⟨Z1791,(R Z5329 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3769,Z263,Z263⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z4907 u12 12) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z1982,Z5526,Z1982,Z1982⟩,⟨Z2754,Z6636,Z2754,Z2754⟩⟩,⟨⟨Z478,(R (R Z4066 u12 12) u76 76),Z478,Z478⟩,⟨Z1395,(R (R Z4981 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2218,Z5800,Z2218,Z2218⟩,⟨Z2989,Z6869,Z2989,Z2989⟩⟩,⟨⟨Z767,Z4450,Z767,Z767⟩,⟨(R u93 Z1527 93),Z5114,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6088,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),Z7160,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,Z7720,(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R Z4799 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1835,(R Z5358 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,(R (R Z4925 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2041,Z5589,Z2041,Z2041⟩,⟨Z2780,Z6681,Z2780,Z2780⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4099 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,(R (R Z5001 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨Z3012,Z6957,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5195 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,Z6144,Z2381,Z2381⟩,⟨Z3318,Z7312,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z7789,(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R Z4829 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1857 98),Z5418,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2591 49),Z6514,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1348,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5652,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z6729,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),(R Z4254 u20 20),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,Z6002,Z2270,Z2270⟩,⟨(R u60 Z3054 60),Z7022,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z930,Z4702,Z930,Z930⟩,⟨(R u24 Z1611 24),Z5240,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 Z2421 109),Z6200,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,Z7493,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7586,(R u65 Z21 65)⟩,⟨Z982,(R Z4757 u72 72),Z982,Z982⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5312,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2493 49),Z6280,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,Z7844,(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4868 u72 72) u103 103),Z1193,Z1193⟩,⟨Z1954,Z5493,Z1954,Z1954⟩,⟨(R u120 Z2673 120),Z6604,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4042 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z4967 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u98 Z2180 98),(R Z5717 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4370,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1498 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z7141,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7699,(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R Z4783 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5335 u20 20),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6386,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨Z1254,(R (R Z4911 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1989,Z5540,Z1989,Z1989⟩,⟨(R u120 Z2764 120),Z6648,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4075 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1402,(R (R Z4985 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2222,Z5816,Z2222,Z2222⟩,⟨(R Z2993 u124 124),Z6876,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4483 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1532 93),Z5152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7240,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,Z7730,(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),(R (R Z4805 u72 72) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1845 98),(R (R Z5374 u20 20) u103 103),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3860,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1329,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1329,Z1329⟩,⟨(R Z2053 u56 56),Z5596,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2802,Z6690,Z2802,Z2802⟩⟩,⟨⟨Z531,(R (R Z4114 u12 12) u76 76),Z531,Z531⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5005 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨Z3038,Z6986,Z3038,Z3038⟩⟩,⟨⟨Z883,Z4603,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5208,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6152,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,Z7344,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7800,Z141⟩,⟨(R Z1147 u88 88),(R Z4839 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1861,Z5429,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6524,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1353,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1353,Z1353⟩,⟨Z2136,(R Z5664 u103 103),Z2136,Z2136⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6742,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4278 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6010,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3061 60),Z7086,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z936,(R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76),Z936,Z936⟩,⟨(R u80 Z1644 80),(R Z5250 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2457 u16 16),Z6214,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,Z7532,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7540,(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4740 u12 12) u72 72) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5284,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2468 80),Z6238,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3706,Z7809,(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1155 24),(R Z4847 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1873 45),Z5449,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z3986 u20 20) u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1358,(R (R Z4954 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2158 u34 34),Z5675,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6772,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6024,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3072 60),Z7099,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7607,(R u65 Z28 65)⟩,⟨Z988,(R Z4769 u72 72),Z988,Z988⟩,⟨Z1770,(R Z5318 u20 20),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6360,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z4882 u72 72) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z1962 98),Z5509,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2714 113),Z6614,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4054 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z4972 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2198,(R Z5767 u103 103),Z2198,Z2198⟩,⟨(R u60 Z2958 60),Z6856,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4414,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),Z5097,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6074,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7150,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z7706,(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R (R Z4789 u20 20) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,(R Z5343 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z6396,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z3813,Z282,Z282⟩,⟨(R u93 Z1287 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z5554,Z2001,Z2001⟩,⟨(R u120 Z2772 120),Z6662,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z503,(R (R Z4083 u12 12) u76 76),Z503,Z503⟩,⟨Z1407,(R (R Z4992 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2230,(R Z5831 u103 103),Z2230,Z2230⟩,⟨(R Z2998 u124 124),Z6921,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4523 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1553,(R Z5170 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7273,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7774,(R u65 Z115 65)⟩,⟨Z1127,(R Z4815 u72 72),Z1127,Z1127⟩,⟨Z1850,(R Z5385 u20 20),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z310,Z3873,Z310,Z310⟩,⟨Z1341,(R (R Z4936 u12 12) u76 76),Z1341,Z1341⟩,⟨(R (R Z2078 u72 72) u103 103),Z5606,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2811 u56 56),Z6713,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z550,Z4130,Z550,Z550⟩,⟨(R Z1460 u76 76),(R (R Z5012 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u60 Z2248 60),Z5976,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,Z7002,Z3045,Z3045⟩⟩,⟨⟨Z921,(R Z4626 u103 103),Z921,Z921⟩,⟨(R u93 Z1591 93),Z5222,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2396 45),Z6162,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3339,Z7370,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7544,(R u1 Z8 1)⟩,⟨Z969,(R (R (R Z4744 u12 12) u72 72) u76 76),Z969,Z969⟩,⟨(R u98 Z1752 98),(R Z5291 u103 103),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u128 Z2478 128),Z6258,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3716,Z7821,(R (R Z188 u72 72) u76 76)⟩,⟨Z1167,(R Z4852 u72 72),Z1167,Z1167⟩,⟨(R (R Z1920 u97 97) u103 103),Z5463,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6586,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4002 u72 72),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1368,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1368,Z1368⟩,⟨(R u98 Z2171 98),Z5688,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6813,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7120,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7613,Z35⟩,⟨Z1023,(R Z4773 u72 72),Z1023,Z1023⟩,⟨Z1787,(R Z5325 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6372,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u24 Z1204 24),(R (R Z4904 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u98 Z1969 98),Z5522,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2731,Z6630,Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4062 u12 12) u76 76),Z459,Z459⟩,⟨Z1392,(R (R Z4978 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2210,(R Z5790 u103 103),Z2210,Z2210⟩,⟨Z2978,Z6863,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z757 80),Z4435,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1508 29),Z5103,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6082,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3575,Z7712,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1077 93),(R (R Z4794 u20 20) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,(R Z5351 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨Z1304,(R (R Z4922 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2035,Z5572,Z2035,Z2035⟩,⟨(R u120 Z2776 120),Z6676,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1411,(R (R Z4996 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨(R u60 Z3006 60),Z6951,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5185,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6138,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7285,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z7780,(R u65 Z125 65)⟩,⟨Z1139,(R Z4825 u72 72),Z1139,Z1139⟩,⟨Z1854,(R Z5403 u20 20),Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6508,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,Z3877,Z323,Z323⟩,⟨Z1345,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5633,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2818 120),Z6723,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z556,Z4234,Z556,Z556⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5016 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),Z5996,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3049 u124 124),Z7011,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z926,Z4655,Z926,Z926⟩,⟨(R u93 Z1595 93),Z5228,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z6180,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3353,Z7378,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7557,(R u1 Z18 1)⟩,⟨Z979,(R (R (R Z4750 u12 12) u72 72) u76 76),Z979,Z979⟩,⟨(R u98 Z1756 98),Z5302,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2490 49),Z6270,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3733,Z7834,(R (R Z192 u72 72) u76 76)⟩,⟨Z1190,(R Z4862 u72 72),Z1190,Z1190⟩,⟨(R Z1946 u34 34),(R Z5483 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2666 120),Z6601,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4023 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1376,(R (R Z4964 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u98 Z2177 98),Z5701,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2927 113),Z6833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4350,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1495 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7125,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7625,(R u1 Z40 1)⟩,⟨Z1030,(R Z4777 u72 72),Z1030,Z1030⟩,⟨Z1799,(R Z5330 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z265,Z3773,Z265,Z265⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z4908 u12 12) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z1983,Z5527,Z1983,Z1983⟩,⟨(R Z2757 u56 56),Z6638,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4067 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,(R (R Z4982 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2219,Z5802,Z2219,Z2219⟩,⟨Z2990,Z6872,Z2990,Z2990⟩⟩,⟨⟨Z776,Z4466,Z776,Z776⟩,⟨(R u93 Z1528 93),Z5133,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6090,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7721,(R u1 Z91 1)⟩,⟨Z1091,(R Z4801 u72 72),Z1091,Z1091⟩,⟨Z1836,(R Z5367 u20 20),Z1836,Z1836⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6426,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3855,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R (R Z4926 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2043,(R Z5590 u103 103),Z2043,Z2043⟩,⟨Z2785,Z6682,Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R Z4101 u12 12) u76 76),Z512,Z512⟩,⟨(R u60 Z1417 60),(R (R Z5002 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨Z3018,Z6960,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4587,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5198 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6146,Z2382,Z2382⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,Z7797,(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R (R Z4830 u72 72) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1858 98),Z5421,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2602 113),Z6516,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1349,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5655 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6737,Z2831,Z2831⟩⟩,⟨⟨(R Z560 u76 76),(R Z4258 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z6004,Z2273,Z2273⟩,⟨(R u60 Z3055 60),Z7025,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z932,Z4730,Z932,Z932⟩,⟨(R u24 Z1617 24),Z5246,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2424 109),Z6208,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,Z7514,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7598,(R u65 Z22 65)⟩,⟨Z983,(R Z4758 u72 72),Z983,Z983⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5313 u20 20),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2495 49),Z6284,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,Z7846,(R u1 Z206 1)⟩,⟨Z1194,(R Z4869 u72 72),Z1194,Z1194⟩,⟨(R u98 Z1956 98),Z5497,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2678 u124 124),Z6606,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4043 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z4968 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u98 Z2182 98),Z5736,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2939 113),Z6849,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4382,Z715,Z715⟩,⟨(R u93 Z1499 93),(R Z5078 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6066,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3179 u64 64),Z7143,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z7701,(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R (R Z4784 u20 20) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5338 u20 20),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3797,Z270,Z270⟩,⟨(R u29 Z1255 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,Z5541,Z1990,Z1990⟩,⟨Z2768,Z6654,Z2768,Z2768⟩⟩,⟨⟨Z491,(R (R Z4078 u12 12) u76 76),Z491,Z491⟩,⟨Z1403,(R (R Z4986 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2223,(R Z5821 u103 103),Z2223,Z2223⟩,⟨(R Z2994 u124 124),Z6890,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4490,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),Z5155,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6108,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7245,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z7769,(R u1 Z101 1)⟩,⟨(R u24 Z1110 24),(R Z4811 u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u98 Z1846 98),(R Z5377 u20 20),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6434,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1330,(R (R Z4930 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2054 u56 56),Z5599,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2805,Z6692,Z2805,Z2805⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4115 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1440,(R (R Z5006 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2243,Z5964,Z2243,Z2243⟩,⟨Z3041,Z6987,Z3041,Z3041⟩⟩,⟨⟨(R Z904 u20 20),Z4614,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z5211,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,Z7346,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3684,Z7801,(R (R Z162 u12 12) u20 20)⟩,⟨Z1148,(R Z4840 u72 72),Z1148,Z1148⟩,⟨Z1862,Z5430,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6528,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3885,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1354,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1354,Z1354⟩,⟨Z2146,Z5667,Z2146,Z2146⟩,⟨(R u120 Z2869 120),Z6743,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z564,(R (R Z4282 u20 20) u103 103),Z564,Z564⟩,⟨(R u29 Z1483 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6012,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3062 60),Z7087,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z953,(R (R (R Z4736 u12 12) u72 72) u76 76),Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5253,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6216,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7541,(R u1 Z5 1)⟩,⟨Z962,(R (R (R Z4741 u12 12) u72 72) u76 76),Z962,Z962⟩,⟨(R u98 Z1749 98),(R Z5285 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6240,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3708,Z7810,(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1156 24),(R Z4848 u72 72),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1905 109),Z5452,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6580,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,(R Z3990 u72 72),Z357,Z357⟩,⟨Z1359,(R (R Z4955 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2159,(R Z5682 u103 103),Z2159,Z2159⟩,⟨(R u120 Z2878 120),Z6774,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4319,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z6030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7100,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7608,(R u65 Z29 65)⟩,⟨Z1017,(R Z4770 u72 72),Z1017,Z1017⟩,⟨Z1772,(R (R Z5319 u20 20) u103 103),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6366,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z4887 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u98 Z1963 98),Z5510,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4055 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z4973 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2199,Z5774,Z2199,Z2199⟩,⟨(R u60 Z2959 60),Z6857,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4418,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5100,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6076,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3195 128),Z7152,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3564,Z7708,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1042,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1042,Z1042⟩,⟨Z1823,(R (R Z5344 u20 20) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,Z3818,Z283,Z283⟩,⟨(R u93 Z1292 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R u120 Z2773 120),Z6664,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z504,(R (R Z4085 u12 12) u76 76),Z504,Z504⟩,⟨Z1408,(R (R Z4993 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2231,(R Z5837 u103 103),Z2231,Z2231⟩,⟨Z2999,Z6927,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4527,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5171 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6128,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3300 128),Z7275,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7776,(R u65 Z116 65)⟩,⟨Z1128,(R Z4816 u72 72),Z1128,Z1128⟩,⟨Z1851,(R (R Z5392 u20 20) u103 103),Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6444,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨Z1342,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1342,Z1342⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R Z2812 u56 56),Z6717,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5013 u12 12) u76 76) u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2250 60),Z5980,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3046 u124 124),Z7004,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z922,(R Z4627 u103 103),Z922,Z922⟩,⟨(R u93 Z1592 93),Z5223,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2397 45),Z6164,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,Z7372,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7547,(R u1 Z12 1)⟩,⟨Z970,(R (R (R Z4745 u12 12) u72 72) u76 76),Z970,Z970⟩,⟨(R u98 Z1753 98),Z5296,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u80 Z2479 80),Z6260,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3718,Z7823,(R (R Z189 u72 72) u76 76)⟩,⟨Z1174,(R Z4857 u72 72),Z1174,Z1174⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R u120 Z2660 120),Z6588,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4014 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,(R (R Z4959 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2172,Z5691,Z2172,Z2172⟩,⟨Z2893,Z6830,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R Z4338 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7121,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z7614,(R u1 Z36 1)⟩,⟨Z1024,(R Z4774 u72 72),Z1024,Z1024⟩,⟨Z1788,(R Z5327 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6374,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3765,Z261,Z261⟩,⟨(R u24 Z1209 24),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨Z2734,Z6632,Z2734,Z2734⟩⟩,⟨⟨Z465,(R (R Z4063 u12 12) u76 76),Z465,Z465⟩,⟨Z1393,(R (R Z4979 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2214,(R Z5794 u103 103),Z2214,Z2214⟩,⟨Z2979,Z6864,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z758 80),Z4442,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),Z5110,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z7158,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7715,Z88⟩,⟨(R u93 Z1082 93),(R (R Z4797 u20 20) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,(R Z5353 u20 20),Z1827,Z1827⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6420,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1307,(R (R Z4923 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2037,Z5576,Z2037,Z2037⟩,⟨Z2777,Z6678,Z2777,Z2777⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4094 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1412,(R (R Z4997 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R u60 Z3009 60),Z6952,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4566,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5186,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6140,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7290,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,Z7783,(R u65 Z126 65)⟩,⟨Z1140,(R Z4826 u72 72),Z1140,Z1140⟩,⟨(R u98 Z1855 98),(R Z5410 u20 20),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2589 49),Z6510,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z324,Z3878,Z324,Z324⟩,⟨Z1346,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z5638,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2820 120),Z6724,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z5998,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),Z7014,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨Z1604,Z5233,Z1604,Z1604⟩,⟨(R u109 Z2412 109),Z6184,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3355,Z7383,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7559,(R u65 Z19 65)⟩,⟨Z980,(R Z4753 u72 72),Z980,Z980⟩,⟨(R u98 Z1757 98),Z5305,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2491 49),Z6272,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3735,Z7835,(R (R Z193 u72 72) u76 76)⟩,⟨Z1191,(R Z4863 u72 72),Z1191,Z1191⟩,⟨Z1948,(R Z5486 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2667 120),Z6602,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4026 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1377,(R (R Z4965 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2178,Z5707,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z6836,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4362,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1496 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7126,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7697,(R u1 Z41 1)⟩,⟨Z1031,(R Z4779 u72 72),Z1031,Z1031⟩,⟨Z1800,(R (R Z5332 u20 20) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3793,Z267,Z267⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R Z4909 u12 12) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z1984,Z5530,Z1984,Z1984⟩,⟨(R u120 Z2762 120),Z6640,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4070 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1400,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1400,Z1400⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨Z2991,Z6874,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z806 80),Z4478,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1529 93),Z5136,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),Z6092,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3242 128),Z7207,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7725,(R u1 Z92 1)⟩,⟨Z1095,(R Z4803 u72 72),Z1095,Z1095⟩,⟨Z1837,(R Z5368 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3858,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1323,(R (R Z4927 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2045,Z5591,Z2045,Z2045⟩,⟨Z2787,Z6683,Z2787,Z2787⟩⟩,⟨⟨Z525,(R (R Z4102 u12 12) u76 76),Z525,Z525⟩,⟨(R u60 Z1420 60),(R (R Z5003 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z3025,Z6984,Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4591 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5203 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6148,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,Z7318,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,Z7798,(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z4831 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1859 98),(R Z5423 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3882,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1350,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1350,Z1350⟩,⟨(R u109 Z2128 109),Z5658,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),Z6740,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4262 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,Z6006,Z2279,Z2279⟩,⟨(R u60 Z3056 60),Z7027,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z933,(R (R (R Z4733 u12 12) u72 72) u76 76),Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),Z5248,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3375,Z7517,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7601,(R u65 Z24 65)⟩,⟨Z984,(R Z4761 u72 72),Z984,Z984⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5314 u20 20),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2497 49),Z6288,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z4874 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z1957 98),Z5501,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2682 49),Z6608,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4046 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1383,(R (R Z4969 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2185,(R Z5761 u103 103),Z2185,Z2185⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩,⟨⟨Z722,Z4386,Z722,Z722⟩,⟨(R u29 Z1501 29),(R Z5083 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6068,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z7145,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7702,(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R (R Z4785 u20 20) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5339 u20 20),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3799,Z272,Z272⟩,⟨Z1278,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1278,Z1278⟩,⟨Z1993,(R Z5543 u103 103),Z1993,Z1993⟩,⟨Z2769,Z6656,Z2769,Z2769⟩⟩,⟨⟨Z492,(R (R Z4079 u12 12) u76 76),Z492,Z492⟩,⟨Z1404,(R (R Z4989 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2224,(R Z5823 u103 103),Z2224,Z2224⟩,⟨(R Z2995 u124 124),Z6893,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4494,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z5158,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3293 128),Z7265,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,Z7770,(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),(R Z4812 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z1847 98),(R Z5380 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2575,Z6436,Z2575,Z2575⟩⟩,⟨⟨Z307,Z3863,Z307,Z307⟩,⟨Z1335,(R (R Z4931 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2055 u56 56),(R Z5600 u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2807,Z6694,Z2807,Z2807⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4118 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1441,(R (R Z5007 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2244,Z5966,Z2244,Z2244⟩,⟨Z3042,Z6989,Z3042,Z3042⟩⟩,⟨⟨(R Z906 u20 20),Z4615,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5214 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),Z6156,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3333,Z7350,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,Z7803,(R Z163 u12 12)⟩,⟨(R u24 Z1149 24),(R (R Z4841 u72 72) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1864,(R Z5435 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6570,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3886,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1355,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1355,Z1355⟩,⟨Z2152,Z5671,Z2152,Z2152⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6746,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4306 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6014,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),Z7091,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5256,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6220,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,Z7535,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7542,(R u1 Z6 1)⟩,⟨Z967,(R (R (R Z4742 u12 12) u72 72) u76 76),Z967,Z967⟩,⟨(R u98 Z1750 98),(R Z5287 u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u80 Z2476 80),Z6244,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z177,Z3710,Z7818,Z177⟩,⟨(R u24 Z1158 24),(R Z4850 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R Z5456 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6582,Z2626,Z2626⟩⟩,⟨⟨(R u24 Z359 24),(R Z3994 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1360,(R (R Z4956 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u98 Z2164 98),(R Z5685 u103 103),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6798,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6032,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7103,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7609,(R u65 Z31 65)⟩,⟨Z1018,(R Z4771 u72 72),Z1018,Z1018⟩,⟨Z1773,(R Z5321 u20 20),Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z6368,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R Z4897 u72 72),Z1200,Z1200⟩,⟨(R u98 Z1967 98),Z5515,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2720 113),Z6620,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z4974 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2205,Z5788,Z2205,Z2205⟩,⟨(R u60 Z2962 60),Z6858,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4427,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),Z5101,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6078,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3197 128),Z7153,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7709,(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z4792 u20 20) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5347 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6414,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨(R u93 Z1293 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,Z5567,Z2032,Z2032⟩,⟨(R u120 Z2774 120),Z6666,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z505,(R (R Z4086 u12 12) u76 76),Z505,Z505⟩,⟨Z1409,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1409,Z1409⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u60 Z3004 60),Z6948,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4555,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5173,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6134,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7278,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7777,(R u65 Z117 65)⟩,⟨Z1131,(R (R Z4818 u72 72) u103 103),Z1131,Z1131⟩,⟨Z1852,(R (R Z5396 u20 20) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z6500,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨Z1343,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5612,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2815 120),Z6720,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z554,Z4182,Z554,Z554⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5014 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2253,Z5988,Z2253,Z2253⟩,⟨(R Z3047 u124 124),Z7005,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z923,(R Z4643 u103 103),Z923,Z923⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,Z7374,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,Z7550,(R u1 Z13 1)⟩,⟨Z971,(R (R (R Z4746 u12 12) u72 72) u76 76),Z971,Z971⟩,⟨(R u98 Z1754 98),Z5298,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6262,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z190 u72 72),Z3719,Z7825,(R Z190 u72 72)⟩,⟨Z1186,(R Z4858 u72 72),Z1186,Z1186⟩,⟨Z1940,(R Z5465 u103 103),Z1940,Z1940⟩,⟨(R u120 Z2661 120),Z6592,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z366,(R Z4015 u72 72),Z366,Z366⟩,⟨Z1370,(R (R Z4960 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u98 Z2173 98),Z5693,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u49 Z2895 49),Z6831,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4343,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6046,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7122,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7616,(R u1 Z37 1)⟩,⟨Z1025,(R Z4775 u72 72),Z1025,Z1025⟩,⟨Z1789,(R Z5328 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6376,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3767,Z262,Z262⟩,⟨(R u24 Z1215 24),(R (R Z4906 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1978,Z5525,Z1978,Z1978⟩,⟨Z2743,Z6634,Z2743,Z2743⟩⟩,⟨⟨Z466,(R (R Z4065 u12 12) u76 76),Z466,Z466⟩,⟨Z1394,(R (R Z4980 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2217,(R Z5795 u103 103),Z2217,Z2217⟩,⟨Z2982,Z6867,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z759 80),Z4446,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1510 29),Z5113,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z6086,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),Z7159,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,Z7716,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z4798 u20 20) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R (R Z5355 u20 20) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1309,(R (R Z4924 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2039,Z5586,Z2039,Z2039⟩,⟨Z2779,Z6680,Z2779,Z2779⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4095 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,(R (R Z5000 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨Z3011,Z6955,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5192,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),Z6142,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z7785,(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z4827 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1856 98),(R Z5411 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2590 49),Z6512,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z325,Z3879,Z325,Z325⟩,⟨Z1347,(R (R (R Z4942 u12 12) u20 20) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5645,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2822 120),Z6726,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z558,Z4251,Z558,Z558⟩,⟨(R u29 Z1469 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2269,Z6000,Z2269,Z2269⟩,⟨Z3051,Z7017,Z3051,Z3051⟩⟩,⟨⟨Z929,Z4687,Z929,Z929⟩,⟨Z1606,(R Z5239 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,Z7390,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7585,(R u65 Z20 65)⟩,⟨Z981,(R Z4756 u72 72),Z981,Z981⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5306,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2492 49),Z6274,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3737,Z7840,Z194⟩,⟨Z1192,(R Z4867 u72 72),Z1192,Z1192⟩,⟨(R u98 Z1951 98),Z5492,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2670,Z6603,Z2670,Z2670⟩⟩,⟨⟨Z406,(R Z4030 u72 72),Z406,Z406⟩,⟨Z1380,(R (R Z4966 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u98 Z2179 98),Z5712,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4366,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1497 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7138,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,Z7698,(R u1 Z43 1)⟩,⟨Z1035,(R Z4782 u72 72),Z1035,Z1035⟩,⟨Z1811,(R Z5334 u20 20),Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z6384,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z268,Z3794,Z268,Z268⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R Z4910 u12 12) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z1987,Z5531,Z1987,Z1987⟩,⟨(R u120 Z2763 120),Z6644,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4071 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1401,(R (R Z4984 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2221,Z5806,Z2221,Z2221⟩,⟨Z2992,Z6875,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z807 80),Z4479,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1531 93),Z5150,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6094,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3246 128),Z7239,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,Z7727,(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R Z4804 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,(R Z5372 u20 20),Z1838,Z1838⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6430,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z298,Z3859,Z298,Z298⟩,⟨Z1327,(R (R Z4928 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,⟨Z2801,Z6684,Z2801,Z2801⟩⟩,⟨⟨Z528,(R (R Z4103 u12 12) u76 76),Z528,Z528⟩,⟨(R u60 Z1426 60),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨Z3037,Z6985,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4595,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5207 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),Z6150,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3323,Z7325,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3677,Z7799,Z139⟩,⟨Z1146,(R Z4836 u72 72),Z1146,Z1146⟩,⟨(R u98 Z1860 98),Z5426,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2604 113),Z6522,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3883,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1351,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1351,Z1351⟩,⟨(R Z2133 u97 97),Z5662,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2867 120),Z6741,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4266 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6008,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),Z7029,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z934,(R (R (R Z4734 u12 12) u72 72) u76 76),Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5249,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R Z2456 u64 64),Z6212,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7603,(R u65 Z25 65)⟩,⟨Z985,(R Z4766 u72 72),Z985,Z985⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5316 u20 20),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2498 49),Z6350,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z4877 u72 72) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,Z5502,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6610,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4050 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,(R (R Z4970 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2189,(R Z5762 u103 103),Z2189,Z2189⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨Z724,(R Z4391 u103 103),Z724,Z724⟩,⟨(R u29 Z1502 29),Z5090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z7146,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3547,Z7703,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1039,(R (R Z4786 u20 20) u72 72),Z1039,Z1039⟩,⟨(R Z1815 u97 97),(R Z5340 u20 20),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2524 49),Z6392,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3800,Z273,Z273⟩,⟨(R u93 Z1281 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5550,Z1996,Z1996⟩,⟨Z2770,Z6658,Z2770,Z2770⟩⟩,⟨⟨Z495,(R (R Z4081 u12 12) u76 76),Z495,Z495⟩,⟨Z1405,(R (R Z4990 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2225,(R Z5827 u103 103),Z2225,Z2225⟩,⟨(R Z2996 u124 124),Z6894,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4510,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5163,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6116,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3294 128),Z7267,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z7771,(R u1 Z103 1)⟩,⟨Z1114,(R Z4813 u72 72),Z1114,Z1114⟩,⟨(R u98 Z1848 98),(R Z5381 u20 20),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1336,(R (R Z4932 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u120 Z2068 120),Z5601,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2809 u56 56),Z6696,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4119 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1444,(R (R Z5010 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u60 Z2245 60),Z5968,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3043,Z6990,Z3043,Z3043⟩⟩,⟨⟨(R Z907 u20 20),Z4618,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),Z5216,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z6158,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7351,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3696,Z7805,(R Z164 u20 20)⟩,⟨(R u24 Z1153 24),(R Z4842 u72 72),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1869,Z5438,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z6572,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,(R (R Z4952 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2155,(R Z5672 u103 103),Z2155,Z2155⟩,⟨(R u120 Z2872 120),Z6753,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4310 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6016,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),Z7092,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4738 u12 12) u72 72) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6224,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,Z7537,Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40827 ok40827)
