import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s22695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135002774548742190) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 7084333445201925619756) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 1130537660042870852) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372063017957162926262)) (node (node (lf 109960357789828) (lf 1135030264486920288) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 9298113871936450363438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 7305586271203111387150) (lf 8523620447) (lf 8523620447)) (lf 3408159)) (node (node (lf 12282159251) (lf 9298113862040845713436) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 7231916401692590342182) (lf 7986798663) (lf 7986798663)) (lf 3490145)) (node (node (lf 10773348927598900822020) (lf 1135043456143425566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614601) (lf 10403037198) (lf 114912455614601) (lf 114912455614601)) (lf 16040960209) (lf 810734798842003486))) (node (node (node (lf 1335443) (lf 864791188510081078) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 9297978762848117375020) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1071971070926241872) (lf 135804653068439) (lf 135804653068439)) (lf 2056427)) (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780468) (lf 1116998272784269364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321425) (lf 96766553096206) (lf 15101321425) (lf 15101321425)) (lf 3408175)) (node (node (lf 12416360585) (lf 123155906297886) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 1144050659022061652) (lf 17114325151) (lf 17114325151)) (node (lf 197919140266084) (lf 8781541983078813581350) (lf 197919140266084) (lf 197919140266084)) (lf 3482023)) (node (node (lf 1035927981531652258) (lf 109962840309806) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832771269) (lf 1130531059885998102) (lf 14832771269) (lf 14832771269)) (lf 16443662515) (lf 13087637548))) (node (node (node (lf 10000375941) (lf 1008911876090257472) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 9371900847131911159852) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 6493884492663606050824) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 3288457225) (lf 7084324429206577840156) (lf 3288457225) (lf 3288457225)) (node (lf 1466539) (lf 7896071254737473241142) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 114359142055956) (lf 1925283) (lf 1925283)) (lf 3473729)) (node (node (lf 10537312397) (lf 1116988375703076894) (lf 10537312397) (lf 10537312397)) (node (lf 11953940559313576148996) (lf 9127813128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 108864805060676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 734173611149213724)) (node (node (lf 26941055082509) (lf 16644489270) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399631) (lf 1130534359494672422) (lf 5436399631) (lf 5436399631)) (lf 136905641074869) (lf 16913031292))) (node (node (node (lf 10134560903) (lf 963886874261880899) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 8264961095818015064110) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 129751499767816) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 12147925139) (lf 1116991674103791644) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 1135043457754038326) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 8781442895090918227990) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 1581215) (lf 9298023791147809767454) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 135255768875116) (lf 1941677) (lf 1941677)) (lf 963856087936163868)) (node (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843409) (lf 1130534360165761072) (lf 1843409) (lf 1843409)) (lf 136905775538359) (lf 1135001675037114412)))) (node (node (node (node (lf 1106053) (lf 864790095440904244) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 9297942734051098345516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653250196) (lf 13288562758) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905641238713)) (node (node (lf 11476770955) (lf 138555109433468) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 9371909855430677545006) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 90169483231246) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 14429708439) (lf 9371909845535072895004) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 8560081975002093977638) (lf 16577798375) (lf 16577798375)) (lf 3309923)) (node (node (lf 810742502000967812) (lf 98967589650476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044949476249747652) (lf 1071941932995690510) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040730801) (lf 900806791725080606))) (node (node (node (lf 872488965) (lf 1008906378532118582) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 15838961772) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054703836)) (node (node (lf 3154370575) (lf 9371657643955939688476) (lf 3154370575) (lf 3154370575)) (node (lf 1007679) (lf 8265096207105371308084) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 9076590795872761413646) (lf 843843) (lf 843843)) (lf 3244337)) (node (node (lf 253979) (lf 6420241643651337650206) (lf 253979) (lf 253979)) (node (lf 12953575601) (lf 1144050659156279382) (lf 12953575601) (lf 12953575601)) (node (lf 197919140249672) (lf 130853024677926) (lf 197919140249672) (lf 197919140249672)) (lf 3219847)) (node (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 1062939682415673380) (lf 15906513037) (lf 15906513037)) (lf 2007157) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 1135012667535679552) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 1117015864433705004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (lf 8389402689)) (node (node (lf 5435924489) (lf 6641611578635998052380) (lf 5435924489) (lf 5435924489)) (node (lf 2056363) (lf 9371810780636921724982) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 7305658333195195957270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 1302559) (lf 8264952079822667284510) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 1130537656016338952) (lf 15369674949) (lf 15369674949)) (node (lf 1639370194860933164) (lf 130855037943876) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 774708756574732316)) (node (node (lf 90671650296583557193433100) (lf 116561118134336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879407054918) (lf 1130511270421233712) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 134705544077493) (lf 783720904101576748))) (node (node (node (lf 11208351879) (lf 1135023662652096579) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 7379562416274619760686) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 6493893502061884063756) (lf 15101305045) (lf 15101305045)) (lf 3408145)) (node (node (lf 12147990677) (lf 8264961085922410414108) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 7896107289032050409536) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 1843393) (lf 9371846796239801221150) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 1130485979371716622) (lf 57729796874311) (lf 57729796874311)) (lf 1957999) (lf 136350381867036)) (node (node (lf 61026184060967) (lf 123159664394326) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 1130534360702631992) (lf 16309199059) (lf 16309199059)) (lf 136905775440087) (lf 810743601377476654)))) (node (node (node (node (lf 1597573) (lf 963869282075697204) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 7896017206044386557996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 1062958374113345606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1121531563521933496)) (node (node (lf 1155085) (lf 139654620758083) (lf 1155085) (lf 1155085)) (node (lf 136901614297269) (lf 1135043457217167406) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 7674593210272011567118) (lf 15101321431) (lf 15101321431)) (lf 3309861)) (node (node (lf 118209782145171) (lf 1135043456009207836) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 8560172046994641551398) (lf 16040911047) (lf 16040911047)) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 1130494775867523092) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15638077617) (lf 1008895937332641822))) (node (node (node (lf 4630618117) (lf 1135007169977540662) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 9371810775139363586092) (lf 12282405043) (lf 12282405043)) (node (lf 761939) (lf 16846340214) (lf 761939) (lf 761939)) (lf 2089087)) (node (node (lf 86871016292486) (lf 105563585773596) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548467) (lf 1117015864970575924) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 108861181181966) (lf 1990885) (lf 1990885)) (lf 3211577)) (node (node (lf 1269907) (lf 8264916051025648255006) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1144052860461236348) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 114361021104176) (lf 16712016101) (lf 16712016101)) (lf 3506557)) (node (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298791108) (lf 1130511269750145062) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 136905641320629) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 1144021520621748288) (lf 2617319431) (lf 2617319431)) (node (lf 6936804533563976614036) (lf 1144050656337707052) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 1225023082331226124) (lf 7895990175650529263644) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362575925) (lf 9371846809433940754486) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 8707610882799672016918) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 8264961087021922041886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5839069255) (lf 738675560435449868) (lf 5839069255) (lf 5839069255)) (node (lf 16980484331) (lf 129755660517446) (lf 16980484331) (lf 16980484331)) (lf 810737553593761820)) (node (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879004368910) (lf 1130517867491098672) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 9150688575524852891828) (lf 864785697394393132))) (node (node (node (lf 13356032135) (lf 1008923977362178134) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 1116998272381616174) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 6493920523659648335884) (lf 16980353237) (lf 16980353237)) (lf 3277077)) (node (node (lf 14295670933) (lf 7896071240443822080028) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 8265096213702441074752) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 352291) (lf 9371900839435329765406) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 792718756098211854) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443) (lf 1144000075715338268)) (node (node (lf 91276186993368266130636814) (lf 16644833376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (lf 140204310421687) (lf 900827139535339566)))) (node (node (node (node (lf 1597575) (lf 136351521988660) (lf 1597575) (lf 1597575)) (node (lf 4362477615) (lf 9371756731943835041836) (lf 4362477615) (lf 4362477615)) (node (lf 118211661586583) (lf 13959651408) (lf 118211661586583) (lf 118211661586583)) (lf 1040507)) (node (node (lf 10537246853) (lf 86871887822876) (lf 10537246853) (lf 10537246853)) (node (lf 12953526453) (lf 8264961099116549947444) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 8781397854696597929998) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 1237129) (lf 95668115193886) (lf 1237129) (lf 1237129)) (node (lf 12819292319) (lf 1117010369559838804) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 7674737338654227218470) (lf 15503777959) (lf 15503777959)) (lf 3309933)) (node (node (lf 10847144912192639614982) (lf 139649520484396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027415749) (lf 1130494776001740822) (lf 14027415749) (lf 14027415749)) (lf 130857723101360) (lf 1134993975838007326))) (node (node (node (lf 9463472261) (lf 963875879145463872) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 7896161321232462676012) (lf 16308953267) (lf 16308953267)) (node (lf 680011) (lf 1130534364192292972) (lf 680011) (lf 680011)) (lf 1148555360443678942)) (node (node (lf 783713206178758790) (lf 123155772080156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 1144050656874577972) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 9076689875064563744782) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 6715398556030482104350) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 1130500272620437512) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 135251742343216) (lf 7449976939) (lf 7449976939)) (lf 3408255)) (node (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 1062970471896088716) (lf 16845684774) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139104933028053) (lf 2031779))) (node (node (node (lf 2617434119) (lf 136352865214536) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 1116991675311751214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 7674737322161552801800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 9371729701549977747484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 9371909859828724056118) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 7305703369191469744150) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 8191210140077751713934) (lf 7822284265248361283614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 1130512367516958732) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941733) (lf 130855843250256) (lf 1941733) (lf 1941733)) (lf 864776894858919964)) (node (node (lf 6936768500368374268044) (lf 123158724870216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794705) (lf 1130531061630828592) (lf 794705) (lf 794705)) (lf 69826975260727) (lf 1008900885470511148))) (node (node (node (lf 4899020805) (lf 136354475016259) (lf 4899020805) (lf 4899020805)) (node (lf 135802505322663) (lf 9298059828740921819182) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353181) (lf 114358605185036) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 7822230220957683957892) (lf 9371810766343270563868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1117010368217661504) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 8781541981979301953572) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1400995) (lf 9371909846634584522782) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 891797947900542990) (lf 114912455614661) (lf 114912455614661)) (lf 17114718383) (lf 774706001822973982)) (node (node (lf 97318524477583) (lf 17047683198) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 1130531062973005892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9372063017957968363734) (lf 1008901980485607470))))) (node (node (node (node (node (lf 286727) (lf 1135002771931029550) (lf 286727) (lf 286727)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 1130538759554515012) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372058511608756486326)) (node (node (lf 1006739467) (lf 1144037461594194016) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 9371900848231422787630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 7674521152677973508110) (lf 6510338079) (lf 6510338079)) (lf 3440927)) (node (node (lf 14429642899) (lf 9371900838335818137628) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 9371954901322555981888) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 7305703377987562766374) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 99517413499013) (lf 1144050655398182942) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 16845488142) (lf 128106595147913) (lf 128106595147913)) (lf 16040960177) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 954863182198366262) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 9371765739143089799212) (lf 12953460911) (lf 12953460911)) (node (lf 135804116066455) (lf 1130534362313244752) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 3154370575) (lf 8264852999531353325596) (lf 3154370575) (lf 3154370575)) (node (lf 499755) (lf 9298023803242437673012) (lf 499755) (lf 499755)) (node (lf 15101305041) (lf 8560081961807954444302) (lf 15101305041) (lf 15101305041)) (lf 3457327)) (node (node (lf 1515657) (lf 16644292638) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 9372081013107238862932) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 9076689888258703278118) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906513093) (lf 1130534358420930582) (lf 15906513093) (lf 15906513093)) (lf 16577880275) (lf 11678277678))) (node (node (node (lf 11074117765) (lf 136352327295040) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 8265105209906579554348) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 7674476113383164837896) (lf 2056413) (lf 2056413)) (lf 8523849825)) (node (node (lf 5435940873) (lf 8264916049926136627228) (lf 5435940873) (lf 5435940873)) (node (lf 1466523) (lf 8265006136212335362102) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 12684861581) (lf 9297942726354516951070) (lf 12684861581) (lf 12684861581)) (node (lf 97926681115941660810297348) (lf 16845438984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613)) (lf 711654507528044572)) (node (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747471) (lf 1130537658029604902) (lf 7449747471) (lf 7449747471)) (lf 139104664461525) (lf 17046986878))) (node (node (node (lf 11208302727) (lf 1008922875703066708) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 1116992774823395374) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 130851011411976) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 14295408787) (lf 9297969746852769595420) (lf 14295408787) (lf 14295408787)) (node (lf 8389107741) (lf 1144050657008795702) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 7674737329858134196246) (lf 15638241445) (lf 15638241445)) (lf 3539285)) (node (node (lf 1843359) (lf 9371810767442782191646) (lf 1843359) (lf 1843359)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (lf 16980484325) (lf 1008895937198424092)) (node (node (lf 8707709976289488437388) (lf 16644735060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1130538758212337712) (lf 15101206729) (lf 15101206729)) (lf 140204444672231) (lf 1135001672419401772)))) (node (node (node (node (lf 1138821) (lf 864790088998453300) (lf 1138821) (lf 1138821)) (node (lf 8781442908838841073806) (lf 9371729710346070769708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 16845946950) (lf 1761367) (lf 1761367)) (lf 136905708437736)) (node (node (lf 11476787339) (lf 138555109113923) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1117015864567922734) (lf 35737953558581) (lf 35737953558581)) (node (lf 1040479) (lf 6494001589552452780046) (lf 1040479) (lf 1040479)) (lf 3178789)) (node (node (lf 12282159239) (lf 1117015863359963164) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 1117010368754532424) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 9076590809066900946982) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 1026919682631049378) (lf 105564659515436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 936859236700815496) (lf 1130534357884059662) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906709713) (lf 900827138461597726))) (node (node (node (lf 2483101701) (lf 136351656992822) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 16846258284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054703804)) (node (node (lf 96217938911371) (lf 94568469331996) (lf 96217938911371) (lf 96217938911371)) (node (lf 417835) (lf 9298113875234985246772) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 9002839848374808018958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 221195) (lf 6641602572536254922782) (lf 221195) (lf 221195)) (node (lf 12953559217) (lf 1135043460572610656) (lf 12953559217) (lf 12953559217)) (node (lf 16712016103) (lf 107763951239216) (lf 16712016103) (lf 16712016103)) (lf 3375485)) (node (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 15906611397) (lf 792724804284579878) (lf 15906611397) (lf 15906611397)) (lf 68727329169461) (lf 13423370312))) (node (node (node (lf 1105927) (lf 1135014321366990912) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 9298167914032467279916) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 78074452492296) (lf 2056415) (lf 2056415)) (lf 211114689265728)) (node (node (lf 5436219405) (lf 6715398554930970476572) (lf 5436219405) (lf 5436219405)) (node (lf 2056347) (lf 8265042165009354391606) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 7674593214670058078230) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 1116991674238009374) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14295801989) (lf 639588114712608780) (lf 14295801989) (lf 14295801989)) (node (lf 16980484331) (lf 114362497499206) (lf 16980484331) (lf 16980484331)) (lf 774704902311346204)) (node (node (lf 90673421238059478307651596) (lf 117660629778496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322848423588385046542) (lf 891809493645049904) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9298276040563618513108) (lf 810742501865848876))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 7822284274044454305838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 7674485122781442850828) (lf 1843421) (lf 1843421)) (lf 3457297)) (node (node (lf 14295474325) (lf 9297978754052024352796) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 8265042170506912530496) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3473751)) (node (node (lf 123158188507292) (lf 8265096195010743402526) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (lf 7449960495) (lf 136349911375900)) (node (node (lf 61026184060943) (lf 16644751446) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1107986671322202139) (lf 14295916691) (lf 14295916691)) (lf 136905775440055) (lf 810743594935025710)))) (node (node (node (node (lf 1138823) (lf 1008905283517022260) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 1130533262130511942) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905708339384)) (node (node (lf 3020136461) (lf 1144052854756982908) (lf 3020136461) (lf 3020136461)) (node (lf 12953526455) (lf 1144050656471924782) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 91268994875406) (lf 17114603743) (lf 17114603743)) (lf 3326245)) (node (node (lf 7896026205551422750854) (lf 1144050655263965212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 1135043458961997896) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 8707745999584586399782) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 10403086356) (lf 1663051) (lf 1663051)) (lf 130857723298000) (lf 1008893184392585246))) (node (node (node (lf 2483200005) (lf 900825483422752832) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 8265042159511796252716) (lf 12148170899) (lf 12148170899)) (node (lf 761931) (lf 1130533264412213352) (lf 761931) (lf 761931)) (lf 8523800687)) (node (node (lf 95667109314694) (lf 109961632350236) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 8560181040999756775438) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 1269899) (lf 1116987276191432734) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 15638241481) (lf 9002947953457562779696) (lf 15638241481) (lf 15638241481)) (lf 3539325)) (node (node (lf 11745452171) (lf 16644472884) (lf 11745452171) (lf 11745452171)) (node (lf 990906280788394124) (lf 891803996086911014) (lf 990906280788394124) (lf 990906280788394124)) (lf 139104664576213) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 954873085252239432) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 9002803816279254106120) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 1225023082331226120) (lf 8264925057125391384604) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 8781397859094644441110) (lf 7047258149) (lf 7047258149)) (lf 3457353)) (node (node (lf 86441664369572064459407374) (lf 9297978755151535980574) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 130855172161606) (lf 139104127639725) (lf 139104127639725)) (lf 819744752848519196)) (node (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 11812429872) (lf 1712209) (lf 1712209)) (lf 9298262528114529304756) (lf 900827139401121836))) (node (node (node (lf 7305658333200028598407) (lf 136353803845699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669463) (lf 9298023799943902789678) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 7674638245168773726220) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 99516339626117) (lf 8265006121918684200988) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 1117009268706017344) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 9076626836764408348708) (lf 7449944167) (lf 7449944167)) (lf 3440987)) (node (node (lf 417827) (lf 8265105202209998159902) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1130500273023090702) (lf 57729259970569) (lf 57729259970569)) (lf 16040943791) (lf 10940039198)) (node (node (lf 91277957880799342247591950) (lf 138553498501216) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 64327135043605) (lf 13154607172) (lf 64327135043605) (lf 64327135043605)) (lf 140204310323415) (lf 954858789453594670)))) (node (node (node (node (lf 1204363) (lf 1135006073083625524) (lf 1204363) (lf 1204363)) (node (lf 4362477613) (lf 7084369473998944649260) (lf 4362477613) (lf 4362477613)) (node (lf 135804116164759) (lf 16846028880) (lf 135804116164759) (lf 135804116164759)) (lf 2072827)) (node (node (lf 11610988677) (lf 6346391615862070296604) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184565) (lf 9297978767246163886132) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587295) (lf 9076545759876487626766) (lf 17114587295) (lf 17114587295)) (lf 3457325)) (node (node (lf 1515671) (lf 100066161770526) (lf 1515671) (lf 1515671)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 108862791794726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342701)) (node (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027415693) (lf 1130512368188047382) (lf 14027415693) (lf 14027415693)) (lf 130857454665904) (lf 1144003926154002462))) (node (node (node (lf 10000343173) (lf 963877535526600768) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 8265096202707324796972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608356753915930) (lf 1130537662727225452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443678910)) (node (node (lf 1006739465) (lf 16644276252) (lf 1006739465) (lf 1006739465)) (node (lf 1564843) (lf 9372080995515052818484) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 114358739402766) (lf 1892547) (lf 1892547)) (lf 3375425)) (node (node (lf 10478164998020038606868) (lf 7084333437505344225310) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 1130511267736879112) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7674737348549831868472) (lf 16040960235) (lf 16040960235)) (lf 3473791)) (node (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298741900) (lf 1130531060959739942) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 139104933028021) (lf 2031811))) (node (node (node (lf 4764917767) (lf 1135017065582231619) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 9371756733043346669614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 108860778528776) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1220629) (lf 7084360458003596869660) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1117015865104793654) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 7674638250666331865110) (lf 7852564517) (lf 7852564517)) (lf 3539279)) (node (node (lf 1302685) (lf 7896071241543333707806) (lf 1302685) (lf 1302685)) (node (lf 963880284776317062) (lf 936833944040112140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 134154378182736) (lf 15906676909) (lf 15906676909)) (lf 900805692213452828)) (node (node (lf 8707709976289488486564) (lf 16644636744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 1062946279485440048) (lf 6510223433) (lf 6510223433)) (lf 69826975031351) (lf 1008900880973979692))) (node (node (node (lf 1188989884648439812) (lf 136354475827296) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968320663) (lf 9371846805035894243374) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 6124994650483552600078) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 1237015) (lf 9298059818845317169180) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 9298122889031309770816) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 114360215797796) (lf 7986864231) (lf 7986864231)) (lf 3375457)) (node (node (lf 1466531) (lf 1117015863494180894) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 1130512367651176462) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463) (lf 783715955963707422)) (node (node (lf 131403519221927) (lf 139654889193596) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726246480931749908) (lf 1062957274601717828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9372063017957968363702) (lf 1008913530592428078))))) (node (node (node (node (node (lf 548871) (lf 1144009971319988270) (lf 548871) (lf 548871)) (node (lf 131404458745999) (lf 8264925065921484406828) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 1130517868967493702) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775554793)) (node (node (lf 80396297311661228071944203) (lf 1144037459110920259) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653869361651826838) (lf 8265105211006091182126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 82472901722126) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 10671546503) (lf 8265105201110486532124) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 1135043458425126976) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 7674638259462424887334) (lf 6912794663) (lf 6912794663)) (lf 3539297)) (node (node (lf 125906229502117) (lf 9372080983420424912926) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 1130531059349127182) (lf 128107132035269) (lf 128107132035269)) (lf 16040927441) (lf 864780749256523806))) (node (node (node (lf 7158066364012550996100) (lf 963870381587324982) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953460909) (lf 7379562415175108132908) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951430) (lf 1130537660848177232) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566573)) (node (node (lf 253967) (lf 1116979579475705884) (lf 253967) (lf 253967)) (node (lf 1007677) (lf 9298059832039456702516) (lf 1007677) (lf 1007677)) (node (lf 123709958095056) (lf 8707655914397899292686) (lf 123709958095056) (lf 123709958095056)) (lf 3506479)) (node (node (lf 101165137297544) (lf 138549069316126) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806208975238779568176) (lf 1117015867252277334) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1621353597059760200) (lf 114360350015526) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 123156980039726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027366541) (lf 792723704772952100) (lf 14027366541) (lf 14027366541)) (lf 16577880243) (lf 13087653934))) (node (node (node (lf 13221601413) (lf 136352529645632) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 1117010366875484204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (lf 8523849793)) (node (node (lf 5436219407) (lf 9297933718055750565916) (lf 5436219407) (lf 5436219407)) (node (lf 2056371) (lf 1116998272918487094) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 6494001593950499291158) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 103914386137229) (lf 9371729702649489375262) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834821) (lf 1130531058946473992) (lf 14295834821) (lf 14295834821)) (node (lf 68726792429613) (lf 127556503011396) (lf 68726792429613) (lf 68726792429613)) (lf 10940022812)) (node (node (lf 59926672416781) (lf 139650191573046) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449698375) (lf 1130538757541249062) (lf 7449698375) (lf 7449698375)) (lf 139104664461493) (lf 17046683715))) (node (node (node (lf 13355786375) (lf 1008922871206674499) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 9297978763947629002798) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 134149546344456) (lf 6241820701) (lf 6241820701)) (lf 3358987)) (node (node (lf 117108525670547) (lf 9371756723147742019612) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 9372080996614564446262) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 8781541974282720559126) (lf 16443613413) (lf 16443613413)) (lf 3359063)) (node (node (lf 1581213) (lf 8265042151815214858270) (lf 1581213) (lf 1581213)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573) (lf 1008892084880957468)) (node (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 16845832248) (lf 5839167571) (lf 5839167571)) (lf 140204444672215) (lf 1144008874291871788)))) (node (node (node (node (lf 1204357) (lf 900827139937992756) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651726) (lf 6715425585324827770924) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 1044943973456347206) (lf 65426780905495) (lf 65426780905495)) (lf 1121531563521933496)) (node (node (lf 13624270987) (lf 138555109695612) (lf 13624270987) (lf 13624270987)) (node (lf 171527639580724) (lf 9298167915131978907694) (lf 171527639580724) (lf 171527639580724)) (node (lf 778271) (lf 7231871352502177021966) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 14429642887) (lf 9298167905236374257692) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 9371909869724328706120) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 7305793449980110340134) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 1130537656418992142) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906709681) (lf 954849988058832926))) (node (node (node (lf 4630585349) (lf 136351656206390) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 1116998272247398444) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553853078) (lf 16846274670) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548161054572732)) (node (node (lf 96217938911367) (lf 95667980976156) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 8265105214304626065460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 107761669537806) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 1286299) (lf 7084324430306089467934) (lf 1286299) (lf 1286299)) (node (lf 869299194305118384) (lf 1144050659827368032) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257865) (lf 7674737344151785357360) (lf 15638257865) (lf 15638257865)) (lf 3391869)) (node (node (lf 11745468587) (lf 105565196386356) (lf 11745468587) (lf 11745468587)) (node (lf 14832672909) (lf 1130500274633703462) (lf 14832672909) (lf 14832672909)) (lf 139104933028083) (lf 14362001475))) (node (node (node (lf 1006706695) (lf 1144019869408149568) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 9371954890327439704108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 90169080578056) (lf 1826971) (lf 1826971)) (lf 3187075)) (node (node (lf 5436219401) (lf 7084333436405832597532) (lf 5436219401) (lf 5436219401)) (node (lf 9224227824150015983770) (lf 1117002670965063734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 91269531746326) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 9371756724247253647390) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 698136016963354636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941739) (lf 8560226107782356140102) (lf 1941739) (lf 1941739)) (lf 783715955829489692)) (node (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879407054862) (lf 1130512369932877872) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9298276040563618513076) (lf 810742495423397932))) (node (node (node (lf 11208417415) (lf 1144030862041055299) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730988573316399126) (lf 7896071250339426730030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980386013) (lf 78074720927756) (lf 16980386013) (lf 16980386013)) (lf 3490065)) (node (node (lf 12147925125) (lf 9371765730346996776988) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 9298059838636526469184) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 7305703376888051138596) (lf 15369543845) (lf 15369543845)) (lf 3539287)) (node (node (lf 303139) (lf 1117009266424315934) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 1134992876326379548)) (node (node (lf 61026049810471) (lf 138552827412566) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 1107986671658254392) (lf 16309215443) (lf 16309215443)) (lf 136905775308983) (lf 819750800632234030)))) (node (node (node (node (lf 1204359) (lf 1008905279020490804) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 1116991675177533484) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038389123694614) (lf 1130534361642156102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905574121656)) (node (node (lf 10537246859) (lf 1144052852273938499) (lf 10537246859) (lf 10537246859)) (node (lf 136902151184567) (lf 9372080992216517935150) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321375) (lf 8560036925811680657422) (lf 15101321375) (lf 15101321375)) (lf 3162407)) (node (node (lf 1237141) (lf 9372080982320913285148) (lf 1237141) (lf 1237141)) (node (lf 17114341567) (lf 1144050658216755272) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 8781532975879558823974) (lf 16577781959) (lf 16577781959)) (lf 3195245)) (node (node (lf 30239724199943) (lf 16644407340) (lf 30239724199943) (lf 30239724199943)) (node (lf 1925323) (lf 16845537300) (lf 1925323) (lf 1925323)) (lf 130857723297968) (lf 136350381883422))) (node (node (node (lf 4630683653) (lf 900827140743299136) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 9298059827641410191404) (lf 16308936883) (lf 16308936883)) (node (lf 1007709) (lf 1130537662458789992) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 95668115988618) (lf 116558702215196) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548443) (lf 9371954894725486215220) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 8707754993589701623822) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 1286173) (lf 9297933719155262193694) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 16712016073) (lf 127555160834096) (lf 16712016073) (lf 16712016073)) (lf 3359103)) (node (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 1062963874826322060) (lf 1130512369261789222) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 139104664576181) (lf 15033172035))) (node (node (node (lf 1543626759) (lf 1008916280780783688) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759956) (lf 7084360467899201519662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 9002839845076273135624) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 1543675923) (lf 1116988375568859164) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 9298113876334496874550) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 9076545764274534137878) (lf 7315693637) (lf 7315693637)) (lf 3359055)) (node (node (lf 10671546511) (lf 9371765731446508404766) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 792718755963994124) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726061) (lf 134153707094086) (lf 15906726061) (lf 15906726061)) (lf 819740898585133084)) (node (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223433) (lf 16845766704) (lf 6510223433) (lf 6510223433)) (lf 9298276040562678857908) (lf 954857689941966892))) (node (node (node (lf 1122313) (lf 1135024762163740739) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 9371810776238875213870) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072797) (lf 96766418878476) (lf 2072797) (lf 2072797)) (lf 3391773)) (node (node (lf 117108525670533) (lf 1116998271173656604) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 9298113881832055013440) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 107763145932836) (lf 7986815079) (lf 7986815079)) (lf 3473755)) (node (node (lf 1351843) (lf 1117010365935960094) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 1130504671069667342) (lf 57729796874249) (lf 57729796874249)) (lf 17114718439) (lf 13087522846)) (node (node (lf 91277957943850287122169870) (lf 139653010145376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509879364) (lf 13154345028) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204310323383) (lf 954858784151855150)))) (node (node (node (node (lf 1335435) (lf 1135006070465912884) (lf 1335435) (lf 1335435)) (node (lf 1369129474381430828) (lf 7896026213243641315372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804653068487) (lf 1044949473161969744) (lf 135804653068487) (lf 135804653068487)) (lf 2089211)) (node (node (lf 11611119757) (lf 6420178592157042720796) (lf 11611119757) (lf 11611119757)) (node (lf 16711622837) (lf 7379562419573154644020) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 7305703364793423233038) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 1220745) (lf 105563719991326) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 1117015867118059604) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 8560181054193896308774) (lf 1908841) (lf 1908841)) (lf 3162479)) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 1130517865746268182) (lf 15906463941) (lf 15906463941)) (lf 129757943038128) (lf 1144001175226966046))) (node (node (node (lf 11074084997) (lf 1008911876090232867) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1117009267363840044) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (lf 1148555360443547838)) (node (node (lf 3288457229) (lf 138548935098396) (lf 3288457229) (lf 3288457229)) (node (lf 1564827) (lf 7379562420672666271798) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515)) (lf 3408193)) (node (node (lf 10478164998020038606860) (lf 7895990176750040891422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 108863999754296) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 59926672416811) (lf 117659958689846) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747531) (lf 1062940781927301158) (lf 7449747531) (lf 7449747531)) (lf 136905641205973) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 1135017070347386952) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 114358336749576) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 46732801187861) (lf 7896017197248293535772) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 9298167919530025418806) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 96767089967126) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 12953313437) (lf 8265006123018195828766) (lf 12953313437) (lf 12953313437)) (node (lf 1035937878814244998) (lf 10403020812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2072813) (lf 135253889826896) (lf 2072813) (lf 2072813)) (lf 900827138327379996)) (node (node (lf 8707655931444491223180) (lf 138551887888456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 1130533260654116912) (lf 15101206729) (lf 15101206729)) (lf 140204444672243) (lf 1008913530458210348))) (node (node (node (lf 13490004103) (lf 1135030262339436640) (lf 13490004103) (lf 13490004103)) (node (lf 7010591510958326464662) (lf 8265096203806836424750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 6493929531958414721038) (lf 6510338135) (lf 6510338135)) (lf 3522845)) (node (node (lf 47832447049751) (lf 9371846795140289593372) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 9371909865326282195008) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 127554355527716) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 1351717) (lf 9298167906335885885470) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 936833944174329870) (lf 110514274869385) (lf 110514274869385)) (lf 1144045712696983726) (lf 783713201077731358)) (node (node (lf 131404458762415) (lf 6641611587432091074604) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704470204565) (lf 1130533261996294212) (lf 134704470204565) (lf 134704470204565)) (lf 9372063017957968232630) (lf 136351120121902))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819754092724666420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010555477762724118670) (lf 1116988376642601004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002017000365523092) (lf 13288824902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775554745)) (node (node (lf 9597722763) (lf 1144037463741677664) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1117010367009701934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 6493992582353198022670) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 12282224791) (lf 1117010365801742364) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 1144050657679884352) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 96768163708966) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 125905692565637) (lf 95669054717996) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 1062934733740933134) (lf 128106595131529) (lf 128106595131529)) (lf 16040927409) (lf 864777994370547742))) (node (node (node (lf 1089541) (lf 1008906383028650038) (lf 1089541) (lf 1089541)) (node (lf 105564995961004) (lf 7822284272944942678060) (lf 105564995961004) (lf 105564995961004)) (node (lf 999917328870719638) (lf 16846225512) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852565098911132447113276)) (node (node (lf 385039) (lf 9297870667660967264284) (lf 385039) (lf 385039)) (node (lf 516139) (lf 9371846808334429126708) (lf 516139) (lf 516139)) (node (lf 827459) (lf 9002803819577788989454) (lf 827459) (lf 827459)) (lf 3522863)) (node (node (lf 237595) (lf 139648580960286) (lf 237595) (lf 237595)) (node (lf 12953575609) (lf 9371954913417183887446) (lf 12953575609) (lf 12953575609)) (node (lf 197919140266056) (lf 127554489745446) (lf 197919140266056) (lf 197919140266056)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 16644423726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771213) (lf 11007123492) (lf 14832771213) (lf 14832771213)) (lf 9224480056519836713138) (lf 12886237248))) (node (node (node (lf 11074183301) (lf 1135012670153392192) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025196665124454420) (lf 9371909854331165917228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827027) (lf 6493893499862860808200) (lf 1827027) (lf 1827027)) (lf 8523620417)) (node (node (lf 3288440841) (lf 9371720694350722990108) (lf 3288440841) (lf 3288440841)) (node (lf 1400987) (lf 9298023804341949300790) (lf 1400987) (lf 1400987)) (node (lf 1597603) (lf 7231871356900223533078) (lf 1597603) (lf 1597603)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 7084360459103108497438) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369576645) (lf 1130534357481406472) (lf 15369576645) (lf 15369576645)) (node (lf 13429788191944845590572) (lf 129755526299716) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 13087506460)) (node (node (lf 59926403915789) (lf 109964048269376) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449665551) (lf 882802294390292528) (lf 7449665551) (lf 7449665551)) (lf 139104664330421) (lf 17047249022))) (node (node (node (lf 10134610055) (lf 136353669611587) (lf 10134610055) (lf 10134610055)) (node (lf 30239992635415) (lf 9371765740242601426990) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 135249057988616) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 117110136283283) (lf 7896026204447548293148) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 9076689879462610255894) (lf 15906676901) (lf 15906676901)) (lf 3408215)) (node (node (lf 1843357) (lf 9298059819944828796958) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 1130537656284774412) (lf 40136939708425) (lf 40136939708425)) (lf 16980484269) (lf 1008913529384468508)) (node (node (lf 26941189316623) (lf 139652204838996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1130531062167699512) (lf 14430150867) (lf 14430150867)) (lf 140204444672183) (lf 1144008871808360492)))) (node (node (node (node (lf 1335429) (lf 954862082686738484) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 7084360466799689891884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672326) (lf 1130531063107223622) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 136905708437688)) (node (node (lf 7453250302387237781643) (lf 139654621061246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639157) (lf 9371954891426951331886) (lf 12416639157) (lf 12416639157)) (node (lf 8523603999) (lf 7305658328797149446158) (lf 8523603999) (lf 8523603999)) (lf 3227941)) (node (node (lf 14429905047) (lf 9371954881531346681884) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 1117015866312753224) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 107763280150566) (lf 16577847527) (lf 16577847527)) (lf 3228009)) (node (node (lf 1026919682161262724) (lf 116559775957036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747592) (lf 1130538755930636302) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906513073) (lf 963857187447791646))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 7717969971) (lf 9298023798844391161900) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 16846323828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548160517701820)) (node (node (lf 783713206178758790) (lf 100066027552796) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 9371909858729212428340) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 7674737325460087685134) (lf 1925349) (lf 1925349)) (lf 3178809)) (node (node (lf 1302683) (lf 7895981169550786134046) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 9372081019704308629600) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 108863462883376) (lf 136904835915977) (lf 136904835915977)) (lf 3416479)) (node (node (lf 11611234443) (lf 109963242962996) (lf 11611234443) (lf 11611234443)) (node (lf 15906414733) (lf 1130504672680280102) (lf 15906414733) (lf 15906414733)) (lf 136905641320661) (lf 14362894422))) (node (node (node (lf 1543577607) (lf 1144019866924638272) (lf 1543577607) (lf 1543577607)) (node (lf 134702322458773) (lf 1135043457082949676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 7674638242969750470664) (lf 1728715) (lf 1728715)) (lf 3260675)) (node (node (lf 1225005487863463944) (lf 7822203199355556839452) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1548349) (lf 9298059833138968330294) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 8560036930209727168534) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 7084369466302363254814) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 639588121155059724) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 127556637229126) (lf 15906726061) (lf 15906726061)) (lf 783712101566103580)) (node (node (lf 95119232770189) (lf 16644571200) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879407022094) (lf 936845489918836784) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 9298276040563618382004) (lf 819749701120606252))) (node (node (node (lf 13355901063) (lf 1008923970718318659) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 8265006131814288850990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 6051198665889813790732) (lf 1810645) (lf 1810645)) (lf 3522833)) (node (node (lf 14295408773) (lf 7379562406379015110684) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 9371846814931498893376) (lf 12685058205) (lf 12685058205)) (node (lf 9003074085041038983332) (lf 96768029491236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067)) (node (node (lf 319523) (lf 9298113863140357341214) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 792711602964226062) (lf 57729796874309) (lf 57729796874309)) (lf 13503584176538450182190) (lf 1144003926019784732)) (node (node (lf 61026049777679) (lf 139652339056726) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1130512371275055172) (lf 14430134419) (lf 14430134419)) (lf 140204310421719) (lf 864786790463569966)))) (node (node (node (node (lf 1335431) (lf 136351522775092) (lf 1335431) (lf 1335431)) (node (lf 3288719405) (lf 9297969755648862617644) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (lf 1024123)) (node (node (lf 11610988683) (lf 1144052856904466556) (lf 11610988683) (lf 11610988683)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 8707610878401625505806) (lf 17114587351) (lf 17114587351)) (lf 3375405)) (node (node (lf 10134659209) (lf 94568603549726) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 9076680881059448520742) (lf 16577781927) (lf 16577781927)) (lf 3244397)) (node (node (lf 10847144907794593103878) (lf 138550008840236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663115) (lf 747682760361295894) (lf 1663115) (lf 1663115)) (lf 1071986469257216176) (lf 136350045593630))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 9371846803936382615596) (lf 12282388627) (lf 12282388627)) (node (lf 1007711) (lf 1130538761970434152) (lf 1007711) (lf 1007711)) (lf 140204310388927)) (node (node (lf 95668115988614) (lf 117658213859356) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056381) (lf 1135043457619820596) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 8781541969884674048014) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 10478020865789331144716) (lf 9371720695450234617886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 1130484879457419272) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 134152230699056) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707)) (node (node (lf 8633859947400709554314) (lf 139650057355316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298791052) (lf 1130517866820010022) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139104933028069) (lf 15033983072))) (node (node (node (lf 2617368583) (lf 136352864206915) (lf 2617368583) (lf 2617368583)) (node (lf 9002839869819446395028) (lf 8264952088618760306734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131)) (lf 3482023)) (node (node (lf 12013723795) (lf 9297942725255005323292) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 7231916392896497319958) (lf 7315693605) (lf 7315693605)) (lf 3408207)) (node (node (lf 14966579343) (lf 7379562407478526738462) (lf 14966579343) (lf 14966579343)) (node (lf 118210990497927) (lf 1130500272888872972) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 127557308317776) (lf 16980484325) (lf 16980484325)) (lf 864780749122306076)) (node (node (lf 130303739076749) (lf 117661166649416) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 1044931880975925296) (lf 663625) (lf 663625)) (lf 2023543) (lf 954857684640227372))) (node (node (node (lf 4899020807) (lf 136354475565152) (lf 4899020807) (lf 4899020807)) (node (lf 135801968418967) (lf 8265042160611307880494) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810589) (lf 9002839847275296391180) (lf 1810589) (lf 1810589)) (lf 3440925)) (node (node (lf 117110136348821) (lf 9298023790048298139676) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 8265105220901695832128) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 108862657576996) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 1368227) (lf 9298122870339612098590) (lf 1368227) (lf 1368227)) (node (lf 12101424440460528091144) (lf 891790796242771982) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16040911023) (lf 774708756708950046)) (node (node (lf 91277957943850287122137102) (lf 16913465468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 16845930564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310192311) (lf 963865983540813870)))) (node (node (node (node (lf 1597579) (lf 1144013269854871604) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 8264961094718503436332) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 1130533262801600592) (lf 122609976533143) (lf 122609976533143)) (lf 2056435)) (node (node (lf 774704907278172292) (lf 6641539521041959993372) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348688) (lf 7674638246268285353998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359023)) (node (node (lf 1515669) (lf 109961766567966) (lf 1515669) (lf 1515669)) (node (lf 17114325167) (lf 1135043459767304276) (lf 17114325167) (lf 17114325167)) (node (lf 1621353597059760200) (lf 8707755006783841157158) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 105564793733166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 16845553686) (lf 13624713357) (lf 13624713357)) (lf 16577896691) (lf 11544059948))) (node (node (node (lf 13221568645) (lf 1008911880586788928) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 9298113870836938735660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (lf 1148555359906676926)) (node (node (lf 5435940877) (lf 139648446742556) (lf 5435940877) (lf 5435940877)) (node (lf 2056383) (lf 7822284278442500816950) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 85837127663780156267462668) (lf 8264925058224903012382) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 10402988040) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787)) (lf 3244417)) (node (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747527) (lf 1130533259983028262) (lf 7449747527) (lf 7449747527)) (lf 136905641205941) (lf 16912449603))) (node (node (node (lf 9597689991) (lf 1144024269602144328) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 7896026214343152943150) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 127552476479496) (lf 8389402717) (lf 8389402717)) (lf 3211529)) (node (node (lf 10182981059645083369476) (lf 8264952078723155656732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094009373) (lf 9371954895824997842998) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 8560081966206000955414) (lf 16443580645) (lf 16443580645)) (lf 3391829)) (node (node (lf 15100797085) (lf 1116998271307874334) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575395639430) (lf 16845471756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 130857453863016) (lf 16980484269) (lf 16980484269)) (lf 954848888547205148)) (node (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712329) (lf 1071953478740197424) (lf 1712329) (lf 1712329)) (lf 136905775538391) (lf 136350985904172))) (node (node (node (lf 13490004101) (lf 1135030259721961539) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925158) (lf 1117009267498057774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 7231799294908138962958) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 10671546515) (lf 1117009266290098204) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 1117015865775882304) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 130852890460196) (lf 7449927719) (lf 7449927719)) (lf 3473761)) (node (node (lf 10773348923200854310916) (lf 9371954882630858309662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035271) (lf 1130517865209397262) (lf 128107132035271) (lf 128107132035271)) (lf 16040960233) (lf 810737553727979550)) (node (node (lf 131403519221903) (lf 6715398563727063498796) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364932) (lf 1130534361507938372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934) (lf 136351119335470))))))
set_option maxRecDepth 524288 in
private def p22695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106e0fc8cde870b10640288053009a1c1c6478693018e014402984190e0e340c00083851a190e4e19b8175009200921c2c05100a6013464781ff1a4207940aa825d00ee012c058801b02260e142108d230b1e347c00185911a390e1612e804b00a2014c0268c8f02aa02c400d811300160e4c0ff8d2103ca2ed45d98077070a34745c5841b1a46000c1d18d1e97170e8422c4385866e0e1427083a117130d3448fc3e708b11c1e12e804b02ee067c20c80c700a601343838c9d03ca013402981fb196e05dc12e807700a6013402581a50a2e143465c8cb30006163c65a470783f2106420fc0c700a634ba20cc00104ba0324028804d00961c1c0d384190d26324220cc25d034e1a4c6468b6d16d60de419c835b083e10641d0839908b11c1e3838001018e03240288d2503ca01dc028804d0096247c5c48c8d06f201dc028804d00960dfc6dd8c950a22145464c8c9b0006163c64b4b8983ca0974025815503fe02c41c9837f1b2e006c089841f084610645c483a3074211645e08bbb178a000c5df4b899a2a344468b80030b1e344a48fc3391a022eac6458bad06f2055405883931b760d6c00584ad083e10641a6846f08b11c1e12e804b1b8d1766393871c89f72e2c5c48458800b0de46dd400389f6001400184cd0a721494385864d0e0e1c7425585d90add1b2e37c86ca8003000412e804f00a2014c025891f199a332466fc177033d333612e8001123e013c028804b034e3332651c58919a5247e48f869319051a36394868c9907014c0268cb0923f012c0d38051009a324c349c15501690dfe1bf86538a1636ea27ac6530d25023e099808e872702340584001867e097406380c9009e0144029804d00ea012c1c9800109ea26340aa8109123e32bc63ec33906b5263664181f91995247e0aa8d09192113d627a8cda8003056c0638077009e0144029804d0096000448f8221131a024c459491f89ea36fa000c33f00ee013c0288053009a01d4025891f000234246854001867e01dc0288053009a01d4025815502123424647833906fe0d7c64a84f10001247e0638077009e0144029804d009631f427ac155021232746d78c8a872713d419f80c701920244026804b072611ac1f083b3072e02c465d4393867e097403b805100a60134025816b08ee328c66f816b08ee0cfc03b804f00a601341ef858f077227644e3891f0726358c23f8ce09a17332463d837f03fe333c6d68cd2994705ac23b812d009e0144029804b1a62328c6df8115028e0abc1598d2f1a1636ee19c835c994705ac027805100a601346518c7d99b233146dd8c7c994711dc096833f00a2014c0268075009604540a382af05660adc6848d030412144423b812d00960ce41bf835f083e108c20c8459072e02c46514dbf99b20ce46e04d0b8a2214641044d0982ee3422682c3391b7d337e1d98397016232bc6e38c9089eb058404880770192031c27a8053009e088c66f8d3100960c4412e80511a0a012c0298051009e09740b482231a16372417583df1466372e3218a349b93088c6dc4b719b2e2dc266fc053009e088c188825d00a2012c66f8d0585ce06b40ec81751a0a0cb2684c1a50a1a14641c64d058236342266fc05304460974028804b19be34b46828dc78a3237160bb81a499bf012c0298051009e01341118dc505660adc6e38cd9198a31f419c85190406337c1ae4dc78096097418883df146e15e4106863f0162125c00d81129b8b012c0298051009e09741118d0b1b730c441964d0b82361e7c684ccd91b46331233fcdb90cfd33861e58ca98cae1a1227ac161018e032403b809302ca22cc025804d00a60144027822309ea31f464f8c9d19160ce467044f58096014c028804f04ba088c058801b003a32a46828cc51a06044c1bf84231a1213d46854ca98096014c12e822307be368c6964ca39952328a670c37f0a320d7c6518423195313d46544cdf99c20dfc6d68cde9b87187431f44f589ea000263fc1f918fd370666c8cc51b7f14641ae4dbd8a2e06926ddc37f0406337c6d68ce08dab1b546dcc7370df503d607a80e5004903be07180ef004936de0d6820c9b6b0f2c32ec6d50cba1bec24f4db388de10026d8c33906bd36be19c851906bd069e0bb8519034d36b627980008e3f1cdc36a46718e3e19c238bc7230e2d36ae2cf85ca9b5311ac1d9473f8e461cfa6d3c46d05e2369630d862e8d931ca43644da38a3206926d0c6fb0dcb1cdc37246d98cda1bf232bc6570db11a6639786988cab195437446918d961be43484d9f85ce362a6cec6ab0e4a19da31dc61d0c750006002800109a20d046cdc5251b331b24394870c9b2f04bc09980b09b2b06b41044d93895a17ea6c8cd690e61363e28785fa9b1b05e40bd82cc9b1706b40ef4d89856608226c3c05f0102002c0584d7985f635e26c2c6570cd6034233ac6bd0cdb1cbc33a46598cb219b26c1c33b067a11626c0c3e5082535fe1188d7d835a0bb41664d7b824e119c09d4d79845609aa6bbc4e9069935d634586c58e4e1a5205ac0b5002602da32dc65b0d891a9e32d86a68e7707d439d86a38e421a8a34fc7370d3d35ce1f384028e5b1cbc3964d718d7635be39b867e9adb1cf4343c7030d0d1cd639b87349ad70bb40ed4d698cb219ea6b3c127012604f46b2c0d10cd319d439786689ac704a424182ff029d) (q (ReplayFast.packedGroup 6 0x1b4a335c7210cd51aae39286aa8ccb1cbc332464f8e5e193a35ac7370d69021639b808489571c24255443b8dee10ea377c6f308751ade37a843a8d6b1bbc21d46658de210ea156c6b70559193e35a82ac810b199404240078c9e001a328c651000d34a6288835899af017466b425b8672096a0c8c1750321320630f8c808e3b04bc38e43a18c360e82693c48d0d19069e0ba81a6811701a404540d9826203622d3c61f0b4d06de0bc81b68c73187431c463d8c3a18f20d0c1770341051e0968146831f05d40c7418b82ea062a0c6c1750319150631085408c5b186c316462b8c3618aa314c61b0c5108ee0bd823a831305d40c44159825e056213dc06d04f51ac618d86b08c7f187431f4d2385820aec13f41e38b3e180a0ccc4f902de2e240cc41dd83ba0acc0f14d218036027a68fc5111b75347618b8d7e8cf719ec15687030d6d2e2e0b7820103d22e2a5cbc16f03d22e5a68bc49700ed2e265c4852484f705dc13d8dbc834b05dc0d246df8e5e1b7a68ac02d00f5344e0a4816a86870cbc1a14d0382de13e46814cb382ee32ca216c16f08591ba621d86e90e4a1bca659c26f1965344627c8cd29a1b01ac6d8466389a213cc29141a58a2e0692300c0711b5d10763008662882f107420b472988de100a38ac7290e29140e13186950a051ace39b86b30559334e0b78cd29a1705dc65944098bda0a0a202c405087e1022684c5ed08550d3619b834c9a0f00e40404d05870e3392681c2610331140e0b785029a0318cc0f489aa99cf14e42a4465f8cbe01ea1d6c3ad073e116220bc41708b109e62ee84c884eb09d413c82cc86f7142c1bd8ce589c214da66fc0870165073602081410112073404f4bab82de0144281c5031755069613881a499b719b43404cd9828a03e266bc16f0a0a066266ac43b0de21cbc37e849e99a7079c0cb4cc983ca02e20eac1d5039a0b32368c6d11992147a668c4490761333e2668524999b143c3018ccb897e15f2664c6f90e2110b60f48196885710ac223842c998f01c46824cc587ce10a265cc59f09d21322646c3371aed0d4e280840d06a5198664680530e2201ec142c6f90cc10a0e14182b9050900ce0b68032996b172c11a85ce86bb18f42be435986720d6212dc06b06b9095e12d82b104ad32ce0388da2995f042424c84289947326c55182e1141d326e16b82d105a6285a64bcc971933192432389fa992f27cc32289f4992b110c21e831b0c79324e2f380b6992305d402181888bab029405389188b9f175425885ce991f0f7423583ba8d371c8434d4c8d89ee1492645c1ab03e9064627681908e27021c04f46b9862e09f2300c6b90e2517f62fe84b90c0118be188862e8d5b1c943564c838bf617e413d842699030fa42d34c7f810e02c263dc179035e00925d5c26303312e6600b84c88e4708c416646a98e461aa25cbc5231717065c5c4c6c50e15001600a8004931b06b410346e18e4a1b82393c4c90c3e168c22c4341865e0d02367c7270d9d05fe0b6817e8d5f0cbc268836f068100ce11f84d30066060234ac28d0d2a1c9c35745c78b8e18b238ec1090932056231fc49b064218fa383c46f068a0eca358c61d092e17dc31e46938c7609c4107468d82520c2405481508c9b14d41ef859c8c83170c2d984c88c5f06b410f820c8847187418a863e883f104c20cc6550d050e8623a862e86ff186c316862f0b3e1394264435f844616521adc175007a13ac126818e833f01bc0cf41f98c3a177431e84470b4d068e39a86fa833f0ce4211851506bd01de18f8002809f134c0bf404b82ee09bc0d240018002013c03b8053018e33640258ce501921624671404b8002013c03b80530096014466480c719b2013464081f9083615a40bb81a3033e145c6738633016e27e414b8612816f0c6c31d40778002031c064804f00a20134025807719b6332c4c6852680ef0004063804f00a2107c6628ca300a2107c000804f0096013463d837f199e2e645cb833900ee02dc0598157001602343208cc706f20e846dd835b08b212b420c407780a2107c000804f00960dfc66784f3018e331403b81e50c82331c1bc858f1b76334428a8539099a3354294870b0c9a1c74319856e8c8301dc6d645278a3210860bb81a2883f012c0bb85190346107c0fc8001009e0134642441f8002031c0278cdc82ab12740b54001800201440298d1b00020554641441b82ee14340d1420189e6149a0aac04b02aa106c0fc80b68117022c10080ae8837000420f4005803602c2000c005019201440008d24870b08e416641ff88de0eda000c005009a0144649804b070a1a4c0ff837f000a0ce4000807700a2106c1ad83791a52349c6d68d0e8837012c1bf811b0846043c30989c0870b001406380511a0d097634686b0834f0bc417a8190800b146419c804b06be1464087817700960692001c61d0c81000612e80c70192013c0288053009a012c00083850006320466c841b1991000e12e804f00a20134025800319b6332c4c681a680070ce412e804f00a201340258005198e2e5c6628c7b17320de41ad83a11b7612b4288851519a633542c78cd1000602dc0598157001602345c4441987ce0d32001c051009e012c1bf8ccf00ee07940014005809e01340258519034e001463f8cd6870b097406380c900a2014c026804b08320e146578d2d1a32) (ReplayFast.packedGroup 6 0x334c5ef4b93825a04cc5c94cd398520efc1d48bce984330a40668cd307523082669cc2917e200b43318cc989a21c34364834097e30ea41d78bf0982300b41d78bc6980f13441a04bfb8b0230a25edc581179d2e9e0218ba6977b03e40924bb381f604920e9c04703a52ea602481d2974f139c0eb818c9727158404f41d383a635b25adc74d01261f2226dc03709b61b345a8c4f502fd263e22b812d088a04cc04f80450761262612584028a4f123c0a8441d889a0af46e142b580e2149a0ecc2990659037e13e82611339001e00380de83831794212405d96ba01745e980c7167d01765e9802900be2d445ae403b814e24f2014c05d16b60e8c15a82c700522ea401e81d917a62e9c01d8b9308a6111401d8401007a10740e08b5c883b0ad409682c3131e22ac06e841d13112e9e01e8ba697532d6c01483df01012e1e14b810f0bda0a025adcb5b17a6365c5c380c516992e1e5c38b5b96b62f4c05e8d9716f92e1e0658bd289f7365c27d4b798b5a169a5b1c5ad0c592d565f98367180d2d4605e8b80966b0dcc5f9402997a62cfc0638b5c800300a40004719866e0ce41c646cb885236c2282c5b90c590e4e3cf80930e8901765e9805d0726111401f8b86883b048c128439387262d746cb80bd16690e4e0638e3881732de405c8bb2840704cc09780b9840602e20e2c7190d960d02000c41d0001017615a82c703be115c0988445026601745ed8b55038a2e940e385050771071622b8131088a04cc1c983b880bb01745b181c5026604c40e18b5107262ea25b1cb63175311145c3c45707712d8e15a82c703be04c40998505866e1e7c012405d856a0b1c0ef813102662d8c02e802502ea2ea40e0879e80bb0ad416381df1c762ef45b18133025e0cdc19c8bfb182200c4282805d19922ea40e084dd02fe2e1c3454cc9896606325c3c6c519a605bc6648b869c77115c0988445026605dc0128337077138e6099812f018202c45a645c788e20bc42e34e378a9a15642644e35867a0ce42134e3385ee11e470d8da51c6316b471446bf8d5a1afa29ec6210a7a1162717c17902ee081a716c4810c32049c23086649c570f9c2004e298aae152c26445c58b6a17142644e2788fa120457e4e2587220e2c2858db09c4715741dc4e2188c23872337c66f0e09387e04c81469c3b0b7c049813c9c370bdc3164df588f237d270cc0e904ad385e18f820f8bca125c31e420b841e0aec1054e158af23842709c0eb0801348e69182089c230c7c6e14e0f8ada07d2706c46d1b491cee2b6873b0c69382e2d582449c130fbc06c4e0785d63692702c43f0851054e247830d0bb6054a701c4970845380604881c89adb139c0c646a783ea1a9c1e6415381fa18d46b681529bff37e40fa418b89ce062a6fec5e70c7937ee30c8617162d37e634386a49bef1a7c0fa4df585ee36926f9c57919251ae62dd862c8ca3066c35c44ab8ca212aa6f8c55b0a9e13226f3c2f51bcd37be22483b69bdb113c1db4deb81e2100a6f4c6ad0d05379e2368dda9bcb15e418f820900d208326f1c3eb01b11b8e33e86e29bc303a412a4ddf87ce109a6eec0690049376e2af8da49bb314541ac4dd799b604ea6eac2bb03b5374e37083f49ba30c441064dcf84561aca09fc0dd027d1a9e35386da84bb13ac0c54189808e0622120c6570795060601e818c80f70604120825c8003000403d4dcd8642126c31e4dc780d6347a26cc3f309b1370632b86b69b7f010c0c64dbb89da36ea6d7c0471b5d33660208cd8809701b4025424f808e13ac127818e9b7b1b9c2074dbb80920d320f7c1ef0e0510b627f842c9b5f138c6d6c24b031d0606120818089b713741a0418189b606026d1c0f104a935fe1ca8540851b08c4140425d84ba0a326bcc6e10ddd35de275818e9acf08c418b82809ac70bb46c54d2d89c6063268ecdc50842063c68e818c9a2313b40c74cfd8576077a676c4ed0319194e0328652937b01941c1808087770a24141826113790ed61da84410775322638686c90d5d015e02b8c88878308c4128405780ae0f0467d4b8b8472320202bc05719fa33b40628cfa83f706d4264405780ae018c67d81fb1b5e2e2a681c70d0a3d33f602b80631b5d1cde29f8089036d015e6448cfb07821cdc02b838319ed33e624a84a480af015c6444cf186360b3202bc05719f133ae236862880af33ac02b8c88998714446d8405980b2340a0ccc6b50ce5015e09180570e6e0df41b08cfd19e2066413081191985066667a84d103311496267852489b313641a147378e6e322467cccfb078233da65cc4470949320e200844f07652e5e344843a97170f0c1e08cf88e6f019463e472f89360562392c49309491c861cb808e8e13015c688470389f205ba380c4d10a451be630a859f0c2514a626785288ce3111c20141fb83f6144c21040078ce2001a37bc517190519861b686608d270c6c34946f585be359a379c4f9172d1b1e27c8b8a8a0701442814353866e32e20b6c33106a5013e0b6804e8b8f186c2e3413b824e04ea0a5c1290295054609481508c4f185c313418182da060209ec127027904fe093813e826f049c09b4139824e04e20cbc28b1af1054e0948152829f04a40a7414d825205320b7c16f032d18d630c86348d131b1c344467d8d8e19f2337c6c70cdd1bc638187008ca31be432846d38e42))) (q (ReplayFast.packedGroup 6 0xbb44f885350c2618542f185dd0b7e05ac09680e90f6e3aac2b886371b1a1322755c12d05da18747558d8d1b8637c426484491bc13aae17682b9057609440ba8df1099216542a081d10882051a752cd6f1ca13a4e05084fa91d336044744e5d9cba27c2350c2d7046a167c16682550352036c0fa86a10cda3a4a72ec32105ae14d4743863f0c2a15c42ba85a90b7e397417682ef0fb21d9c2338d810cfa1ccc3138543044e19323b3c63f0ae21d9c3b186609cbb37342f2863f0aea0c8474385bf0ae2075c6d88535093604bc30e8d8d1cba0d4c0ac8e7782320e320a0c2ed039e050272ec63f0aea15c433081d71cb917d67528eab02d63a7c18d82310c3a04b417780e9059a09440d4817d1cce175418d82d7151625ec7268a491bfe1a042b486991b8602dc0e4843d089217d42f883df1cee02441db4eab9d4a3a7c754c16b1d4f0bb418d82310c3a04b407481ef059a09440c281cf028e11cc2e584b90be209fc140842180da1082752c23116d60c6c08382810bea13ec034842092173934524890b1cf339e43404ea38b960952750ce671516292448582fd1bef06ac6fb8d809d3f14d42f386129cd7254424689511cd6054274ec43d028d3a6e6ca8517131d3a3e74789f09d3311bc7214e97868a0ed26f5cdeb12613a3e4fa8e7d13623a5c34885e30af2107c68b831f1d0e14d430e86150b7e3a642c78e45066e07ec2a68e3703ae3a3a74cc3df0b253a5e2bc853507be166a74ac6910bc615e4649831f035a263a749cd7b12153a4604884da858f0d1c72241fb85820acc16381fa9d1f00740bb80b1042102ae05580249d1b08d42d34e8b84a60954023818c8fb31f643ee84c89d1316fc30a4e87846a16c40fc4d178bca345a742c2330049041624d810502b13a0e24d8e829afb0bb46be8d8d046a1322741c11502b137fe69383091bfd37de6fb867284cf07c4133814a9d0319cc73fcd6f02a139f673789b09cf711dc0a34e798cda360273bc87710f638da71ec5f51c7939d67228009007e36c41c74e738c7e05aa738c21b132539be14e89f0931f0824731820c88af111422b898f076d39b618f861d0bea17c40fdcd8d03f60b32735c0a512a139a617f82fb12a1399e10c821b140939960218d2c9cbf0bf472f4deb85fe37aa731c0691b89398629a859a9cbf0bec5304e5d803e02ca6dbc31f1b6d396e11a82cc9cb30cdc19c83889caf028c0a84e5581fa052a729c4b1095a17fa728c9a51a4e2482727c6bb1ade3932124c2ed049139365458d2712f5392e05387fa9c9335c41924e47843226922d1c5a3099139161c8838900ca36c2721c34507613906052848d02a109260ed82490599000e2b4849b0642000a71fc0f7028d38f62f884c89c770fa41ff4e39836235fa711c48902a1386e17f81509c1b11dc7064e1385e602740ef4e0d85e6027408f81469bd702940a84de1836215026eec0fd0912053a6c4c0f1080936062338e1c99db0d142024cd3899230a4644c19d04fd30a62f085eb099130860748146828305041284c1d8a6a184a608c0e905de051a5fdc15b12fd2fc62b9857709912e261888b8897bf11f46c04bdb87ce384a59ac4751c4507be1778de0825701440f7408582560212381c2f11669136e171870289b3019426d416d806a136202dc05b02d92f5e0248cec979f0bac7064bcb88f2386a0c8c04903212f1e2f085eb1c6d2e96249831b0c792e6623583e109492e4e169821b06492d7e2328e1c96bb1704201441f8af218fa041cb5f16ba1162017c41f029d001e041802f000d2e261118d8906592df621e844716e317046f54b6b820e0c6413e4b358b7618aa397c209041a021c6ee470388ce04f2379c56103bd1b362f2860e8d5f11cc70945678ace0e82348c31f0af218ea13cc5e304f11986190849b0c7e18f42ba827889f70c84397425f85560bec12f832487570bec10a81ab064a0ab412fc25f03e10e761ce83ab08b1134e01584d30cc11376028870289b70e046834203934e08644e74053826204cc029416f971205ba02ec0a50f1501360268b3f040601721d4c4dd09b5080e6148b93001200e4014404d985201741d4804d00ba2f4c27d8203025e197e0348c7e89f70b1c15e812f041202d4101c0cd0d21075e00c8b98809b01342bf8c28809f03045c0404d9852017402683af166a013a029c17500860092026c04d009f01745eb8c29019a0ea460e404d80ba013c029804f009a017461481d700d60ea435741d7809e075c1018bfb1b2e1a42101cbdb1851075e10184d117a6365c0608b6b03ae01443794203809a080c03884fa840701c4101865e8d5f2f3c348c0c116f9197e5c080c117a513ee16382bd1b2e083415a41d788ae1134222845309f5013e0278009019a030c5b840b989f2148a027c0b900ba30a40968133019a027c02786910d5d02e602e8c29019a3042026c05d17be2e94026802d019a014e5f88c28809b30a40968133009a03341d4809f00a606e40eb86cd191233ea029cc0717e101366148009009a1b2460380cd17e1013632f8133025e014c028804d01712e966108bca8d5f0ea41d78bcf0d5e2f1a027cc290372075c0278ba4984330a46088c29025a04cc61083a9013e0ebc5e781b903ae2f1c3578ba50d9a322627a804e984301145e384f718520ea45e78c890e012f7e02e8c211796) (q (ReplayFast.packedGroup 6 0x184272ac091026d394666d822c85470a8c1924e4f8a9a35fa726c5c101e2095a725c5d70ad218d270fc535071d38462f38c950c5938062b48c929bef16ec5e5407780ee27c46f5c5bb1b0b0bc465bc4750c592dde4f889658abe1c0a03bc07713e5198631f85710cc124c605285449217157c6fa48e982b625f221bcd6f0146097c21b815086ff360c1bf47fb99b639023ecc0db01e204ec09b8465012628ea308c55d074117d6232813c80ef39bc03b41ef9ade02b617f8e4080ef19143ec8611015a188c11e85f50ff6056c07482ef00ee2c44526897f07ae0bfc0528e410d0a19ac23b81470122086c06840778af208c40f782ef01d209442758077002206323fdc0ad0c221f64311823d0bea056c07482ef13ea39c42bc8e11087a051c04889211cd2029472086850cd603441eb89d88fb302b4322816b083e27d23b3c43f089e0ee239bc1c902fa095a27fc993117213fc4ec46ad823213ec0b546118c2202b2350c17b1d0918463228610895708840d684aa8c2308844fa8e9513e112ae18f85791d361a421aec43d1bdd099e14182b51a1106c631081b10599061617681850b7e094a12fc1291ade1a7c13386b2845f1754293422d891e395a0dbca4d1b02243a056c0ad0c46325a0a5c5350c21050602f8080820b027473d40ff9146028c46940ad815a15a407f8105028208c418d85710c3a05ac09682ef01d207bc1668d8d04a21cdc0db84eb028e007c71e8c9482830c6c118810702b613ec14080a10bce3a82082c0ff1cce188c11e86310bea397c08285d50282281453b893f091a0f5c0a886810d0a19b43358d8101a2234c048822c828302b407f81051d5a02d42ea8e5f1cce15d42b48623047a18c42fa816b05de03a40a0814b0c26161c650414b8baa399c2eb85e5045e097a0a0c951143e06ac6ff410581fe02b42b48623047a18c42fa849b0642056c08280a102b21c7407d80a7140a29dc4698a8507ae36041a884850ce61c7c37283c9087210542eb8dcc820b056c07f8e670c4608f431885f50d5a02b4190815b1cbe03fc73385750ae215a47508e87020a1d9c6fb87d8820b056c34c8ea081ff188c17680ff0462394418d823105da18740b5812d01d23a9c16685e7028232540a340ff815a03fc0b5812d01d20bb42ba857113e212ac0a582b904a209540ba85b10209052e176861d1b1a3a1c082c7b7099103fe05685750ae2188c11e86310bea187424d832102b603fc3508a77020a2a2c2f2835c820b234c23383d70ff60c84176861d025e363424d85750ae215a416b8a8506a212141e786d70cda04ec06d8a8b06ba12ac13c40ff86420bb430e812f1b1a02b424d85750ae2028472581590e3a3a0c08280ff11d208d40a584ab099123a617682cd04a2060c63d46a18d4237342f289f08d43086419082ed0c3a04bc6c6815b1cbe15d42b885691b9a1a8474388e88d431a842ff48e98f6e132434cc5bf0a621852255c1850b7e095a0a5c2350aea17fc6e640ad815a324c0a5831b046218fc48580e905de09440be812d0c3a0b340d4890b1cce0b5c6e18a491c9a10f434081470d323802117c6bb0d8235bc335822f09551ab65028a7711a613fe23382ab87ae1bd20a5c0ad1926188c75482ed04623942056c63f0baa188c11e86310bea02b431f8e671cbe0b5c73980e90296298450f8951035604a415586811cd50aae17786170d32193c114825108ee05f47008146829703a4177863f1cce397c0a582ab0c7618e415c843d08f609440a3817d012213fc53b893f0d3b05442b5c3d70a8b361434244ff85ae185c27f86850d0e19ac35184ab01a204a41d583d7146513fe0a88deb12ca06ac1eb81c901a2196434e42ab829603a431f8e5f0d7635bc155893f02a211ec31c42ab8d8219ac35d8d6f05de399c31c84ab092e08ba0a5c63f1cbe175c1558ead0bca151453b893f150a03f4244814b0d0a1a0c32b865509fd15162f285e30bae03a4177825f9cce0b5c30b80b506b2097c33384ab025208bc34286830d0e1a8c32b8655075628cc521848d01fa13fe0f6835108721052255c96507ae03440488e7a84bf0b5c30b8d6f0d3e08bc12f893109fe06ac5bb86b2855718fc72f86bb1ade12ac2f282ab127e395454242ab8956179435d863f055513fe4b2835112e512ae31f8e4e877b28146c088d284db23a450f41ed87ae0d441e540ad815a18fc31c843d02d60bb4074809d028d02b6723863f0baa27c42f285e30bae188c11e86310bea18fc4d28e5f05561aec4df82d70c2e09b449089e90d0a1a0c343812901fa1a8c35680ad04be0ab40f689e913b202d41ac8351196d0aae6b7826d924208be72e89e8845b0bbc0748e7a815b07c4155826c815702b405540f381e6387a03bc231025a0bbc07481ef04a213ac736818d00ee010c74e41958d021a6432781c9045205f41284085814e0c0c0d5821705c2185c093846701261bd46c086730cf21a7c359866b0d3607c40fa822d045e033c0e581c909fe06542b583bd0a8a00ac04284aa9cbb028c1848e229ca30c6c30e812f16d6041c16684fb035e01a40594637939a17d673e89b113ea3a3c2fa8e5d0c6d2dbe34d86788c6f0b5c30b85d50c6e399c05a8227134a2dbc72889931d5626fa756c5d505ae185c5248a8b15b625ec72681291d571a146b786870d461aec1d546378c3a) (ReplayFast.packedGroup 6 0x11d42b14e97820e13ea2b1c5631d1f16dc3144e3188ea0e84718862c9d17142c2644d218b7218a266cc009016501060208d2119b135c66b88db89cfb15a42ca4e6f85162b7a733c2fd1725396e17d8b92837706ec3594e51835a362c717c1db1c1f010c640c4e3031d0a9e11c81f78b5e32020f9c1f7054e07ca133c5ed021e099a705c3df1d2d37f6487844f0e0d1afe2d4860e832f1afc0cb4de981ba382a35fc6bf064937762de86149b7f0b6c23280dd027536e61828ddc9aef0124688426b81fa12241358de9029d329655a8645153d09166ce8244993f16f42644c8788ce0b8c64f84da98e7077c0ed8c47808635da620cadb165a176c5924157997631e405d8c5c8157055c6c180aa9843007c008809e96df123c186814e94df336c5af4527861a149a203c46f0772113c2034a2b8cea2e4a502c6731b011cde17d832480ef3a3c39b822300ed1cde74782990e6d247e1f3890f868a36ca441c83f0c8a220a486c17902ee0822042c2ef1c7e03dc042465f841a197c10448c3816238ba451c251032a063241ec05f18fd1f762ed86348fb308c42df85b119a51cee1f3846f068a0ffa036c63700da081a39bce8f00ee1bce1728db88d370c1472046978c3e396a12bc0410086095a31bc20d040e144c6e2447985e21ae221cc46f123d0fbe1f78b2a86ff36341bf44379882311c05d80c318e50dfe23c812d1bea0dfc29d863e81e711dc17780f287df10dc59640779cde01da1e6c3ef08b107362e08473079902160ca8dbf04a101de21c81cd00ee02122b5c31b1bf9065612884eb04a902160e68b0114de06543188085047a18dc0538aeb02b611dc37981cb05de30844ae8a6f012215ac6934195832a10e604282ef0c2110de3228afe855b0ab411641cb9cce072c5374195839a0652209ca4b0c8a29320cac08505de1bcc03b80e9160229bc5158b030c2e0b840e581ab061611dc0ad814712ba0244094819504590f3607b8d72855b1a1c15642ab84a6139c745426d89161cea0e9c73d0c69071e65281c7190d07360b280848397086410b8a2a81ff2dbc0e540859cae021475e82e5010a243430b86f311860b8446981ab042e09b4155890f0c3a0c543d88161114603fc6938dff02520c2434085690c9e108c114843d089211341298255059a2f5c0e981cd07710aae04288d306161bcc46181ab042e0584451822d0d0a1a8c70740859cfa02120e4c0450e2503b624c8158810b049c13686f301da2c045378a2b0c2e0b846c08093042e06ac33986790d3607240be82570556094c1578aff1b0219cc34f81ab042e210441e8115010a383c5618b03077b179c14042ab845208c43598303158508be242871f0dca0f3421c841281db0b9413680ed0f62084c0b0822f1d6e06ac75282aa845f09b43798a8d140a0ef4758893f0ce608c46b78437054e39020dbc5350c2903b6172822f01da05840db42ab81260b7c37986730d2e1f6439b41b784da1bcc75c82ab05be085c0d58437045208c40db443781260b7c379825304aa05f472887d885571bcc52440ed845e0b9413686f302c23a9c0768eb902f608a415c82c1046a08c419682ab05be06ac0dbc7dd165e06dc4bf84370ce51f7616f81270c321acc3398d8113e50aae3ee86150a623ab2117c6f302c208ba076c25304aa03b4696861484db09b41558ebd80ee23ca155ce5704da1bcc11e8077160229bc51584671b02085c339869f1d7a18dc57580a705553af65158a6f042e06ac707c30b014e383a75dc5150bf509b675d826c9d0b0c246b7869f02a207d423d8e84886f35bc21b822d15bd3aee17286109d6f1bcc4c94e5196de072264fc67d193d1ec618a832c84db058413644ff812619a2136ce510f620b94136823104a203c418786f31d4e047408a85d51d2a0a0415a85f10bce172c27484df071a13fa728c6f31d6e3ae44f98993117227d44908e511b013ae6184830b12fd3ade379822e9d6b139426f85929d6715d431d4e4f8ae2393a758ca8d14c224fc1de8eaf860a1fea756c58d0a56161c6bf84c88f63058437984eb031a002c0048043015e17543d84e7f887a10023dac451088610023d8cc6d1326024c45c422f951e24fc186822e84db1bcc2ea89a50f622b7413689510ce60c242468e7e8f6327cc3d887b51326021445c4eab8ce60c2c6b7822c89ff13fc4f94ea9812631a2117ca8d151e24fc11783bc9d4f269410b89929d07029c068471787ca00be244802e8beb0b542fa46518e2e1c3a085c10b0ca10dfe30d8dcd0c7e126c287837e9c8f391c4e64dd59baa0cb2627c311043e0cb25bbc3151d051bce5bb86f31cfa313c18889cc8de739f462786f3062a2732379c6f31d1d35ee1718d7a9d4314ac309422f8ce635bc1174e9d87da177c2d88e8c8de7313c1898e9d05f20aec4f982ed134a24844fa822d0d0219b40b288b909b602443794e9d8652313a74dc2ed01d20412229c453089a109a74ac23104f9313e73e89cd0532313a64fc7330c4d313e73e89cd1d2a0bb41964c47988e31a40648c9e9883311c62080bf189d3a561128e8e8cd3136c33480ce9d1f39f44e64e878462179c13f4e858ad2370a741c2250659328610682070a26018c6e24c7598ea314405d8ca09cfb0c8c03b4e7b8bce373271fc4731c7d395606d8e549ce70c94736c6bb1cd735bc7204e5785e2)))) (q (q (ReplayFast.packedGroup 6 0x9961d1823d00c2018c13283bb17722e7c13086948777098c1b0844308a23d1c5f28dbb06b62622132c2650b22309a132c3a3057e017c225806100c6098c1648451040e10b406f85090a0e10bc091826517c20f1c5b94265857e0b14143826517460f1c5b4426584ca2db45ba83bb171d09962658baf178a2f04206826503d6297a265c3c717d230f41ddc40d0775037e15f82c9040e2e145ec8bbb03ce048c5d08bbb057e0b1406f8be6885b0e8c00c86210c3e05d426484e3184d0e8e1b08efc86e72fdc60583631835098e1b0826318490d0e22a844317523cf41db426384c62efc1b98bf908960ce40ba84430c42115416584ed0e4e30dc5bf8bbb06c236ec6bb8343074630d21a1c23d049a0d0a1d1c23d08a216a4394824b0687140c5f3426386e60d841ba826302ea2fdc5eb84ed0a5206e45bf84f10a220d0c616852909e214840288bd703721c3438587150d8a339c1a783a3183e2ea421643a3874630aa1a1cbb7178214e43288f4e84c70dcc19c83610c421154165844b088605d426584cd16fe1c9c5db8bf7057e0b146bb8dbb068609342e0827f17ca30c413189c086e7300c1b98361184b3bfc5a14c03984e2efe0ba84e3177d2f462c48c0296ff188430f83391e411c2630f861d1d7513e61b2816c88e7187c30d8472885b2f44384842d184630146e38b7e868713342678c3b07463092142c4f900a20a145e440b989a2187c30d824d09d6174c1f883431b3202e2239c24d08e5300e31082c9057e18742888dc7040e15f25dfc6210c3e0ce474547118c421154165844b0886300c5f783390e4d0a163808711050a34525dbcbb717620e8c5df4d1586e634527a7c4cd0a413d363228ad09e97309c1b68b429e932d0c605836717ed3d1e605836517ed14a6310861f02ea0cdc27684c884030ce4310861f02ea14a426484f10a221c041008bfe999f30e43318bfc8a53139c2758ccf09f214a45e14ccf999e149461d4f45838605fa7a1c29b1b9132461258c9082df13e40b741d3891e0c2c693856d0d0e074a7a0c5610b311ae6178846d0d71311e1268c4685870b0c15e827c8d2b1a5466b4f3f872a0eda79ec1d117ad1ba637484149e770d9c67a4d078026341a79cc46f07fd37561738dd49baf119c1718dd698cb31843128c649e6f1b6424f4f3588d633442524f3385d618aa798c29f036d3cbe6bd8cdb029d3cb6118828f1b453cae2ae8d209e530bac3084f27863e18ea792c50b06b115462a88d7e9a2712746894e9f85b604ea20dc06908353a1e1488e86921b0a4474f40e785aa039a2b2c2f50ac90eae35283aa8e5f243439743bb81f60eea791cc5706de317a684c10f1a11039e16f80e69c9b0a747264c438902120c23e8978818310dc06080bd018a310a61fc0cd019630fa009c0130012027a790c51909913c767908d3098eb31d478e8c4b018e31b2779cef31e4203346254f219de632ea78fcf0d1e1f315c7878c5e9e3b02f40608c449e2305d4788423388be118447d40e785c628ba006c00d0466039c4514e3f85de38fa78dc3731a853c6623086f49e2f1ea410c87a49e2b01141a64f1385aa04f2786cf0d1a8a0d9c6a74f1182f2076a787c36518b53c361b683731a813bde77b891c9e1713841a64f0988be117457a4f078f3e086c3d34f058612267a0c0c4e703011b7e36f83f49203117c230845d12013c0e6a58d5706da3172780c2d505a60b5c4624eff80ca3bf601e80809df719fc0a74ef1807a0502678c61d046233c2751cea31de13be616082b304b1038611980e101b13bde10d89169deb1b947764eef842e29b270cceef1c313bce06080c518b93bc64968217127538664cf8217131532d665a8e189d47086c10c8928832b09542cf81951d453bbe10d8219130d3bb623e840e8987130c25d85fe9dd736fc66d8db89dd3005400480f8993f16bc64f4d2188e23482773c30105fe25fa06bc12f01ae0562763c4710c8218b25edc22b0c9d11ce27585cc84eb11cc5ed408b811609d20ebcec703ae132206bc0d705993ae64df89b10516273266cceb915650dfe239840084ef0c84096861d05ee0dfa06bc27701ad065e17d81968017002c66c4ee58016002405845a39b06168c22c41d783ae007c05745658aca16dc3154ee385260cb206bc0d71dc3169411d4edf845609ae182826a827f0b6c232813e9dbb11c41ff4edb89ca174a3eec5c11b4504161798104880f16a431443078622087c762422d8246184a0c8c3070fb9062e185822c831309740c58c91032206242034ed985d60a5618782949daf08ac1224ed585d61412769c2d105a6284a767c5df1d9d3b462ef85e91be13b3e2f48e368e4f14543934ecd860a0c3456f464f83560b643274e138ac2384a765c2dd0c4d2d8e17a8b629d930a2c72448c3803a005c46141978516065a122c2db048a36fa763c01d002e02ba6f4c5e51989373e1818dce8bef17dc6624d9d85b636fc6ce8de89d8b0a7c1964ec38abe31cc3154ea795fe3a9c56d4ec1847209fa4bec64512f9078e30981e30c291f7624387dc9d7f150c2d486269d7b175c2154eb985162b722b3c2f50acd194632885489d6f17b43094883910621f2652cca515650a5614a832c8a0b11c4282424581ba0912758c0b302b13ab62ae86289d4f0a2c5584ea585f60c0456f4b35866e0cec6108b348ac7) (q (ReplayFast.packedGroup 6 0x27e432189f680030f8401a80011aee018430d861d1b7617045878047962a190c5894035800213b42218451006a011c2018050806b000401a805187be36ea01ac0011aee0adc1628da28063000401a8c2b00622ea40658bd4806b150c02880350002150c02883d30a52141c2cc405b884e17f2028c00107a60d0a000c00107a603c201ac3d30b3900c622a844b088611440414001800200d401880df181d00c660180019836000401a8c0b00622d0a013c9e50c86279a000c0351816009c60d8001099a016c61686210c3a14442be81e500e201845dc805102dd016e0138c1b00b61624616405b804e306c15b82bf0c36187461680b907c60562013cc1b004e016c0c0811109e600045a181210d9204ac00084cd006a01840ba8be50a461c2c362816d180213ac5bf871117562ec20b6c061049504ae60d8001004e016c2d4851d0c36189430a89f6824313cc26680611a05016e0c0811109e600042668061030e1c3438586c90d8a079c02d807102562cec5a4812102da2ccc0e88b368257016c3648001099a0184100812b17622f0c090816d16a62e440e8c1d11921080600086c9049a016c26680610412093c10084dc849f2ec45b6812100d6337c5a9424d80c2079426e8bb1049700b46034209899a2f0c10481e509b9016e30f861b00b508266008b8d024201ac66f8b668403186c30e86250ada27ea0f3c061167201c41428bac830f0004266824a8303044401a8bef167a00b4279806119921c02088c0350062302a038c44b08a214646858071196609c436540279836000428e8543042639f2000c035004e2fbc6098ba716b2163c5e68001167a139c01e818f056e0afc30d861d017a2dec77883e303b2098a000c58b181e018400086630b023052000cba716b201840004027977e009c6198ba70b1e2d845ec80c700622d12013c3390c42187c0ba80270a2213242738c2a8173331c5e84027804e163c615403187023bfa013c111006206045ee80b91b32009a0c0c18718722e9c0c08b65018e2d1a0c3c0610cc61c343648c2b004f01846b68027180d044603082c9057e05d45fe8bff1792139c5bf8bb1041207a436389a100a20e0459d403180c205d40188ccf09ce2dfc10040b980c2198c5f04031977e0ce4030862108aa0b2c22584430c3a05d40888be117ba2e9c2738b5716fe1c9c0188bad17c618cc4fc860b0172184a088cc2d0672187c0ba81110a2a37c461541118e1e1aa40dc82c9057e186c30e81110412079c5e281e9135626a4322821c82230ce4164861f056e112c15f845102ea0ad428c8d0b00e22dfc6f881871b62077c39781110851079e16482bf04122ee430e8d00806b00d407840df80c205d427180de82b30cb413140df8c42187c06f85350a5a1eec264408398562e9c041412180620d0208bc5351cb1016e275824f049a1ed42e9403582b2018402d8121006a079c5fb8be51862133c27b85a9069e187c225861d08a21494386870b0d921b1427c8269172a2d0c08b8bb90c2a1bda08bc059022d098e64b8264840f368424f403582b2309c10382630e1a1b2401a4269805a0d0201ac06117ee30bc1278b95006a0d02131c4f70497018428f412180b605641a78c27186213dc1348c2f17ee309c030812104c6092c5ca42698c0e11ca125c0610886186c228824f04960ffc61789dd13aa16ac4d7426389a2098a090cbf7184e1344030838d06b630bc0908b9504c7366c0b6405b82b20d3c134805b184e098c1c6405b8a0205640308c2717ee13441378b9f0da2016a137cbf702b2309c134806108960d3c2eb8451084a140430e870113be275c38585db0d8a335c4dd826f177109a62808159069e01845fb8c2709a2147c38586cf00b62e7c73b85d70c26276a132c9d3139a190c4e8426397ee1344280806106b630bc28f870d0e161b2436784f900b62e5408bc117173d081e2688bf6808f011c6d641e7984e05660ac84e3069e188430f844b057e110c30e82c508a205d410385d7084a14d40f383ff17ee30bc1318b951b5e27e44f587bb0bb613244e0850d04fd098e1f989e2840f056429a845109c616441a786210592187c15b844b057e18740ba8c310a1217ec2fc86f7099238d42c2827304120cb478b8bd483cf187c30d824f0f6a172a0acc4e300c2188430f817501bf1eac264852b13b50186030826306c2037c6dd8f4881e3115422183b3174e0ec206fc15901be011c0788c8082b3037c271836103ce14dc2838159174e39940e88207074a1662103c06104c63d220acc455088605645eb83b30b160ee20f3c06104c6079c6bb8f4883cf110c2288b5c82b30b2422a82b7088615841db859103bd037e06f806104c63d2c60740df80c2098c5a1836d18150186131803d00c232046bb80df1e8e303a06fc26300c235dc01e8c8101be0d9461340df9e8e2fe2030c26302b201841a1837280c3098c0ac837317aa0e8c0318bb900be2e0c0f383a302b214a415f805f00c6112c03082c5018a2e741e38c230a0e0eec06f41e784c60e8c0ac805f180a2dec0628bcc82b30afc1d1805f089601840ac80630032098c31082c90c3e0b140ba826516f62ed45cd842d181e138c2c884c9040e2f3428481e7050e305c13480a5127110b61d1806104c62e6c0318bb500be2dec22582bf058a0eee1dd81590512098413e80a51235) (ReplayFast.packedGroup 6 0x3852264c6450f8509f6157827c898f178c2ee828d1a41130e1458ede8977152c25d8dc3087a11246d282b30a8112ee15782bb1b4a11042a040b7867a02da259c5f30805128e1458ed6886f142c68640c1886e030461f8c49018e31aa239c61708c6199222ac48507ae0d441e741b5836a1542228ce4107b224c2221c2191d0510be2f1857b1e4d034e33780d2885b17cc2f781168837120c34640ff812603fc7104403892e18e2104c46501ba08221ffc07f00fa00921fcc62d087a111431e8d8d04f10fce25b8291046212e425682ca878f0bd45b185651b4a154c08b43bd8bce2e921ddc06b18f90ea629a860a83f3141469082b1055e07e431d85750519001e6bd800709b50e8e2418efb093d0e362ff8cf10bf1004600886a087030044763437f8022327a1b9c0111d9d0db60088ed086c30044718435b80221f621a1c0111af907ee00881fa86830044330433d802238f219dc0110e5d09e60088278867300445e34337802237c2165c01119a50b160088bf0856b004461440ef802203ba156c0111c650a360088e2884cb004471b420d8022171207ac01101e908060088c7a82430044320411780221322012c0110049016e24b85e50c7100f601e818e80af112c30e84510e12016a029c14100ad012628485f8805701245eb8d631a21006600880530051004600887b7003200aa028c28f1acd00ae00887b70402045c132802b0032093402841178056045c428801904c9045e318826500560834028402b8f7605941068117005604841ef885c850f04a430c830d055909ce18a863a822f045c01587aa822f045c3dd40df8592037a132c0110f6d080632387c683730a7c6e4405180a2225c324885080a3191c028418788fe127a06fc00103b502ae2a28150806f087c01b408385ca0992011cf371b7d007e14b8186803302ac06f801900461eba00cc0ab01060c8c24e8019003e107c059815b0d5a08040158121041a2172011c08300460bfc055847d064612740b581b90242093443583d91c82117413440238156008c015878a815709cc12680ab0105070e18f81c284e7020c191849d02d637341398109020e130a137c321041d06961348d268107020c3d48775034a089411187a50f42349c340866d1c4205943a341a58032007c0588019034a0ce419b816500561d1c3d287ab1a4e1a043368e210f420b9c3d8829f02460a4c38c838b0b0a09ba0d2c3150af21a440e1820b034a0a1615987b08107058404142738032007c138c49b0642107c758426f862a108c31d8497098509a633f849e84cb0a6c196424f8632041c14641b981d606e2126c55d1be9092e17a855f0c55087617a8dda841b159c59a42099b7e1b8c1fc42018a6a1c620f5c21503d306ac0f3c0a91bfd074666d8dbe838b157c70341c38af208320e0c315041d06e619b833d06fd069e1788254830f08c418d83bc82db14d42ce4121824205b404141818b1218fa0b6c02302ca0044015885508be0a7c00c801f0eba190c42f816d05ce1f4c0b080b118421e2c052809318d905b60b087b11b921e2c10982250fe202a43e983d90de905662e08d888243004432487b681730c6c74340ab8c922232041c02b106a2114011c5350105004600880230a6a1eea02ec21f1b3d008e0ac8011805600440b48834802300ac0b684a30022008c097805c802300ac0b680111702128c011c0b90241004625184c700460064008801f0166365c05880ab017302e430d885f0c8a21720bfc491084905b6015807110be0c04322885d10b211b435c816d094a203442984950f1605fc0b3875c82ff1fec6df416f88da1c920acc339066e0f8c1c4412b8ba61852030c0611a5d0166248842680a3190c425403786222632019c491094900b602c8d75006500ae015836100320044040402b86720cdc0958159006e3c342c2858b0b2205bc0c3818100561edc01683671a8e352426b81c309fa14e4028817f0d161a3c2ec86a90ade191c10e402d867235440e1802d0f41061e0ac8337067200dc7868361096612ec2c8816f0b16161429b8b5502563d2400c8011031e063468e870305da069c1b38d1b030e354a0d3c3371a1e35240c3c1e90f821edc3d286491e861ea20c0c03706720cdc79d8cf682df00dc19c83371a560d9c69740378302188c19b81590966004462b816f0b1616442c28c6118a2318c29c8037189a069c308403789aa00dc0e185470e3613d47a2416d8b7205b20c0c12b0672061c43d81b9110e037c0c08870837304ac0c3887b110205640b7858b0b0a319463186050c66319a0c3c7bb0f82061c32187c6830f061c18a815902de162c2c28c650c0a18ea0c3c3390c86192442880df107606061a88c5a82df0ce419b8f0e82db0cdc19e8edc81bf125c06f412b866e0ce47a4812b02b2048619d833d0241056619c833702b2315c62d836318b9056619c833702b20dac1b88d4082b30ce419b8d4306ce352a095c339066e2d5459f41218946128422c411185ca3d0a078c0a50a4d037e19c833d038102e630e84931b05020e1ef8e58805b0ce419b81b9005a135c0418ce71a92354c1b383a8810700ac0dc8b510e3500b619c833719fe33d467b8539005a13541b381c50a9101c62498b9880c334e42068cdc80a307940f581e9195a106c687403187ce39fc6ef40018062306c1ef8000806b))) (q (ReplayFast.packedGroup 6 0x243a010c56d03d1003e083800f030e1e9a007c00f0992008200ec2f10ba1005e1688196801f007400b800f0446041c27c817a803b005c00e800f0442088c3e8884d02ee20fc1748d810ce635bc078853882ef003c1118545002f005c007401d801e075c00bc17902ee15e418f8211002e007420f80b083af003c0838223108e076429141bb9cf605aa007c107001e061e3de864909f21eca007c00f044a1e9a0bdc1d91105003e00781070f7a140c0b48226801f089c19584c1097a12d400784c5003a094c0bd81bb013e075c1c98b5b030d0e4e113832b02f6113421184c5096a130425e81bb03ae003c00e8253013e084c2c0877701460e4c5a645818ad206ac2c081e70e8116060498187830e2d32174c1670ead094e09682e902f507660ec8253109915ee30985870c71060e2cd853b0b3900460c180108adf178411c82808aab112422387071caa243a2a9c4a5023e19c21d6c5311bb909d6096849707ce0eb413a44e38442362a263c49709c507e664982970bce15c42ba837f0c1d051626385b903f101060a2804086b70a441ad454987b215ba026c46f0099138e08785f6806711a40194409852e102226ac47109a90ade1738c4e83f70aec0fd403d89c600f206fc2b701bd0c0e2aa8e3884bf0c0c12f43ab8d860eaa165c31705950d6e18b835a83db12140f6426d861609b2292c29d0fb90b2614b8eb683f70b240fd451f892e10b431e44f58472169a278c27108c21174278824d116913c61388f2b04e2118412688ba899b06b4709427188be27dc22f84cd04e22742266c45f08c2059445e4443842e149216cc0eb020909c622f849d192e11744f28461117a03ac082899704e2270c16c89b51c9a2f5c0ac42d985f60a2c72d86bb02b635bc720892484e3179c6498e7b0d2215a449281eb1351078617f8f0482f705e40bd861d062a0b320e3c31f0599065e17f8ec91b71061e05380a50ef505d61ec8e82820f041c17a817902ea157c0f08df509e9050e10c8524820f003c00e8107013e050c3084107830e152423a84f1020e01dc308855d05ee18a43b181971e5621da0cbc5a9102612d426288630ba2128c28f8826820f3ca478383d9030e071c2a4824d0e920b5400b801d0c8e1f940dd8dcd05e2175c3e5827101f6041c0cb87ce838f061c2a48553038e0c7426682d9083e15220e3c553030e086c794801702ea007405984430c22157417b874d014e089c0e34443849a005c00e80b305a6086c3a68443014e19ac32c8b4b18d22d3c63586c10c8e0eac2c487690ede324c3a94553830e152471080930cf219ac2a984430f45154e323841f0f85061e2788f29107e1f44126875708c2388433686fd0aa6061a2b7c217014e3c622a9c4f107b220fa2a4c4f11e52151e126816a8a8b1e9c32387c28a73058c3c245298122149620d80a30a89099e14b82668a4713e443e451f82ee05ec14b8b6a8a3b381425244f980e213e2250c3e504110c4e17d8a2b1b0106ee09781ba85b3191c3b7429b88ea3ab2129c643108d07663248647112506ee30e83211b1902be1ec8186805312445cc4021805200843dc82af02f605d414d82530b760c543e187bd02d20762010c51f00520c543e184a103b200a4189802106221dec3bb877f03560b64187878305f208ac18a879b0c3205a40b287910e82049c33d8e20804300a418a87c300520c4400b801d062602bc094830f05f200840dd81650a4620ac0c5822b0c321a0432787de837704a401080290622005c00e8313015e0c3c0078165013e148c0dd87cf0a3a1d4a291c00f003a027c3e587510a3b085c0518ea883771864094822b0a3a00a418782f90a4a193c76a8522804300a4188801d0c320c3c17c800f004205d43e488010fd21fb416c822b0a523b540b287f301f21d3404f8b5f012603740dd452986221ff2292c82f0fc22f6c40d41bb8ce631bc0dd8c708a4700a4188831506261f943e587770f921f543a48eab1b7d147e3ef8029062a0c3c188831305f2205c447879510561ff430c81290456193c28ec681031501361ef8e42805305a402680290c3a147c28e88768a3f00a4026861b11111476321888e809b00a402684a10c3618743de85038f86076632187b2809b00a415b81d8805305e40bd802905d60b340268543074100a6014879f02d20ba43a287bd0f66119c70e86731ade05843b984830d1a230c3d1402982f205ec166800f002e0074096809f0051132617382250ac23c42250c16909e21ef425087a704321e8c26584c88943140c0b381630eae1e14038884d061a2e6421e844909423904340866d09b6360404887d10a3315841db450b8bb609aa281c5030a1614640b181670e81146616e85190c8a059c3b7451985fe0ef428c828b1ce514660b387528a17191428c82ff0a15146603881630f35142e2358b9907c21124249850b076e02443fd84da8a1715843228e411cf21f92281c4f11036059c0b481630ea2202428184db1b0202443e5850588d615845cc83e11bdd140e3bf82ff0ff514061f18e6089fb08ac6ce44f989921ef2278c16709e113de1f184a489eb003c00e8567013d13ce17f8e6c89e300740078567013e139e2368b9907c215746f744dd8ce635bc07844d7855e1842204c10f081113562dc8d7289a339b45c944cf892e37a2266c12d0c360bdc6c644cb8926) (q (ReplayFast.packedGroup 6 0x127c1fa83db0b52216c445829702950146094847d0c2e117c1de82f701f603f42eb80510c92059441b83ff101501460948333066a185c22f843b0d12059432488210836014205fc03310fe00cc2a284870912221405f87928a8b00cc0b288410c8a21e444280bf0f2604a403b881507fe219416c81f90fb620a427cc21b002d0ffe30b832f066a0ccc23185ab07fd06661978335066611740cc44598b521b7a227c331066619741e442a58c92191c44a42418c8e1dc20d3c291034d05be198833307b2029c6da40bf8c7e15a46e685d700660cd41988333083e1fe4242840f0dd6195c05383d0806705a4019405180a21fba019c0bf02c61e1c019844f08ca049c22c8240806702fc0b482a5017e05a427c884f006620cc1eb816f09961fba17bc33506620bda27cc4f9017e113a27cc169017e210c41b80bf02c61e1c27c8f2b109113e61868029017e20e424381270c320cd419984670cca13e229cc619090e0ef222cc0bf00660f5c419416f861205ba120c33506620ccc22c80a5091a0aa41204523872a045a260c1610f390ef619a8331077912f60098c7c896b122426044738b5a07621d8c045191902fe01980bf10ae058c23940bf806611ac1f080711732112423d8495017e157479585630762139a05fc033097a0bfc25a853910b637ec0b382d7017e1d6a25ac2ff096a0f5c26344b587ae191425a40bf88ce02fa25ec523097911ce1eb847287633c541d8447388e61e5a29cc4730f11148e3228798898f11643cc44b588e61e7212dc51504b51166052845887970bf417f877c85ef0e046de41999af20fda0b7c0a908b100ce1f1803302de12d401982f702de131c3cc815f0ed905be17b8033066a0ccc093813502c61e64236816f0f3a18642528567088e112423d84910ef20f2c0cc878c8a3f16a4104450388da1292263c46d19f10bde17b8645098d13de3368e908993150c2c944c7806611ac25ec72519f21e7225ac1670e850ef61c086e708210bde0b48033054b058c3c3403387c600cc1de82f702de0a9217bc03305ee05bc1e98473814a0bfc22cc3310666123422c42f785fe11cc1de80331c821a043368b990c221574273844905ee0bc474c80910ee2207c09f886c88e70cc419983d3091a029422ccce11c810ef62478331066611641e980a507790666232819916bd1166019845902ce123c186861902520cc419980a51c821a0434283810cae11941e885690aba164c29a876a88b300cc2b3846d094a12442248447091e0c34198833302ce0f2c0528e410d0a195c1e8855d0ad2164c29a886687970d144878707023a004c71243bd87961b6c344852686f304a419a833308761a240a74357891e18d2152c169109d023623584f680670cbc1bc803310ea1244152846907ce0ef41ab834517e62fdc715845901de02340528cac877b0cbc19883451a810a9601984bd00660a9443440bf82520cd4199843b0d1219f40a880bf02790a9617f84b5025212340b382a509f100ce1bc83bd0066113c17f8129066a0ccc0b3875f1c8212342398680806700cc0b38760877b0de426384c90779131e1bc84c9098d13e63408e408993119c09483350666185c246843b05fe1a2472044c782520cd41988333098e05a44218837014a123423986810dae349c07883d10fde213c2b48d16898f05a441c442d872e03ba1dec48d02d2185c0948335066620e4227846708761a24078869b109e131c410424184821ada1bcc4c9091204a40b38169077a19b4152837908ce113c322842c86f31db4424846505aa21a41ee855517310a96336832f066a0cc419986650c2e0a946048bf50eda04f41bc837d183203245a043bd82d2122419a83310d021b9c6dc8411081e03ec2eb83bd015a20821dec681077a13e40b3851f08ce140a28fc6810a3d13e61de84f90a3f03c444a44f9852e0ef40b38129066a0ccc30b843b0cfa184c27c812501b635ec281c44f0c8a1dc227cc07f065e0cc41c389bd1a8113262448129066a0cc4199888b0c2e132441685030d021b9c208840f01f6175c27c843b0cfa059c3b5868d1af6136c3ff80db012201441ee8dfd103236fc43344f989f2222a281c88b0c2e04a41c084f988ce059c3b544c98912131619a8331098303f420886ed0d1236e225ec169109112d623281670ed9113e0b381690eb110b603881670ee10ffe6e986ee80670f8c01943f385ca1c8a1f7c2f10b763842128c3ef04a219243238b3084a30fbc1f98b0481ef38fc07b82ef010a073c12843f38c862c1a1e3c1ad056208dc0ed84e3008600920d3c231034d0e4e0d6822118e50e0619983350cc90dfe1a2846f01d61abc0838c8307d60fa40bd809506a60dce296839086db14d41ef839086c3282c3238a00828b2ac458e85ab165501762b0805c811f06cc047400f801e05121adc00f0a3d07e600781f8816f003c05b4353801e0ffa1a0c00f08590cf600783c68673003c1f94337801e168a195c00f07010ba6007837e8597003c1b942c5801e0db215ac00f06c10ab6007835a851b003c1a04279801e0cf2132c00f04f1094e00783388423003c19b420d801e0b2a0ecc00f0589075e00782b481df003c0774197801e0ab20c3c00f051905ee007826482f3003c10640f5801e03d20bbc00f06a504860078120822f003c08b4025801e0092083c04d089e) (ReplayFast.packedGroup 6 0x201a0f5c3310666179c2b58e7b1926325423d856903d60f2c34888031a4e02a41ff43cb8bce15ac22382a5192a324c2ba8571030e3a3c08b42a584722de20f5c7870f32381c2c18ed8801f000c323800f0f89079e74e87030b760a740c385e90c1d003e0078241000619241e582a4801f000c324805108c2003c0f382a510d221d41bc847d103a0a740f58831098a1e6431f828d0ad216fc22783d5036e216a0f5c05100061184649890d0ad2216c1ea844e83cf003c001864703d6079c1fb800307a211f41f783790f9a08742b2843d051a15ac3c084c5100d0fbe001847d0fae08742b2843d051a15ac3c684c510450f4643083791021079e1fb83d107de20441fb800308fa11d41fc8dcd0d221e043f584c5035608544038e0103cd0fe6028800308c20cbc19a83310bae17742f18eed030e1b9c22c862887ef186c23c870305e216ec21f843d0aae152c1fc82650572169c31c8575030d0fbe6f5880e87a31eb402882d5000611f4028846106f20f4433986fb027a127c04883d30c22158c2ae82af05660d7472782650c790f460018335066235bc3728eed0bae3734348878d1a4e1fd21bcc00300a236fc06e86770dc20fda0f5c051066a21b423a855d08f218a42d48209103d003e00186470c92003c7958894801f003c00186490f7d056614e81591c9a1704276860f04ca15c41818bd6806717a42ef8116800700cc001888507a22104322887f06f221e430c8051024e0cd41998f2b08ea157443284790c52119440a85a90d6a07aa1e8c03300a20f442338f2910fd0f460198333066a000c442861900a2049c1bc843b0d120584078879286f300cc001848b110907ae36e83fa800700cc03b803303d620a41e88865093621bc02888151b7e3bac33980030f2507ae019887906f221fc0f5884105d60f444328051066a0fbc708851f102907ae01988790066101c3c982ff093621bc24483d110ca0de443f805103d620a41f788151b7e19cc6b7814f1a4e135c3fc41eb83d600cc1bc887f093621bc203879307a221940288eeb102a16ec20c41eb8066126c43784070f26122419a83310bae179c0f58828880f00cc1bc887f10f239ec414863f1b9a0f44432805108ea158c23c8265102a14ec20384a287a300cc1bc887f001e21e2001c485066a0cc4199871f0dca104407d84fb081e02842eb800307a1126e24d84970c7a100c15784c70ae212ca263c03306f232dc43f44b3806612cc43280510936125c31e831510821ac4414840306f221fc2d484a3102a15d40bc44b38066126c24b863d057a0abc201837910fe0f9c238853d0aea0caa24dc0330bca21e2246c57109750de601983790642126c31e8dc310f2175c2f28569096621ba1bcc0330f2600cc263884105fe01442338617024e0cd4199848d0cca0de43408d270ff221e426bc31f0066083c43780fd1be620a2263c05108ce185c0938033066a0ccc43c81c110de131c3c984890cca1a046dc8d27105237cc3fc44c7806621e40e0886f0c7e37342b485d7096701442338617024e0cd41988333090a1adc259865701f63a4c1e844b380a2119c30b8127066a0cc419986e887f70144197833501ba0fea20cc29d0c1d0ffe65483d083d703f46dc8419082905be29a86130596193204cc34506d9025604a809900490146028816f0c8607aa1fbc32f066a11741fb41eb83d60ffc0b2824d10910ffe0b7864700a105be02881eb006605944208645049a21fa028c1eb00a205bc126888a86ff15d4259416f82de19240b2884282df00cc43c405183d60144019824d06fe0ffc243816f10de0704420416f8c2e117c2638335066611fc1ec816f093e1fdc37d841f0d6a04a43c744c788be185c19a83310666125c2f281c11c2a016c6e687ef0ad21e1c23f80a9025237041e8448790ea070442443ff87fe21d41e5c5e5092e00cc43f83310666385402d8dcd10060f2c2b4879908fe02a41e88ca902a10ffe32482d7006621bc03b8497102a09bc3c982ff0d62385441487f905160864739437f83d6093444a8033110a0594324884e867b120c5cb841a855315d402d41eb80a200cc3b2876103d61d6432486470eda1dc43b5824189ae083a0f5c0510ec207ac3b881c10ed507ae01987650c860aa20a5c3210e39014602881eb0eb2052c0b08742829701440f58759029600cc3b2847d025209043b886190ed614e417b8381053e03ec07e85d70d021d54187828105620a541118e5d0e9d0906094805103d61d640a580330eca11f412085d705ee185c154cf290ed9090602881eb0eb20c540a580330eca11f4154863a83d700cc028876508fa090432484c50eda1d5432387710ed6324c2f385690aea15e464a874f067a07ac3a5424180a21d0c120814b006601443b2847d0c7e0aa62b483d9089d0906028803304821d920a5c05100661d9422e875f08be1db4795876a817f0a7c60e4051849a02fc23e805102960aa40948333066a117c30b86650dfa0594324849f07a60f6c1bf88328553052c0a48165017e212417f83d9098d052e0a58165055202fa028c0bf00a2052c0b282a982b619243c3414b82b61e62028c0bf08fa014443484c510621174094847d0296175c17b8619112a179c445414b88ba04a423e814b05520ef473586fa877b0f6424f414b88ba11f419783350666199435a86fd0dba))))) (q (q (q (ReplayFast.packedGroup 6 0xcd609682f309962bf40b1895b01e2059c34088f10cda136c048850485e709a44e58219134504b61fd8b2507f609a4109812d05e60cd45218165120a0f1c0b08b271b0213744b943fb93d609a409682f3066a084c32189ef078f06e4159829f0af21a4426281c285e727a4321812d05ce09a410989eb053e1ec44f7412d87f605ac134812d1396086c3248a42825b103c09683fb035a0bcc1e384c10c8a2c9c30e831f0821130632483c7878e103e260826887f709a426084cd083e103c1fd44cd881e2bda263ca03043228a2260c9cb0432192454244a785b604f2208c241059909a601089ec84bf0a34298829d1d11008612f816904be008426582690c8a058c5cc83e10936059c253890884d32bf4235816312b62e641f0830d0892059c72088f10d0219b46c084db1452024428c402184be0084208807104d2058c1f08b990c8a129e25386810cda136c6c08091148e15841ae441184be059c45b40218982097c20888f115fa29b45cc83e102c6256c0c580210d0228a4336856109b602441ae44c180e2097a208c16704bf097c4f443fb8c8a2c9a134c3010821097e324825f04d20fec2608a4302ca24146c086731ade2c940b08973014a149c1978b2689830fec17381b916490fee260816507b2131c1fd8907148a107c78c84c9814a25d2263c1610c860cbc4848979148e024c0528458898b324c5c485e31cc5130617381b902c2022c1fd4381843e0a64379426995f22bdc22f825f081e256c24183810af2324c1ec8ac104d21a6a1e3c3c715ed097e4e589eb0c2e0a7c2608077150a2ab416e816112e6028c2628a43035605944828d810ce635bc12f868d03162b5c23d856b164d13161738561044a059419687b1120a0aec593848583be12140c544c1853e058432184c1098a0f6422f803b0dea2642262c165116d13061738561044a0cf43d8832d161a2a244bc82bb07b614a40ef403b814a00ea259c68d095f336c71041a589060692254c97505fe39044ba4487890e24ba253ce4112f10e1630f838489370c0417f8978800f09e46e640038006001a245c2ff05fa24f2243c0f1148d121627b8680867b089419e447985120ada0f5c2e703d5118e23185ab1d9505b61f1816c87bb11ac1ee872488b3359426d444f842e008221dc3890a2a391220cc2210999104617e8a88878f0f1c1c0440f883e0e02151c2fd0df61c1434f865b054607d2203c5cf1a6d0e3634b838c87ff152452243fb8c862ca21fcca891212152452343f58ad213221e4c22501050f1e18f8579044236540d6869115f2145c2f3898e877b086c77743818c86192457e4379914224f42a4892e867b158432643359346085c4c8433384220f1a198c2251d890cbe18a857904461a446498ec50bc60cae159898e85ef14c42c94241835a0c7c2bc82210d22365432f85a50a2e0844271408b8af2107418f82211b2a36dc348861d05ce022c25540e581ca243a0f5c2250529066614f87b080a314541fc400f87da045a001c0031e520662001c241000611fc0cc800f00a2118409381eb0ae2108c13984970bae0cac30b82f710e50cae007888a83d7000c1ec81eb0483003c445800f0006190c44841eb800611fc0f58199001e01442308127066a0cc4199831506b6222c30b86b7087621cc32b8689080e0f243cb85691b7202dc41641eb801e01440018461024e0cd4199824103d611fc445861719a907ae25784ad03320bac0f5832b02f2003c4338379103109061ec8002840f14cc2ce41eb8aae3cca0ccc00f0332210a0d3c471024218a20ccc003001e0664323889108fe014423081a7089e15a46e1863b092e175c1038872834f003c00181990c8e2244324888b00a20cd41ea88570c220a6c2ae82b305e216a472788190412219c0268121089215d46e14199801e000c15781990c92184444541999086003e0f5800f0332090444a861700a2000c2308127066a0ccc14f832f0fce36040d38672865f01440018461024e0cd41998161056e1e7419e880484830664001800f00a20cd419986431c5a0904340867d053e38843f18161056e1e6420d8802834f069c35a424180a2000c2308127066a0ccc30c84810875069e24184c083333ca4007c1eb001e01440018461024e213c30c84810c86212412088391e5620dc0cc82f70bb620820ccc051000611841998335024e1ad436e8673065e06646df83f501b6202c2d481a684830144001846106660cd409386b50ce60904028800308c2171c26a880b01b63a7a120c8371b7e079c405420780a2000c23083350662081c77641eb800611fc1de81eb0c2e003c2058241090d07ae00781eb07020ef430b83fb098a1e1c3cc8ed507ee1e341bc878087f7014441c83ff10ea1a0476a83f70cda0fea1dec051024e000c2308333066a0ef21ffc69b0f1d0e063188051000611840938331066609bc6e6863f051a178c2b4853107f20ffc1c086d707b20f22203c051024e000c2308dcd0bae0bda1ffc4a9094e0cc430b864b0e7e1c3c2908c0c87f336c40cf806b09f507ae0f583ef852e179c649831b0d2215d42b883f907de045a1fdc8611b7e20421fcc5310c250fbe2b784211d810f46174860d0a620a9c08b41eb801e07ac41081c1104a0144001846106660cd430b812708fa0ef635a86fb077907ae0f5882110623b541fb882306f2) (q (ReplayFast.packedGroup 6 0x191c3248984873723dc32188f887031b64107425585c63cbc26d80db0122095475f81de86f3049c33d8e1c8673049c70e82df0cf50cb6453854912690c9e185861917b50c3e2898420858314b42cd419b844a066a13ac61d04e909ce25b827281ef0b0407b4307861e0fca166c2ff09910af64b28378854b00c41e3423b8bc20a9211cc3170671087e16983aa81ff0b7c07f420f88c2127a0bcc48d05e2083c0bc843f0c56155c0c383411d190436086805a841f0bc40bc862c839f2bbc3218aec821b0aa42b8810c827329cc3218a7480af1524516404f9d3a16fc08b404b9e0213ec6514019835a006201ec3550a5e17a428d4031841e04e4018805d0096058463f806b056e046c173821f07f60e0418881ad0856015c002803c80970adc188821f035a0b9c31780370a26012c2c0838107f618dc685842b002a00f67708453059900c6183857b0272083c1738031009e15841ef859d0b320e0c1c383b50136025c1ff819b020600f2018c57b0272083c027819b0ac20b9c1fd8031023216742cc86530079066e17381230f61013e2bd8139041e0b9c2b3804f0f6200d2027c2e707f6066c1938299023e15842b382e7006a125c31e8dc30bde15c411c8585009e0f9c06fc46f06921002027c035092e037c2e782bd18ea0e6c1d381cf079a08ec1668bd3009e2cfa15ec1dd074a13ba0cdc3d91e3900f60cd842a8063158415e82e707f6159c0918119023a0cb43d88dd508560ae415d819b03be16541d2803d00620652100c119023a3824100435b9526190c5484233846610aa199c0a7014a2502183c20f02c202d2124c0df05ce09241964239862a0d6a0cdcd8f0a1e332a00cc19b0472006416642398472067419942c5887a334215fc4b11b250af626c8eff03b908ce1f685fa8273083c1738307041e0b9c2bd81390b160cb415d89651d8504e62bd820f05ce162c19682b9057604e4298852b046614942b5854f1baa383c0ef42338a322404107816103820f6429e4139841e0cf4107857b05ce14642c581610c260b146ea80b50b3a165419682bb03be0e6c04885690086175c17c82bf057a0ae40e083a5012e0e9c08184170b4e0f9c29284011bbe036c08e847b02723c7c11941398b4a16e42e286430c6a1ce43368139114e074c46b45c5814a029c4a245b99e1a312a2d2c5290b4a190c0e989668b4b2a9c2d288fd12d2054466d8e9e8b4f184c162859d07a6240429e45a5814e29ea29ec545034a14f22d1ce2f03bd163e62e8c79018e34c22c5c29f041d160630f821101bd15ee112820e8ad700cc174860e80f734fc03d8d5a8a8b249c32189248a7b26ac32189a88a77251432189428a7325a4321896682571be4095452994f6190c53c45219502190c541451f93be190c4ee451982ca083e10789cf0ace083c282c64913ed13ee16e82db11ed083e2b3820f09ef127413144ed88c2008a107c49d092e09bc2f2820f057613b2271c2ff09c513b6276816a821b0ba408644ed820a384c08f857a89c70864724841a89af0294053893a89ab125c70a44cf8b3616642958210899b1454284838e821b179430585350219132618082fb12a9131e050871c8853125c2b5440388be118447b410d87ce125c2f284cf021a100a212c429021b10940868d1e898b3ba409244c195ce23bc6df8a9c84b7042424c8caf04b6109a1e6c131079912ee14584fc8403080404b8024895334941308d3e838f18740d681c689370ae40ca448b814a250a05dcc77195602ec62a44099a12331c20444878a82045a100c2010049106620c80b481eb0e5c07a420184021c82081c10d020510b61f3846f16e110464b1864312c1040e0818024881f260c321898087ff08941fdc30f1dc50f1e4f5812d049600ec112855f05d6259476282bb18e50e4e0b2803a866b175c348427384ca15d413940bd98f234c405e8cba807704b401d8de70aba0f84126861105e20e4c1e3833509ce01c479a8091068a241c1fd8907165225d407886810cda2d7c58c43fb890e284451c86810cda04fa1deca6f01e10cd6096803b08da157431483e11bce139c79a804509d20d342d983bd04260cd41fcc1d90b310ef6096803b09ce2e6423d809100e20e4c1e383f9077a2c2c1eb84c901a10ef61de866687f3256c57e8ae9014a0c3434e43c788da157431483e11bce158c79585ad09ce3cd4022834d0c9a14d42c981d9044d0ef66b784a88727058c01dc03b13d10de617a855f0726092a01dc12d0ace184412682cf05e20fe401d89cb0c8e0de41f58909148e126c4bc8093043611421bcc4a9148a12bc483403b86f20cd401d83fb05fe120c0a886470d0235bc1e383bd0cda1aec71083251212237414583cb11cd0fe623a855d0c5216a430882f1056209341fc841f07fe191c5948909155e158c79585ad1636076425181b515b20a5c10643ff87f2107c30882cf049a159c4788a291c4e1184049813d07b23cda1fcc24d0ace0fec32383c70ac60a341fc43fb91e228a42a48a6c87d715e425d8e15087a1a442f185dd05e6061c74743c7920e0ffc54343bd8916291c501892f14220f2c69382d11d922872026ce0b009a041c009842c85e70994793426984261652072c3eb01c9022e20f808a825b27b4134812d05e605a44c8821b13950cd61de84c685e704b40b482f3025a0cd4265864513dd) (ReplayFast.packedGroup 6 0x166c02bc52b02f50156185856d0a4500f601d8055003e00f405486470c92015c72b81ef054a0eac2a48a52815300f472b805703de0a94292839a80af395c15280570c9207cc2a48a4e80af015c47a403d8172073415281b10c8e192474e8e570612120c0f783cd164606ac10a80a91a4e11740f486851ade15a435186fb03e2064c24f83d307aa2c5c29a803d02f6164a0f5c3db034906c672b81cd036102e61778e57093a094424b82a50172349c6b786bb03d6192452782151cce07a4144856901d2370c24d863883d7395c0d8cf09082102e613a8e3e80ab061472b805512b619244bb40559cae00840f783a48043257c3248980803f266c02a829d030a007c1728021017225940f58225079200c4152816505720aec17c8c43046a0d040d88643128a299c46c8db901fa09520d8c943152a299426c8a80817302e40d88643141506c605c8643017206c40fa848308be188c6c0866d0cfa1bf4399851b0a520b8c22f8f310b52189c2a1864d042617142ad41f582ca079e32188d88363188c29d40b9817206c42308deb14122a5426e8e1c8363059446b8df703ce0aac46c81f511a2232c18684d8817337ac4a14021803e015418a83c9003e015418a8083042605940e081850362117c010825f01721464010855f08be144a2bbc0fd07b20e8a28cc8cb0a270f641c0c30501fa0e8a12fc47d125222746c083d9070106c600f8055030a06c41fb894283eb235c76a88ce83630b9414e83f70a25007e02a81850362117c3248643127629d40f78a6d003e24ec24184d704bd007e07d80fd003e29720f7c29d05521b3402d8571009d06c602a8185093a06c40b58df702b2146453941b1830a12740b5818500aa06c46fb8a7303ea0f64241849f03de1bea0d8c93b1286191c1fb894480ab06c42bb818512820a643118055050a0d6a02ac29905ca188c503816511aa024c1ad87b1042602941ec845880070154001813a8aef06140d889411e520a64172835b0a271ec414281650426282405283d90a25157e4ff80a50ab70f6478c41b19cae06c21c6c38d14e10d06230845d119d04e628c813884bf053433f80ae83eb117c22e8a80836307d45384185830a06c412f816114a9097e0b08a7104be0d0453a425f84be29c22a7c8d51c42281a29ec6d91c410d066f5864314e506160c281b102c226b2163c9b70c8626d20c2c1610362061412f89ce84af14cc163420787be081a0ffc61d087217bc1a0839703fe172412b809e860f14fc183452f8df602ba291c217035611fc05383d919161a9c35284330de202ba0c2c1b1030a058424e852305da184412845238a4615241d3418582c206c40c289d28953133430141858362061429141a3895233a20c2c30b0902190c297803b0a7a06144b28ac70bb615b41ec86350346083a29ec6430a92395c517452f8062079c292c5490799148e0b0852302b623d2291c15b1bd60e6a069c3d9014e034c05740ff842e03fa28dc3db093d0d3e1a7842a8a33191c3248a94871b191c54941f58c922a420d7c1af0e4106c60fa81b114b207d40d886491cae2a420fac1b103ea0e343238ab904ee23842a4856714290e360fa81b1049f192455b41f59cae07d2117c46108ba23fa0fac15b04320bf40d88323025e1274128864903e618fc6e6832108c215a42ba83d908fe029c2a48a4f00620bb41c681a903ea1a94378849e83e7192448841b18362159c11741b1845e06c46f589fd03e6232413b864714b507ce2308e210cda1bf405741b1845e37ac32381b104ca056c47241b1845e37ac3238323049e00ec23081b11cf618fc6e685690bae15240f98a0c849f09bc0d8c549143103fe0d580fe830b0bb414e812f063208c412781850362075a289cf1911ad0a9e37d83511de908be289822e84c31784153422f8c9226d20f9c0a707b2086405786fb05461a7c117826103e5144e12f8c98846b0a742e085251e5a183c30a82350a56180a22ac6d508a9144620f8250876b150c1ae41ff876a07fc1a485228a173c8c62e44fb8a0e14da277c50f022d136607e85db0e2d099623a855d0c5216b430882af0ac612341328eb3022d09f623886290b32170c2d981d8846f0ac413e40e3846e038c6f144c99d6a02da258c35d076a05dc31e41a7891a373431f850f034d05ce246830f02e512ae4d8822b137d00961da83b706960e5c012437f9bf2322a0b9c48d034e04842ab8173030d05e61bf817884f339bc55a417384f22e2a0b8c17102e61aca229c52b0422168a222c5790d22178c4c74191832236e2210c5310ab61672104c5ab0411105e2da818681ab03541ac424b8456142a124c5db098507160d68311044a0b9c0e2855f049611141248c7284ab095434040d587761444663820a80070354001441187b20692187c4ad0aea02da0e1c2230af2070a178c965055502e664980b9061e007a142c2e716ed070e0e1869305090aae17885bb0e060a4411882aa87e72444321891283231a1c39e819084ab19b43968254848315e464984aa838f09040e343ed9b72286a13fc613050209fc2958420879b0f34518864914a50f363238643145d00de1868d6f0e6a2dbc29380fb014218bc01b85691a163af431a43c787da2de21d5c39b0c9224521d3ca510c8e28b2180ca510c86293a160c5770581006618089828003000400c43a58822))) (q (ReplayFast.packedGroup 6 0x1bf420d853903d711f428d40ff9e5207ac32180ff126a39746b786fb08c202ba07fc47d02a203fc2a1804d074a259a0f5c007133211f40a880ff0a8601341d28968808f3ca400383f306b6011c0b0840e808f001c20d86810cda36fc0fa8461000e08f420d86810cda0e540f5804683c306ac6e741cd852e070e0eb8612833715341298ea107a1061e29a8345087630720a5c41b01460c241bf402f860a03f4017405183560de2011c47d004500be01784310745001e0288161000d01460038f2900a1034e23f80d3113504be11181990566111205bc2e7066101460038051025e05dc0a5822303863b941fd871305663854224843d0d2217c42bc830f02f6393c1af83b909c202da0a5c00700a2052c09781770302066c0c389a6833705dc0c0847f11aa1a346b786fb09e202ba0c0c8a512821524499417785ce0ffa097c17702960144003818109aa022c09689c11b7204bc3404181800e05dc241814b00a206040f0812d1c0615a40cd868d0612028c3428d6f0d461bec0e681728337298c0cd869a83c322ec0c38a631b72066e340866d0a9d061e23084108303001c05a817702960144112819b1176269c16d846109061a34340866d027a024463a41779246052e1f7800704e60c540a5857904460cac0cc414b800e0a7c0a58007050a0704096805102ee261c4ce8db90d0219b471088ac82ef11fc3468681061204a4142817702a222f430b864f045622ba0bbc68d1ade1bec0b9c3f9015d052e0288007050a246448b85491131034e1ec832d113101460b28007800e0a8c4e7400783c20a8c154841f04ee052c0b9847f000e235453f83d909d9001e154841f03c209dc0a58e97001612340038557054605cc11786b100a218fc6e6850f064208642b38713053612c426f84eb030234bc0698cef09a634d20a5c1e1055209dc19a803b0c7e373428785ef030e052c152841f00161c4c2468321053612c40bb83df0ece096a19ac2a90c7e373428781e10546102c2ff859f05350bce19a84c28553078424e8546854709940f041e9825a00841ec8ac5060a07a41c041e183c214144e7428b84423652138c5e50c2507a6218845f089e00ba0f0c1e10062385c137805b0bca15a40078613051238641798271133e07a44c542718c920b4427189a8801f016c2b882a9092e14d4298800f084907861f7812d08fa07841388155083e0a3431f856904ae0f64458899f138e029c22a820e84af12b41ef825684e30784096847d0c9214f420f863f0ad222f44d489c307b2029c10c828b0546083a0f0c12d02b614f40f086910af2385421785dd089205ec06f85310b260f4c1aa89b883c3056c29e812d078e09c417981e10aed0f1e1e38a5d158e117c208453d8c9204b429e86910bae0bcc26189c28a7b0bcc324853d0c92270a29ec017043226a2215c2d10e6d0f1e4a7864912a50d5623e8271093e1bec6b78db905e72474324892481bf10bc0fd82f28153037c39485af01510ad65108643144500ce2b1803308560d5415a811705620f1a1eac3d509d9149646084ed144d148e30b864e8a3322a432188a68a2f23b432188ea899322fc32188bc849f093c550420987ca082218dc31b091a370c26480b7087a155c314405180a23732289c17b06b9139632389f889b3157432644b385fe2b12212c5e5084a016a0d8c5310361117622e851a804b11bc01244af862e348a0f9c1f311e912662348552840f1564103410185fe040221cc2eb1b9102e620580b8861f12dc18743c78bbe0f1a139c4ad04e5109e00f8a56807b08f401e41af812e06ba1cec2f51d850e561a28e9f094e036c048839519da1394090439599da243c1f485cc847302842b48dd082030c341848a7481c70404071412f8cda08e2090c7671b6503b61f384990212109c6628515025e186c21c839502421cec79c825b073a03b4157862a89371b6425341fb83f61502216ca4f0c9228b20b8c42d120105462578e5c80071cac3988d6f1ad2053c6b78617025205440b88002889f2bec07e8ac6885b059478443ed87da28a2211c2e5053237221fcc45f08c223121a0cd0b0682371211cc23913290f26451818d196908e671088ba841b07641188291047208340bd83ab83f635fa1d2c3db06590e6e4548e1d126d0d0628b842a839f073c3248647162d0cb629e820e8153076405443018756191c1cd42ad847216fc2d882ad03f605ec0ec8d7e85570dac6a74275887e37b212fc3df058205ec10383f8846733a42068d4a83ff08cc21341f188ba06920bcc9550c86254a01ec0b9007a3ca409640b9817200f400f818502f200c414c83090906059479481ff085a07c412f8643014605443408d6f0cda1bec48084831c42074c28d85d7183a28d212fc5c5053205940188f2903fe10b40f8848306120544340866d1c4226620f8c0311e5207fc18484830d1a028c3428d6f0d461bec0f88643089e23120f8cf291202231c28d8217191623f42b4853507be07c460e41ff89060fcc259830082f300c414c82e5062a125c21187b102f2059431e85830ae215d42c4845703fe09564808410842b2b8c3218ae083eb2c7c3218b2083e30b2c2c941cd842e322a05cc03d003e061405c41b18a56161c2c681939afe045a05cc0b9006207040b28deb065a190c49b8549115102e601881651266152445240a98b32) (q (ReplayFast.packedGroup 6 0xa646e4801f083635bc37d803d064602e4013823502e207ac19e851e808f001c02882e50532372400f841b1ade1bec01e83230172009c01a823502e207ac02a86830caa011c05f85d701060ad407e8bdf1482190c51f408380a200d4013800705ca0a646e4801f083635bc37d803d064602e411a817103d601540238f310b7e14d405f81cd07be1884129859308ae0c1a01ac02700690156003805105ca0a646e4801f007a009c0a88165099101460138007058d009e0b28f2900460c540038027016e0144088808302b2007c109890100aa104448b40559202001c00f802300aa1524069405583560c540518e850a5d01460138023062a02dc003832f003e01441fc8411125501460038027065e007c01180510a92227a028c007004e0cbc00f8255004e07040968315000e07e4028812f003d014620d81511ade238c37d845f015d009e0118007004e0b9414c84230f620a1400f81810426106c1848d6f0df611440b98093117500ce0038a14804f001c4d94023800e107c0c240078046093400380550066008c02882bd08fe009c2ae829b1e56158c2d681d9036a045c295859307a60f7c2928647118e29041ea8a3680ab008c126803300460144013855d0536158c2d681d9036a045c295859307a6001c02a864709020cb4458405580aa22fa036c29703ae322202ac47f06590146013800700a100c634d80ad1591009e0198023038a059417581b907b211fc45d832d1329008e02a80f50066088c1888031047a05940dc829f02060ac41598161004604b45c3802702de001c2a2848301422404003823d000a3b9407c8141024a03ec0a686810cda132400381a90c8603fa013c637194201b4262402382ca00c4480800707b2132401180268063001c27b81650061011e6e58a36806300c40038c988063001c02381030602100c24e800704a200cc11082a50062158432681cf07b203541a881eb1a5e1bf437f866d0da6129c74f8091018e036c1bb833f0241040e01982e704420a94003816103720fec20783f3042a11846dc86810cda129c02ec09100b9011e00384f7008e04b40198007006a088c18881b9053e05bc1598409020614c4295856b0ae6263a081c6150c261be42de82cb03b20d7a023c1030c86001c08483f3053e058428c840b008e23ec05280f10d0a35bc32b86fb027307b421981ea8213190c07a829f02c2118420580470212388449a8a3501e219fc0f541098ce619b46b786fd03d603c44b34103800e22fc07a829f081600cc111804701aa001c1ec846108fa08f4196849f146e1bf41a8866d1a7a3a7c11f824319ee09746aa40f5800e00d2023c3df030d00ce0198567021100ce0038033008e191c4d540d188fa0cb2023c007008e00cc09c824d008e00cc4668007008e00cc1b084611c3a19b437e86790cd619cc6b7809314ea120409c81030aba0e8414d8f2b055e16a453584a108ba00ec534826709b2297410983d90d360344263893a81cb14d41ef8099068a03941c48065012a1c1c07a8dfc806700cc1268109808e015600384f68067011c0ba864700aa230400383cd0902040c2ae83a1053611d479582af0b52289c6df84a10ce619b401d8d6f0dfa106c22e892d144a042438e83df0066002c3898f3e80ab01540bac00702ea07444638047000e28c4081829b1e5616a452084a30942288c133803a83a3152400388be82f30a6c2d686110566158c795855d0906106c0a586811ade15a433686fb0aa2388408b89030a5611742c983df11f905d60038047079a15241804103808e001c1c68007008e1274128824d000e011c1d3854911ea191c489405189ca273a026c1750cde02ba023c16502c2011c7948007009a04b415280510a76077c0e882671416299c7578e2080a3099c00380510a32145c0948309083608ac34081030c860c9c4624103922a148c463405184ce001c093846105b6014408186190c8606a43398d6f083605e40f08934835338746df8a3e82070b6c2308127000e03fc3398d6f083624dc0bc89850356079a07fce1d1b7e2902028c2db08c2099c00380ff0c32190c185810302f224d411580508207120432183e708de0b6c2308267000e106c05186810d0a19b432b8e1d094e3a7c15a809101b608ac48f8401050e28d41a581a907b602d439081d30ada040c2eb834f079d03fe16d8461024e099c00380ff126e0e6c0bc8985035619cc0f3c6171b9d03fe230800708361a043368e1d13310136794800701fe01340efc1e711ad0136794800701fe011c23081df009a148401184a107b616a4798852883bf11840238f29000e0b9c11280b7067a158415d852903be07ac048849a809b3ca400380ff0a76011c14f804d03a3190c50484dd1c4101362308a0b1c4219cc3368d6f0dfa36e40f58a670a52066c02640ff808e3ca400380ff1202074428c8e5d0d0235bc37d81eb03ea0cf447d864311f907d639681291e52001c0fa8643118a23ec10b814b064e02fc29a83df0ad2145c129859283eb2454463890311fa118c10b814b0a6a0f7c1fa41d19e52240400381f508fa001c117864303a224d44b784a1074a16a4798896683a3054472e81d1147d08be1178151130a08244b8422f9482082452940ff9e52001c26480471e52001c23080ff03eb0b9c11280b7067a158415d81df0122129c339866d1ade) (ReplayFast.packedGroup 6 0x26fa0a3c00711e5050e00388de8273001c4f0412f800e22e2088c00711a5043e0038b2c821b001c5474105800e2932081c007162103fe0038a7681d7001c51940e98c3e188408b40d5855e33f2068c1d9090d031e25b8297039a17ac0ce8507095d01462ae829b058a0ec41ae400f82ce00d4003824d02b6059c028809d00460e4c00780eb021a247c20480e8801f001c126815b02ce008c1c98051013a03442f28e170852003c06340d1800e03440038ee7193603fc081821b0a62041406a8e728213001c06841058bda0a5c0878267062e183c2b785d281d339a407440c78c2603cc72f8289018d040e0038ee7059203a606a80ff17261aec6b780e9015a25f207fc0070825035600380d50c8a09e207bc0071ce103d628580f51aae0dc46a240f586ea3c6a074c00701d103ce00381ca81d300c44bf40e5800e27d206fc0071da5034e00389d8813b059404e890b01a502760118393013a003c7068270818f031c49040d5800e3362069c16704c503464be897e8177378408b409d82ce001c011839302b6242c706809d05b2041420c81450b9e047412886b11d4e02ea063c0c705ae39ca063c00715662b74279842a812b001c5454077800e25ea011c0070046059c03b40838bc213d2011c167000e008c04180c7012a2a640b28a9f01a62ad43228ab31216056c06840d3800e2a7c54c8241083e034650989491d7235c472d4095800e02546f981651949031e0038ab1010705940038023010600d4063864501a2034c5fd8007083e2482069c00705fe034c3488eb90bae3b7c2688a1e81a7001c56f84f914990346041804d0c46008c1208262818f008c02680831be602e63118262815f001c05689508107020c042c00713e5020e00380850106056c4908007137e001c75c824a8107020c04acbcb1bea065c2db854b0a560732042c0070106008c0428095165e23a40038df305e62b7204ac023000e0fac4fa4085800e2c041f58b0281070934013c0071655008e0b38007004602140b2815b000e008c0418077000e252454f809505ae3ae4013408382ca020c0118055000e2a7c04a864507de2ad204ac007049a2aca042c077084d020e011805500b7001c5584055800e01da011c15b02ce008c023c0071241008e0b38007134a011c0118623192e08f401180470646014416e8027000e0fbc75c405182ce013600389f0808f059c0b28034807b001c6204035800e2732019c00715fd00be32a83c50829008e0b38022804f086417e8e491cb9008e003824d13e500860d5826c803f05ec08b85310b2d00060d68317070a076411081ad062e0e14145819d000208440ed400d814e122a003c0211cae007c006815b003e015400f8007004e0144010800d030a0af4023802304360c741ec80d11e32131c01d4023800e009c4d6400d801a009c003894d0c8e251a010c035003f007c72b8007001a008c00f82651295007e00f800d0c92008c492401f800e009c011800d128e007c1fb895e803f009c011800d003e135401d80210d2217742eb842f12c2117c003894702f600bc0ac83df12b2255c1f282a703d5007e0198023001a009c003894701d20bbc00f896108be3a6c23b8ea3028e024402640338046009c0aa400d87b200f472b800d000e009c028803d00660af4023824d0aba0a6c2b180550b5a07640da80a5022e3c642958268808f009c003804680ab009c00388db0c8e2392019c0070066007a028caa10c8e2ae2019c03d001a009c00385670066011e50c8647141d00ce006841b0d0219b401e824d0ace00cc0138007042e38840bc864711b500ce00380331c42238201ec00d006b009c27b402f9c2a112434885dd0af20bdc06f400d806a3854224800d0d2217742178579005e0a740bd869901bd00d61ec8007003e00bc006815907ee00d40a18091034a116c6088900806b00bc006815907ee011a017c00d04ca00340138007005e04b41528e1700b6007c2b48035142e1924507402f87b20034003802f0482007c01e80470c9207c45554047804e3c240d2403d800e00340178241003e106c6b786fb0d0a195c0518561029200f432481430122382c09c8aa4807b009c003849d1546117c0f58a9d01ca05aa017c00d000e00f400f86911be6175c0238649005e2a6a023c027000e00bc54b403d834a106c34380a3001a04a40138007086a117c5518a17006a087c2b48c93153500360068567001a395c1ec800d049a00f40198483065900f600388e0806b085c0a5400d8292009c003824f001a0bb401a8579083a071a01ac00d000e007c1ec80270836001c1278483006a3a6c0f940359ade1bec107400d806a13540138007049e0f64052803d1c2a10f417780e9028e024401d84470d22175c18f8579090603cc006804705120a3c08d8e5301c236ac0c680951df209646f28229042609ac25980aa808f0bbc07481950462394c1e4400d804e0f6401e8007049e03cc01d8149005e011c147800c808f009c0f4864915c100360488007004e093c1ec80a5007a0bbc2418149001a021407b8231067607a410982ff015500f60138d12806b0f640138007003e106c6b786fb049e120c01a81f301d20bbc01e8091028e116c24f403d804e110c0a18a2c806b009c003801f049e00f40a8842c804f3ca400380510846009c0c28545008e014401a800705ca)))) (q (q (ReplayFast.packedGroup 6 0x5840058262832f03240618e81026d064e0b586f4832305a4051c161044a05340c880470446028c0d58213065205940c98a05025d064e6b78e850a4e03920c8cf290109063e1cb809e8317185430981310b3506262b980f4830306040c48958830306044b7800b12d9060631181c5030201c44b8418982d207120c0c64512dd05f617182e1115504ce23587248263167c27740cf819e086410d89a7132a132c6f3808b811627e2067c075015a0294342866b00e2033c4fc80910c8a139c4fb4079826604c41a9405d80f201720b5c3d700b905661b8805c82ab0dbc02e414b86d601720a3c36900b9050e1b3805c824f0d9402e410f86c60172063c4ad018d00c60788030821b088412040dd88e20372081c4e103e9000e233800281ff0c7c22240e981d20cda07ac0e9068503ce014826f038205ac0f781c1001d00766d2801d0c5103ae01d8e07025903762d98e3a81af03d41c8805c816f0d4402e40a7855a0a4402886990106083204ec9f9139e022e32289f680ef058c0b0803d0c461442015c02b03b901b61c7822f00bb022c053805d15de01c40c0405d814e022c03680b70b520174053808b030201dc4598b99088e1254394809d01b6375a05bc08b014e02dc036c06d15d903561f0855d04f902de03b88b308ce0b8c053808b03022e641f08495013a1a04336872d09b6189c04883b480bb029c045818100ba058c4ab405d814e022c02e8ae90116029c014818080bb029c0a4805d0d02027202ec0a701162b9c05b805d00ee22cc232866d1c3a28944ed80770116029c33684c105da0a3c0c088b30d722bb46bd80db078236ec069c56107c23cd205bc3e5091e01dc45984650c32049c2ed8db901fa00be0c886810d0600bc33240a782d2034a04ec08b01e2255a045c08b00e2034a045c08b13bd025637c81d8811701b432289dc80ef059c069406d8016276a028c43f19710086248851c8017002c311806d007a3cac1f080511731002e311806d007a0f8c005855d0042164a036c55d052e002c0368565011608742208de1022e14ac0e1406d811601dc0058f290ac6184415882af056635fc08b806d044d022e2d6823b087e18a203bc00b0b2a0086295853100160a6c30885ad0566064a005c00b0c46025401e829b0c22182403b860505620abc13f400b8c46025401e800b0aae152c0e6400b813a188c04a803d05e20f2c045861b0b3a37d410982c9052e185430985b700ee175c6ec81d7004214fc11780a7006e0bd410e843d02d60c6406b800b0281029e04580950c4600f42ce82970c2a01dc79482268043159c010409d9e52159c26c829b00ee089a04ac55d19d601dc5e78095011616746f38226812b022c23684a50a6a3cac028408b8c46022c1f0803c81170f841e585891db20a6c03b85850ace136414b80f30c26175c2f68dd9007600841a88d2e804303fc0758103014e008203bc5b708e5017602e8abd02d2073a02ec1cf00ba2b3c0388f4c80bb01dc02e8ad080ef0994566405d839e11ac02e8645159a2b3c7958051094901761f081ce80870bac1fd4037828600dc0458150806f050c0a38055013a0b9c1128037053e06e405b810d01ba0eb42b08dd501aa010c0c7403780aa0274173822507f600f40b0807700b6025408782b7091e0a241258197006e19cc02e84da828f0b9c11283fb03b606e40e34143809a058405b82bb05720a7c0a18055013a0894173804701ca074c06e85d7028d050e17382250332013204ec055013a04ba06ec2e7044a0fec01e816100aa052c06e805b031a06e405b8143084d052e0b082e7044a0fec01e819d038a06e405b81a502870aec2b0848481bb0b9c11283fb007a0b8c0b08dbf028603742d586730cee150c6b786ab02960a7c0dc8dd502fa091c11581950316076a0a5cdbf0ce635bc0e380770456062c12284790129051e30981f708a502e60b080b90079050e6df8d9108c503ee15982b10622123c1868d6f0e6a053c29380fb01420a047258dd0827304e40b982d5028504e616882db028d03b60b2800e807b0214794820f010a00f4794816a807b3ca402a800f04a600f414d85a9025e055409c84a30295037e0f98234807b094c794805503e6003c2ae8f2b034e03b415081eb007a17f46b08bed17d6159c07b80df03120c9467986bb02b206fc00386b284a73ca401a40df81be051c16d8172849f029405381e0848700ec011816a830f061c0b981471dd606a2120c42103b2133a07bc0f7006908c6007816a845f3c0c117823118b508f610b814c8223109c0888dbf034908d601a814b025e055409c81e91b7e19d4215423186d2317a117c375055501be1bd806f1c49088e1118150845317f4746421f816a06ba10ac16b041f015400741f5870e00fc1a64007800e12aa0a2c007028907ce0038eb883e3001c77341ed800e3b320f5c0071d4907a60038e4683cf001c72f41e1800e24fa0efc0071519076e0038a6083a3001c54c41cf800e2b2a0e5c0071585071e0038ada838b001c4b541b5800e2b4a0d4c00715e106960038a7c833b001c58e4197800e2c920cac00712a106360038948830f001c4ae4185800e2c020c0c00715d505e60038a1282eb001c5544173800e2a7a0b8c007143d05be0038a4a82b7001c51d4159800e29220aac0071361054600389a4829b001c4c9414b800e) (q (ReplayFast.packedGroup 6 0x8c005804c80471914042400f8086008c1ef80270c4600cc007819100aa07040038077025e05142e780371a6638542bc82c1087a11242cc859b0a86321c04880c90766341462940238086009c31180230322001c02a8145080d010e019800f0485008e003800f00aa009c3118033025a008c0e083ef025e010c02d8017041206d202dc00f00aa009c3118033025a02dc0ba4043830208240c6402387de009c3118033025a003c02181cb0046061a021c0270c4600cc096819104e60d6405b8d2e804f009c01e8043121601f40464043807a016c01381770309009e01e83ef017a00f4013831b008615742ce8df501460232021c5870afe37d4021808c817b00f41878033001e0f7c1ac80bd004e3ca4126808c817b0f7c01e800b1be6324c096816f03be003405a8589042e02dc64e405b807a00cc191808d004600ea019c0330d6200f2019c0550c4600cc07984971c2a06442e78145001e00de05a8007049e329a019c6b101e603b4019812e801f01540b0800f006e04bc04680f3007a00ce01981c7033a12ec02d403782c20154007808d03e6058402a800f011a00f409780370352072c27e8172806f058402a803b000e003c046803d083e188c09c812f03ce0c9435e866d022236040e18037026a02340f2805501bd02ee0af805502ba003a059c16700aa03b2058cd4318ba050c6a540a985aa0b4c455408d8376013203fce7b009901f60c8804280f306440b0803700ee05940058085008e053409780a508ce064a03bc3df0a6a3cc405f859b0306081c098406b809a002c1f7826280bf084405d404f81ee00a402c804f034a3bdc07b81ab00be274c186816711621fec6c0405f80b2013c0d28ef701ee06ac70c82131462059c455817d08ce017c1f080f10d0219b409d80db00a202a4516405f81ee01640b388ab009e00ec70c8005145a289c1f080a70412283a02cc04f043603dc0d580b0809f016410d804e80b3016407b8e190426272406a89d080b3069477b80f70356262c4e98167077a22c2027c99700162652015c0b702d63162012c011018a00861198d5c802332fc642840d1961001600380bd07ba004400381a5017a084c02c80210022001400380bd0bfa124401581a5004900ae2fe805f00ce01ac26681fe8043001c1f180bc8023001c05e83e3000e02f41098ef30246004470c80cb0405004605e8ef300fe01f403c81230022001400381670426069c265804f0c6e17f415f82b909220084105850f0ae611ac015818f01d100ae03f807d0401008613d8340800b008400281a500ce009663f8010804302f400383e3000a04647794005818e080c00380bd07c6031c00280251de5001600380bd07c6008410982c1018e00440b381a5010e3b9463f80051a1a027c0468257034e017c01580b300ee2ef2063c007017a0f8c29a80c70c26048c77940c7817a001c0d2821300b3004463f805f00b100ae05e838b075e001c10982a11ad6311c01540b3889a031c7a0407781320d141c5806b010e01dc05940cb8a6a14040db86130842060c09840b18c8a266203bc0770161031e1028188809f002c26585010a6a06dc160816d0ae6078c37c804f05d23b6a02cc36d075e05b2015c2030426132c028825f00b208a2012c025034a248c00380cf139d00460d28007004a059c05e83e3042601c4273801100563bdc06388b113a2262c73c8030818f086c4cc8645132d00ae2b0802b191d004600381a50426386405a8561018206bc64781dd04ea01f408c811d06a635dc00880d8817b02f406280cb019a031c0d28d8718d902f606680f5018e06941098d870179033607a80c70426163c06680cb188903d61f08006818f031c0d28ee5000e0f84063800702ce1c4c1098f410426001c063802502ce1c4c0d28c7f00d60414036812100ce014402c803b08d61294249847b089a159c05a80a1012215a4102857f0a0e15cc79a810d0a623c2c2d780f50152126472880db0c1e0b3c2eb80ff026e26e40a989d2826f0b3470d86810d0e19b439e81370c6a22fa090c56101a6166427084fa820b00e40a040c7800e00940b381a5018e341c1f080e30baa132c6f38104821702944af4105814a03fe48e80fb924e191449240e382d632ea068ccbb1962051c65e40c7800e0f84779402582d2001e0d68165009a03440e880c7007a009406d81ad006e084c14f81b9056604bc07f8d7b000e19cc0b88d6f0d3503460d68037047a0542063c0d1042e074410981ad02ca010c0a8812f010a360433980c701ca0fbc02640d1835a00dc0a640c78526084c07d82950099009602681cf03a201540d6803704260a7c0058165037a0fbc14a81c505620acc0a880c7021604bc0e98179020a03ec33984db1b7e02440ad819b01c60984090802506920e6406841d38426360407280fb0ce506f60e78151007a06b41098165053e074401b81b9056603fc097814d000f119c0f6861700aa084c0498d81000e0394336833903a606f42eb86bf190d074e24787390d0218d411c852683a3069402341cf835a00dc11e41c582de085c0ef84390109070e0bc815b02de082445541c180460e4a0dfc4171b0906ce6f38a2c835b069410a41ab899638620bac18d02ea07441f284b4834f06cc0d6809e834b058c0b081e902c606940b08055042603dc0d6841f073a09420d2c41f0333) (ReplayFast.packedGroup 6 0x11c07c817b004e083423d8e950b2602442ea82f90ad2002417184591af619a433981970e6a18d44934009917e19144584007800e000400285350016015402d800301660f7c014803d00e201e422482570012003c32683b71d32164c0088221001a040471186810cda27444f285f51179004600080050a6a016c05983df0052004c6618e1f02460254113400f80120004014800504ae01e4038803d000e0f7c02885350016000c02d854d0ac2073400780e70022294c5178a21015a09243408a170cda2dc47898465147d004601e801116122b9410d80ad002e1a0455d866d16e22d7c5914011861a122405280310d021a0c343866d0caa1cf470e855516be10c457a80d515aa086c1ab80fd01560efc20a400f800a002c05988bc80130004014800504ae01e42248071000e14d4005800301660f7c048835d0e0e15342b081cd117a1224094809314a628fc510861901e20f9423280fd0bb600ba003c0050016015402d896100e203ea002c071000a0154000805b01660f7c4af8b0711ea0c340038b0505c6119c0048d81027a28b40488561019d002602d805512be000c3398d6f0216388a003c00100b6000c05988f500aa257c1ef80a3017a042c16f8e230d0219b42aa8b5f15e5001602a800100b602cc04585670152016400c8007000a0a2408f83250d7a19b42ae8e57020e0022003c09100fd001600780010116001c08c800500aa000c0218029003620f42ae829b04ae00742cf8011014a248a00dc07f0115003e0008007023a0f7c028890e800f001400083df07160d140458001000a0f7c036852d000e015400c8567014611ec059807f0c2202440208bb3001d006617f8018801f003c0a78922801f1a043368009806e22ec5af89e2800b022c00080b300aa001449189f9117603c43408e57068a19b44d98dbf13c5001600083df0116028c224856700b602cc014800501ae0dcc7128533086e01bc00380150012004c06081250b1a089c07c80dd018d001600083df011600a41c180230aba164a001c0290195000602680050002000c057400180b60004014800f1e4a01e41ae858d0ac2013c00f400f8052000403683bb02d6055a002c05b000201fc038809c8003003c01680290382000405f8055107a034401c83af000a0204009833304421672007c001007200b40078f0b0199003e0008005005201c4010801b023a003a010c02d075e033200dc001023200b4002802100b600a403b80eb00360182010c03519ca01f200dc029005a000402a883d004a00ea000c16b005200b4058803d075e03ac038804500da3c2c02a84e1073e001400d800119760ccc01084b90a6d00860ec80c70a1a00d4105400180e2015427080290382021c0e48c7f00ce00842fe8069058608dc00080b48037047c08d8021001f03640244005805a00a40e08055000a004c63f80c9016201b40228f0b013e34b400d808900da14ac02a8029001604b402d804f003e06c413085af1b8a044c042802b00ba003c061814b1961003e67d81a300f5001602a805b005a02ec04b809b000601b4785803f0b0e007c00780050169003e016800300da3c2c025802d003e01b402d8005801e0984002404b80aa1754071403f80da14c42958079089201540288f410606017c11082e9010602d40d08729022a01cc077402d8052070425e8561005234a47928592800f06fc003400380b600fc09180030206323430a4003824604740328029007601e42248051007e04641a48b7d0e5216bc0a080811aee014c03180030506184c295805701a6001403040038246047402887290b5e16a403c8b7d07e202cc014803b00d611ec005803d011a181401980d10426037c01685c5021a076402588bf0b26150c0cd82cd016e119c31387310e6635a432d8d7b064a08fc001894c816f02944c2402d8016191400681d9018a02dc1e18ce31a9a34ec68c802d1981037e059806b09ae04340ec80c91162031406f83c318f1037e049898a80cb01940148c7c81b30fa42cf872881ab176c55f864515a9034e2c380c700be089a00fc01f1a61033e1ae8078819b02c4057c0790176112405780c98166341a058c0b10192315c0878c5a8197016c01d40358a1216440288035032200ec05b816b1a950326058814b02b23502063c11703b207ea062cd5f1ab2051c6a940bf817e350c6a081471a8902fe05f8d4b024e355a05fc10f02aa353a003cda7000d02f60d980068177034c00340b98266001a053c0a7000d00a60148006815f36a4003405180a2001a051c503000d02363928006810b1264003407180e2001a03fc4e7000d01f679a800680f32e64003407788d2001a035c495000d016e0b4800680ab058c003404d87c2001a023c4a5000d010e2368006807b11ac003403582fe001a013c00717320f84289402380ca330a00fcc51029634ba007c5310a56015c0ec83ab003d001e026800f000e01e2007c04d006a015400781490461003e035800f001602e4084400f801e07e40118055001e00f400281f305ae0c9435e866d004e02ec146812f0b7a35ec06d83490809009e00580f3025a001401e82d7004601540f983250d7635bc0578db9008d008e01182ff05fa0bec013841f1be60652011c1f1004607aa01bca15147a04fc45540338306062a013c1e103b6008e03f81990099003e00780e5006a))) (q (ReplayFast.packedGroup 3 0x16c00180b30ac2003c48e89d31372092c4d6400f8c8a266445f831313890036002800107be19341d780c08017001414e82970002048c00583df0052174c25483a88013001400083df036e13a429a800d007a011c23d84490172387c08c80750066084c2d486f9000e0144005805500b602cc1a2812b01c20d4c00780a7044207642c98543075e023c050800900b602cc003817d0052119c27f86270e5635bc0088e1b07d90046003805500b624dc322892c801f087c113400d800a00041ef8535036e13a401982130c26175c37c800700aa016c05980290c020df428a819f1cea36c409280b9007a005406d83fd0c06) (q (ReplayFast.packedGroup 2 0xf404c800b097212fc6868db1001a001c1d485a10006001400083df008e113422584490a6a02cc1db8593002607540fe857c800f0004004812307be001470f80290172026400584b91a1a00346d88015007a011c226844b08920a7414b82890a6a02cc7708003076e164c00981d503fa3332001c00700aa) (ReplayFast.packedGroup 1 0x80050a6a0f7c0148003072210ec116400380020d1c0028009053a00041ef81231c3e0a5c14480290172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22695 : (runProg 6 (evenMask 217) (s22695,get4 s22695 0) p22695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h44 h60 h64 h72 h76 h80 h84 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4414,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1186,Z5420,Z1186,Z1186⟩,⟨(R Z2184 u108 108),Z6560,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3050⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4704,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1409,Z5570,Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z7059,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3462⟩,⟨⟨(R u76 Z541 76),Z5176,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1557 29),Z5745,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z7568,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩,⟨⟨(R Z907 u20 20),(R Z5310 u60 60),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1851,(R (R Z6142 u44 44) u108 108),Z1851,Z1851⟩,(R u120 Z2869 120),Z4203⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1231 120),Z5452,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2234,Z6614,Z2234,Z2234⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z5067,Z300,Z300⟩,⟨(R Z1461 u84 84),(R Z5605 u60 60),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u80 Z2470 80),(R (R Z7111 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3538⟩,⟨⟨(R u76 Z605 76),(R (R Z5203 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1595 93),(R Z5851 u60 60),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7601,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3830⟩,⟨⟨(R Z984 u84 84),(R (R Z5330 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1961 102),Z6272,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u113 Z2928 113),(R (R Z4256 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4535,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5493,Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z6719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨(R u8 Z359 8),Z5091,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1493 93),Z5657,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩,⟨⟨(R u80 Z708 80),(R Z5232 u60 60),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1735 u38 38),(R (R Z6003 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2731,(R (R Z7734 u44 44) u108 108),Z2731,Z2731⟩,Z4122⟩,⟨⟨Z1107,(R (R (R Z5360 u20 20) u60 60) u84 84),Z1107,Z1107⟩,⟨(R u39 Z1984 39),Z6436,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2988,(R (R Z4308 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,Z5527,Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩,⟨⟨(R u76 Z488 76),(R Z5124 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1509 29),(R Z5705 u60 60),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z7339,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5266,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7825 u44 44) u108 108),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩,Z4167⟩,⟨⟨Z1146,(R (R Z5398 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6480,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,Z3029,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1196,Z5429,Z1196,Z1196⟩,⟨(R Z2188 u108 108),(R (R Z6575 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3093⟩,⟨⟨(R u65 Z226 65),(R Z4722 u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,Z5576,Z1413,Z1413⟩,⟨(R u45 Z2395 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3467⟩,⟨⟨(R u76 Z545 76),Z5182,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),Z5752,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),Z7572,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩,⟨⟨(R Z930 u84 84),(R (R Z5314 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1865 u108 108),Z6154,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2876 120),Z4215⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5458,Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u39 Z320 39),Z5072,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1476 29),Z5633,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),Z7116,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3547⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5208,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1640 80),(R Z5861 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7614 u44 44) u108 108),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3868⟩,⟨⟨Z1042,(R (R Z5338 u20 20) u84 84),Z1042,Z1042⟩,⟨(R u102 Z1966 102),Z6382,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2946,(R (R Z4272 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z5500 u60 60),Z1335,Z1335⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u8 Z366 8),Z5102,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1497 93),Z5662,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z7323,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨(R u102 Z1755 102),Z6020,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7750 u44 44) u108 108),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z4130⟩,⟨⟨Z1116,(R (R Z5366 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u39 Z1998 39),Z6456,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2992,Z4314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4667,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z5532,Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z6889,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3393⟩,⟨⟨(R u76 Z497 76),Z5133,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1529 93),Z5711,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5276,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1824,Z6108,Z1824,Z1824⟩,Z2787,(R Z4178 u60 60)⟩,⟨⟨Z1155,(R (R Z5403 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u109 Z2115 109),Z6520,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3033,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,Z5437,Z1200,Z1200⟩,⟨(R Z2211 u44 44),Z6582,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z247,(R Z4727 u60 60),Z247,Z247⟩,⟨Z1443,(R Z5584 u60 60),Z1443,Z1443⟩,⟨(R u109 Z2409 109),Z7099,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495⟩,⟨⟨Z554,(R Z5190 u60 60),Z554,Z554⟩,⟨(R u93 Z1581 93),Z5782,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z7591,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩,⟨⟨Z934,(R (R Z5321 u20 20) u84 84),Z934,Z934⟩,⟨(R Z1870 u108 108),Z6184,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u120 Z2885 120),Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4507,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5463,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2298 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3211⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5077 u20 20) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5644 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3582⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5217,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5872 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2665 120),(R (R Z7660 u44 44) u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3878⟩,⟨⟨(R u93 Z1077 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1971 102),Z6412,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2976,(R (R Z4293 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1354,(R Z5507 u60 60),Z1354,Z1354⟩,⟨(R u109 Z2323 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5109,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1501 29),Z5671,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z7327,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩,⟨⟨(R Z748 u16 16),Z5253,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u39 Z1770 39),Z6046,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u102 Z2768 102),(R (R Z7777 u44 44) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4138⟩,⟨⟨Z1133,(R (R Z5371 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u39 Z2003 39),Z6464,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2996,Z4326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4676,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,(R Z5539 u60 60),Z1395,Z1395⟩,⟨(R u109 Z2361 109),Z6905,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3417⟩,⟨⟨(R u76 Z501 76),Z5142,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),Z5733,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,(R (R Z7515 u44 44) u108 108),Z2575,Z2575⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5297,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,(R u120 Z2815 120),Z4187⟩,⟨⟨Z1169,(R (R (R Z5409 u20 20) u60 60) u84 84),Z1169,Z1169⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,Z3038,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4459 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1209 8),Z5442,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2230,(R (R Z6603 u44 44) u108 108),Z2230,Z2230⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u102 Z291 102),(R (R Z5057 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u76 Z1451 76),Z5593,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2421 109),Z7103,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5194 u20 20) u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5840 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z7597,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3816⟩,⟨⟨(R Z960 u20 20),(R (R Z5326 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1951 102),Z6244,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R u120 Z2890 120) u128 128),Z4247⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),Z5488,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z5083 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1489 93),(R Z5651 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z7143,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩,⟨⟨(R Z693 u16 16),Z5223,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7671 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3882⟩,⟨⟨Z1095,(R (R Z5352 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u102 Z1975 102),(R (R Z6424 u44 44) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2984,(R (R (R Z4302 u20 20) u60 60) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4580 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,(R Z5518 u60 60),Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6848,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3337⟩,⟨⟨Z455,Z5114,Z455,Z455⟩,⟨(R u29 Z1505 29),Z5697,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z7334,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩,⟨⟨Z776,Z5261,Z776,Z776⟩,⟨(R Z1812 u103 103),Z6068,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7799 u44 44) u108 108),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩,Z4147⟩,⟨⟨Z1142,(R (R Z5377 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6472,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z3012,Z4350⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4699 u60 60),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R u109 Z2365 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3455⟩,⟨⟨Z510,Z5147,Z510,Z510⟩,⟨Z1553,(R Z5740 u60 60),Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z7535,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,(R u120 Z2822 120),Z4195⟩,⟨⟨Z1180,(R (R (R Z5416 u20 20) u60 60) u84 84),Z1180,Z1180⟩,⟨(R Z2159 u44 44),Z6548,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3046,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨(R Z2185 u108 108),Z6564,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3051⟩,⟨⟨(R u1 Z195 1),Z4706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,Z5571,Z1410,Z1410⟩,⟨(R u45 Z2386 45),Z7060,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩,⟨⟨(R u76 Z542 76),Z5177,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),Z5746,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),Z7569,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩,⟨⟨Z926,(R Z5311 u60 60),Z926,Z926⟩,⟨Z1854,(R (R Z6144 u44 44) u108 108),Z1854,Z1854⟩,(R u120 Z2870 120),Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4487,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1236 120),Z5453,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2235,Z6616,Z2235,Z2235⟩,Z3158⟩,⟨⟨(R u8 Z308 8),Z5068,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1470 29),Z5606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2476 80),Z7112,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3540⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5205 u20 20) u60 60) u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1606,Z5852,Z1606,Z1606⟩,⟨(R (R Z2651 u20 20) u56 56),Z7603,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3854⟩,⟨⟨(R Z985 u84 84),(R (R Z5334 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1962 102),Z6280,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2933 113),(R (R Z4258 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4543 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5494,Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z6723,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u8 Z360 8),Z5097,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1494 93),Z5658,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩,⟨⟨(R u80 Z711 80),Z5233,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1736,(R (R Z6004 u44 44) u108 108),Z1736,Z1736⟩,⟨Z2734,(R (R Z7741 u44 44) u108 108),Z2734,Z2734⟩,Z4123⟩,⟨⟨Z1108,(R (R Z5361 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u39 Z1987 39),Z6440,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2989,(R (R Z4310 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R Z5529 u60 60),Z1369,Z1369⟩,⟨(R u45 Z2335 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩,⟨⟨(R u76 Z489 76),Z5125,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1510 29),(R Z5706 u60 60),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z7362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5267,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,(R u102 Z2777 102),Z4170⟩,⟨⟨Z1147,(R (R (R Z5400 u20 20) u60 60) u84 84),Z1147,Z1147⟩,⟨(R u120 Z2073 120),Z6488,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3030,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1197,Z5430,Z1197,Z1197⟩,⟨Z2189,(R (R Z6576 u44 44) u108 108),Z2189,Z2189⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u65 Z232 65),(R Z4723 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,(R Z5578 u60 60),Z1414,Z1414⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7095,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3488⟩,⟨⟨(R u76 Z546 76),(R Z5184 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),(R Z5776 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z7576,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨(R Z931 u84 84),(R (R Z5316 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1866 u108 108),Z6156,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2878 120),Z4216⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4502 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z5459,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2239 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z340,(R (R Z5073 u20 20) u84 84),Z340,Z340⟩,⟨(R u29 Z1477 29),Z5636,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z7125,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5209,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u80 Z1646 80),(R Z5866 u60 60),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 Z2659 120),(R (R Z7645 u44 44) u108 108),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3873⟩,⟨⟨(R u29 Z1044 29),(R (R Z5339 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1967 102),Z6402,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2965,(R (R Z4276 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨Z1347,Z5501,Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩,⟨⟨(R u8 Z369 8),Z5103,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1498 93),Z5667,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,Z7324,Z2522,Z2522⟩,Z3639⟩,⟨⟨(R Z745 u16 16),(R Z5244 u60 60),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u102 Z1756 102),Z6029,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2762 120),(R (R Z7769 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4131⟩,⟨⟨Z1119,(R (R Z5367 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u39 Z1999 39),Z6458,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2993,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z5535,Z1383,Z1383⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6893,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3395⟩,⟨⟨(R u76 Z498 76),Z5136,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1530 93),Z5712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3721⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5293,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,(R u39 Z2803 39),(R Z4179 u60 60)⟩,⟨⟨Z1158,(R (R (R Z5405 u20 20) u60 60) u84 84),Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z6525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3034,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4450,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨(R Z2212 u44 44),Z6584,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u8 Z261 8),Z4730,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u76 Z1445 76),(R Z5585 u60 60),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2411 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3496⟩,⟨⟨Z564,(R Z5191 u60 60),Z564,Z564⟩,⟨(R u93 Z1582 93),(R Z5786 u60 60),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z7592,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨Z936,(R (R Z5322 u20 20) u84 84),Z936,Z936⟩,⟨Z1871,(R (R Z6206 u44 44) u108 108),Z1871,Z1871⟩,(R (R u120 Z2887 120) u128 128),Z4235⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4515,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5468,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2299 45),Z6656,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5078 u20 20) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z7139,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5219 u60 60),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2666 120),Z7664,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3879⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5349 u20 20) u60 60) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1972 102),Z6414,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2978,(R (R Z4294 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z6826,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5110,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1502 29),Z5688,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z7328,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3656⟩,⟨⟨Z750,Z5256,Z750,Z750⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨Z2769,(R (R Z7778 u44 44) u108 108),Z2769,Z2769⟩,Z4142⟩,⟨⟨Z1134,(R (R Z5372 u20 20) u84 84),Z1134,Z1134⟩,⟨Z2030,(R (R Z6466 u44 44) u108 108),Z2030,Z2030⟩,Z2997,Z4332⟩⟩,⟨⟨⟨Z139,(R Z4683 u60 60),Z139,Z139⟩,⟨Z1396,Z5540,Z1396,Z1396⟩,⟨(R u109 Z2362 109),Z6974,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3451⟩,⟨⟨Z502,Z5143,Z502,Z502⟩,⟨(R u93 Z1534 93),(R Z5735 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z7520,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5298,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,Z6124,Z1834,Z1834⟩,(R u120 Z2817 120),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨Z1171,(R (R Z5410 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2156,(R (R Z6542 u44 44) u108 108),Z2156,Z2156⟩,Z3042,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1215 8),Z5443,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2231,(R (R Z6604 u44 44) u108 108),Z2231,Z2231⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u102 Z292 102),Z5058,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1452,Z5596,Z1452,Z1452⟩,⟨(R u109 Z2424 109),Z7105,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5196 u20 20) u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1592 93),Z5842,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,(R (R Z7598 u44 44) u108 108),Z2626,Z2626⟩,Z3817⟩,⟨⟨Z979,(R (R Z5327 u20 20) u84 84),Z979,Z979⟩,⟨(R u102 Z1954 102),Z6260,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R u120 Z2891 120) u128 128),Z4250⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z5489,Z1304,Z1304⟩,⟨(R u45 Z2312 45),Z6680,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u8 Z354 8),(R (R (R Z5085 u20 20) u60 60) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1490 93),Z5652,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩,⟨⟨(R Z694 u16 16),Z5224,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z7697,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3884⟩,⟨⟨Z1096,(R (R Z5353 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u102 Z1976 102),Z6428,(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2985,(R (R (R Z4304 u20 20) u60 60) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4583,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,Z5520,Z1359,Z1359⟩,⟨Z2329,(R (R Z6849 u44 44) u108 108),Z2329,Z2329⟩,Z3339⟩,⟨⟨Z459,Z5116,Z459,Z459⟩,⟨(R u29 Z1506 29),(R Z5699 u60 60),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z7335,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3688⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5262,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1813 u103 103),Z6070,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2773 120),(R (R Z7800 u44 44) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4151⟩,⟨⟨Z1143,(R (R (R Z5379 u20 20) u60 60) u84 84),Z1143,Z1143⟩,⟨(R u8 Z2048 8),Z6474,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3018,Z4351⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4700 u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨Z2382,Z7055,Z2382,Z2382⟩,Z3456⟩,⟨⟨Z512,Z5155,Z512,Z512⟩,⟨(R u29 Z1554 29),Z5741,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5304 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,Z2831,Z4198⟩,⟨⟨Z1181,(R (R Z5417 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2161,Z6550,Z2161,Z2161⟩,Z3047,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4419,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1194,Z5426,Z1194,Z1194⟩,⟨(R Z2186 u108 108),Z6572,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3080⟩,⟨⟨Z218,Z4707,Z218,Z218⟩,⟨Z1411,Z5572,Z1411,Z1411⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7061 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3464⟩,⟨⟨(R u76 Z543 76),Z5178,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),(R Z5750 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z7570,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩,⟨⟨Z927,Z5312,Z927,Z927⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,(R u120 Z2872 120),Z4210⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1242 120),Z5454,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2236 u108 108),Z6620,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5070 u60 60),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u29 Z1472 29),Z5615,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7113,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3542⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5206 u20 20) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1627 u16 16),(R Z5854 u60 60),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7605 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3861⟩,⟨⟨(R Z986 u84 84),(R (R Z5335 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1963 102),Z6354,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u113 Z2934 113),(R (R Z4260 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4544 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,(R Z5496 u60 60),Z1330,Z1330⟩,⟨(R u109 Z2317 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u8 Z363 8),Z5100,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1495 93),(R Z5660 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z7320,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩,⟨⟨Z714,Z5234,Z714,Z714⟩,⟨(R u102 Z1749 102),Z6008,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2752,(R (R Z7748 u44 44) u108 108),Z2752,Z2752⟩,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z1111,(R (R Z5362 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u39 Z1989 39),Z6444,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2990,(R (R Z4311 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4655,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,Z5530,Z1370,Z1370⟩,⟨(R u45 Z2336 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3361⟩,⟨⟨Z492,Z5126,Z492,Z492⟩,⟨(R u93 Z1527 93),Z5707,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z7366,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5272,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,Z2778,Z4171⟩,⟨⟨Z1148,(R (R Z5401 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3031,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1198,Z5431,Z1198,Z1198⟩,⟨Z2209,Z6579,Z2209,Z2209⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z233 65),(R Z4724 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5579,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7097,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3489⟩,⟨⟨(R u76 Z547 76),Z5185,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),Z5778,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),Z7588,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨(R Z932 u84 84),(R (R Z5317 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1868 u108 108),Z6160,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2879 120),Z4227⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4503 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),(R Z5461 u60 60),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2240 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z343,(R (R Z5074 u20 20) u84 84),Z343,Z343⟩,⟨(R u29 Z1483 29),Z5638,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u128 128),(R Z5867 u60 60),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2660 120),Z7652,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3874⟩,⟨⟨(R u93 Z1070 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1968 102),Z6404,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2973,(R (R Z4291 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,Z5502,Z1348,Z1348⟩,⟨(R u109 Z2321 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3318⟩,⟨⟨(R u8 Z372 8),Z5104,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1499 93),(R Z5669 u60 60),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),(R (R Z7325 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨(R Z746 u16 16),Z5246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1762,Z6030,Z1762,Z1762⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7770,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩,Z4134⟩,⟨⟨Z1124,(R (R Z5368 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u39 Z2001 39),Z6460,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2994,Z4319⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1386,Z5536,Z1386,Z1386⟩,⟨(R u109 Z2358 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3397⟩,⟨⟨(R u76 Z499 76),Z5137,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1531 93),Z5715,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z7503,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5295 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,(R u39 Z2807 39),Z4183⟩,⟨⟨Z1161,(R (R Z5406 u20 20) u84 84),Z1161,Z1161⟩,⟨(R u109 Z2121 109),Z6527,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3035,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R Z5440 u60 60),Z1203,Z1203⟩,⟨Z2215,Z6588,Z2215,Z2215⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u102 Z282 102),Z4731,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1446,Z5586,Z1446,Z1446⟩,⟨(R u109 Z2412 109),Z7101,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5192,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1583 93),(R Z5787 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),Z7593,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3811⟩,⟨⟨Z953,(R (R (R Z5324 u20 20) u60 60) u84 84),Z953,Z953⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6208 u44 44) u108 108),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R (R u120 Z2888 120) u128 128),(R Z4242 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4516,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5471,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2300 45),Z6664,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5081 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1487 93),Z5646,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z7140,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨Z671,Z5220,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2671 120),(R (R Z7667 u44 44) u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3880⟩,⟨⟨(R u93 Z1083 93),(R (R Z5350 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1973 102),Z6416,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2979,(R (R Z4295 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1356,Z5510,Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z6836,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R Z5112 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),Z5691,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),Z7330,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩,⟨⟨(R u80 Z755 80),Z5257,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,Z6054,Z1799,Z1799⟩,⟨(R u102 Z2770 102),(R (R Z7779 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4143⟩,⟨⟨Z1135,(R (R Z5375 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u39 Z2035 39),(R (R Z6468 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2998,Z4342⟩⟩,⟨⟨⟨Z141,Z4687,Z141,Z141⟩,⟨Z1401,Z5541,Z1401,Z1401⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6975 u44 44) u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3452⟩,⟨⟨Z503,(R Z5145 u60 60),Z503,Z503⟩,⟨(R u93 Z1535 93),Z5736,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R (R Z7524 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5300 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z6128,Z1837,Z1837⟩,(R u120 Z2818 120),(R (R Z4192 u20 20) u84 84)⟩,⟨⟨Z1172,(R (R Z5411 u20 20) u84 84),Z1172,Z1172⟩,⟨(R Z2157 u44 44),(R (R Z6543 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3043,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5448,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2232,Z6606,Z2232,Z2232⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u102 Z293 102),Z5059,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u76 Z1455 76),Z5598,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2435,Z7109,Z2435,Z2435⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5197 u20 20) u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5844 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z7599,Z2628,Z2628⟩,Z3818⟩,⟨⟨Z980,(R (R Z5328 u20 20) u84 84),Z980,Z980⟩,⟨(R u102 Z1956 102),Z6264,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R u120 Z2892 120) u128 128),Z4251⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R Z5491 u60 60),Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u8 Z356 8),(R (R Z5086 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1491 93),Z5653,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩,⟨⟨(R Z695 u16 16),Z5229,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨Z1099,(R (R Z5357 u20 20) u84 84),Z1099,Z1099⟩,⟨(R u39 Z1980 39),Z6430,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2986,(R (R Z4306 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4584,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z5521,Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨Z478,Z5121,Z478,Z478⟩,⟨(R u29 Z1507 29),Z5700,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R (R Z7336 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨(R u80 Z806 80),Z5263,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1814 u103 103),(R (R Z6074 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u102 Z2774 102) 120),(R (R Z7801 u44 44) u108 108),(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩,Z4152⟩,⟨⟨Z1144,(R (R Z5380 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u102 Z2067 102),Z6476,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3026,Z4352⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4702,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1407,Z5567,Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z7056,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3458⟩,⟨⟨Z531,Z5156,Z531,Z531⟩,⟨(R u29 Z1555 29),Z5742,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨Z883,Z5305,Z883,Z883⟩,⟨Z1848,Z6138,Z1848,Z1848⟩,(R Z2839 u103 103),Z4199⟩,⟨⟨Z1183,Z5418,Z1183,Z1183⟩,⟨Z2182,Z6552,Z2182,Z2182⟩,Z3048,(R Z4410 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4423,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1195,(R Z5428 u60 60),Z1195,Z1195⟩,⟨Z2187,(R (R Z6574 u44 44) u108 108),Z2187,Z2187⟩,Z3082⟩,⟨⟨(R u65 Z221 65),Z4708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5574 u60 60),Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z7083,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3465⟩,⟨⟨(R u76 Z544 76),(R Z5180 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1566 29),(R Z5751 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),(R (R Z7571 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨Z928,(R (R Z5313 u20 20) u84 84),Z928,Z928⟩,⟨Z1860,Z6150,Z1860,Z1860⟩,(R u120 Z2873 120),Z4211⟩⟩,⟨⟨⟨Z35,Z4494,Z35,Z35⟩,⟨(R (R Z1248 u72 72) u84 84),Z5457,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2237 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3183⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5071,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1474 29),Z5616,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2493 49),Z7115,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3543⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5207 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1638 80),Z5856,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7612 u44 44) u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3866⟩,⟨⟨Z988,(R (R (R Z5337 u20 20) u60 60) u84 84),Z988,Z988⟩,⟨(R u102 Z1965 102),(R (R Z6374 u44 44) u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2942,(R (R Z4270 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1332,Z5498,Z1332,Z1332⟩,⟨(R u109 Z2318 109),Z6736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u8 Z365 8),Z5101,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1496 93),Z5661,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2520 113),Z7322,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3620⟩,⟨⟨Z722,Z5236,Z722,Z722⟩,⟨(R u102 Z1750 102),Z6016,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2756 u56 56),(R (R Z7749 u44 44) u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z5363 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u39 Z1996 39),Z6454,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2991,(R (R Z4312 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4663 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1374,Z5531,Z1374,Z1374⟩,⟨(R u45 Z2339 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3392⟩,⟨⟨Z495,Z5132,Z495,Z495⟩,⟨(R u93 Z1528 93),Z5710,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z7368,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5275,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,(R u102 Z2780 102),Z4172⟩,⟨⟨Z1154,(R (R Z5402 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u109 Z2110 109),Z6512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3032,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,Z5432,Z1199,Z1199⟩,⟨(R Z2210 u44 44),Z6580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z244,(R Z4726 u60 60),Z244,Z244⟩,⟨(R u76 Z1442 76),Z5580,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2398 45),Z7098,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3491⟩,⟨⟨(R u76 Z548 76),Z5186,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1580 93),(R Z5780 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3795⟩,⟨⟨(R Z933 u84 84),(R (R Z5320 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1869 u108 108),Z6164,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2882 120),Z4231⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1267 29),Z5462,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2241,(R (R Z6644 u44 44) u108 108),Z2241,Z2241⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z347 u72 72),(R (R Z5076 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1484 93),Z5642,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z7137,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5216,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5868,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2662,(R (R Z7653 u44 44) u108 108),Z2662,Z2662⟩,Z3875⟩,⟨⟨(R u93 Z1076 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1969 102),Z6408,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2975,(R (R Z4292 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4551,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1353,(R Z5506 u60 60),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6821,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5108,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1500,Z5670,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7326,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),Z5247,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R u120 Z2764 120),(R (R Z7776 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4135⟩,⟨⟨Z1127,(R (R (R Z5370 u20 20) u60 60) u84 84),Z1127,Z1127⟩,⟨(R u39 Z2002 39),Z6462,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2995,Z4322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4675,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6903,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3399⟩,⟨⟨(R u76 Z500 76),Z5138,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1532 93),Z5716,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2574,(R (R Z7505 u44 44) u108 108),Z2574,Z2574⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5296,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z6121,Z1830,Z1830⟩,(R Z2809 u56 56),Z4186⟩,⟨⟨Z1167,(R (R Z5407 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z6536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3037,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4458 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1204 8),Z5441,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u102 Z283 102),Z4732,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u76 Z1449 76),Z5587,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2420 109),Z7102,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3527⟩,⟨⟨(R u76 Z593 76),(R (R Z5193 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),Z5788,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z7595,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3813⟩,⟨⟨(R Z959 u20 20),(R (R Z5325 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6242,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u120 Z2889 120),(R Z4243 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5472,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2304 45),Z6668,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3255⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5082 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),(R Z5650 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z7141,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R Z692 u16 16),Z5221,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5964,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2678 u84 84),(R (R Z7670 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3881⟩,⟨⟨Z1091,(R (R Z5351 u20 20) u84 84),Z1091,Z1091⟩,⟨(R u102 Z1974 102),Z6420,(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2983,(R (R Z4296 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4579 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1357,Z5516,Z1357,Z1357⟩,⟨(R u109 Z2326 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩,⟨⟨(R u65 Z446 65),Z5113,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),Z5693,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z7333,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3682⟩,⟨⟨(R u80 Z759 80),Z5258,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1800,Z6056,Z1800,Z1800⟩,⟨(R u120 Z2771 120),(R (R Z7797 u44 44) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4146⟩,⟨⟨Z1140,(R (R Z5376 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6470,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2999,Z4343⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4698 u60 60),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1402,Z5546,Z1402,Z1402⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6989,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3454⟩,⟨⟨Z504,Z5146,Z504,Z504⟩,⟨(R u93 Z1536 93),Z5738,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),(R (R Z7532 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5301,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1840 u44 44),Z6133,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u120 Z2820 120),Z4194⟩,⟨⟨Z1173,(R (R (R Z5415 u20 20) u60 60) u84 84),Z1173,Z1173⟩,⟨(R Z2158 u44 44),(R (R Z6544 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3044,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1229,Z5449,Z1229,Z1229⟩,⟨Z2233,Z6612,Z2233,Z2233⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z294 u72 72),Z5060,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u76 Z1458 76),Z5603,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7110,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5198 u20 20) u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5850 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7600,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3823⟩,⟨⟨(R Z983 u84 84),(R (R Z5329 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z6268 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2921 113),(R (R Z4254 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z5492,Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u8 Z357 8),(R (R Z5087 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1492 93),Z5656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨Z696,Z5230,Z696,Z696⟩,⟨Z1712,(R (R Z6002 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2720 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3889⟩,⟨⟨Z1102,(R (R Z5358 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u39 Z1983 39),Z6432,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2987,(R (R Z4307 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z5526,Z1362,Z1362⟩,⟨(R u45 Z2332 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩,⟨⟨(R Z483 u12 12),Z5122,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1508 29),Z5701,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z7337,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩,⟨⟨(R u80 Z807 80),(R Z5265 u60 60),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1817 u103 103),(R (R Z6076 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2775 120),(R (R Z7819 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4163⟩,⟨⟨Z1145,(R (R Z5381 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6478,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,Z3028,(R Z4358 u60 60)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4703,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1408,(R Z5569 u60 60),Z1408,Z1408⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7058,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3460⟩,⟨⟨(R u76 Z539 76),(R Z5175 u60 60),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1556 29),(R Z5744 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R (R Z7548 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩,⟨⟨(R Z906 u20 20),Z5306,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1850,Z6140,Z1850,Z1850⟩,(R u120 Z2867 120),Z4202⟩,⟨⟨Z1184,Z5419,Z1184,Z1184⟩,⟨(R Z2183 u108 108),Z6556,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3049,(R Z4411 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22695 ok22695)
