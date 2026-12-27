import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s26745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 1286299) (lf 1671244) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 140747421515796) (lf 1466523) (lf 1466523)) (lf 6510321749)) (node (node (lf 84122371432583) (lf 7379481334988652527632) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 1044920335768289302) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 118760544075846) (lf 6912811079) (lf 6912811079)) (lf 16443547845)) (node (node (lf 87420906365067) (lf 105563585773596) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105872015) (lf 1108013062084804712) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 8707755023276515573828) (lf 130306960629957) (lf 130306960629957)) (lf 1056873)) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 9002983960264349253640) (lf 31339772698647) (lf 31339772698647)) (lf 119311441748167) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 882790748243132424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 118757322850326) (lf 4362592303) (lf 4362592303)) (lf 6376054815)) (node (node (lf 7379454313395251101828) (lf 116557896908816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7046897705) (lf 16509747227) (lf 7046897705) (lf 7046897705)) (node (lf 57729259986953) (lf 135255500439656) (lf 57729259986953) (lf 57729259986953)) (lf 16577798375)) (node (node (lf 1140973577) (lf 94568603549726) (lf 1140973577) (lf 1140973577)) (node (lf 532527) (lf 6124985639985762959368) (lf 532527) (lf 532527)) (node (lf 15034056848) (lf 8707836089169320017990) (lf 15034056848) (lf 15034056848)) (lf 134706416615604)) (node (node (lf 100615582834823) (lf 117659287601196) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 108861046964236) (lf 135802102669479) (lf 135802102669479)) (lf 8191327264458147414166) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 1044920335097200652) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575993) (lf 101166076067876) (lf 8657575993) (lf 8657575993)) (lf 15101305049)) (node (node (lf 42334217707533) (lf 95667712540696) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936279962468488) (lf 891803996086911014) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906181) (lf 7305739405685070168100) (lf 128107668906181) (lf 128107668906181)) (lf 1049465172316979368)) (node (node (lf 14161436819) (lf 117658348077086) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 135249057988616) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 9445795934007196483672) (lf 48933972254741) (lf 48933972254741)) (lf 17249001695)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 81373390077966) (lf 35737953558553) (lf 35737953558553)) (lf 12691760790363645214744) (lf 3244337))) (node (node (node (lf 11208351879) (lf 6346436645261274316816) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794660253702) (lf 1071941932995690510) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940565911115702276) (lf 140748629475366) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7315726437)) (node (node (lf 112710479093893) (lf 7084306414808068325404) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 1071964473856475204) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 7305793449980110340134) (lf 42336231399437) (lf 42336231399437)) (lf 130307833233580)) (node (node (lf 86321931657349) (lf 7896026211044618059816) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 7305793433487435923464) (lf 103916265447589) (lf 103916265447589)) (lf 9003002018649834406084) (lf 3195139)) (node (node (lf 101715094462601) (lf 1490998) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 9445561706144642564110) (lf 864792845495992472) (lf 864792845495992472)) (lf 778333) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1835104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 8707601874500905631764) (lf 4362575925) (lf 4362575925)) (lf 6241820701)) (node (node (lf 110511187370119) (lf 7084360451406527102992) (lf 110511187370119) (lf 110511187370119)) (node (lf 2751782921) (lf 11007123492) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044231) (lf 134153707094086) (lf 127008023044231) (lf 127008023044231)) (lf 1892455)) (node (node (lf 96217938927759) (lf 116558702215196) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 1153055655428358260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6375923727) (lf 8560262135479863541828) (lf 6375923727) (lf 6375923727)) (lf 16443662515)) (node (node (lf 30238650327059) (lf 100067101294636) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 9445777875628221857800) (lf 34638307581975) (lf 34638307581975)) (lf 135804653084887) (lf 3522835))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 999886538786652302) (lf 1098963530357309448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 140747555733526) (lf 4228243487) (lf 4228243487)) (lf 15101321375)) (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 747687708499165220) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 135255768875116) (lf 57730333745161) (lf 57730333745161)) (lf 16040911047)) (node (node (lf 9731956877) (lf 7896017198347805163550) (lf 9731956877) (lf 9731956877)) (node (lf 368681) (lf 82472499068936) (lf 368681) (lf 368681)) (node (lf 5704933395) (lf 9445705852119044259910) (lf 5704933395) (lf 5704933395)) (lf 2023543)) (node (node (lf 118208171532435) (lf 98967723868206) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 135249326424076) (lf 135801968320663) (lf 135801968320663)) (lf 9076798001593970114710) (lf 3178789))) (node (node (node (lf 2617319431) (lf 6715299469142098378768) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 1107970729880502284) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 127554355527716) (lf 106115624304824) (lf 106115624304824)) (lf 843877)) (node (node (lf 95117487743115) (lf 105563317338136) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 1098969578946330662) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 7969885242734605287460) (lf 14564270217) (lf 14564270217)) (lf 16040960235)) (node (node (lf 29139004497941) (lf 6641602578033813061672) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089971177462849682) (lf 7969732104954111623176) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771155) (lf 9445804952201567518828) (lf 134704738771155) (lf 134704738771155)) (lf 16040845503)) (node (node (lf 31337759301641) (lf 109963242962996) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 101164599672846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 119311441764505) (lf 3178809))) (node (node (node (lf 13356032135) (lf 7822176171160722800656) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 738675560972320788) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 127555697705016) (lf 117111478853765) (lf 117111478853765)) (lf 7315693637)) (node (node (lf 7526974222789667537028) (lf 92369446043676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 972886381565771846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153036) (lf 8781541983078813581350) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1957999)) (node (node (lf 117108257235077) (lf 105564391079976) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025301) (lf 8781532959386884407304) (lf 134702591025301) (lf 134702591025301)) (lf 9003002017000365523092) (lf 3350935)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 9445804900524521013262) (lf 516157) (lf 516157)) (lf 1827037) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 698134917183275016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 7305739396888977145876) (lf 12953559221) (lf 12953559221)) (lf 15101304989)) (node (node (lf 92919001325701) (lf 100065222246416) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 13288824902) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789254) (lf 129756868477016) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7047274535)) (node (node (lf 711647915559436422) (lf 1277980) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664227982) (lf 78074452492296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754990112782) (lf 9445705851019532632132) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1108019665060905138)) (node (node (lf 47832447049751) (lf 105564659515436) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 9445804897225986129928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804250415255) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 698139315498287116) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 7305658333195195957270) (lf 1581247) (lf 1581247)) (lf 1843297)) (node (node (lf 13624254603) (lf 6346436649659320827928) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 972867689868099620) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270279) (lf 135256305746036) (lf 14564270279) (lf 14564270279)) (lf 15503777959)) (node (node (lf 1204243) (lf 7896071241543333707806) (lf 1204243) (lf 1204243)) (node (lf 4362412049) (lf 101164197019656) (lf 4362412049) (lf 4362412049)) (node (lf 16309215443) (lf 9445777909713082318918) (lf 16309215443) (lf 16309215443)) (lf 16577880247)) (node (node (lf 118209782210711) (lf 105564793733166) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 9002749775282748817420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287348809) (lf 3309861))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631073957) (lf 10403037198) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140750441922744) (lf 140748495257636) (lf 140750441922744) (lf 140750441922744)) (lf 1892581)) (node (node (lf 112711552835723) (lf 116558433779736) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417261) (lf 891813891691561016) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8560262117887677497380) (lf 1663051) (lf 1663051)) (lf 16040943787)) (node (node (lf 46732801187861) (lf 94569274638376) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 9445471630853560107016) (lf 64325255864341) (lf 64325255864341)) (lf 134705007239381) (lf 140753462083774)) (node (node (lf 48929945329673) (lf 7896071254737473241142) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719529) (lf 127552879132686) (lf 106115288719529) (lf 106115288719529)) (lf 123709622493337) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 6420241635954756255760) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360903) (lf 1044920335634071572) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 108864805060676) (lf 125908377182341) (lf 125908377182341)) (lf 6778560549)) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 1107994370387132486) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9445705834526858215462) (lf 130305886871749) (lf 130305886871749)) (lf 131407344877742)) (node (node (lf 117110136348821) (lf 112161460944936) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 8560181037701221892104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 48934106488855) (lf 3178761)) (node (node (lf 972861642219094152) (lf 123158187999296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 101165002326036) (lf 1564861) (lf 1564861)) (lf 1827027) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 10402988040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 8560181044298291658772) (lf 12685058205) (lf 12685058205)) (lf 6510338135)) (node (node (lf 110511187435657) (lf 109960827043856) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 15838576667) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 140751984918616) (lf 57729259987013) (lf 57729259987013)) (lf 7986798663)) (node (node (lf 783713206178758790) (lf 7379454321087469649950) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362461225) (lf 8707502788712033533960) (lf 4362461225) (lf 4362461225)) (node (lf 15101173905) (lf 9445795923012080205892) (lf 15101173905) (lf 15101173905)) (lf 1675403389523623988)) (node (node (lf 118207768879251) (lf 112161729380396) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 9445372553860781031436) (lf 135802102669491) (lf 135802102669491)) (lf 135804653068487) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923201055662084) (lf 747682759690207244) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12819226783) (lf 8560181045397803286550) (lf 12819226783) (lf 12819226783)) (lf 1585337444088922200)) (node (node (lf 7453250302387237781643) (lf 7084324427007554584600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 1098968479434702884) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 7305658340891777351716) (lf 128106595147913) (lf 128106595147913)) (lf 128108608430249)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (node (lf 11215908652483279650832) (lf 127552476479496) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1744981) (lf 8707908156658962727000) (lf 1744981) (lf 1744981)) (lf 1112522164304265398)) (node (node (lf 7896026205551489900690) (lf 117659421818926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 9445480640251838119948) (lf 35737953558581) (lf 35737953558581)) (lf 53332287332377) (lf 3227943))) (node (node (node (lf 10134560903) (lf 7084261372214724771856) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 882790748645785614) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 127554489745446) (lf 55531042086981) (lf 55531042086981)) (lf 1990887)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234853) (lf 1153022670079524920) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 7231952430489609371686) (lf 13758980235) (lf 13758980235)) (lf 7315497005)) (node (node (lf 117108257235091) (lf 7822203205952626606120) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 8707610875103090622472) (lf 101716973740181) (lf 101716973740181)) (lf 134704738771093) (lf 17248821441)) (node (node (lf 10330573028832560988168) (lf 116560447045686) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703129) (lf 140747018862606) (lf 106115288703129) (lf 106115288703129)) (lf 1008925627905638552) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 94567664025616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981128999046) (lf 747682760361295894) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276696404100) (lf 130855037943876) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241445)) (node (node (lf 3154255887) (lf 100066027552796) (lf 3154255887) (lf 3154255887)) (node (lf 61026049777679) (lf 1098997066737025112) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 7969885253729721565240) (lf 13758931085) (lf 13758931085)) (lf 1056879)) (node (node (lf 7822230220957885309074) (lf 123156577386536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 9445624753240890982408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 52232641372183) (lf 3326217)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 127553281785876) (lf 1564851) (lf 1564851)) (lf 1728667) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 1302683) (lf 117661971955796) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 7231862348601457147924) (lf 1400987) (lf 1400987)) (lf 6510321741)) (node (node (lf 92918464454791) (lf 7822203192758487072784) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 1071941933532561430) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504451858438) (lf 127556637229126) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443547813)) (node (node (lf 96216999387275) (lf 109961632350236) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 1099009161364930670) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 8781541999571487998020) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395)) (node (node (lf 30238650343447) (lf 7822230229749414133804) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 9445705818034183798792) (lf 65424767508519) (lf 65424767508519)) (lf 135804250415315) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 891797947497889800) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 127553416003606) (lf 4362592287) (lf 4362592287)) (lf 778271)) (node (node (lf 7379454317793297612932) (lf 117657408552976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046766601) (lf 16510050422) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 140753058660456) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863)) (node (node (lf 1140957193) (lf 94568603549726) (lf 1140957193) (lf 1140957193)) (node (lf 385041) (lf 7305577260705321746440) (lf 385041) (lf 385041)) (node (lf 15034024080) (lf 8781623065464292442182) (lf 15034024080) (lf 15034024080)) (lf 134706416484532)) (node (node (lf 118207768879239) (lf 123156845821996) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 118756651761676) (lf 135802102669463) (lf 135802102669463)) (lf 9076798002144061571222) (lf 3440927))) (node (node (node (lf 1105927) (lf 6198790635077291409424) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 1062934733606715404) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 107763145932836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 17248821469)) (node (node (lf 42334217805837) (lf 98966247473176) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936279962452104) (lf 972868789379727398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502109321) (lf 8560118002699601379364) (lf 119310502109321) (lf 119310502109321)) (lf 1049465172316979368)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 140746616209416) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 9445804941206451241048) (lf 64327403610133) (lf 64327403610133)) (lf 17248936159)) (node (node (lf 13745439023113) (lf 7896071253637961613364) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 7969669057857863204878) (lf 35737953542169) (lf 35737953542169)) (lf 12691792317210438467608) (lf 3424565))) (node (node (node (lf 13355835527) (lf 6420223621556246741008) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 1107970730014720014) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747322053) (lf 107764488110136) (lf 117111747322053) (lf 117111747322053)) (lf 7852597349)) (node (node (lf 112711552835717) (lf 7527028272577902870556) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 1098986071620747332) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 9002893904764476096550) (lf 51132458639373) (lf 51132458639373)) (lf 1067481769849749676)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 7969876220142187741192) (lf 103916265447573) (lf 103916265447573)) (lf 8117540287063797563540) (lf 3219847)) (node (node (lf 119307280507017) (lf 109964048269376) (lf 119307280507017) (lf 119307280507017)) (node (lf 833265998702641304) (lf 8707836058382994440206) (lf 833265998702641304) (lf 833265998702641304)) (lf 761931) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 85221547401228) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 7305658332095684329492) (lf 4362575901) (lf 4362575901)) (lf 6241755165)) (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (node (lf 7046766631) (lf 11141341222) (lf 7046766631) (lf 7046766631)) (node (lf 126458200129735) (lf 135253218738246) (lf 126458200129735) (lf 126458200129735)) (lf 7449944167)) (node (node (lf 96217938911371) (lf 116558702215196) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 76974940848136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 8707836088069808390212) (lf 7449665551) (lf 7449665551)) (lf 16577880275)) (node (node (lf 47830836371475) (lf 100067101294636) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 8781713103371979554824) (lf 65424633159703) (lf 65424633159703)) (lf 122610110881943) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459926) (lf 1107970729612066824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 6125057705276382412822) (lf 12953575607) (lf 12953575607)) (lf 1827031)) (node (node (lf 1006739467) (lf 6198817661073102192664) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 828752501791981604) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512069) (lf 140753327095916) (lf 13490512069) (lf 13490512069)) (lf 16040911015)) (node (node (lf 9731956873) (lf 98966650126366) (lf 9731956873) (lf 9731956873)) (node (lf 4362444817) (lf 8707538817509052563464) (lf 4362444817) (lf 4362444817)) (node (lf 14430150867) (lf 8707908146763358076998) (lf 14430150867) (lf 14430150867)) (lf 1684411689229664342)) (node (node (lf 118209782145171) (lf 98967723868206) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 140746884644876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777753) (lf 3195173))) (node (node (node (lf 4764803079) (lf 7379382255796850196496) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 1153006726154289164) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 129753378816036) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 942181)) (node (node (lf 112709673787531) (lf 109961363914776) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452171) (lf 1107976778201088038) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 8560181053094384680996) (lf 15638012041) (lf 15638012041)) (lf 15906726091)) (node (node (lf 46731190542357) (lf 7084324435803647606824) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8707601867903835865096) (lf 1482805) (lf 1482805)) (lf 119311307530389) (lf 140753999085790)) (node (node (lf 48929945346057) (lf 112162266251316) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 107761669537806) (lf 106115288719541) (lf 106115288719541)) (lf 123709622509721) (lf 3211577))) (node (node (node (lf 7305658333200028598407) (lf 7895963147455695224848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 747682760227078164) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 129754720993336) (lf 125907571875973) (lf 125907571875973)) (lf 7315693605)) (node (node (lf 7527046280383705464964) (lf 7084324429206577840156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 1044943975603830854) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980293) (lf 9002902911963730853926) (lf 13758980293) (lf 13758980293)) (lf 909359)) (node (node (lf 117110136316053) (lf 7896107275837910876200) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 9002893888271801679880) (lf 103915996881045) (lf 103915996881045)) (lf 9003002018649834291348) (lf 3449251)) (node (node (lf 119309428007061) (lf 116561118134336) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 82473304375316) (lf 516147) (lf 516147)) (lf 1810643) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 698136016694919176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 7969822183543728963604) (lf 12953559213) (lf 12953559213)) (lf 14832804045)) (node (node (lf 110511187370117) (lf 7822284257551779889168) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825541157) (lf 13288562758) (lf 3825541157) (lf 3825541157)) (node (lf 126458200121478) (lf 130856380121176) (lf 126458200121478) (lf 126458200121478)) (lf 7986864231)) (node (node (lf 783705509597364358) (lf 6346436652957855711262) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362461229) (lf 6051171642093026263048) (lf 4362461229) (lf 4362461229)) (node (lf 12322920488879004368910) (lf 8707908145663846449220) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 64329148440629)) (node (node (lf 84023517546404981246148614) (lf 7896107278036934131756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9445831918823750402056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 135804116164807) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 698140415009931276) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 8560036930209727168534) (lf 12819292335) (lf 12819292335)) (lf 1585320401457348696)) (node (node (lf 11476787339) (lf 7379454317788934766616) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 1044925283906158628) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 140753998184566) (lf 15638012103) (lf 15638012103)) (lf 1908841)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (node (lf 532521) (lf 107761266884616) (lf 532521) (lf 532521)) (node (lf 14430134419) (lf 8781713137456840015942) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 118209782145159) (lf 105564793733166) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 9445471633052583362572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332287348761) (lf 3326245))) (node (node (node (lf 4764917767) (lf 6198817656675055681552) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284316102788) (lf 738675560569667598) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140750441906360) (lf 107763280150566) (lf 140750441906360) (lf 140750441906360)) (lf 1925349)) (node (node (lf 86321394720901) (lf 117657945423896) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251173) (lf 1044936279022436408) (lf 3020251173) (lf 3020251173)) (node (lf 630859) (lf 8707836070477622345764) (lf 630859) (lf 630859)) (lf 15772246187)) (node (node (lf 83418980840614172431630340) (lf 94569274638376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 6789149491433807593480) (lf 64324987297813) (lf 64324987297813)) (lf 121510599237781) (lf 135255903944894)) (node (node (lf 48932092846101) (lf 105565330604086) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 129751902421006) (lf 106115288719513) (lf 106115288719513)) (lf 119311307448473) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 6715389541134645952528) (lf 40133852274697) (lf 40133852274697)) (node (lf 819750800968704134) (lf 1071941933398343700) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1026937276964864197) (lf 118760409858116) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906709733)) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1153030366660919366) (lf 3154436111) (lf 3154436111)) (node (lf 130305886871693) (lf 9445777892120896274470) (lf 130305886871693) (lf 130305886871693)) (lf 7449976937)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 8707754990291166740488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65426915254295) (lf 3211529)) (node (node (lf 972878684850667668) (lf 1572928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 107762072190996) (lf 1548467) (lf 1548467)) (lf 1827019) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 738675560167014408) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8707836061681529323540) (lf 12684992669) (lf 12684992669)) (lf 794719)) (node (node (lf 110512261243017) (lf 112159850332176) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 15838961772) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 129757942218856) (lf 40136939708425) (lf 40136939708425)) (lf 7986798631)) (node (node (lf 1187857) (lf 92369580261406) (lf 1187857) (lf 1187857)) (node (lf 3154452497) (lf 9002650693891923230728) (lf 3154452497) (lf 3154452497)) (node (lf 15101141137) (lf 9445804930211334963268) (lf 15101141137) (lf 15101141137)) (lf 134706483601589)) (node (node (lf 87421443301511) (lf 116559775957036) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7969669056758351577100) (lf 105015777091751) (lf 105015777091751)) (lf 122609976533143) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173188) (lf 882790748511567884) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564847) (lf 8707836062781040951318) (lf 1564847) (lf 1564847)) (lf 1585337444088905816)) (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 1107975678689460260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270277) (lf 7969741127546529169444) (lf 14564270277) (lf 14564270277)) (lf 128108474212521)) (node (node (lf 14161191059) (lf 116558836432926) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 129751499767816) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 9445777919608686968920) (lf 48933972369477) (lf 48933972369477)) (lf 1007731)) (node (node (lf 7896026202252887867526) (lf 123156980039726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 8707754992490189996044) (lf 31339772813353) (lf 31339772813353)) (lf 48933972287513) (lf 3260711))) (node (node (node (lf 11208302727) (lf 7379409277394614468624) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 891797947900542990) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918762827780) (lf 129753513033766) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1990891)) (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315234829) (lf 891820488761327684) (lf 7315234829) (lf 7315234829)) (node (lf 15772246155) (lf 7305739406784581795878) (lf 15772246155) (lf 15772246155)) (lf 130307900154029)) (node (node (lf 99516339626131) (lf 95668786282536) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 9002758780282980319240) (lf 134702591025331) (lf 134702591025331)) (lf 134705007206597) (lf 17248813248)) (node (node (lf 84122774184073) (lf 116560447045686) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 8781388847497343172622) (lf 101716973658265) (lf 101716973658265)) (lf 977398781112287384) (lf 3522881))) (node (node (node (lf 79791760605869319544422404) (lf 94567664025616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531652230) (lf 882790749182656534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964839556) (lf 134153572876356) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16443613413)) (node (node (lf 3154239499) (lf 7822284264148849655836) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 1108004265991782488) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 8560181064089500958776) (lf 15906611405) (lf 15906611405)) (lf 8657936489)) (node (node (lf 7822230218758660702340) (lf 1376296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 8560262102494514708488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 65426780905495) (lf 3457291)) (node (node (lf 237595) (lf 123158724870216) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 129752305074196) (lf 1564843) (lf 1564843)) (lf 1663131) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 90119) (lf 90119)) (node (lf 1269907) (lf 1736788) (lf 1269907) (lf 1269907)) (node (lf 855787295240175770) (lf 7969732111551181389844) (lf 855787295240175770) (lf 855787295240175770)) (lf 6510321693)) (node (node (lf 110510650499207) (lf 7895990169053459496976) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241189) (lf 1098963531296833558) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 129755660517446) (lf 127008023060679) (lf 127008023060679)) (lf 15369543845)) (node (node (lf 87420906365063) (lf 112160655638556) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 1108016360619688046) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9002902928456405270596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 47830836387863) (lf 98967589650476) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 8707908112678497615880) (lf 65424767508503) (lf 65424767508503)) (lf 119311441748119) (lf 3375377))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 122606218043535) (lf 972862740790706184) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 129752439291926) (lf 4228309039) (lf 4228309039)) (lf 15101321431)) (node (node (lf 7379454317793767399558) (lf 123154966773776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 16509788278) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 130857722298476) (lf 48933166948361) (lf 48933166948361)) (lf 15638257831)) (node (node (lf 1224988445433233416) (lf 95668115193886) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362444841) (lf 8707529810309797806088) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 9002983994349209714758) (lf 1728595) (lf 1728595)) (lf 1103514964915290292)) (node (node (lf 118209782161559) (lf 1409068) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 127552744914956) (lf 135801968418967) (lf 135801968418967)) (lf 9076770979996205891734) (lf 3473695))) (node (node (node (lf 1006706695) (lf 6346364587667236257808) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 1071941932861472780) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744825) (lf 108862657576996) (lf 141300197744825) (lf 141300197744825)) (lf 17248821465)) (node (node (lf 81000834017446539126980612) (lf 100065759117336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1044926383417786406) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 9445561718239270469668) (lf 128106595131529) (lf 128106595131529)) (lf 128108541313192)) (node (node (lf 1220629) (lf 1294366) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 6125057697579801018376) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8781713156148537688168) (lf 64327135043605) (lf 64327135043605)) (lf 17248936127)) (node (node (lf 31337759301653) (lf 105565196386356) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 8781325797102559870990) (lf 31339638497305) (lf 31339638497305)) (lf 123709622509781) (lf 3359031))) (node (node (node (lf 11208417415) (lf 6715371526736136437776) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 698140415546802196) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 108863999754296) (lf 125907840344261) (lf 125907840344261)) (lf 7047258181)) (node (node (lf 112711552966797) (lf 7822176177757792567324) (lf 112711552966797) (lf 112711552966797)) (node (lf 846771849111306380) (lf 1107993270875504708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 9076680881059448520742) (lf 59928551661581) (lf 59928551661581)) (lf 130307833036972)) (node (node (lf 117108525703317) (lf 100066832859176) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 8560172030501967134728) (lf 101716973625493) (lf 101716973625493)) (lf 9003002018649834406036) (lf 3285391)) (node (node (lf 119309428007063) (lf 112163071557696) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495894168) (lf 9445705821332718682126) (lf 864792845495894168) (lf 864792845495894168)) (lf 680011) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 130852286586990) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 8560036929110215540756) (lf 4094074909) (lf 4094074909)) (lf 15101305045)) (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 12349300792) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661167575174) (lf 140750776959046) (lf 117661167575174) (lf 117661167575174)) (lf 7986815079)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 8707493781512778776584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504262754990112838) (lf 8781623064364780814404) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 16577880243)) (node (node (lf 47832446984211) (lf 7896071249239915102252) (lf 47832446984211) (lf 47832446984211)) (node (lf 93694038668630720082395158) (lf 9003074032256896827400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804250415303) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459918) (lf 1153006725885853704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 7305649325995941199894) (lf 12953575599) (lf 12953575599)) (lf 14967038111)) (node (node (lf 80396297311661228071944203) (lf 86871619387416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716168335497) (lf 882795697320525860) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 135255903092846) (lf 128106595147973) (lf 128106595147973)) (lf 16577781959)) (node (node (lf 9731940489) (lf 98966650126366) (lf 9731940489) (lf 9731940489)) (node (lf 532525) (lf 90169080578056) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 8781695123058330501190) (lf 16309199059) (lf 16309199059)) (lf 13798700558169410289718)) (node (node (lf 100615985488007) (lf 7527091332868290822190) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 7231862344203410636812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287348821) (lf 3227941))) (node (node (node (lf 1543626759) (lf 83572547584016) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436549) (lf 698139315632504846) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 134151425392676) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 942183)) (node (node (lf 95118293049483) (lf 112160387203096) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 1153012774474874918) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 8707755005684329529380) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059)) (node (node (lf 46732801155093) (lf 7379472340983537303592) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 8781388844198808289288) (lf 31339638464533) (lf 31339638464533)) (lf 134704470319301) (lf 140753999085758)) (node (node (lf 48932092846103) (lf 117659824472116) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974313) (lf 108861181181966) (lf 101717107974313) (lf 101717107974313)) (lf 119311441666201) (lf 3277113))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 882790749048438804) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 135252279214136) (lf 125908377247941) (lf 125908377247941)) (lf 7852564549)) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 1071965573368102982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480331) (lf 8560262118987189125158) (lf 15906480331) (lf 15906480331)) (lf 16040943791)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 9445615746041636225032) (lf 134702859460773) (lf 134702859460773)) (lf 1761367) (lf 3482023)) (node (node (lf 119309428007049) (lf 117660629778496) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007679) (lf 8559964871516177481748) (lf 1007679) (lf 1007679)) (lf 1810635) (lf 3260743)))) (node (node (node (node (lf 80273610948740) (lf 3375457) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873428) (lf 698139315229851656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 8560117993903508357140) (lf 12953559197) (lf 12953559197)) (lf 14832803997)) (node (node (lf 110512261111941) (lf 105562780467216) (lf 110512261111941) (lf 110512261111941)) (node (lf 2751766537) (lf 14496784472) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 134154915053656) (lf 1646665) (lf 1646665)) (lf 7449927751)) (node (node (lf 783713206245908618) (lf 6420223629252828135454) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3154485265) (lf 6124958618387998687240) (lf 3154485265) (lf 3154485265)) (node (lf 15101173961) (lf 9445777908613570691140) (lf 15101173961) (lf 15101173961)) (lf 1675403390463148084)) (node (node (lf 87421443301523) (lf 109962706092076) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 78074720927756) (lf 101717107957927) (lf 101717107957927)) (lf 118211661586583) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418941878276) (lf 10403020812) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819292319) (lf 8560172038198548529174) (lf 12819292319) (lf 12819292319)) (lf 12987084341976450695256)) (node (node (lf 13624270987) (lf 7895963151853741735960) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 1062939682415673380) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 6789149506826970382372) (lf 13490512009) (lf 13490512009)) (lf 7047028777)) (node (node (lf 82814444134824463330082835) (lf 105563719991326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 335889) (lf 108860778528776) (lf 335889) (lf 335889)) (node (lf 16309182611) (lf 9445795924111591833670) (lf 16309182611) (lf 16309182611)) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 109962840309806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7231871351402665394188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 48934106505241) (lf 3162407))) (node (node (node (lf 4765048839) (lf 6346391609265000529936) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682362613892) (lf 747682759824424974) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 108862791794726) (lf 1613893) (lf 1613893)) (lf 1990885)) (node (node (lf 95117487743109) (lf 1245208) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009381) (lf 1071957876786708536) (lf 4094009381) (lf 4094009381)) (node (lf 614411) (lf 9445705833427346587684) (lf 614411) (lf 614411)) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 6641611585233067819048) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 7231871349203642138632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 134704738771141) (lf 2105473)) (node (node (lf 48932092846089) (lf 105565330604086) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 130851414065166) (lf 101717107875993) (lf 101717107875993)) (lf 123709622395033) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 7084324422609508073488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531660455) (lf 10403102742) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 954875284611965060) (lf 127556503011396) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443580645)) (node (node (lf 25840603766799) (lf 7896026204447548293148) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468967) (lf 1044953871208480856) (lf 7449468967) (lf 7449468967)) (node (lf 14832738501) (lf 9445804913718660546598) (lf 14832738501) (lf 14832738501)) (lf 909421)) (node (node (lf 6641530511650192507012) (lf 116559507521576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 8781541966586139164680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 65426781003847) (lf 3227913)) (node (node (lf 972878684850667656) (lf 7896161336625625464904) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 108861583835156) (lf 1548459) (lf 1548459)) (lf 1826971) (lf 3457357)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 747682759421771784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864795044384964764) (lf 90170020102166) (lf 864795044384964764) (lf 864795044384964764)) (lf 6510338079)) (node (node (lf 6198790635083801870468) (lf 112159850332176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 15838699628) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 130857453863016) (lf 57730333745223) (lf 57730333745223)) (lf 6912794663)) (node (node (lf 9346855575561) (lf 92369580261406) (lf 9346855575561) (lf 9346855575561)) (node (lf 385065) (lf 81372987424776) (lf 385065) (lf 385065)) (node (lf 15034056904) (lf 9445831951809099235396) (lf 15034056904) (lf 15034056904)) (lf 134705544077493)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 90169349013516) (lf 135802505339063) (lf 135802505339063)) (lf 135804116066455) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 891797947766325260) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564831) (lf 9445705825730765193238) (lf 1564831) (lf 1564831)) (lf 15101321433)) (node (node (lf 24740957921293) (lf 6641611576436974796824) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962468516) (lf 828753601303609382) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012101) (lf 8560036937906308562980) (lf 15638012101) (lf 15638012101)) (lf 128108541542600)) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 130851011411976) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 8781713147352444665944) (lf 64327135158341) (lf 64327135158341)) (lf 1007723)) (node (node (lf 7896026205551489900678) (lf 1425454) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 9002902897670079692812) (lf 31339772813337) (lf 31339772813337)) (lf 53332287234073) (lf 3309863))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (node (lf 10846928735012546469894) (lf 972862741193359374) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11953940561512800755716) (lf 130853024677926) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 133056612319460)) (node (node (lf 112711552868493) (lf 6346436651858344083484) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 972885282054144068) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656552321162) (lf 8560118003799113007142) (lf 128656552321162) (lf 128656552321162)) (lf 130307497500845)) (node (node (lf 117108525670547) (lf 95668786282536) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 9445480638052814864392) (lf 99517816152213) (lf 99517816152213)) (lf 121510330671253) (lf 3162371)) (node (node (lf 101715094462613) (lf 117659958689846) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 9445471634152094990350) (lf 106115288604825) (lf 106115288604825)) (lf 1008925627905540248) (lf 3547567))) (node (node (node (lf 79791760605869320014209030) (lf 6715398548333900709904) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 891797948437413910) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 135253084520516) (lf 1630279) (lf 1630279)) (lf 15906676933)) (node (node (lf 3154370575) (lf 7896071240443822080028) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971431) (lf 1071984265065775208) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738445) (lf 7969885260326791331908) (lf 14832738445) (lf 14832738445)) (lf 893033)) (node (node (lf 7822230220957683957892) (lf 6641611587432091074604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 8707836055084459556872) (lf 1499191) (lf 1499191)) (lf 103367511432038939215151174) (lf 3195149)) (node (node (lf 253979) (lf 1638472) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 134150351650836) (lf 1564827) (lf 1564827)) (lf 999920077649821850) (lf 3424599))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3342681) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1269899) (lf 1753174) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 8560027921910960783380) (lf 1548349) (lf 1548349)) (lf 6241820749)) (node (node (lf 92919001325703) (lf 95667175669776) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825541159) (lf 1153006726825377814) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497927) (lf 130855172161606) (lf 118210990497927) (lf 118210990497927)) (lf 9003074085041038983332)) (node (node (lf 96216999387271) (lf 112160655638556) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458745999) (lf 1108019659154571380) (lf 131404458745999) (lf 131404458745999)) (node (lf 5033746447) (lf 9445624786226239815748) (lf 5033746447) (lf 5033746447)) (lf 16443662547)) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8781695088973470040072) (lf 30239992635415) (lf 30239992635415)) (lf 122610110881991) (lf 3408145))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 855771350710796430) (lf 1071941932593037320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 135249997512726) (lf 4228309023) (lf 4228309023)) (lf 1843423)) (node (node (lf 7379454317793767399556) (lf 1179664) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 17181139072) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 134156257230956) (lf 57729259970569) (lf 57729259970569)) (lf 16577847527)) (node (node (lf 79724190736521) (lf 95668115193886) (lf 79724190736521) (lf 79724190736521)) (node (lf 3020234769) (lf 8781316786604770230280) (lf 3020234769) (lf 3020234769)) (node (lf 5839167571) (lf 9076770970644182138950) (lf 5839167571) (lf 5839167571)) (lf 134705476960436)) (node (node (lf 100615985488019) (lf 7822230230848925761582) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 129751768203276) (lf 135802505322663) (lf 135802505322663)) (lf 9076798002144061472918) (lf 3522847))) (node (node (node (lf 1543577607) (lf 6420151563962208682000) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 1098963530625744908) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 118758262374436) (lf 141300197728441) (lf 141300197728441)) (lf 1153045214564942040)) (node (node (lf 86321394720907) (lf 105563317338136) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 1071947981182058534) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 7969876235535350530084) (lf 15638143177) (lf 15638143177)) (lf 128108407095464)) (node (node (lf 29139004465171) (lf 6420241649148895789096) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308920467) (lf 7305649318299359805448) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 9445795942803289505896) (lf 119311307530437) (lf 119311307530437)) (lf 16577847519)) (node (node (lf 48929945346069) (lf 7896107282434980642868) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953443865) (lf 91268994875406) (lf 35737953443865) (lf 35737953443865)) (lf 119311441764553) (lf 3424567))) (node (node (node (lf 13355901063) (lf 7379454313390888255504) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 10403086356) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 118759604551736) (lf 112713432342661) (lf 112713432342661)) (lf 7047258149)) (node (node (lf 6346382602072256233604) (lf 92369446043676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 1153029267149291588) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 7969885243834116915238) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 130307430383788)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 8707745983091911983112) (lf 134702591025317) (lf 134702591025317)) (lf 9002984002601856041108) (lf 3293443)) (node (node (lf 101715094446217) (lf 112163071557696) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845361676440) (lf 9076870019049658892302) (lf 864792845361676440) (lf 864792845361676440)) (lf 104576584825608356753915930) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 121506572181645) (lf 135250333098102) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 7231952420594004721684) (lf 4094009373) (lf 4094009373)) (lf 15101305037)) (node (node (lf 92918464454789) (lf 7084369458605781860368) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 13154607172) (lf 57728185999399) (lf 57728185999399)) (node (lf 126457260597382) (lf 127557845188696) (lf 126457260597382) (lf 126457260597382)) (lf 7047274567)) (node (node (lf 6420178585566483398790) (lf 123155772080156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664260750) (lf 5460875831733246869512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504253957554880526) (lf 9002983993249698086980) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16309182643)) (node (node (lf 47830836371463) (lf 105564659515436) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 9003083039456151584776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441649815) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 698136016963354636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7231871356900223533078) (lf 12953575583) (lf 12953575583)) (lf 1826975)) (node (node (lf 9597722763) (lf 86871619387416) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 891802896575283236) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 140753461313646) (lf 110514274869385) (lf 110514274869385)) (lf 16577781927)) (node (node (lf 79724123619464) (lf 100066161770526) (lf 79724123619464) (lf 79724123619464)) (node (lf 368657) (lf 91268592222216) (lf 368657) (lf 368657)) (node (lf 14295916691) (lf 9003056051943247773766) (lf 14295916691) (lf 14295916691)) (lf 16577880279)) (node (node (lf 118208171532423) (lf 100067235512366) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7305649320498383061004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 48934106603545) (lf 3260709))) (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (node (lf 810742502202318980) (lf 698140415144149006) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140750441922748) (lf 135250937036836) (lf 140750441922748) (lf 140750441922748)) (lf 1594336947366314084)) (node (node (lf 112710479093899) (lf 7896161310237346398232) (lf 112710479093899) (lf 112710479093899)) (node (lf 1053937981860438154) (lf 882806692436803640) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262138234951729288) (lf 9002902910864219226148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819)) (node (node (lf 29139004465157) (lf 7527046293573482151976) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 9002749773083725561864) (lf 64325255864357) (lf 64325255864357)) (lf 117112149942421) (lf 140753998954686)) (node (node (lf 31337759285257) (lf 1474612) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 118756785979406) (lf 101717107974297) (lf 101717107974297)) (lf 123709622493385) (lf 3473723))) (node (node (node (lf 40133315338245) (lf 92368640737296) (lf 40133315338245) (lf 40133315338245)) (node (lf 127004935774343) (lf 891797948303196180) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747289221) (lf 140749837434936) (lf 117111747289221) (lf 117111747289221)) (lf 7852564517)) (node (node (lf 7527046286980775231620) (lf 95667980976156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 1098987171132375110) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980237) (lf 8707836071577133973542) (lf 13758980237) (lf 13758980237)) (lf 16040911023)) (node (node (lf 117108525670533) (lf 109962437656616) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 7969885227341442498568) (lf 134702322458773) (lf 134702322458773)) (lf 65426915254343) (lf 3547567)) (node (node (lf 828746454143238280) (lf 117660629778496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 8707538824106122330132) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1810587) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 698140414741495816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 7969885233938512265236) (lf 12685058221) (lf 12685058221)) (lf 14832738461)) (node (node (lf 92919001391241) (lf 7896107262643771342864) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766629) (lf 15570526312) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964805) (lf 135254426697816) (lf 48933166964805) (lf 48933166964805)) (lf 7449927719)) (node (node (lf 783713206245908614) (lf 7084306415907579953182) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385069) (lf 7969633025762309292040) (lf 385069) (lf 385069)) (node (lf 13758963857) (lf 8781713136357328388164) (lf 13758963857) (lf 13758963857)) (lf 13724904574675183108148)) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9002650696090946486284) (lf 101717107957911) (lf 101717107957911)) (lf 135804116164759) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370633253) (lf 738675560435449868) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1564855) (lf 7969885235038023893014) (lf 1564855) (lf 1564855)) (lf 1585337444088922204)) (node (node (lf 13624500363) (lf 92369177608216) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 1071946881670430756) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 7231871364596804927524) (lf 128107668906183) (lf 128107668906183)) (lf 13282128667113555558440)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (node (lf 532497) (lf 118756383326216) (lf 532497) (lf 532497)) (node (lf 1089988771796639890) (lf 9445804931310846591046) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577650871)) (node (node (lf 7895918115861830975622) (lf 7896161322331974303790) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 9002758782482003574796) (lf 1515577) (lf 1515577)) (lf 53332287332425) (lf 3211559))) (node (node (node (lf 9597689991) (lf 6420178585559972954128) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631049348) (lf 828747553117241358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 118758396592166) (lf 46734412161093) (lf 46734412161093)) (lf 1925351)) (node (node (lf 112709673787525) (lf 7895918118056491204636) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020201997) (lf 1107986673805738040) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 9445804912619148918820) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 99516071190675) (lf 7379481348182792060968) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 7969741112153366380552) (lf 101716973740197) (lf 101716973740197)) (lf 119311307415701) (lf 8657838145)) (node (node (lf 10330573028832560988180) (lf 109963377180726) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703145) (lf 135249460641806) (lf 106115288703145) (lf 106115288703145)) (lf 1008925627905638600) (lf 3440961))) (node (node (node (lf 79791760533807327459983364) (lf 7379472327789397770256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583082487942) (lf 738675561106538518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026932878649892996) (lf 129755526299716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241477)) (node (node (lf 2080514063) (lf 100066027552796) (lf 2080514063) (lf 2080514063)) (node (lf 7449468943) (lf 1071975468972752984) (lf 7449468943) (lf 7449468943)) (node (lf 15906480325) (lf 7305793459875714990136) (lf 15906480325) (lf 15906480325)) (lf 909417)) (node (node (lf 7822122132367603810436) (lf 117659019165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 9002902895471056437256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 47834326425623) (lf 3293449)) (node (node (lf 972878684850651272) (lf 116561655005256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 118757188632596) (lf 1548443) (lf 1548443)) (lf 1728715) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 828747552714588168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 108861718052886) (lf 4362592311) (lf 4362592311)) (lf 778327)) (node (node (lf 7379382255801213173892) (lf 116557896908816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541129) (lf 15973179502) (lf 3825541129) (lf 3825541129)) (node (lf 48933166964745) (lf 134155988795496) (lf 48933166964745) (lf 48933166964745)) (lf 16040927463)) (node (node (lf 1140973581) (lf 7084324430306089467934) (lf 1140973581) (lf 1140973581)) (node (lf 4362461201) (lf 6051198663690790535176) (lf 4362461201) (lf 4362461201)) (node (lf 13691846800) (lf 8560262136579375169606) (lf 13691846800) (lf 13691846800)) (lf 134706416615636)) (node (node (lf 118208171548823) (lf 117659287601196) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 91268860657676) (lf 101717107859607) (lf 101717107859607)) (lf 9076798002144061571270) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 972862741059141644) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 91270471270436) (lf 1581121) (lf 1581121)) (lf 17248821471)) (node (node (lf 42333143965709) (lf 95667712540696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044928033423917192) (lf 882796796832153638) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490495625) (lf 9445480653445977653284) (lf 13490495625) (lf 13490495625)) (lf 128108541542568)) (node (node (lf 14161207443) (lf 117658348077086) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 134149546344456) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 9003074076237361938520) (lf 64327403610181) (lf 64327403610181)) (lf 17249001711)) (node (node (lf 7896026205551422750854) (lf 7896026217641687826484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 8707836057283482812428) (lf 35737953558569) (lf 35737953558569)) (lf 12691792317210438565912) (lf 3326247))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912193109426215) (lf 1044920335231418382) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 11953940565910847266820) (lf 135251071254566) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1876069)) (node (node (lf 95118293049477) (lf 6420223628153316507676) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 1044942876092203076) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 9445561719338782097446) (lf 1679437) (lf 1679437)) (lf 130307833233612)) (node (node (lf 117110136283283) (lf 98967321215016) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 7305739390291907379208) (lf 134702322573477) (lf 134702322573477)) (lf 134704470204565) (lf 3187075)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992488) (lf 8707610878401625505806) (lf 864792845495992488) (lf 864792845495992488)) (lf 1008925627771322520) (lf 3178821))) (node (node (node (lf 79791760605869320014209028) (lf 7084333429808762830864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 972862741730230294) (lf 2751782949) (lf 2751782949)) (node (lf 5839069255) (lf 140750642741316) (lf 5839069255) (lf 5839069255)) (lf 15906676901)) (node (node (lf 81604190059559036492267526) (lf 105563585773596) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971407) (lf 1099005862830047336) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480269) (lf 8560181070686570725444) (lf 15906480269) (lf 15906480269)) (lf 1056877)) (node (node (lf 7822230220957885309060) (lf 7084333445201925619756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 8781623031379431981064) (lf 31339772796967) (lf 31339772796967)) (lf 103367511432038939215151126) (lf 3244301)) (node (node (lf 221203) (lf 116561923440716) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 135249863294996) (lf 1466539) (lf 1466539)) (lf 1810525) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p26745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c2fe469980961a6241bc7d1106d3b2e33b86c29cb31a6c72c407f8d921b8a03ec43b0809000603e800100fd3b2625686bc9d8f0e8413c4ec5803e117a761c6c90de137de0ee8df69d831a7c3784ebf9d460b146bf87229d7b1e643d04833859a10123f0c8330fc13aee00f85a69d731a6c1c582629d6b00f475a4eb78d3a098a702c6a51c093ad626084789d670bcc1304eb185e2046234cc6990ade120a757c43d1d5b18bc1154eab90521ada743c38106a2384c7434ea99b561faa753c7390d4e05fa2c5c8130f7916162c585850bf93a9617a82609d471b8432d871e8b4f19b429f845e8b4b16942f885a69d4301a46e44e9f8b923a7629585a29d371c14340865c9d33150422f4e358d02155471a4e9787163a1a74ac6990af6120a749ce79009620a43bbc07b0767204c3bb43b187620fe41d94e918cea1b0a747c4311b153a362c784909d17003400481b49d1300240db4e878d2201441314e8585721334052437b80c6123a1bbc37b07e60dda6d4c0691b513a0e0cf862d0b453a062c6848a9cff12f433b86bc97e310dc3a741bd837a2fc40e88c66837b073c0ea8bf6837306f400881b8988339fc6208c49053231a2620c29d054a310273fcb3916620a6c5964e7d806e093a393c13702e91c8e39386550e451b9e00980cf1ae11b9637386530dc939ee26486469cf31a3c35b4e778d0a095a73ac54f0bf9039e05780e6873b1c14390422d87ee0fc4314822c87330e741cc84049ce710d421c827a9ce310cc1d54e6f826e06da736c02305ba08e2735c13702f5399605780ea9af7080c6bd85fc82bb05747324e69885a36ea733c3f507f6113a3e3c8390f8d399630a8d4c842f080410b4e63815e03a2730c207040203a272fc52d0e2120be41e882e9cbb02bc0884e5b858e005272cc38304c5395e21684489cab0bc43784e5380aa120a728c04900aa2dda727c7af106320ac4184e4d867a1012725c3f708060b92724c03d02ed391e355865c9c8b045c3b84e43855a1aac02d82769c8301e43d5c7ab106720f43b947c190661f0271fc117104538f603c8e3b8fd220ec3b84e398022004c0884e37858a0c2271ac4c31c6700cc23c4e3189821af2717c69f0d7d38b66d1823c9c571ea4714c83b0fd1389e7138c5904fe3122713c297051630fa712c059013d388e18486f09c43099c3784e1f8d3e1af270ec77f0f59386e37882c50809386638385fc9c2f0d3433380270475385633284a30d6d384e1e487b510761f22708c13702ed383e0cf862d045d03c6317843d0ea103b6076800b01e135ae21a8d6a903b18ac39b874e903707f42138183043d1f660fe842901fa0882229c81b103a1f62115c203045505fe313875908621d420bcc179001a05fa228c0310d060d9c1598254814f114c1f88450814b029c00480a48ec700f423a4761800e1d8c3b04e0d8d9e1372705c0671c151e5641c87949c17167435684929c1319dc2394e078cf20aac3604e05873e0abc13c4e038cce08e22adc54d0ab617f2700c6750d7d37fe1a284049bfb0cf41d64dfb9bca1f2a6fcc83b1045241644d8905018223b26fbc13703751f3641587cc9beb00fc00a4df38a5617f26f8c5390b8137be2568ddc9bdb37a435b478b907a1e2a6f5ca610bf937a66f288249bcf1a1401f84768fcb204c3f24de5907a1eaa6f1c7050e7137862c784b10919377e2598ddd8d46123a6edc58f096212426ecc03b06de05ea3d9c58d0e711da63b487b28173081c05c4dd7904e200e41588029bab02d40884dd38d523746358830a9b83090400a476f8f4e18dc3b7881e8f3f37043cf4dcf8a1e37363b687a49b9709ec35586af0ea53726358848e9b8f1abc13c4dc5827a06d26e1c1370369354e3088d529b83210440a416f82de057400a4dbf82b205a400a4dbd8cb61c826ddc2c5061d085630a82149b73184c2b14db7876e112a6dac3dd1b1d369e1008da69b671ac413d478d882a113a3b2c7650f1936c629585688eff20cc3bf478d8f1a054a6d2c2011b491fde42087f69b5f20ac3c64dad8e0a1c7a6d5c83d0fc136a635882788ff721043fd47f98f32205a3b6c76d0ff11dae3b587fc9b4f185c6d2c415042d368e3f288130f6136862098d869b3f17043f0883d1001355630b8d549b3b1f8441e88249b37080c10381109b331b243704d9799361bd464e4d95858a0c2a6c9c6a10d79364616286dd04860b9a363c6750e42196435e46c58d8a19443634d8f882611226c6c3dd0891362e1ec8d589b13038410b4d87858a0baa6c2c4d90bf9360e0f8835903e9360602b80a1001604423ccc83f0f3135fe11f841705c935f6086822c9af704fc1154d798a4e15fa176c0e304920bb26bbc33d1aeb0b1420b84049ae710640b18d4c9ae3085c109841902f535be1ea81f49adb05ac0fb4d6b840606741154d698cea1af2410c68108f11f6e3d4811790761ed208ac115001e045a3afc76f0fb5193e3af88210c9d359e4eb83b91391359609b80149ac7080c1164d618a5615926afc7d31abb21043cf4d5b87ae356620884489aaf105c1734d55840203946a9c41b042d226e44d8997017e21e244dc0bd0186226a6a8c61b0c6d085610081650429353e32d8657040608ac0cf819d0e71353610082149a9707ec302840b041518ee0fe861d0846087a31cc09b03ed178631d85e10c71) (q (ReplayFast.packedGroup 6 0x117c22e86070a4e3f7627487f50f113f6e3378fb09f230aac7c84fb98cee3ee2752c6971d493f6615a86791faf0d9412a4fd580d237ba7e9c69710553f361a78fcc9fa3019c6ee4fcf8ce211727dfc6a31f7d3f36337823a9f97135c36a4fc9867a0eba6fdcdfb079136be2a08f928f7736bc3dd4fc78cee13043614fc580f239141304fc38cf21b0a7e0c4c70d893efe259837a896f1a8c25b86c29f7b1a943614fbb80ca3e427dcc4ad08ed3ede35882769f6b016c0514e2583c638927d9c057024e02bc7694fb180460b5c11c49638702258a7d7c029069a08ea76ec0511db93eb634182549f0b3e144124fab867a10cc1d74fa98bd2168a7d3c65104a53e960cc81429f470a2c17989569f4301640f080a29f3f0adc018805b1f213e7633c82529f3710b46ad4f99805619c474c834d1f2f1f9c3b4823a9f2b00c41744f938ce208e46d1845e9f231a9433c889784f209dc12a8d7704a5216e34282549097225c425818510b53e3e1fd82ea9f1b00cc25f80a09f171a141294eed9e3215c47764f8980b2078404e4f878062093a6f6ce170cce37b27c2cde5047520de02e883692c30edc1d8838112c13e0e0b184190c2e353279bc02b08be08ec29c8f369f031a4414882609eff1d6c22287529e9f045c7698eb700263d3a769c69d00aa045c76982609efb228c45285ad113d3dee18286ab04f53de609b8f3b1cdd35f61828d7c8aa714d438681428a97154c2a54f1980a63c627bbc3d308913dd6215844a8ebb18d43ae88169ee70cf41b848099012209a7b8c5b311453dbe166865c9edb157c23d4f6b8cae1b7a7b4c42f089d3d9e34f8f658ce61afa7b1c43708093d863cc8d4a9ebf0fd410b4f5d872e06ea3f4c0510fd13d6e1b485609eb31aa42494f578c1a158a7aac43d1ea718bc6b14f51904639e274dc6c91d353d3e1be81ba9e9b057c0a14f4b8cda117a48cc187090522ce459896b030a24627a4c3f107693d1e0198f358cee11da789c6a10d853c3620a8d4c99870cfc0a14cbd8562016c0504cb5997a330c1458cb48f4f1e9c2f348218abe208277ac05d0919210602e88409de3136405c4eeb955e17f23b3c7670f793b7e02782f30d2209822c5c58b1d6d3b4633986bc9d7f19f423b4e93818e0052718c6291ac536263088212997b0a841438cbc9afb1aac13b4d718d621242420c6a3092120fe33d8ebe907b1284749483b840235c241cc0551dd520d624e8f0c905b0114789482b80923bd2409c0511dbd204602a8ed0901f0154778480d8cee38c2105c1fb041508860fe82209017185c6c4420d83f60832104c1fb0411087e0fe821e843b07f410e47dd887235f23e8c4a31e6904d63ee81348f4f1f743d347798fa21de23b3c8130ecd201640988048fdf204c3f7478190261e02056c82d01591fd641687f48f8720e43e1475d907e1d723f9c83f0fe51dee420877a8f8b21043e24809905620d23bec83d0ef9001e41d80068bcf20442f347cf901a179a3c4c80f0bcd1dee40485e68ebb202c2f343ef8f9e0fba09ac789026902b63bd80ac800f1d7400347678ece001a751c67b1d453ba61008ee89e8b1aa42454e8583da3a1275bc0551d6d1a6624f86989cdb19ac7364e0f8406383a3ecc6230fb1385e14d8e169e8710b46c74de180ce37826edc0671bb5381e3528e069aa708046a94143840a050a108c2010421084e10082128433080410c4229840608a2117c203045d089e1018226875301941d44f038d5a3c0a702c0651c09207621b881c9b6701a46d94f4189f211da79fc52b0b3d3cf60ca80149e77040400a4f3189463cc2177c6911e5e098a174c2e907ea0bba79cc4af091d3c9e2518f269e6b00a47934ecf80ba37e6354848e8f6b1a3c3da8df91cf1390e33e8ece9aef10cc6bb4303855a016c72186ab05fa0c0c79a4f37869605ea78fc05b055a3b1a3dfc7d10f7d1fa61478f1e8f6b1ed43f4826309060df42b681ba9e6b09e4799c39508093cc60148e151b3a3c9a743c28f1d0d1ff62f387fd0afd3cbe71f86b69b8f002c08943a98752371a796c6651cf11e463c881929e571abc13a46e78c2e1b9a740c6ad1d013ca61a581529e4f199474c4e75827617f22aec55d1ce93c9617c82609e4719ec36f4f218cc61ada78fc6911db93c7608e80789e3719ec6d64f198ae2120a78bc5e70ffb1ff441c880c9e2b0e7c6d44f138d223bd2788c06309253c3e09180789e1b198c73c4ec78d5e3b1a785c6cb0bf93c2636486de9e0f1f8403d4ef783ce3bda782ce4500e93b362cc8ecc9d1b019c746454b8a9617f2781c0670b3a1242780c6130ac93bfe3518efd80ba123a77dc5b711a11e0e41d87829db7079476d4ef9802604620f4c1e91def00bc0514eb58cee155c75a4ec98d463b2277ac2891d653bae2b88eea9de7196c3784eeb851a1a747758ef187023ada777c1e9005e027a776c7e910761ffc2e048378d4612e4247472d8e5a20dc3df456b83b6028a2b3c5670bd615aa3c8c7910fa2201a775c58b09053ba630a82129dcf1afc772c6530de13b8e1ff83089dc30fd41844ecb8d4a0ac42628eca8f1f20ec3c74edf8c923b761c082629d9f00e47674edb8b220e8c0dc4ed986d205e2746c6a3096e3a3276bc52f0bf93b561cb84049da70bc40894ed187163a5475b858b8b161fba767c50308ed3b2633b8ec89d9b) (ReplayFast.packedGroup 6 0x1c963d883b320491c1638282950cd63ec43d883b321e643d400b82070406377c39290311e3a012c0248a5b203a2b02392c7250d3e12544c1849b093e203473f8adc901b17bc34f85fb0dfe20342828ae70c8a14724c1c3f705b6100c17589830bf617bc406850515b62aae272899693072bbc11883f70bde10042fc8ae9094a2b6c01e837914de15941a9854313051c9614a866b1f621eb43bf869f02460b6c00b86750e4a0314002900320611c9600b872513331a7c73f472589ca19d4335869f0d7a0a5424a84b32062012c56d4705a1e61a7c09182db21ea005c1fb840305d617ec10285ef0bf2081c5558abb04fa40146fa803b0cf2091415a85051332265c2728acf157e29b40e7804900ea1dc408b8e5915ca1c1439286bd098e158a4ccc5ef0bf614144cc84e5159e2b8c5368351130d401616d83f708060bac802869f0bf617bc4cb8e7f0a09401634f84e51cfe2ab255dcaab05b601b41fb840305d62aec87e8952957740148794aab87ee100c1758aab15760a7c16d8950957743cc1558abb2213081c101901d860a046255dcaab02460b6c87a801714a602ac80e87730efa03142728aad097a2aea80ec045053e005c03c910905a92aee03684df025e147a555cabb05560abc5554abba1e61a7c16d901d07ee100c17585f50bf22aac7028ec714ee2aec7e08ab10b4615cc4cf510f8a8a0d4c4c1510d873e3a2a885c61d219944260e781d5039229a45588a77007a3a34556849b155d441e881812ea1e71bd454f4ab58d4a09da521cab521e6290a55ac2d705b62ad2882d10505ee0bcc56351058bf617d42f785f914aa0bd46f55103840e080c08c5101840e080c08c8d9b05e2046c7e250ff8846110a87ed0fd04fe0a5450e50fd95520a2450d50fba1f60a5c1458aa8a1f72acc13f8ac4a1f304ac6cd50f780961a3c3328eab00f143d61028207002943ce16c8a36a1e3081c101800105aa046c0888a2ea1df061410e50ed81860832875c26507aa0b022dbc5b7113143a633e867b0ac1439e3029068835f06a40d78014a1cb16942d4852b0bbd43161b790c4a1c7180c27450e1886a18b40d8822aa193181486450df886a067411350dd8c5a067c11550db886a06b411350d98c0a43243fc8634a1af186c86ac6052192434e3fc8636a1a31e7c2f050cf8bee17cc2d150cd8442432e3cf8634a193103c05e820ca18f1b2c26e50c58d06095a861c26705750c46315874e861b0c441fd830ca183059477450a9883242a285fc265076142ae39b90aaa17b181c7ee50bb88761d4285cc6111ae542de06d8212a16b1d5405350b388621122858c533028542be2168d8c889b10441ec844ca15b018413950ab834a0eba854c1630421429e2168d8aa14b099c13883e2a1471c2c29b50a1873e01946e1509f8822418a84ec06504e5426e33f8250a0ab183482a509981b6369a274c4d309d1425e1388e709eef10ac7bb5095847e0cfc1b8509388360364108815502c2020404b8e5b2101423e06a908e89cf134c3bd853d09cd424635286bca11f032400a508d8cfa11e2845c77300ed42263e387a2a10f1a0423b42758d5609d2841c41b210542162978142a1071844825508181b2084417582e502c241f283fc2e520fb19fc12a507b8826418a83cc52b0b4141de06c8210a0eb18942e58646a0e7134c288507180c20052837c6291ad5417e21c905ea0db1ab4245506b88263bca834c1490415419e1bc83ff05cd3bce2188759089d3a9e75386a71de541960b88d4ca0c710b422745498a9217f2830c6111e1941563129054a0bf0424718505d8ba21834323505b87ba029a82cc75920af10c43c650558b8a191a829c7f50f3941463568efca09f1a0c128504d89ba17f2825c0d9042d4126172904785921b7a822c03d1d7d410e33d87210cb61b7a6acc42b07963562820c03b049d40fe3ac80a6a07b0994184503b8cf2094281cc611042d40de033848c9c77012424f869d00f638ec24148418ce23ec226ac679097300c412943ef85263ec21c4c4b910810e1e7e6834f1bf50b56022812100e90b4e0e78faf0f560002107c03502fa080410785fc815b1dcc3b88de5022e38a411c8eb709060b541698389070e06341f7876109aa02b281ac6f10ca61af26b2c05f1ac940ce34e8260a0633ec40918e40a05f0ecc000502d80c23dea2acc5591bb13be602f8ef9037d40ae00e81231c823fea814cf7b060a06c408c502783aa40960918000a047189c3a7502180c637e27e1c69f1f85407e00f81d51e0e169a80ec6790d7d3d2e2a28f4aa03736ac024801f0cca1d8422f845d09aa181c28887898eda1e226bec0611af9406634886b6a02f1a4470a5015806a3a4c0be5013882a1122808c771022e20b2807c6591de5403600d84a51d3108d61a682349fdb1a147f6500b852a19bc1a9807520131eac11d4fd980763f6279bc6711e6d401e3168d62a00b19e47175003892a1af2800c065073e09e27ffc03b0d060dbc12a4ffd807211d27fdc6671f613fe6342803f08f53fde2158d8a9feb02c47064ff38da20b3a7f8c01f00f53c7600c80451e393fbe09b836502f53fb601f84789fd7161c2c085fc9d570ecc7554fe983aa00027f3c4ab1e813f963328fde9ccb19c422e823909be0b447324fe38cee12f47a04fe1807e3e42410c03d10413d0601c8f409fbf))) (q (q (ReplayFast.packedGroup 6 0xec4418a150ad20dd44d38a1ea04f287450d90fd1f621f6c7524883945228842f785f900760ad450a85690d82151428b8882934f15141a889a69ff70fdc200903b21ea00ec1ba4eb18d4a2c226e4c7050d92372475886730dc13dee7bd849f09362b727bdcadb094a2ba2798c01d003228da78ac6731c3d3b6614a88409d63001454b4e3d807643126e4c0051b922a5a34cc04b1c7a1a626f4c56d08a9374613e86be9b931a7c38283f708060b9433f86bf05561b2434f86bd0dbe100c1fe82070406145c378811106112c2615586be960f1254583849b1c3e2baa583c4951c3e2b7a002c705080608141fb8207000a2b9c5828df505ca291a582c4951bf22c1425484a709422b5a582ca2309322882564cac911bd2c0e37b8ae095e7100c1fe8207040604646e8837a800b0014573c6f7153d2a1e5308a73150620b409981c3158e064c1be827a94cb1bdc57b4a31808a011c52e8ddb149d260e37b8aec800b0014103820514ca37d45438ad71432260c09180190e0a0a8c5738a3120062bcc34486ab1582012488080792022296a579c6650d921bc439f8af10d1a3aac00c8f1d00f2296c0248305158128c6382800514ca2a1c5738207040a37d43598ae9146237e2573c6c90cfe17d41fe8ae715d21aa432e84930e5e1d3a573d0030e022bca56bcadd20062b6a543c7050d9228640028a651306048c00c8207040a37d433f82a3009601e43b987750efa1f045438add15ae2b663808ae695af081c10186450dc21b7c3ad82d109be10fc55583391d622962543ca19000a29944c181230546006487b4983840e08146fa82a30e0a1b5c51f8a3b003e1bdc5229003150e260c51e868f009638f422a4983803e400c54389831479299650c82a3000a1c1436b840307ee0b9437b8a65147e28dc522801d200628f4347804b150e01e43b88e2908aa260c542ca3b148f19f452349838096282c15181f900f2187c3b989831b5628bc2838fe494cb1bdc50c82a3000a2994542804b20562a22532ca6520062a7a532ca6515612b266e482be8aab12ec27b855508e52a1e08d8d9b142d12462e484908b1f163c53d4a8585461acc2fd85f50bde17e4775902b0dee0124022804715da2b0452d8a7d1afa3dec1cf82c294cb0a8c81586f70092011457b8ac322122972525c1231469285e0908123145d0dbe14b8ffa800b0814103836f000a28445108df514360a5c7fd86f71bca289c4128207040a37d450d82970cce39e450b8a22800b00145474a318e0a19fc36482050bde10042fc8207099e0054354803b0cba1cfc2b191170e2100161518705080608141fb8201040e37d41728005146e199c00e8a4b104a20a46f283b3047643c41a581c1039607445198a31007a1c9a525c207040a37d451b86670dee39e45228a3d142f12ac6fc40058cfa0a8c5258a170e020012525c207040a37d433e86f7156e291e27b807e942f199c7fd8de922310016091801905460b5c7fd902b0dee1eb43d88005009601243bf83b3018a137c3718a170d922bb21b7c36f0e0928b651686ab0d4e2b2a516cb050d5e2b1a50bca470d521ab458244558096120a1b7ca1705460dbc3b983b31b5620a45818e1486df285c151836f0cca11546d588250dee385488c8e790e021a243488a2d148e28f45768af115823c741d0902d14b5291e2d585f50bf2081c2498a471596168c5828a4920523c745314a479c16291c39f8a4522362a0a523ca872236292a516cad515ae1cfc56c44558546007c33284550fa2117c2d38539151a291c091902500f20704516804904022b2476c8a6a945b291c81281cb038208141038a2d054e2994020801494cb08041018a64948f08045188a4706d205e40e081dd00f6011c5194a2d8402080c091902500f207040e5804b145a2996850817906d22a12516ca6f1e2a299250bc36f1422287c0128a2d04fa0a5c1458a1b143a285c3e885a7142a3ffc5144a179d8e28ac34685ab0bea17e43ef8e290dee289c3559001142e168c78c8493144528b6516868d0d2228ac50e8ec7054e286c7fd87b10fca2c0a516c0250cca081410086b71e62209450a8dab1bca117c2d388410a7228a450d8369007605f21b7c665040a08041508a2d0d6e3cc441288291b5637941d98b0914222854012884108be169c50d8539145200ec1b7817c945b0a84345868d204e1dcc5838b0914561c0451650279b562c0a584c01f03aa40948784b07944e409c5224b038d1a1a2c33287011606289c5158a2d8e7e28b2581c01f1d76117422f84df0a72447c5818b070e7e2c2288fc67b1e363c245824e478d92391a7adc205040217bc2fc81771eb605d288ec67d2221446e0e590248b1f0814101858f036d446634686b6a22f100c1fb8ea30e46445612482e4a22719f425d911189ee11da879c04b053243ca887c28d21e7075403d501d8ce6131c35e4fbd8cee13047de50058f5601d2392c7251cd91c163828a9aa00712c46fc4acf808e070c03a4aab8156047c0624a438c8a113a382c3f708060bac87a90f30e0a28645218033151e17bc2fd80330a0a0b6c5554abb9522126454b4a43942200cc018802f14861bf45208abb0d3e132c6b44abb946228dc51d83f70bde10042fc8a4706f215a488747058e0a28d24c1c04b040e080c08c830514720a2434e91008e0b1c14406c6fd152d) (ReplayFast.packedGroup 6 0x2c1c43f8df11446129c7588abf14f6237c4168a6d0f7a0ecc5674a239be221fc5208a81158a288c56f80ab094a29c26f8ca5f094e2962538c18915ea1dc446f8acf14e1374678e8a34929b00141fe8063080601a4184870500da10044a6910506e52c1e27b8de6929b0ff40028063080601a41848a9b119f1b2435486f088032a6c13e8dd1119e25346f88a27000a01a413e8dd1119e37c433f8a27000a002412982d1080209541b2894d00c201940218705054629c45208a8114be006c0e180ab15d619fc2858afd0d921b7c26f84f7018a2c1c3be908a9be30a8c14a8ab2919f233c50c4401854610026e8cdf10d4237426f8cdd10d3e446a513c037144d37463398dd08fdb19f455884a90bf608142fa85ef0bf2081c01e90c5002a3bac032868f14ee072c2b88f190fda200c6f884f708f52a3639b83b4945706940f94a278cfe0b8c12948cf951a2a2c02d88cf1456289a546c8cf050e2a32574c4ff1cc1049e0938004919f2ba4467827d220e024c87a5107a20e023487a5107a20e0282574c8cf04fa022402d8ae90ce63d9c789911b87fa17d43a948cf84fa233c88b805700b6017402c8a79149e29f41458a811ece142c5415117800a00b487a48cf919e44460049107805a0012881c6a70de129ae26286c4919f233c0968005010a016c13e86c515d1233e55d818104fa17d42f785f9014a027426484cb096a016c2d08f5b0ac629ac1458adf14e22bac4678af494d717e42f785630bea06042d08ac315822afc53588cf8ae215040e388cea1f70bc487d51018096007c03c87730ee214242838dab1c523f7c22a50fd83a220f287dc11704c112de15a84b6a1f30a2417981c907020b54722825ca1ef1f6c11c50f1825a00b405050c5840a081c03480149c8319c40158e41047140a633c84b6a04f0a0c03c41898f06045c12e80ff0312001a7fdc00902313ede5768a83158e1eb457b4f279abe110a782c3fd0bea1d42758c4a709522b7270ec0691f6d226e44d884e94ff16d40c28a7e95d32a5c1458a8a929b0a241518ac49073127c41c47ad839615c471d4705800a28d408f812314a2015c50c40058e0a001455d894d0f5a025487a47ad800a081410387ad006200523d6c705000a2aec54780050e0a2aec4a6827d15d228d426f802515120b5c42087ad0efe2aac70e4dbd805619c46de88409c3b43e45284e07889221d2574c705000a43d455d894d011e147a573ce0715ce12642518ae89c0f2b6c56f849d15b92b9e7588aea957719f401984bf2221253678283f70806001487a803105ca00bc00b8e1d1c0e3fec51a8a8f14ce0b5c1b787b10fca3c9c54a84c9129a2aec6fc8ae69ff700c45444f05800a43d40188e1d052e2a22760cabb151d3ac624b8af49c3b2a5c703c0051b93132c3624dbd9b461172569c6f7148928ae01890f49453290416b8ab2942b285451d46c38ce61b0a513ca8905262a32512c5fb0bea17bc2fc8a3d05ae3baa511ca5f05e62b12510caa905e6294a50fc6c91d81287655490fb1dbe2aca50bc205040e00cc00a497d88060ff44be4a1585ae2ab2509d005046925261a78948936f1a9435f47e18fc2116a4d3c0791c8a3a924acc0491e0a3a921b9c12f10c500160028373152d237e102820100760d940f5817488030a7c56943739b921c1420183f707fa19cc1b982e50802289c46f8a2914461afc155830b0a16440c50948df944e081c1028df508060ff435286a30d4243d450e830b048200ec17a8fc1142a28ac5118a210bea17bc2fc8a250b3e158c2a0856f136d10061fb840306e60b9438286731b920ff4200830f143e237c26389a71c0e1b0488286a312ae0a2452548df9b920ff42fa88df12ab1a843a948df943e100450b84031b920ff41878207040a0fdc1b982e51bea21fc3828673040217bc2fc8a29134e09dc8828015049200ec2b18a4b0512012446f895500f225643b88151022e29cc7e98a4c94972b1c5608a438a162952514c205040e12cc00a82410d81287e24a86c5134f0fdc201837305ca08141038dc092fb0c2c881487f8032007c51d440187ee100c1b982e50e0a19cc6e48400907f1a944be4401840e100c1fe820302323ac418543738e0a20fc1b98a4b1b921c1441f8373134e1004339840307fa21fc848830a94372a3c24d8a9090ff3724382883f06e6269c200867310fe441c88183f707fa286c4408a1f0d461af250fc3f707fa3dec521852290ff440c09788748803100c1fe851708020c3c50b8a1f10eb21fc190831710e9287e50b840307fa0c3c1fb8887143744143528277055e1122508cdbd0dc121fe438832d10fd269e372870492fb0abc35f483f8ce613dc37186571cfd0dce6e48a2708060ff41b9830b2206284c2858ddf14450dce6e487050ce6284437286e10cae081c102801506e6288420183fd12fa0c3c20086c1040e081438286730dc2005432d82ab008220fc0b9872092fb137c012827722060aac1578a131436287c055811f05ae19c41f788839c3a03121b9ca2708060ff4441837314260c3c17b897c86e70dcc15786c10803145c6cd437386e60aac7fd4373943e28a41fb840114360dcc16b834f130d25f651483f7080209dc15582af1436287c1b982d7069e25f2441ca21145219b4513840307ee0ff42f784010bf2287418582f52206284c08f804f204e)) (q (ReplayFast.packedGroup 6 0x402281d11462442417cc6f70bf617d42f785f9031a37aa0fccaad14da19fc51382e304ae0d94160418b800e2a6c34c81f9002e007c00e801b0316100454d8201040e13fc17c80ef05c62ab4534867d08f6444c2af8ab10fda2ae450e8e3f106907e654d864f03f2046c57441f98c9e2a6c39d84ff0802012c03c87731bca36ac54d86c90176080410380ef05a20b8c70181f9155a19f436f473b88022a6c100820709fe2ba409480ef14b60b441718045155e01e43d58e028c9f2a6c364873b09fe193a39dc037006a002420082d101aa1cec6f28e0315111cee39d820504061dcc3f5807900f604840e08a910d1e120c2b68d9b036e29340e18a4e8e77081c101804b009201145608a5b060a043a327c037006a00e405d84010402080c076811b0c9e1dcc03c80010096012402381c115b629bc5578ac114fa1994169910d15a1193e2008a9b1bca193c5368aad0cce08ec37183530cf62b8a327cdab153607e45378f4b15de19ec37141f98cca10040fc804b0d1e01e43b88e2909061e0c39d873d0c9d1a66003869902362a6c2fd85f50bde17e409086f71bd62ba40048d9a8d33001c3be89830176100454d81f90402081c025868f00f21dcc3b88dab1bca38a424186f7141a20443c18ae10d32140c70182d101dd1e0e30f86650f061172408ca0d0c3e02ec0fc8039006e2b8455b86651f9e1e0e2698fde85f313fc100820705f204a4074477d9536005c00f801d0dee1a620c5c5fb040217d42f785f9040e3bac0c58ada8d3308041038ae103162ada17cc201040e29640c58a52831b04a46cd418b8a0603fe17180ee800f0014003806101fe288c2008005000e018407f8a9b05f2062c34c818d00322b4a0c6c00500861c1420080790ee2045c7c082f5000a010c20086910e0a01e43b8811704c638a43b9806100be03cc0048a9b03f22bb45418a0d1f6e120c30f8577031a444c80d8ae08d330014021870514822b1457e8019134d062e0028009031503fe17c800500122a6c07f818b9452253434c8aea81ff001c54d86c9000a017c03082f900861c1420080ff031628f45608a7d003201e43b881171f023a5c178910315e1062e2008705000a010c17c800700c2017c54d86c901fe002451a80f30802006403c87730ee2045c7148a750d1e120c30f8a9b0d921ba420081f91d2a3c642bb818b1f023adc178818d2206283c57d901b22262b920c5cacb0e7e1c0456640ff95d629045628a8100321a74408807916021dc487d9102800f0be4003818b15d6296c2008a3d15361a6478e8771022e3b7c56087730efa0064055867f000a002438280ff13051a6624a84a7160e2b6a0c5ca9b000e19fc17c80050086002438284010316128434c80650f06006403c87730ee20ecc3be8e291052282c41686f714c120b60328a4f0dd220b2505c00500ca2a6c33f80090e0a02ac285882d150603fe36486ab0de2099c12982d101fd20b63478043153619fc74a8f19105a282c57b8add145b1b2427b86de9417002454d911315c22b9439f8ad8905b100479647838d1e12842008a9b03f2282c5178a331ba21dcc3b88dab1c52120c78c85070a1228fc889887f1fca28ea34cc68f0942001402180091536100c1fe83090d3221fc00c8a2f147220b428587bd148a1fbc36491130906440c51f856f14911a661fe8403061201b4002806b0d1e1284021870508022a6c2fd85f50bde17e410180790ee2045c71484830ada1e0c52a8ea51d6e37ac1be86c903721a648818a628d3301e43b881170d32396452e81e514ad1e0e250800500861c1420080790ee2045c3b98dab07fa100c18480090a1610042508a9b1dbe292c36486f1145a1a6456191130dbe2afc26f83738cca11720c5c0050086002438284011536290452f8019129a01e43b8811703162a040328ac504df1a74415418b94be29040028705000e0be4036818100d62a6c004894d0a162bf435586c9008619fc0c582d11c42094a0c5ca9b0d9202ac00c840100f21dcc3be80ff818a137c36f400785f20014021870508022a6c20183fd0406392c7988a2900f21dcc3b88de51c520dcc13782f106120c3c0328267000e2acc5208a5f150240c416b80ab0ec21924489818b0905001e38280050086100479880790ee21e0c7148e4b0d1e120c5238a53146e29dc05580ff0316001a523c705000a010c33384010d1e2a6c0fc902b141628bc8808a8486e72bac5128e03155d09be002837300da0afc137804308022a6c17c8a29148e29c446f902b15a529c67618a9a948f001403682bf04de0194382804308023cc454d82f9145201e43b88e290ee637945598a4114be2a0442090310a163a5456f866f15fa2c0474d8afe9453392c0028009129a2bac2538adb148e260a4a6c4a1093e126c57a911315bd237e529850b156d0dce036870508020dcc725870500da04bc18b886085f301b4002806911be0afc1fe806308060c24021800908022a6c4678a1505f22b145548a39129a2afa50ac4ab22390be6002804305f22bf455b8a4515c22536253902a85f33cc4725800500861c1475287bd076601e46f882f9128e28542538a2891bf0ff40028063080601a4184806700861c140368a9b129a0b04467840111be29c453086f714bd29c66e88771022e288c4168fd315f9288e56286f7158d237e2008a9b092a) (ReplayFast.packedGroup 6 0xd4c11d41278cfa155208cc38105dd03fe02f81be810b017c08c4007800e28642c7808500ae049a042ca9b01fe0214169805d15761002169d11105a510065478a95092e2a42042c58f222203fc2008a9b05a6100c2fa83fd0bf2080c02e808500b601640418081061216844ab88b30f05163e8888a9b0b1e0b4e16980048b1f193c88880ff08022a6c2fa85f900ba016c045808900ae01642d0858f07fa100c184820310c6210c429886b030a1e0a327c40101fe193c002870507fa016c201805706121ddc3ba805d0bea17e402c85a11536080c3be878310ce021c425478394f20bcc527477d95762b9a3bbc05d0bea17e402c85a104062204431888510ae021c53f88468eeb193c002805d0bea17e407f80590b420ff402d840300ae0c24382840115363c548828775056e218a3bac00500ba015c1fe805b08060c2438291050eea2204442847f1449193e88882d315350636338802b0c9d03fe0c680ff00ba445a34cc09f014207b415e40ff800e286488887770d3203fc54d840307fa2aec169858f000a016c02b83090efa015c528477d80b63b045458fa305e6020c440477781fe2a5a34cc4c90319193e7a583531f2d17ee34e8055022e395413040ff800e03fc2668a1881ff2a6c3399091153619cc70f840108060ff418580ff031a015c882864f0d3217ec3bac70508060fdc4388863056e0b9234cc70507ee0ff416886c501060ae4703464f953603fc00482d3031917ee04186c485a704b4574418d800e28620c5c02b0ce208e207fca9b0c9e43d2003ca9b031a03fc0c5800705a6286a2c7c11b15d21c1219cc0631b35062e07f84951536001c3518ed081ff2a6c003867301fe1a8c0c540ff952206340038a9b0672007400f8201040e0b4c43f8aad09fe03fa19cc04b031a001c2008a9b0402081c19c858f05a613fc574812901de046c16882e311be39043c145ef8556289a2c7c3391536001c33986c909fe1b7a19cc0051536001c2c785ef00be0184339869f0d92012c200870500f21dd43e087711c52045c20183f70dc20b4417286f105e20ce48198a791d2a2b2c39f8f67159a0ad42208abc8bdf1a7c364840307fa388c7b3869f0d923884002458f8b1e012c200870500f21dc408b80051536001c33985fb0bde1a9403286990c921a5452290311612237a34cc04b00f21dc471484830d322a0c2b884c715ed1a662858a4f098e15c452e45fb80961c1403c87711c52045c002806100be17ec24186991d4a29e4263857115851a66002806100be11f42638fb68bf71a5434e8ac68b1f2a6c0038f150096100438280790ee2045c339858f212217be23e8a4b220a40ca2c7c04b0e0a01e43b88117000a018454f8ea515150b4e25e911c831b00240028037006a00e400b800708022a6c20183fd0b1e17bc35285fb0d3206341878277055e0b4c02587770efa1e0c39e88de8f072b842858a588efb0024002803514e6142c526477795aa142c52b473d85f2073c3bb87b085a72b6c5378aaf14b62b44338812105a50636004818d00091a663528009000a00e480e8f7a8bf7001c00480050e7a2a6a2f7c5fb0b1e00240028a9b000e19cc2f7800915822b1c4be8a428bf7163c00480050072001c2008a9b04b2012434c8f7b0efa25f488285fb0ee2045c75282610d3a2bb22fdc009000a00d400b807900f604842fd81d114b91df600480050e7b19cc2f746999536193c00345ef8d9217ba327c009000a19cc27f84c7203a195c37180d509fe147a2f7c6df01c61b822c7c0070012377a2afc67105a50be63388fae83271a8c339818b89661af2003c06d08022a6c201820107fa001c0c584951c862a5c25084a71d6213fc56d82f90012005c01a8037160a29b45568ae115e60c3c3338a59008a048417b8ac90abe01d44ac87730ee22afc6f2878f0d6235c46d9823b1bb615b41be8147032629ea2afc1c10386163a17cc4011536080410390c515d203bc55f812905a20b8c3488a59155a20ac00e87db1c0507e601b801483172a5c003806d1536062c17c8017003e007400d90c50efa07e217cc18b000e2a6c17c855f0bde1cf42af8a9b09fe11f420090c5221200e401a803714b229b4556804502422b5c03c81d10ee6402c6f2864f15c517be003818b05f217bc8628039160517be003818b05f2157c2008a9b0efa2afc2f7804914b2048434c80788efb19f47f34699a20a1a622afca9b09fe1004004804300d2018c730811b142a01e455f901114b10be60c5800708022a6c201820107fa081c2af82f90012010c031830909fe233c57480ef02360b4417180791c82288434c42f98abe062c0038a9b05f21cf620183fd119e063418442f98abe001c20085ef220a0be402286990e77048403c46998ee2045c7c08a228abf062c003855f0d3201a409082f88d33431401b803500d244242fd811b08022a6c10084ff200603b4168812114a636bc52e45fb824229322afc0070316431401b803500d2100454d855f14d21bdc27f8a73221229340228e4105a21b922afc40103164314003803700d22a6c2af87730ee236ac6f281170f1e13fc7a587d10bf6100454d900315622be4327ce030cf60b4403f45fb80d2431401b803500da100c1fe85ef061e38746d982c3073e1ac451880690dee299454384b10ada35c22f7c0f305f1157e358806900f2)))) (q (q (ReplayFast.packedGroup 6 0x1c2439050978e6e3a7a849c0e305c94246387853306910eb61a283aca11709942198d948a6b14d43885089868e1012838c013001a03a2834c24101c60ba2832c02d01d136362178d8ca0970d0c1d7503d885e40ce209844ea06306140eb502b81ee291a6d7c4371b5d2b8621583d1089508be21a822e85fb0994433830d07fe0bf23b3c0550ece28d24a6c21d030242fc4a6873f15c1298607983088f3729843cd501d8d36098280dc34312993b7e17f8edea02f03c442b8d4f2205284633d8a109fe719fc7f95011858a361c1738037201719e412a4ff3806209527f3c67905d11826206860902a2082a20fc41f088529962138a6490b706541a447c3807e216a1aac79b0f860d527f2c1910c420e3c844821e9fbf19d43904fd3885a112a7e7c00d002202727e5c2eb05ce1c6601b8fac8e2b12d42d04371806e00d41b8464b8e32192c38a4fbb8cfa133a537c6ed14dd3ede00481769f5f0c3c18580611cb903ae007800901d53e8e21c844e9f2711bc0b98db89f17184c28285f70ad13e0e1ba803106e13e062088e569ef70b2c0678ef09edb196c32b87389ecf171c2958f5d88c636e27a9c67b0dc10936126837685fb1cfc17e4f4b8c561d4a7a3d08907190dd61b8837504a50bf617e83ac9e7b14ac2e3861308c615820d6c1ad034e005279bcf1d1e6301941844f2d8a5606ea78ec30f06123c5635582789dff184c6f94eeb96722cbc1428b2c9dcb00240894edf81663fca542ca85013d3b4629985fc958b1e8c530c79503ad202e51284190402185c7c1880b0dce2b14530437586e21a0c1ba4ac195821012760c02f02ed3aee33f8d989ae7059c6b941b580be06d2759c0570139372e19e8dca845f18b40d8822e9d6310bc6c549558d3e255274dc6090296082a74cc05700b60c2274bc1a1212d3a1e20b83571d0d3a566aa852087570cf41d54a8580b22a12743c2df080929f6115805f1ac51d0639c874114f939de71789550d7d39ce1ff82e49ce300b404f4e619d16016404e4e599922324c3798c8e9cab1a8439c86550d7d392e1ae84049c8319ec1bb4e2380b206ea710c30f06121aac703c05b04f137c624a86b69bd700bc1bb4ac788762b1a6e8c4391ae9373e06f82e49af316bc6bc4dcb83620eba6d9c183071d05c630a817095b318bc21e8ad89b5f1cdc3a94d9b82d60dda563c6ef0dda2b1a6b9c24506ed35c621d86ef061635ae3578a7097e317ac2d04b0983ca08aa582cea10b492c0e2f585f70a092c062ff8d7295ff0b242024afd83363cf257dc05701410866072821895f310f40798f5295ef11fc2874af5847e0af2578c1f703e601640504aef88520882576c205067e35d2569c10d15a52bae3ad885695d3358c0578aa895cf019413b4ae58c5e35aa571cd6301662aa2570c3ff06152b7e0d7822a95bb1b241734adb89b22aa256ccdcb00c23d4a56bc6511dc92b5636e8a6295a7042c00a4ad1845635ec0dd4acf86821c42566ccaf0de6328a565c33f00292b2636e824b05cd2b1e6ba83410cb9086630b821894db1cd45364ac582b60052561c30b15720c3a560c4d709b20b3a55ec03701cd2ae60308278956f10141ab82e495670d042024ab18caa194439c4aaf880a0b2432e4a77882e29da556cf2710352aa61158d6300be044a23dc03908f52a7e00981ba952f1c2c32e4a91a206215a543c4ff0a412a1602b881084e7016c1394a8381660b3a540c0f70c46088253fc857220603c253ec5c720f129ee12482e894f3118c2e9856694ef0b9c539c357080929c6317843d0ea505c60b8821894df1bbc32e4a6d8e6219724abc61512ad29a61648fca8dab0b2436a4a2588322892532c1910c42087a531c4650d0d298620c8d4c94bf0b141734a5d852a40c252dc8b321252966013900a872712641c949598512256252bc04921f12956024910e94a7127c8794a4f852e40aa526c2ab1f751b9e00586e69497198c88c42d38cde0b4a524c4372155291e31090ee948b006c5674a43881a41a2520c28f202d08d60138234947f00ac7c94a3d80523a6251dc13d1eb907fe0278eb2826b07fc09a4a39838a3a1a4c1c40f13051df602e877c946f00ac7e74a3580aa40ca519c4a51d7528c60148f4a945f07748504a298836412a512c61520c9288e1458ede9443014c74a4a1d885e38c2405c20110151f7610187dc842b105410a45018cfe1402327c6810c9d286e01f8f8a89ab0adc26a4a15898a3d1a507c0691ae1283601f8e76941710bc86e49a78c0618da4c1c60b21d925f66f38e4305c9255e6a68217015e05ba135c26b00ae0afa4a6c2651ce1237e3138bf09057182c41548b381b242a2442c75b01e1220630c86050c6921fe1fd83f105cd21c620c821490d718840c2821e90cf10cc81e48578c5e10f43a745e789a6181c2f3484b88a618da423c3ff07e608fc173483d86160c3c0579070905b185c10b482b817e0832408c43d044d140601b82e304ad13c627885010bf90fae33d8e468727007c332883d0d1e199473c801f104a208c6d58e2908be16bc22a439187260fac1c847ed8c46373c10e47c19ce608aa3c7c01d0cce20f23c1c0491f011df625a90f08eef19fc17082528eeb36ac6f28f368c9f00f47b645f5898a3bfa2c7c02b0ce2117a2aac059026e076c0dd4401830a0bbe0c3892e83f3081410381f885a7) (q (ReplayFast.packedGroup 6 0x128c5b8519998e6320424d8b3696df18742138b6ea32f324437e8c8ea32b10e46b151938c8617f28c8c14b17ed463e208844e9e67151423047fd894e19943fe47198cd61c621cdc39b1e65463636486cd061d1b8e32886570dc5462e1c182f504bd3bde02d8ef6a0c7011c8314919822e38a448c8262a0c700740e4829900f531ee20a906297fb18a43234573966e04845e7456f8ade307c2b98c8a8adf15c42b78c268a87150c5f9853f17f9150e2a1854118f5421e2b190870ac946163359184a3130a5c1498c68a30f189c291518585b20a4c11c5183902e35428bfc56d02363992780cfd71e013f160f680a29c2b0bd43c14d9d8512048c0248fc48b4f169c6ce8e149ddb0734776455586fa15b42aa47fd904a208c4148dab1c520ecc347801f1d8a45fc22a845d0a4e187c26986070ff94606025801b039e01ea7ebc03b1fad1b0634f86c0a00701a4801517f808e07247f84fef80763fba8bec665094e3b126b3cd6713c5162e2c58e529e0f3c1c762517b8d2201244118829022e38a41d98eb70906061c7f8c4a71fe145e67f685151ff145de34e827f03fe1f6c0c5517580b60ab4050517385b208e28b8c00f09b945be3208feaa2db1a046b047c1873e1f028b5c665093239e28b4c4150421459e34f86ab057d458e33f82e11b3130fe775829d052230fa716c0f7224d35d6314842f045520be0c1881b077a2b12409c01f0cd2117a3d5c6711c5908f6013866f04791c6616c82950f551c5e1b387188c9b3bb42b8864d0b821c5c41788008f97105c6ba8aff0de115ae02c802f0ad51f261c083c90f921f2c08b88128f971f2c3e4882f022e458a2ccc59920d91ee632687168eff07fc555877f0f71384e7098eb6a2cb015c04f4f0f80320a247875027803a409a729c69d1ca5458e38b864d1db9192e015853f069e192c7e65161882a44328afc6130ac138b671684609f6f00447db515d81ba0ba26d1c02b1f9a368c2304e4f8db2254a325ce4f0c95456e2178adea1d3060c2138f629ac318342e28d609e1743a478586de9d7b290c75e886aa2b3104c7bb5157887218bc7aa91558456065456951538c0a213a8a8c43b0e99453e351848aa1cf1034105478f853a1e3a579d02115e5294e00e8a528dcf0804373501b87aa406a6b9c3db1ae50b4e01382d2907f19d441f50d3881a439a29ac3470a693d3e20180070dae0fdc17540ad80aa02b23dac0550f69399602f8f4e831300ac732404d809a0622840c41b210125860c089609ef3017c7bc5089840a42227d2c8bb0b66267a77dc5bd1df52e56207820c81df003c00480ee96f7055c7d24aef884621aa38dc3410e361c4207ac0f515dd2dbe3cf8636962318748694b0b96162c440918b9488f7140c23d4b63a23a2d8c5b78b7aa29b17dc2f68564a29704ec0bb40b3816610120b8c41902e145168a28898867f14bc19f51498a5e06fa72fc3411cbd44b6205820ca23b4474684849b1a3d2dbe24c8b6ea23b12842538cfc922f245c8968331223944b689688529f4b14cc7d251479bce11cc3b1868106ed27ae30089ea843b18743b7821ca28b16f44264f4d848a01021b8c37101dd035e06b8014867f0cfc7a651438cfe12e27d2c33f1f49241e3028603120d447642a8325122d397e38d8e5e9ee344742d985bd13f115467b8884c8a9315442a4514194e210f4781822aa27f105c557490b8c0a1804485513d8f32260a833c41720cd44ee33e847288f719f423d43f987f20fc41bc492f926624bc48d43ad886e1cc41d64b0b8242047c5855139800a17f2865c05d006202823cfc79f043d3d8e30e90cb043d29ce1b08a7299770cf47b14b5783e20d940fa4b49a2722d24142829d16ad2d265a48291197544e66688b7b050633b289bc8b70b7a25b2501c5910455234650188d30b5a234289ac3ff07ea0de2890d12113d944ce32c8536a26316e42de89f6a25f067c2e685a08757017c03083aaa25b0cac48949e78c06279a62ecacb08092bd61ed8af485ef0bdc1798c5c8b6f16dc44f4f7d8c623df2895c6590ca21c7a894c8ad0b7224ea416c0db1059449e30e84230c6e1e7c1104917922e247c1938858925f0efc4975125918e16e44f451238852442a4ffc6030c0227fa890c5ad13d1433630e84232199447e6108b3703862fda1e3c3c70782219288ec8d30b62232a501c5b30b72280a2bec6190af9446e2d989ec953f003c54f51198c2a28a288bc011001205f283ec2eb007641f20a8c15106aa1822820c1a104e20ec273ece7d20820842888c405072a0c2287dc42721f5443e37787388e7b007c39e47ab80f61eac11c510d8c2a085a087c13d080903fe08780fe836b043c0da4dcf8482373a884c0df02c208421d2c3a307c104f61d2813c9dcb002c7724111801600240884fcf9f9e388a04ec0310139441e3158750821f004c008810e952f2a5c2fe5105899e148a85dc62b217504f609e909aa2030f6c12280910575426e38683489fcb0cec2138fe48427185c0b08212a037065c80d4adf8c5a2b7a10cc41b04313e2e827909b1cfa28348208f8a842703841094adb8be62b6a87dc7a30f8e36ce19d83bd1b653bbe2648eeea1f3002c009817aa1e7105457050ef882a3da2849c241212542ae30990ab0a0943b617286c90cfe1b7a862c0130022044a855c4630a4540ce2189032a143) (ReplayFast.packedGroup 6 0x2d0452e80ac81d7328434c86f704fe2a8455280eb06de1ea43d886fd022e38a43f28ca91446394c55d861f18fa36f42c784e309c241cc29387888d33328434e827f0462096424a84a1093212745a08c7d192e155407580330d320dbc02b87a917ae045c0ff40eb994208c412c8ba9015a12542508499093a2d0463e8c970aaa00b427c869901d203ac7fe86150836155c6a640ad9752199c34e805504fe2a845528f51168200747cc811704de1e0c5eb82f1025202bc089805f184e2464056807a9f33007433387710f5201e419782389ea3199c13f8f510af3045c7d98a2317ad15de6b48cb08aab1a7413f812d02562ea45eb82d7004607fc3bf91770f6e137c63e8de5142a380c650426384c62ffc17c8f990f521ec464b8e290fca394c2c7856d0a72078c2ed42638d3a01543ba87b70fd6098c2aa8e5287df322c13f83ef05723a1464b85a50ade25aa1f7cc270ce209fc5508aa518da203c1c087b70b1636ac6f285770af2163c51b91a307de489a722d0271c8a481291fce291ca548f65ff8775104948ee0e881cb17fe480c6135239816213bc70651ff8452089c2f491fea46f151c2fe4fad86ce3eb2783c01f1e0d11ee2ab847aa03f129480f5235801a00240dd4fb580623ed2919c645098e1772780c45105663c02918c205211e3d3a909d0d30ff222028efc42323bd425e21983f306860d1484792128fa718ac84b463b88161f4c3ea8d5d0f3218ec0e3820a8233014408c5081916642026bdc62f1af5357e2048d5e9ba3080c6e84f3380523cca5b2c49f16c93c3e0248f0ea12f069484b52058092481279fc5c51e7d48be2098fd2a39f10ac8e751e98c1a47a20f4c4cd03d13bde1568ef69fdf07747f74f2f8cea0e7211ec35304792bce0318af289e713cc7974a698db629a2767c4b51d9d02b613f80ac95a329f456851118866444208cc28f0231258612c896095ef187c57b4a5d804629722afc2990abd450631791409b67109c6d952178c5648543a7520b82ca0862756cead242e3d52229c4530c69472e905881497ab106c8e548838046220c11c42f785ee2f52679c27f052e33ca916c70119392f565e382f517a948ae206882aa453189c3a8521f8a6e41328f9c3cd243d46666258ba7173b0b6c16c8b9ca323187440d484b8c3a1814425844281eb187407a4eeb85b60b645d84c598b72464261fd1f323310a0e61f8eeb18b20a0c62452278c0e134c7ee425f8d22097a912c1db0e4d37ee1a68e1703a637ea625c2db05ae312a7f2c3b91fc9488e06680df0029488604882410575487e1328dfca43b0c3c723830896c32d945b040e9801e00240744f279e4e087a718c4391c61486e0c285b31ec5486621c8109044d36b633a8daca42f04046b249579ac629f44ab518b8c32462a90ac7330e5e1972440c5b31101388e711800d1c49479e16291e6a4270b146dd91e78612361c8f382e4a423189c3ac84310e9d1f7631487dca41f357431d520d89922d0a562cac5043d482e6ae87d8a1ef0074141804921ee098a904c2df05c21012903c09301120052902c2891d4903fe07f82250ab61364089519f80c2467a062c2db0189480e05780351ac93fa62528fe8a403358c8ffc3f1042d1cee022873aa3fb018c24651fb8d921aa432e518b8c0218d26bdc43d1af53cfe3128f3e8f3f18743cf86328d271a4c143918a9f0b32ec39c4f2f8d9602c426e474389da1d0c2fe4eab8d2201243338299003a3cbc1318eab00f60ef47c290189d57199c7554f2f8d22199c14c8f2ea3f3123c32b84dca3ef377c0048fb895f704ac57d4f3980ba3ce23dcc6630f723c828fac03b1f2147ce8f98b35092e2cca8f9c4a5093e31c285ec45d217a117a4e5c03308e91dd609b81db005e1dd20c4c0350311107e1dc841e930f272c36c898683d3016c15881e8a3e31a941588e06a04f012481351ef9b860f3439351ed85ea47ae00c8d9c9623102c3028b110419357e1e18d5ea3d314ac2e285609b830bac17380af1b813d2e2188f4a81af032c06b4e9381a63a4a8f3c67f1c8d07e60fc80048fc3007c3f080789d13003474451e5875a29ba8f1d1e316720a2462c51e385460a2c59751e18af6320286fc10921bd3d867b08816a3bf10241e18442a3bb18b48ca51db8c4e1d2a39ec2990e79476621b8750a3af0a8c65151d58c621d6a8e9c62b20f147463aa903299bb10ac66e51cf879637f28e6c42d1b2942be20990aea397036417251c983062dba78bc40f1d3533761e58fc8996b32d4149829704fe33723a6c4310e9935e678b8d7898d711046354f6988223da28e3d1ad21a536362098d8ca32b04248ca480d901a001a12fd0191c7e097a8e2c0990a39470e0848f54a37f18148df4d5f95de357c87f51c1830a30a2229c453088544f689e88168a231ba428851bf8c6646f63fc90d2a377184c2b451b9886e18bc11588570746029a75ec4291d7946de06d8170a36b150c5fb4f7587963dd28d9c43d21b942de30b90b6a363126c59c512f8c5a44ba8d7c09903ed46b63fc85e08df72e9c37d8ba4a35715bc61051a98c4a16828d3c62b0b41401e21790069c6f10b471b51a58c22191a8b9c66b22e5468e16c818aa3430b648bb519f860a044a8cec5e91a990bf621b82fca23b447424f84a9094a33fa8cdc62b0bf92d9624b849d16c91eae01587aa96e3))) (q (q (ReplayFast.packedGroup 6 0x2d02118c2311682029462f8235050b128434c423581fe25b2118c01b1dee088e0528c5e81ff006c13e80ff18da053c627829d050a2d0477b8c5e829f1a147eb40ff84fa006c01e82a505360a3c5a08c4f18be3ed43428fed02d60952013cea118bd006e00d84bf004d01d62288c6c804f08d464580751942009c64b849d01fe15b400d8231189e1a145ff8fed1bce0d4429c8f0118da0a840e9896d0b820aa43ff923f18bd009e0138bd7003608c4627803f00ea32840a78bfe81ff006c1188c4f007e009c5eb807519422ffc07f814f898638d46588afb02560acc1548e2518da317c51c8c26828f09f415084e081ff006c25f80fe8167044c11180b281ff08d464580751942325c24e868f003608c46278685007e009c5eb8bff15463fb46f385390c260d442b28f0118da0a840e98eed184e25b41548c5f0dee32b41838a0d1aaa015c46589031392025c0a3814f01fe0bc47a187671ace02a480d801481ff22644da80ff063e45644f143079fda25b46f38057069608fc1b6835f1c263b7c465840506fa025c18380fe86a308c46278fed0a7208d464580751942325c24e802717ae006c02b8685007e2ffc297854d1bea32c4057866317523ba41a882b31f4209540518c270696070432643519942325c6588c6d0542074c1a8896d1196240c4e48097047e226405e8994846b0fbc00dc02717ae01d400d8c8b194208d4281401b968201d465082a30462313c2fa84c117fe006c01f80751942444c87e8c968beb01d46508231189e1bdc65686850cc228b4654450389560dea118c02717ae01d4118866b19522d040528c5f1942140c64584a10096293c37b8ba9195a02bc094919e8a07029462f8ca101d61ac41828ec28463328455d84c0804f17d4013807f897e2d02013c5f5092a08c4627807519420a5c5ff8027008a1cec52786c10ee62ea46548de50cfa140c70182d100fe03aa360c0750cd71bf465045f58462313c03a8ca10bea2d0402286fd1952390c5d48a4f0cd61bdc2508009195a37e464545f5806619ac2fa8ba88d333a84645466b852e199c08f80ab05ae220c37e84df1d7e32a22face430981155615484e3944e130637e8ca887df01d465082639e7208d635480ea846301d46508153815a054c2558c8a82a71a1437e850b195228b465640ad9bce1bf427b8ca880eb2ffc0568bd700ea322c25685f51682006c0908fd518be02941448c4f007e37bc7f680670a72309c0e1813314ae29146368773056a1e2c794900a80eb02b45eb8bff1fc612f45d4802102a6317c0628a151bce2d04627826300ea325a062c15318be3f8c5d480ab023e12f433b84df09ee32a406287810f621bd465686c104fa0aac7368c4e82a73f8c5d484bd0cee1a740528c4f160e379c65484df05b61dfc13e86c10dea32b2056cbff0462017c02b806300c2309c5a08c8b18be0294627801b0266070c021800905121eb464b84c11fda14e40568c6d056a3f1c805869f069632b40a987bb1d4908c65ff8aa3046a313c7f08c5f07de0adc15a8b4118da02b600d82311fc62ea4091895901590fbe1f78c9709821b12270cfc518d90fbe6f78c8b046a313c1f78b4115463f8462f828917fe074400d80490b5619dc3d68e3b093e309c2b6807b0ee2045c9028a351d6e32b4178837d1df2088c11284bd0d82379c15a84f509d607dc56843ef856e29aa11acbff014a317c7f18fbf097a2ea46458263192e01d45a082b100662bea03ac2d7004e0a5409181d10096296403a8cb10ee6379411a883f18d9098e16b80271d962d0414a812300963ef41578c6d142608c60ea81cf192e3ad45ff419385b232a2093c5f51d9e3284075c6f7195902960528c8b01d62d0402e8ecf195a377c37b8ca081d70294645801d032631f41188ca10d46098c2528c971bb63efc6138bd7024e04840758ba884c708c4650819318fa19c400e8049014a322c52e8ba9024e09867df8bd68463064c63e80a519161bf411886f719520bc44678cac832701240528c8b04fe064c65082611d4a288c6568bd709564082130c01d0f6e045c6f28f9906de45cc24a82399752390c6544193814a3b24645412785e60294645827f024e45cc654823103263282118c04904fe129c3c181171f31064e05281931915049e179804915461ea43d8811707663a94130873b195a1a2424a84a5192e48e42458feb22de13f428e40eb80560bcc13f8841015601343d440ad933232b2052c27f00aa02b405280eb1682126c24f8c7d192e3f8c5d48999195a3a9437a87b7195237940938fdb196103ae0528495015a1a7402a827f01d631f40158671092e325c2aa8e8518da08c43db8de51f6245cc0c58fcd175232a41688cb109fe1b8c6b4423184c207fc76e82f117ae309c02b8dc71c4903ae0568677014a125402a827f15763f8c6548ba91cda1ea408b8ea51c3e32b2052c0ad0d3a015413f823101d62d042aa84cb014a31f455d8fe319520ba45d48b9d1cda21dc3d4811706460982052c0ad01d62d04265855508fa09fc1f7826318da0ae40f080a481d702b434e8055003a03ac5d48a5d024636743358e4505e232a450f8cac81d70074056827f1fc631f433880eb0f521f7c8b98239146e32a416884df0dc903ae34e8055022e09840ff82f117ae04a405781151da6017c75740ad80aa3284333869901d6) (ReplayFast.packedGroup 6 0x407c7008cb0815b02b47e08c96815b008c5a0800118fa00642b68a0f1916126c35286c319522a8c2b78e0500ca31b48fa80ad053e07546278bd70e4a03fa011c0190ada07a42658389192e15ac2b740198032008c5a084cb1ded008e0008c7d1c0a309c00d87e310063f0441f8c97196212940e5853f0b81006e0008c7d1f8220fc64b8a33196100660118bd7003600645a080ad98da0a7c34c86a50d8632a40008c7d0936007c39d87731bca468c2858c4f1f8632b2011c01b00322d0463686a5000231f455180611afa47d4656829f189e3efc3618c8b1952126c0258695234638ac241401b803612cc645401b80322d04025849518da000463e8aa3053e006c0308d7d23ea32b462786950ce2120c52e87eb175236ac6f281290311006e5eb80191682125463684c7192e0754025800118fa007c5508aa50a0e1424090829f1fd2407c3b98771196236ac6f28e291ffe115462786490e32163c420853b2179006600c84cb0ad5006602d8ab50d4a381c2198fab075e132c017805b0d4a381c1a18015156a2a8c7cf8c4f03d2325c0008c7d197a040c84b869908fa125c2d2896b138e08cc4c9400180022d040118ca100323b2c62f40198032006c0118ca11d6a325c0008b41098a02b42b5856f0b4a309c0528c4f1fb231b41438960815b008c6508001168201fe15b82308047008c000807e803300040938b408003000465080c5184e006464580671bdd006600d8001194202b46278fd918da2a8c01e80c5184e293462f828d026e3ad464b81d5093e04645eb805f240635945d480b50032409471d87710ada045c75b837d037e08942ae84bd1fd904660568c4f00023284551801b007a03146138a4d18be3ad464b849f1fb231b414681d504de048481787bc818b006c0008ca11d6a325c0568c4f1fb231b40ea806d030207d40628c8b0b4a15bc41c8c5f05560a7c45a40c5803600046508eb5015a313c7ec806d030207d464b8c6d03aa19dc01e84ad1bde3f547dc882108f2004462f8cb10a720a343e4834b141a35540ba40ad800232840568c8b1faa088a056c295003600046508eb5192e127c0258119003a029462f80ad184e072c03d87730ee237947148f190d2a32b40a980c517ad054e1828a1f22e632a2056c0a518be006c0008ca11d6a325c7028c6d015a32c425e88208233006c0008ca1007a19dc25e8476815b19bc00e8a53069e0a6480440018036008c24a800118be02b4645868f02a6193c65884bb192e0464627829d0f1e20d40ea81cb104631b46138e2900ca0e7c6f48df68233006c0a980230976325c0008c5f015a322c34784950d0a08d408c8ff900ca31b429c8eed184d054e0118495003612ec27c84f7192e2ea46548153189e0a7439281c10396064c613415389ea13e401184bb08ca118c0008c5f00da006c01e82350232004403281f5107605da000c023092a006c34882910002054c3b987711bca38a41318463097612ac27c84f7192e322c5d48ca91e3239b46138fef189d098e0a983b310520a4401184950036193c65886632031054e0a98230832704dc01e846309f213d441d8e1082a7008c24a8f0f1752006c00083650a021302000c023092a31b415286b300da006c0008ba902a6317c16086911d563c3c62783b31ffe064a0a9c023092a02b4645804b149e313c11a806102a62f5a000c023092a098c056800084c71acc0368c6d18be0b0475584e3189d08e6613920317ad000663682a504c608d40308bd70242000411c8c9684c731b437b8cad054a008c359806d058635f45eb8121000212ec64b4235854602b4645804b0d1e008c24a801b15461a1408c8c6d0dee32b411a8ba90032048c37e807919520ecc72388291e4232c43278e3d0e121c1c2788749241108d6645868f0046125411a8c270472325c27c8eed0a723fe211cc01b08f6130211ac2a3003600f409b9203002a2f5c0908001192e155c0ef82851ff10006645868f0046125400d81d5000213e41d9864f032720a40a7cf21196104661538fd681ff480c5d440ad8956008e00d803d104232c433180ff029e04640118b41015a313c00e8fcd1bca20940c9908d19521bcc65682351cf2322c0348df8846b12a42508c972006322a0c9c0ad189e053c00d8821196203fc0118b41003a3f346f288250f5e20c41a785390aae1ee42548c968047046400d803d00b6008c62786851fda0aa412a816b0145008e11a8c970232053c07f801b104232c4331823900362084658834f1f9a08dc0118ba91c86064a11ccde5104a20d434c4235803600f411a411998be006c08c85571fda08c60528c4e8233325c08c84a9093a2d041318c8a8233053c1db86b30036208462f8691196203fc331803d15463c8408c896d1046309c08b813704622d0402c81db002a1ed41838c8b057a288c6f38bd709b247f42cd855c84630edc4b6806d0581053e07f801b104232c43318c6d0462313c7f6814f0a72155c15982a7192e2d0462f84a920321bdc4118827105232b408b88030766288c7878bd717524084901923b0ade1702118cc6d003600f40528c5f046208d62ab908d098108c611882ad1682007411a801b192e0d4461380470396293c38c823886a300f409b8a2f03ba01941cf81bb002a18b4183854f1d42167a183c03d0ec60a163738e10846b08c411182ad050a)) (q (ReplayFast.packedGroup 6 0x6465080530d222a8c03a8001014a313c37b8cad004e11f426786fd19521c04659814f22c6191433f87451d761d6c904844906b6428203ac053004e0064650800118fa01dc62f80a5189e132425a8c97191602a441a8a4100ea32c2054c027096a322c00c8ca100ee317c3488053000231f441180a90af200945d44077804e006465080770d1e12d4645407780a6009c0008c7d0032328455180770dee1bf43808cad195232cc36484c9192e169c658867b07d61c1c36f84fb0e8502a60008c7d0032328433288251b56117c29c88231c52014c01384c9096a325c64585a7147a3c646588bff184e076c3ba81371bb2313a03bc00118fa00646508025175200ac2aa8c4e80a701dc0298b4080ef00641518ca080a7006465080ad004632a403b8c5f00b6014c656827d00323284551867f0062450c12a88970eee0b7c15086b118da322c743839b0a1609cc1808bd680ef00641458ca080a709f400c8ca115460a8c145829705422d0462f8c4f18da00c43bb8302804f0064650805316820a8c01388290766208c08b80771916000463e80531682007c00c8ca10e762f5c810837b195a1ac470a8c5e80ef000463e805316820064650839322d6325c4128dab22fa14e403b4027800231f400c8ca10cca39e435b8027191501fe75082c0804f00646508691004d01de347804b104620a471483b308aa3fc42b681c10bb5014e02980a912d9014e0548019194201fc645868f00ee317c0008c7d05520ab46278c6d00a645ac6f6923c80a70aa46278c2700a60064650868f000231f437e802b0cca2a84552916b104a208c6d58de51c5228dc2c7836f0906134c293861f217902a600c8ca1015202b614b8c4e815309f403f807718be016c00c8ca1000200c4150814718da325c2288fa11dee15bc2b385430b4a27d203fc077004d01ee1a190b080ef0064650828b000231f400c8ca100ee2f5c3328a23022e208c80c4077804632a400c8ca1000231f40528c4f00622bec09582b30a46147c63684df09fe2ea401283730e0236ac65988250c8a290464b4023803219aa00dc1e31c45006600d8b411b92006c5a0801900fe317a00dc01918be000463e801b18da008c24d84a51916325c0528c4f0cf212da011c01b18da006462f80770046313c33c82b5240a38bc65640778032317c11887bd07661edc6d5801918be006c636800118fa3f6415a8bff146232c438b8f0f1751006e00c8c5f0092000463e801f15422a941468023189e01dc00d87b70f7a36ac1d987ef14aa01ec64b81c1039e07245ff8c27026e3a342ac8c8b1962394c336861f08ba3b1426986070a7a35e203bc00118fa007c00c8c5f093612946458c971d1a3efc03b8c268037006462f828d0092000463e801f00361f7c3f38e290ef2295403d8079192e07040e4811b015a309c7468c8b1ca615b4732401b8036322c0548c2700ce377a054c01b1916006462f800118fa007c7df807794ae2f5a00dc023189e006462f828d0092000463e801f1546203c51a8eb7184e0bc41be80770fe21de452a801b00f601e464b8bff0382046c01d81370ab232c43368ec50a7205ec1ae836b015202b60908bd68153017c05981b480ef006462f828d1d6e0dfc51a82f1101e008c6278e5300ee32a450f9205195901de30f8049000231f400f8aa1154a19a4409845d0a4e181c26980770f9e1dcc3b58a550afd01de269861f184e000463e8aa1154a149c22c86070f9e1dac2bf8a3d17fe01dc01d8761015203ec6b28bd680ef14a409a85e68047088c00cc00118fa1a9400c827d05620aac1578b41189e31b400f8023092a126c2528c8b192e3a347df8c2717ae072416a87731bca3f342bb402380462ffc0008c7d00320aac627867105622d041578c6d04fa01dc645804b14ba2ea406287731bca02b2062c00118fa007c39d9063047102b60008c7d00320aac627867105622d0403b8c8b009629745d4801f055e31b413e9185031632a416884ff0dc901de0008c7d00320ac45a0801f055e31b41558c4f04fa01dc3b98dab1bca163c8c2818b1f9a14e465482d11d4632c203bc00118fa00641588b41003e09f439d82608047000463e801905622d0400f82af18da0aac627827d039e01dc3d883b305aa2f5c00d8fbf1915006e24d9180803302b4627801b00462d040008c7d00322ffc090829517ae3efc645849b00961cf40c680c518d902b600d802316822a8c091812117522f5c01b80611f2101de14c82f8803702b40118b41000231f400c8bff005203fc5eb804500361f9c3bc82d500ee0a5424d84a5189e322c8148c96803703fc0568023168200645ff86a5000231f408c8ca90d86006c24a84c718da07dc2af829f1086313c2f7812e8233008c5a080ff17ae0114056801917fe1a940008c7d154619a48068c97098e3a446588f3314622964272849b189e2ea4645803700d23e4207fc0ad00462d040008c7d00322ffc0148fbf1916126c02580770ee636ac5188cb10cea26da062c83f196102b60118b4100322ffc0e781c318da3814613402380322ffc3528aa31f3e313c0118ba9015a2f5c26586c319520b740008c7d09ca00a455587810f623a4411e8cb0815b1a946be8cad09961b0c37a8ca88047016c26590f080330064352800118fa008c5a080ad098e12cc64b8c8b0ade012c7028c6d053e) (ReplayFast.packedGroup 6 0x119e38890cf0b4a168c3bc8487090a19bc36d80e308ce2c0a1e3ce8b1c210efe1f28c6f078e0efc43647178e7e1c5a342c71d0d091fae03a82e48f9f06bc75747c98d4616923c5c8ef01ea236238bca692429143e3c588950f161dcc3f785c70f92102428787fd0f9e205c40f87990ebe352c20f814511221c5c42e8a2b076e43fa3e7c78b0e7a1fc2287c7fd0f921fbc295873d0f16454c3b98d51102a205c40f87f70f321d7c6a590d3083e1f3c0a287eb01e63d9c897847d113a186c269850e8ffb1e2c39e884e8fdf1cf43c587c9109e1fbc3f8d1531aa11f26445878b8ee61f243f883370e7a1ff4302840d1aa2205c3cc90e7041a05147b3878a8f931fc419b87fd0c0a354440b87990f911ff639e833711fd1fc619b89c48fdf205c3cc8609113d1fae87088488f9f08bc448411f8c0a047a3e4c60913d11ef630289008f77181430088fa8f73126464647b79cba1ed6071866e8f5b3fb41744239833e18b411c8e828f1f19e435e478b93ca02fc47f47898b223aba234c469099d1e0e0198ebe8f031e043c1849923611e0e64184a716691e066388c7509422cca3bcc2051da11dde019803d03e119be33780d100290c6644a8887063221b23bac2c905d51dce318852280fb0b1403e4771912a217444380fd21991dbe30d90728ed7194432a86530692386a0eac69b0ce207523b0c6310a411d263678719816a13720dac719036a274a3a2d1030ea11c660da87188e8706cc0d580148e7b18c474a473b8c621c963ad881c8e3323141e189c0877f0efc4244717912a217442691df11151c462f58fa88e13177c64c47078d86227a373c33d07691b6e36e86db0cb919be33780148d8716e442646c18c02228235bd00b0f86133a34cc4c90976010234ace5b01711a16236915e8cdf396c778466b8bda02e2324c2c50c91198675090211b29193e29887108c9b004c299904c8c93106c6e7461f87b608fc04390c2883f102420f45a78346169a303c1a30b4201740f845f593fa115c50245ef87f629f472d45e78c5a10e46b1822b03522b4a13ac2751e563d2a2e0d01112aa3d922d3c1990029166e72d84048b1f121c2d0457985ca0ba433990468aef41442d1456ba0a23a722afc61d0ede03d22acc8d321a627320bdc011001205ea2abca6f1f5d1556394837e8a7b13b4290436f91a20dba29dc799230514a60a681d68a4f01c41e281d88a271bac8394027832a0554013450b91460cdc4f645098982455a283cf6d2205140e206820c89e3183c31f85fc89c700cc0fb44e1858a104c6d082e50cfe3f5c3e185668987410c7e544c18836442225bc6590cb612b63788a7081bf058406f9168895710b420982c51daa3d0a249cffd0ec63622241cc7f08f71914639445d95a63dea22ccaed1aee06ea228c4630bba45321f7cab31f090f061e08aac823f2c4408f912687d723d452189be85fb099417e80f312990ece04d90ea875f10e48aa8e30872710ac1e890128713188c37580fd0fb23734839437fa1f6206a1b7c5d9193101de127904f00ed0db689e89a686bb1ab41ae435f8eaa113a1aec4931c16018c408435187963e02183c6e901e6144a181c40b0322188479342d58a622b3a070c42f0c5a0b5480340cf819e038400a4285887a3ab206dd0b701b6185c109815505090c060b18b7b21523a4c0d1808103e10b7e6d392031e190b7620d907685ab480c11542ad887a1cdc6e542ab95d2369a0adc5330352056c66142a9832e068474942a7820a47fa142c21707e20414113920103360a1457e4105820a3cea152c43915a6089a14ecafd1d5d0a6608290da85231d54877416f82de3d52146c3b720250a162f9819282df04140b74273882a10bc4ab426392aa1af2130cf55204245020b7c10102de42da052c625014909766df801508de158a11ec48b091a1944004847684731684356837a846b0c141da4231867a0f3c52442238702339a0f4c7590c8d07962088e4c83ab0e2c87b41c9883603646c341b5836a0ef41e089c4836b230c1dc88c683273a4c7af80b8831318a40d6822a82a713dc89d41278056049a0a7c2cb0171033600a817502f60334886414785e6013c12e413585523ed2093c58f0ce23e5a08cc0511d7103fe34b91ec81f71a6c00040eb883220b2062ccf318a102ce20b8cba815b10ec91440a98eb632aa052c52b0b8a168a03cc24314bd01de50d803b0acd01d61248aca80a70b0401882bc804700541658e5b1f4e09da00ccea91441000600c8ca1000231f401184a7168212646458ecf01d5009e8ce822a804701dc62f801919421bdc65686ab004632a43648027060a1bc2013c019194201e464b80270962322c347870119661914011800118fa01d45a0801f00a62a845528bd70e761dcc3b88dab1c521424283917d06e6115426f86070a4e14847ee80bb025d01e600c8ca10dee32b42608019000201d401385ab099e01dc62f8c7d1682007c0298ca10d92233c1828bd70e761dcc6d58a3306e632c426f8f2280ef000463e805300323284332901900ea2d040008c7d003232840138077191612c464b804900a6208c41481170766288c7f88f0f17ae48ec5d4407780ea2d04024801919421a440008c7d003e014c0138aa1154a11f41c984cf00ee208c414917b0ffa045c71483b3184e31b4511845500f207948bf8bd680ef))))) (q (q (q (ReplayFast.packedGroup 6 0x10b47a78413156d19be14d8dfa8bcf0a6c1c344ab8c0a18ca1c4c5e70eae26c42f3875713ca0e2425589328bcf26f419085e68cd70b1c16484dc8bdf092c6ab45e79362279425586030c3618dc40a8d5d0fb224ca1a2c3cd047e37f413683448b5316e448444ab8956166e19089bc895727944f384aa8b1f035406487ce8957186c318875b0a1e03c431b82298dd220543fb8af90edd05b68478d7e82b718b40ad816d01a6031c08281af045105b6316815b02da0a9c0d78105095505b620c816d0421155e2ab808b10e9155e045853d8a7a0c8c197897e8a7b0cac18f89808957358c1fd866b2401027e15e82c10062027a143c29f050d119e079818104390f1e62b8289166d0efe84d859a8117022c4534345868a1bc21cdcde712fa0b9a1ccc6eb0edd039610c80e50f710e5607c80f712490d1e72d82e48673104c19c434585922b7219cce6705c90c662dc8a048117022c81983188623440c188409d87ba0b02045c319011602743b0833914160b142098345239a018472e87890e2e3d2a1a2c08b063202743b08339060a429c505842d058a104c315873f02220d1c41080d10b4e0d142fc86c307a60ec21a3c319011642bc04e43458b52168c2e68660867338dc734842d08260ce41e9827114920d141a187b523cd0ce6209842d1cd238dc19c86ab058a0d1c36d85311e3a36a40d1827486730b148498338868f39a471b90a7085a0b142098da105ce038c06885a706723c746d48255002209d42fc876a86730b146c8826714de422433742758c561cfc2d4409d8632022c21684130c5609d47a18d5907a217044068319011609d431887610c5636bc3778d59085a104c7a183d10b82355487082c50eaa37fc04e9111073629bc36d87891f96397479e8e9923c620e441142758ec218ac18c808b085a0b142098f43072a09d410385f9040a1c147d780e30e7e005474c8a190242294419c805f0b5109d6209842d1e860e54162827514ee29cc55986dd0aae0b9213ac41300fa10b47a183950c560b1436183e31b22424c38b8f4b14de0d1c1cc82750b52168c2588660873338dc852866e872b0b1410185e72126038c55b83e284eb017c6e2409d9e860b142098399095644441cd90e520424732045c3190116282c08a87730b9a1d5420986310c5610c42908d55089202744858d51102a205c6ae879904ea0e5425a883e872b07c40a2872684eb068c0cc81e10cde038c585409d8b9a14ac7b3816902b207742c7866e8117022c18c8413013a04548628ee5040618b42178ae9104e17bc55b8448813b0c6420982750856112431885210ee6022c3158daf0e6e403c4bd809d1c3a0e541cf86ab0b5221dc378409d9092119c0d983bf01c62c2c265809d1c4d09d618c90070c6214846aa87730116104c315843104ea11241f1897b10920f1c4418a691e96485439787330dba092c713853d05d212cc27e80e30ef21d046d6817720cd220e39f900f08cd0f1e31585211aaa398458591e3150e255435f824b0cea3cf41e3906690ef17e457f48498992131c8f148418e6e473a29ec5210a7a13bc174483f8112024c2d085330cdd20e645b85b912e520d63398fe68eeb3b0c3ba48318c5636ba413c42f141643841f18448904722dc47391c712bd022e18c8413011642ca3c7c033005e158a3bac7750de1016602c805d20f11e2e30289108e7b0b044aa81a88e4f242c3c5820b07d22a044a245b785d61e2436f45739d4241441d844fb8702162a03dc1ab00f506a6160878f0575022e04581a9088b171c3b941a981160c641ee86310bbe13242228521035204545858a870c560f7431885df09922c2c27780e309fa131c22283d707a2104c3bc866f09f61c8c7bf87170486298a27dc779098e12c4264880d0b0a17f43b5806b0d5616da0d4c4130c5a401c53e822b03522ba47728e5b104613ec175420993c2251487488d481171cf418c844507ae0f7431882090a56148c2908f5d01160454772862d0e4e08aa045c63106320f7410485230a5614847ae83d1200e15cc04584b51b86469a2b9c52b1eba184c2318b0b09de038c7ad919a8413082408a8209063211141eb83d1082618c4101862d0a422aa457482c7016a1b0c17584fb0bf908263b9873d06320f5c1ee8631200e1484104808b012a132c25a82b30cde14cc315859f0e462b5438b42098eaa242c2b98b0b225202ec30e855f0c6e205440b8d5d0f321e2c106820907d2103410f81c711792096647828b18ad0bb636d82ec904710bc31682030456456c05a858490430b14209907f1b4106f60de8b1d1662074c59b48138ca23daa407d1b5192a151463947ff885a0b142098da10f12463436f47fda0920ba23f8c61d103626ba3f7cb8302422f92143c28716b91ee61728fd70f130bac33f82e48ee337fc36d46c3a122101231cc015244602e22dbc53121222aba18cc3190a1f1d5c4f944878f72328a18cc31913e512168e58d508633475418c90bb063247542878aa70ec22b1c162841715910bb620b82ec877f06cc0d5866e86330c6439e833722a647542d587710f12215a18cc3bf0c621d8428791b323aa326418c816b1ece148a18cc1150a1e0efc5bd8761066e16dc18c83db0c72026c0b381f5034619ba1dfc761066e143c16891d5193220748a287070d860efc24a846304fa08fc63f8a3f18a1) (q (ReplayFast.packedGroup 6 0x20643ca81fd111e22240c390e90a522164449843d0c5e255a0fec6030b6607f44ea90e9126909b610f88a303ae07f606c841b1d5e446491a834483af180c2f440cd834e075c0fe80cd114d07f60fe86e92386180c30c85b30c6a205c3cc88151aba0e4c90d90e9148e0fa407987ff0176083447c41fd8272228c8e1861b019a180c4d38815102e35743cc83eb10361dea0ebc1a7027218c40fe826d0a42180c2d986190c6a20643ca84130862404c21780d9076e08440a2888105de075a136c1a7027207f430185b30c3218d440a87f704da0e4c7aa882701e6144a1c9c5b310ed09b630185b3078209b20fec823128207267aa80f303fa26e20d3c631034e07241a8cd77154e0d443ad41c98392069c09c89ed067a105c21b86310726080c57f88850eb62a421c9c60313660a661e08934839335640d3c603034e0a641c985590c3216cc31a88151aba22540e480f30212291c49a4559827227ba1c9c7f1114d0a6609c8393043f087c14c4393834e04e42ac839323861ba21c9c5b30c32220c30185b30c3218d440a8d5d058a104c21b8867148e03cc18487ff04e20a368479231068601f20d3c1a7072627cc21b828c8727069c1c9821f076e10dc6c74393827215620d3c1a7072627ca1cbc0fd22450e4e09c8397114e180c2d986190c6a20643ca80d9072645a40a2888103ae06047578927063a246a1cbc39313720c744bb41a782721cec1cb81a68dd3180c30c85b30c6a205c3cc888d21a6213a1cbc73b0b66180c30c8635102a1fdc1cb821f8c0618642d98635102e1e6410f89c4872f10dc2098f551d5e112407983a314e21ba43b741a79146069c14cc8fd1386446c8e341a78c5e080c21b84131eaa3abc14c84490202069c1cb839f07460f440d6908f15fe29c4378865112aa1ff401891e312ed1cee2ac873b0c0618642d98635102e1e6446c8a4312551cee30186190b6618d440c8795078222044d481490e7515663e788170f32156448641d38596074a324c64915a61d02441c84f237e2232440c5b3206117a649891c913a110be21780d9145245a42f4901314fa37dc11548419e621162411c603239227723bdc8d7148624a23aec1091e6e486239dc8ef121a0f0446c4453940e220440b8799130626921e0c4292435073621183c0838b102c302861d0846073431a8453038a3d8a09cc139140114a61de8528885b11ac04a86bb099d04e631881390a410db630d836d122106ae3a4842d09b904e609c862d232a06aa273c4e721c504e646a81390ec11b4e1eb8fd283a710cc72641398c6204e43b581d28c77106c06c8d870dbe106c16280d90f11074e0e98944885b0b3418543198206041c00a41d38c3a269c18c861d102a357440d89e0839310cc100841b058a03640e48dff0f1248720e6c40b03a618ec87f8797039a483a0e9cd4b081618ec0e990fe87230f944978c6e863304e439d421fa1a623fa09cc139128905763918603107e354454e8ca71532087a09cc15d03560e44216878d0eaa180c09c8a250ef504e60d58391085a1e340ae87550c0604e43bd415d8c3a06ac21683910f1a10541c98d590fe239f40ae87550c061b9418c8635102e1fcc4d286d91896438a0aec42d02ba09c40d9810706120ffc5464139885a404c100852b0c2a45840ae919b018e42940838e0d0619033620a8201058a03643ae807d17aa1b4c3ff91690272090408380cc8fe335641c982c50da5057620a916102ba3a4a3bdc31904111d7606c86c2872325141c881ab0eaa10b4315881d0e9e1ca43ae8755213d0e464a2839112210db61b689a4872306ac1c88603239227821c8c3510c3a273c8de89a687130c5c49041ab937a06ac3aa83890722251481e844b862e26921c8c389035618ac3aa84310e9e1ca440e88d50eba104430e875513c2206c0c187a308961f1c1db83d70722096c4bd475d8c3a273c1bf89e08dd7023c15f46d3882a03645ea907d22d114363fc8f16835706ac50044e7817645820d5c9bd03560c8c45343ed917616e44cd43459cd6084213ad199130106ae0d589bc843f205c3f988150c06186c273893a835706ac1c48945200e03cc0fec61b134e1bac40a87f70edd06ae42086030c3a18dc40a8d5d035622fc3f885ab0c06187431b88150c5620c439b86e90fee35740fe84d30a1a11f42cf85a50a4a06043bd83ed043d06ae420860303561b4a136c6030da506ae1c4884110621ba439b862b0c06187431b88150fee07f441184d30ede1434079847d04ea06040d981ab0f3e0fb43ae85250b3e09b474984c9025d09b639b88310712209c136834484eb207439b883119ba169413a88270b8e17ac2998415042e3c340bd8e929083180c24246d3918243a44d746d1926e16f445643cb99261bdc64743718da613721a2c431079621047e486ab15cd093638e8173049909b61eb841108620d140d98841067a09b437886d11976081c1b8800490ef22bc433c92d238e236a424c0ef025d20fe36c8922904f230447791c71355208e318851c8da71b4c20247cf8c36269a3dcd1311df6232a3daca03193107160e28f6081cb106c07246399cb618e2181c427060518ee302863a86d70dac7254435882e4252215c5ad2315079621581e4831310d40c4476b8a1e28223abc08b140d1d0616288668e4f10cc8f947058cda3cca361cf43058a) (ReplayFast.packedGroup 6 0x3eb4276915c850b18c446885d90492316462b82f519261dd4412897284930c7447341fd8392056c20b91d50bc9056e7aa81011d5e18bc21e820302b604e40d882ad0b1e141c56f8ad91ab61cac36e87171cee29c4807872b02721b748fd8249082e0b941ff83110c621c7c1bc873b005e145c3dc85df16c62d244b741c9868a10f40e4835f0822356c6ac8f55020210f43178a7d1d5e48d40fe828515960dd21afc1c90c621dac05486310eb6145c3f841c99eaa040421e862f040604e456f81c908220d7c3098eff0a5605cc2378ac10ad20d6c224435f887a10440ad835f121608bc6a888170f32281478b89a4845f0c5c47641c9836204e40ad863103921d6c11741c98c621dac89287bb08a20722283c63102721d6c156422f8c5e10f410180f110ae08bc2834451931e186c31a88170f323c5c4f441e58bee11420e4c31711d502ce059862f087a080c0f2808b0391114630984510ad10796373862f087a080c7aa8eaf043e2aa40f280b5153e04e477f8f6906461c1c41187551041208e18b88449043454c43c884f081e186c31a88170f323a6c44f477592aa3b9a373c4110c5e10f41018f5501c23abc53e821f218a07940dd40b38c5e10f41018eaf155202cc17745e5887a080c078885722061a9c16483ee8167022c059457d88fe2bdc2f2857c842f16b448440e18272185c78680e1042d13068d690c885bb107408742a785ba28a426081550bda0a9a188c4ed1dfd0ab606e841710ae03c43538774845f3bfc26b8310836310f41178831055a1cdc0d886e7079a35f2404c2c71de11ffe2e985228fe7181447947f18c623dc42ee8c988393072475741fd840628ec0fe8404821f080c21e80f110ae3d540878eae8f9f3dbc185425d8c2609723e3cec30ca236623d1c1972095096e19d825b14ca06447a3479b87e63d220a1c3f302851dee0068009037d1dbe20e8404821f3b7c08741cb97ee2fac0e58b1c8dd300f423b468d8d1a1c0c3748a4a8ebb002c7fd473b826e3922395c0d514f51bc600481748cd719ac2fe46e990121caa327c1f303de02642eb41a18342065c847464983de025c7c1434386da123a0acc34302b2421231cc0971add18ce70c864e8c471b1463443b59dc60ed230ac3ff0682487221ac2c5086a420229ec2c50c290a9e06c8105054e066c31c416d87b605b221ac41b09820364108853d02aa0c620b6c16d02ae10d230fc0c9211e169c04081f48c2b486486f8439021206540cd875d211e14f22acc26520361d041ea85588bd31d6c2b24575810200522b2c62f087a405a2acc1070206488400a416d858a05b229ec097025d0e360ab816700290c1e53287a30f8e1e943b681910876188c21183b906763f941c687290aea09648a88307061105b630f816c85ab485416a4513a0be05fc90887590d4e403c8dc873889cf092400a44ad86420c5c45c44538c1a1592171c2e3057d10be0889164871f0e3c24544259cd23ebc08888208187182c36c80c31306414c27443eb94da1d4a1f4c6f924590c0e1dc83028733182c89643938d6a22da1c7d1fd06d90e265b1911d16c10db63548ea106190d1618b88ba82930f140a442cf877a05260a48a4283fb07f41674291840201f41a1864884130f4410440a9940202a4287836d01520a441a2436d86da02a4318876b128a04e40548a07030a16cc301879f08521d5463d89bc86df0ca4473436d8152143c1a2c3450272281c4d285b30c32180c31988170f32260c4884345a3a202a20a4c1490f350bbe29e8874834f106c06c81a684e723442ec875b193108a60848520815304e40548a070c0618642d98635102a35745778945087e18c43ad822901e109b6197898e843f18bc21e8ae2839302cc55440cd884a0e3a059c2c701662a7a054c0cd015105c61f4882a819b046c3b040a9839202a40668139043e04e44f785b30c06186431a88170fe61b944c886310eb616cc36c90e31a8202ec0b885d8843f180c4f786190b6618d440b89010f32260c4c841c9815203340e48139114e18bc10184110862470c7aa8eaf14fa04046ac923518ba2a0c0fecedf03f9072605480cd03ae16cc09c863106da1b940e4883f144a176464841c986da16cc09c8631030a0722104c43105fa3f4a0e4ca250bb230846ac81b8829b18c41b740a9819a07240a686e50c62264436c80a8829b04e4318814d0c5e09cc37288d10bb232440aec6d91349053620a86e503ae082472b83b70c0618642d98635102e1fcc0a6815d107e139a0a6c6030c3216cc31a88190f2a1b9409c86311102051478686150bb232444c386d9029a2672104c9bd0c060f041c441d78272281a0e4c0cd0272114c48841a79d5e3d5491a8f79042103360d380cd0392180c09c81d70a16223c2d990e910b2080c21e862f1d5e29f454f84591551075e0eb843d040604e410482c502122104408420983ae04e4318875b10ae141c07841d7827218c40dc81d70eb6470449a41c98c62072429041fd9eda29c20e4c431082e180c09c81c90c3216cc31a881510321fdc3ca81fd040618bc8e18ad91ab63d54757844914fa03cc0c083b71476076457f806d0412478c1cc895c841318bc4aa8e55095907f60e486030b6608220e4c1390392470c0fe41c98272072409c81fd904624fa066c1a70c0604e4066821f083609b430c85b30c6a))) (q (q (ReplayFast.packedGroup 6 0xe7c76d8b4318c20004144869b23d625a458888e8808f1dcc24a80e118de103c5ec8e3907563acc72e81b716862eac614829f008e048c3f04375940e06e41ba8c2884f318c40a58a2504f20fb450385511f4a18642d990d5115109e6318875b02960fbc5038a2501c235640dc827918420dd646a818506e90a5655886e084f303840a58a2507de356446a86310bba0d2c07e8f811f3610ec2648a0712f606e413c84011f3a0dd40c28b29052a3072200c375030a2ca41518c2284f325ec31885dd08c6184c00481111e3a0b34919863123c63b1c13c86ab0ca23dfc37085f30bc2141440b80bb066a04521f7c63107db1d6c1a580fd02963e043b982879e7a0da47b34133880230a200bc5390696005c744817308b630a460087e3026606143b2422194de3d2a0a5c34b01fa088421d814d220e18ac40e86ed0dde1d3c90b918f02960fbc64c414b8ee6119463f814d0ada137c07086310b1a16446468c29050e1aec1238ca318a21a3c015814a850f1dcc24a83e518de103c5ec811115723acc630828709f508861a580fd0c6208843ad8f9b10721c1c19383ec84430d2c07e8631044210467cd875a84430384318875b1ab2088419a86c110ba0ca426043898c56168c2cf919b030211f426887ec844303842f088151aba247430e838901ee08842138964881f103c14f82a116861334651440f90da048490643ef8e0e449419583ec8713210c432881b10a507f60fe84aa86cf2d8c1c4911d16ca2dc21accdd31e210c3e7b78ac2849b0b1407242458a6a29ba114c2451bd508961518f0684170b3418741cf881e181410540ff8b662352070c34b01fa18c47aa81090a420d2c07e80ff039e12b42878f55021a042413e80e10ada137c07881c9044a1bb437783050832105c3f8814d191a318424a84630a7217ec63f87df024e116c6288025157a2eaa112c4390406089407841cf81fe03842b6834b01fa10e41018631045203c442b86ed0dde3d54084810b05fe0fbc75784170ed605340e78a6d035a0e8c12641cf87ca3f3c91a8c6f1686359414f8c01039e1152114c0ff0696165c07e422590ae0bfc37783ee822b1e648a9811510a106be537852d035d07961148f5481ff03fc1a580fd1eaa04243b040ff8c621d6c757834b01fa3d540848f9b01fd075e27f812e81ff0d2c07e8f55021a202c112841101c215b421c82030c6211246ac8df7147648d47e7883301fe0d6c0f2807d0e3a0d9c7a980e71cee46648f1895081ff03842b68d59246a0d2c07e810d0216104421c82030c6217644688b3718ba116417f82fb01ce324c62b8ba301fe125429141af8e7e1c6c5374115972a21ea070c34b01fa470c0eb8a07022a1d5c1a580fd0c6215d4085810d0a4606bc07084ad114e06c64d2832712f506be2e38f670532163a070c34b01fa3e6c20880e10eaa0d2c07e85070c6206c4291862d08720d641ad81af1f0208ac2ab8824835f06bc757435b860a35ac55c43598a0e178440b879910de239c8648952835f12ec263810b082210e410181af0b2229c417f8ab3080a1124537835906b60d5c34384ff0d31165e2088fa2813f3a8404f458f82be00522bad0070229155e2658e05078d141e38383ed21ae16a445444ad88221b4a22ac843065e22c21e0c2c5082e44521b9c0670391045608a834b238603f208ac8d5069603f4285863102721d6c3b58114853314ac7c9414b8a46131c25d84950992328c63f8b4306e63aa422a41158c5a10e4115910710ae1bb43da85910b2e485c2dc8685140903f646a83c10eaa0a642088f7501a626f40598299078225140c285b3082203f45128429122218143cf40fd886202a42b681b9030a10a42d986310bb2281407e9099029503f608a80fd17850f0606989bd016616cc28389448533034c4de80b307820a6419088c8853318c43b58321095a1ef414c44ad9aaa02a21e0c0d3137a02cc25685570c621dac1e083210f790f061e083488aaf12b41a48631144a1dac214886b1aba20541e0842b13d60c4c4ce45078852434443540d3940e034c74780d306be155c283414b8eaa24444f0814b0c3a060c6db8ac48aaf26f409c90990c3a23543ec8d5d102a244425585bd0a2e27f2286c61d121618d440b879921d2276c4c58f1711f1141e4de808b114e0c544d244c1908a43a44394451811a15d21bac85f1246130446d431190be0c44491435f8166251218bcd510a1a24f2188d0d711b5034e287859b137a0c5c059831101a623fc3028484862f02cc1ba89bc81a7034c1af80eb116602a446940d386ea034c19083171319034e19086310eb611445bd816321520c0406980c71d2617342d3808103de2d0c1ed89670d8a475a228c429027246dc4f5912506f303f48854375864224ca1afc8b301d604e21a4c321062e247a188c5570a150bd619e841902c642a41548648855b0e340fb40b3816626f20fec7f9219102ce05989ce83cb18bc21e861303ca2b420d3c70f069102ce2cd843d0166362c0d341c986ba3d6453841a7887a437431881a7062e263a0ddcf550c5e10f45418edf1a9e29c20d3c4170eb617920adc323112902ce21e859b0166072420b815b03fa356c6ac8449034e06ea142c62f087a39543ba8a7083770c7445b41a79d5e10f43178a7d037604fc6fb9235034e2b64101863101520a1430985fd03ca) (ReplayFast.packedGroup 6 0x107421e862f026104360708a070c32008431885ab1eaa042c0868aeb1b7e17840998814820b00840678104827b2c0c6dc41338ff63abc39486130302067457e857f156211bc292839d0ad104c675782030336065409e80eb106610142fb82cb1b7e2bf423785671e5e3d4c8558127805a4412089c19d10b5041631887fe81d7184c2fe84d904b9039607285c90a5618b40cf85a10472018c0898f3d09b202bc50890aa81cb1724295862d033e168421c8e0f0472018c0858dbf1eb9033e22591c31379008601080e50c62033c29040e581ca18c40108eaf032a10f43178a7d1eaa0414749816122d217a2072c63100420794067ceaf032a10f43178a7d2366080c06d8617004e2b6c06785fd1b4a428c57540278426009c0ca845d15f9009e21c82a50456055401385f10285008601080e5113e03ac86b899a81d72424010c0e5024e04c40108a0b112a435c4c7402182621804010812301650086098812701ca180401080eb024714ec30440eb865603844c24021833e048c30487990faa107c448802101d621b2098c127141604c447f40eb8e6e03aa098c0e50262213a093c0e1024e244450386190b5a10ac86c88170f3218244c24131865623b2093c0e5114610ac40b879901c2213c304888a8247038444540eb87aa42fa072ca0501ca470c05986090f32205c3008d5081cb470c11788f081c303841a580e506bd0386070878b01d503860708871002d03ae07280e3890a26f2070c34b01ca02cc4de80e106923a3c00b40e186960394069856d137a005c071815f01d6049c07040eb8266038c1a580e5137a10a409880d3002e3d8c0c8891101d62754189898881c704c41a580e501a615b400b83d90266048c2d580e30b6216b40b191af13ed048e099834b002e057c07289bd085204c4069856d0c623d8c0c081910246058c7fb88f682670d2c00b815f01ca034c4de814d0265057e580890a829b15b407083151ef904ce0728397137904c61a580e5016625141a580e501a604c42d68a04826303944de84290c0a0de2093c3132241048e1ec864e820727cc19689a481ff0cdc45340eb879e0bd2072c9a5002e429c19689f281c7085c48640e1933e16b44cd40dda14e005a010c3310041032e19e8e97071a023e10381d2808f078c7574021864a21e200bc8d50042143c00b40218042005e00b834b01fa18c41a88046809710ec576841701ba012c7a7807c808f0d2c07e8631008e1d6c00b843b15da02a426f841705a20384553807d00961d5c0458773037205342318c290a7231fc0c287ab072208fc628404b882e0b1406e80cb07820bac3c480ff0029011e00b834b01fa10ec57680a9058a03843188f8120f60f5c07286c301ba038c068883d0eae022c00a873f0dde16cc0dc8e99008e397c0d786db0bdd011e0bb85d9223d00863aa834b213e03f200bc017003302a446a4017802e1d541a580fd0c62427c3b54017808e048c3f88017069603f406580190b561ee430982990a561a14010804b0106023c0af8563154e13ac8cd404b8d8a44dc051805b024d0086091801701d6006402387b90f160384368834b01fa2d0c010827d0a72032c02580f3020e08740478181067d012e5a1811b09be2f64097804509f231fc25287e080431b148eb91368033006402381230fe218c4070801701d60d2c07e909f0e1214ac3098c99154e032c178812b025a2f645d580ab009609f4041808f02620cfc0af8de10b2216146008c8d1cbe135c27580210ece15a4630871d04d21972025c6c51946012c145829718c204d4628404b91d225b448e8393038a25a200cc34b01fa005c02381230fe23264318909f0e1200640838b430c2614e455380cb0236137c081827d011e0cfc6f08585191a13ac0258c7f09361f82081c7f1103a040a00ccb430c2614e455381d7025e32ac27784f91dfe16147f58c7f0b1230a4646801f0cd2000424d801908bd048e28b801682070f94637829f12f5011e31881330c621d6c091834b01fa005c07086311f36011c0dc85171ee2177436281731842323c558846d071e00046398c81093215ec4fc40cb8596040c26c80cb017105ce7cd81af0a2e177436283ca81ff041c30a4047869603f43188411024614ac309834b01fa18c43ad8f81008e0a1c38e846d0d8a36c41b286870dae001c276919a811f035c00a846f02e6023c7a64047808e03fc72f82208247005c09185170f71052e6d48e070d5e1692091c631024604ce6ac875a824718c41a580fd0822005c09980eb0c62176407085e1102e1e640a5818f044a19440914225936e323c14b82a3188e12e459b418f98ae20941e3827f09aa311a0a5c97511d222dc78b89528267038400b80eb069603f4318875b1f36356402381238c62145c36285df0246323c41282a31c0e2cda093ce270972478a091c90b11d2048c28688b6824722ac18b891281ff10ec39f872f061d011e37787331e95005e1a580fd029610ec13c80170b5603fc50391070a561bb43429216802f09e40a5877308c631fc26f8c99088a0d2c07e8773092a10ec29c80e1002e09f40938c51048e011c1328727079a0eb48f287350f9d011e50381b90266235200bc34b01fa427c5038c990ee61254512853901c20bc448b801706ea011c0918c29030a063c7e084c919462d0c33282248247245c3b984951f12)) (q (ReplayFast.packedGroup 6 0x5ce84c814481cf10c406680a901ce18bc15580b3028b244403886050a76434a07ad2131221039e0c780cd00e2022c50385b3114e178440a8d5d128a03d44de40cd91aa039c059834b019a104c218807101be2b9475781950c5e29f47aa8203043e3b9420283bf096e044a073c8d5019a039c4de82151aaa27fc03881450abe25120a2c07101be229a073c9bd00e2037c191807110be454c24240d380e2008446a40cd819a01c40108344819b01c401088c080e318c43b5843100e21d54226801680e301c44e740778d4a0ec2038c50f0eaa01c403b903d134901de03b832f114d01c64a28071019a235403b88a70eae16cc054861d0eaa46fc4888219028a20bc4f090f312f60c6c4de824d245d0336038843100ee25143ab861d0eaa034c91783d30f1a278448880cd14c9034e03b88a7128a1d5c30e8631137a03d40668e95122103366ae88150f421e6403b88a706961814255922b0c1216c450289fd022a2802038c077114e251430e84310eaa269406988d5019a24440738a07030a16cc038897b21e62784213837f23221e7c39487a50bc61d343b6815181ee1442073c61d0eaa207431589e10aaa1d3a038c077114e01c41e281850b6607643c98d5d2055033603b88a70c3a1d5486487971aba206c4f0881d019a281a069c9a50eaa034c82d897a81a701dc19388a6819b16cc0fe40778eaa039c28780d3139e143c03b875508621e3482d818702a22354488862b13c2434c3a7833b077a1e5c39487c51b6625148ee8eaf137a060406640d3a13e034a03bc077216a143a03bc34b00ee0f8c0a8c755103a061a03bc50f07a60edc1a5875512f62784218833b20661e3422789a51222101c1198605030e18ac3a7873302e605440a28a050a56172403b86071d8e389c73f8f2f0acd061e0738a0682e70d5487340e781ce143c0b98017139d039e0c3843b0a1e470c0c8817311aa16cc0734173830e1d5482d907b12f6052619489a481cf18140c380e70eaa23540b98945030a434c0a4879712f635745708265148e0fd4530419181ce24420c3c1910a1e061c07e80e70eaa235448889bd139e181475e91b9128906460c380fd139e061c073817391aa2784488860502e5061e287818722b2063e22589bc830f1d542878431089a273c28787550aca416c4de897b128a061c4f041738b6605ca0c3c3bb0852096a0bbc48d206e018c1134173830e0b3a0b6cef5091a04f6031812e81cf1d5482b850e81c7037c46a40198032037e0b9861d01be008407382c501c6181409e84131e86429c8578517098618dc40b8799139e140c30480bb140a174c270413d8042039c09e816d031d04f60b9819102ee037c4f9813d139d064607380210ab2063e0c789f2827b04f41dc89e082ab0f7c0fb40e393fa037c302802101ce10ec30d815522b2429c85786c501c602ec31b88170f32140c4e7415581be0084073861b058a18140aa89f30816064431b88170f32063c10680bb1afe273a0c8c6050c6e207c3af841f13c1055601080e70c6215643ad881d071e1b14318875b031e259c4f686b502a9063e199897a82ef109c21189d282e70084073853d1289038e20982c51b420b940718ff30f8619843c0415588fe34c2073c02101ce10c46da89bd063a25ea073c15501be18142cd80e682ab18c40aa85e9126505560bb86310bd1038e710812e81bf038c01084130c6205cc52d909901b222cc10880df025e055428e8431202636d40f590811cb6018c35b87fd0af23eec174417382e6008407188ef086236d41244173804210d448840e3804224441538a29086a17fc0b980e3126905ce488802101b228a42ff8d55031e18c489380f302e5063e4888021086a0a9c0bbc321124905ce8e2812e81970f3c0654151881a05420b4c41b0521004e007801282c70d6c85641618caa0b520afc0d5078103f61a580fc81a70d2c06941418282069a0acc0d1101102a60e080a8829b10ec2e0414388760bf209ec40b109504ce102864c8027004c0c9412383ba47ba08ac5d308c6439c28181450176045453c867b027900864d2802102861d8208ac5d314f23d742968720819f435c4534021819e048c2318143004204cc30285d30c3a040c10a80e121aa18dc40b8799022a073c05d8145027a284453c41438042033c09985170c3a181431b88170f32260c50040cf8042187409990d5114e040c01080cf07ba025c09986050c3a18dc40b8799039e2e540a280bb03de119c09741338206050c09140cf8d8a05344fe80210c0a187409180e10c6e205c3cc8b95039e02ec0a289cf0266283412782511f0e01dc06780090ca212420a6c103024608541b74143842a2442091c123134904ce4bd82330d6a3122093cd0b1836151469f41238246040c1ee81268247040c09184152165048e50281310c02048c488402180422512098c0e1139d049e194897a821b06946b74105832e0562075c32d10f1039e24289b281cb05f41028e74819f010481d8780804f241444d4021819e1d840728eaf032a18bc21e8a7d1eaa2b945058021019e009c10180e10c620dcc08280eb0bee04348ab80e721561f1c5388d4f05290436296816908de159c7ef8a11024e2c0a072c021019e18bc21e802701c218c408680e51ea9009e860802715d1043608680cf05dd043607080cf004218c40868aeb06ba) (ReplayFast.packedGroup 6 0x31e64785711905005e00b85be8183005c2e140ada182059408285d1018e0aa422881f0812b1d54056876a80f7173c2b3405f85a20df413e82650e82422c067814d01ba125404a80e901820ecc46a805f05d20af415f826b1e1219ec26484bf096a04ac07e83a3021238e400081b70ada048c2a1815100f628fc2c58c5282a331343468c48824732546238c73031a2fda07ecf090cbe204c33d86c907e60bc41be879b01fa1cfc503812302a2097c0ad870119e1056e2b885af185e28fc615415184be339c60581c71861048e0a8815b024633fa0adc5fb0f521f7c0b4857102b62fb20b4cd09031633420adc571147a30d20a8cc0d1866071c676407b991231c40c68bf480bf037406083b301d21d048458265019e02540a6841307e63d3c170824323ca017c3cd873114dd017e3a483a30212017c03d83190a4218940a886430c6629ba0a8c07b0632237c290405f80be06dc71c851b0ed61d6c0a84109821606b2060d08b04ca033c06040e9a116099406780e9018320d406082e9056a4792074c7412116033c0a6826501ba0254084841b08260b146bf83b302ea38e4095851b01d21dac3ad82e102a3328c37e8caa8213042408581890a410256120809501d1048e60c8d2f031a332a06ec0cf21161d04132851f0256037412080e982a20ba206ec7412116147c2ac812b020e042428e80cf029a106c2098f4f058a35fc3a482650632056c15f82c10486379c06e879b024604fc07481691eae1c8a0b4c245211503a6074863d0c8215242b440dd874a0e740b481790276183406e856082d3154c537415ba1161a7c41a86bc81d305e403d85da819f033c219841b058a08046ff80d921161d0453781691cba090c03c867304d5033e3a0812901d2104c06740e9a1161d0413282c501d2041c14640e9815e03a48388e6320ca370412081519e1219cc15f414d858a43b46c340c18ce63c2205ec0bd11ba030447140bd817a02fc4a741458876408a0a1c3f11f1d01c607f8070827340dc2468ef5222e07c207fc32d140e005c4e780ff121e268c3b5811512860c0c19089df13761564199897881ff03fc098d05f0b3503fe4e7891103f626944a28621064226f416285190a3628044fe838f0c16134c23f8a93066625ec2ac80ff13c21d5418387a714c9047e2b791e1000104568e185e881ff251418189e081fb10ec4188737046902ce05980f5866e09b2075c4f91ff9039e00b89fa81c7172c01040e1a172008206fc629075d037631e85fc81a7008482c80cf81fe27ca065c33713e502ce07588948153005c4d1408f8ba207dc2b383df0d8e0afa045c017114901c600b89f08043005c5044019858a105c3f58dd0802f02cc054807101c210ec5768017011e006406f808b058a105c31880cb004202cc054807101c210ec5768017011e037c3ab861901a63554067878b0c6d034e30c8071019e269c50040cf866e20546ae889114ca2172065c20315661d6c575910f01e1023e20b83cf011e032c19e8f731d2e139a054c0a9139d02ce2cd80a9003201c405980df01fa2712059c01902b626c2054c0d3016600644f980cf128a037405489bd23ba022c453832b134902a605980d3003227cc20483c3019e251406e80710152108422187d70f2a038c0b78eaf21c228140c089e10b7214a2071c01913e60c7c45340dd803227cc05481c101ba03fa067c0b3003227cc20480710c6218746af81cd019e281a06ec01900e218c40b7827281a7051405940cf8e4a2782066c337113d02ce06988d500e2006406f808b0a160d2c31880210166229c18f89bd0a122bac3c589110e52354440a88170fee1fec3cc86092456281450081151eaa27f407985b10af902ce010807101be229c4a2811f122202cc30186011402482c50240b380e238b2010c9f3003301c405980210032033c02580cd139d033e0388131019b0334038802102e60062066c07101c6008605980dd139e008406680a901ce033c3ab8071015203d4073cf550c2e0b7c75740cf80e2244406789a4819b034c01080b306960b146b884130c5e23545728d8d1d5e3d547a18ab912f607840a691e280430084066875700e2484c0548d551221033609c8a07114e0084066894500e218744d280e713c20dfc8c881830e521e945b78f4b0eda178c0a840e78152185c20a82010e6e03dc07385ab0b720e242958a0481cf187405980710bc20c9c40a80e712f504e64538071004216cc2f088190f2a20546ae80cd128a00842d98619082a02cc0c291910a4e2784104897a81cf357410440cd914e03340388310819b1874038891121aa2692010c76100423554069402180e2033448380210272281c30c8637102e1e6442688a924562332010c90700e200843ab80e7102e229c488879924562802073c61900e218da066c8d5128a02cc038802108261d5c30c834b019a16c42d6878b01ce36441ee81430c6e205440b8d5d0f3229944eb88f7022a27620a1d08b04ca4792073c07100421d5c3c586190c6e20546ae8a6501cd03360598071004203343ab86190bc220546ae8a6501ce0f740a189e081cf02cc0388021019a0d2c21880e70dde1cfc4f083d320821e8c3db82c5082636847a7877081cf0b1421240cd80e2008483d80b3819a070407e80e7030e02cc4de80a921321fcc03884851259061e06680a901ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1f628d803e804f047c010807d01ee022404c809307b2079c83083d302e21454265817f2422048c78a8f6d156241ec36f825501da009c37d80c512f505c603e814f8eb2008208fc02100fa07b40f0817f01ae3b3c2f591a881ef01f401081ed01ee183c06b40f780fa030c28f40c78a86203a03ec1e11d5e01f205dc207040a481a03ec94501ee1b1403e40b98c4e008203ec0210172189c03e40b981ee086c0198afb157602ec117802103da079c0408233025a272c23b8de705d2466411a86510d0217dc2978451029e02e413b91351c4e03fc4a5407d84362aec07b80330042147c8ba84f9032e03dc0f680210176086c28f860f0c8e078477a850b023e031c27584f9006645d457d8abb08da01f4780817080fb11b439f85f9048205c450d836106ae01f417b822512b505c6174817084831f0c1ef81710daa05ca10dc21b01ee1b1210dc0bb01ee07b477a823e817703dc36280210c4a07b40f380bb0066090455d823309f23e348ba8059032f45e40ef8171a332389c4a5833710c102ee0f681e1004203dc0b886c50c4a08fc02e877d20a237e47508efd219e19443bc80bb011a08cc095810106860bdc3718253048503e67138946817703dc0f686c5047e3a8402e8df90ada086c1db8d81219602ec0cb80f8847f08fc6418c8f041631d2122cc9918fe087c65140f985ee389c07c88628487389c8cc8946848300cc0af423f847e084c10f8c70847f32041068c7282e317ac3889051235104965e78bcd04162f2a07bc09901ee2254199886e81ef008428a822f00da049419b80f713c9049619b833511c103de05f80f7024a1e143c38d5d0f3205c454042398c4a39ec25a8bf0846b183484341ad8bda06b20a7c319029d08ce28c8020845f008406981e7025a3622063c0c71845030624a80c0845b125422f4227894a27f2112c6b513f9088625389fc843f128c4fe406f80de27f210ec5b513f9086625089fc842f127c4fe4213893a27f2108c49b13f9083624c89fc8417125c4fe4209890227f20c7c4a913f90606258818082df3ff40b740ff887e03fa027c04f031d01c6259807083fb046c06941618cb6058206ec67701b907ee06a861e835702d40d541ef8c223624017883a8367004437841918366041c138819083d30ccc1968321128d07962dd89fc83c72f6435e86730dfe2f4a05ec2bf05d20cd40c980bd174d047e08f91aa83bf45e417441d986e217f207cc0f701f22452039c07313f9075e6f391471b36153438e84770f1e35b20dec1f7037a235209fd13303ad04ee09d813f0261075e4fe86bd09160d9a098c1f10261056627984dd016a04ba084d08f068d029661f89fc813f00c402e8ef50c8a027c20b823f0142028c28c8b7b0212005204fcefd0ca200c412a82b31dea189402e90511aa63d3c0eb80a50c8618946fc8d5303b2027c0ac90cf01ca07ca0acc5a702b2147a0ecc5191026050e0a18752814b183429580a5244a158a0ebcde71fda13ac77f41d3856e1b120e7c9fd090e31fa0e6c47f13f9072e0e58baf05b22eea0e5c2d705b6333204fcddd013d071e6bd8014838b1e044fe41c388ae27f20ddc6ff0dfa328a0dcc2c51ba20d0417641af891a003c008921e826304c446a41ad8be6191a0a0c1410edd069e84180d2833b1374367820a82bf11dc8b68474829b019478a83a922a2427205dc1c117922f3c5e58bd103ce033c5e040758c2236246a68e7100ae08b2025c41702be10ec02582c515da0c646dd830902121bb403a863b04ce030c05d89f3066623a205dc0c302be10ec5768319058a0c240258417021201d413389f301760ccc4b840bb818627cc21d815f15da0c6402584171b76053405d860b07321e743fa843b058a057c57683190612012c20b810900ea099c6dd814d01761bbc27486d705ce092c35f880d158d01d69188074833702dc202419786da3bf20cac7392421030e010905920d6146448889a5018628020c9ce4f12e1064621983b4831f1a5c792418d973e0474597418b9ce23e520c4c68b0d1e1a4467440cf8a82033a0c3c9670642256a0c0c6451d02476a0bacc9d167a20dc6434173886e0faa0adcc251676070c5fd4131839604c40e181d1184104c659b81c716510456201866a82130b1c06480b909b616da080c081011a04b4095869508a1039e31383fb058a0b243a2902281b742e446a40d78c4e07a2038cfbf10223c0c0338df914e100fe01f81310c5e10f48e18f551d5e2b948d98ad9008e29f45848101032a077c14e80e701b601c422485d70826147406b846f00821cf47c540db81b61472073d1c302623ac42f4403f8262039c317843d1eaa3abc53e8101032a114408a803f07b20ab201fc2611d5e06547aa810108a20a748e18ae515b246cc01f81f7007a00ec1b382bb050900fe130811502b63abc0ca8f550202114414e91b315ca470c21e862f0406111c1ee828506ce00fc28e84eb09ee13d48ae85fd037604220add1c30ac904c6098815b13e5039e073815b13c604c4073415b8a36056c289416fa2761eb20b4c9730b7625b20adca1d1aea417c3ac817f242229fc130851920aa1a9c2c8865308e61af4095815186ce27f2091c17f1d4e4842084c1410809041641f893881fb299c50c81c314e901d620b840518ba01d406a80e987e639ca06ec4c51c65033e2518d9f0fa1) (ReplayFast.packedGroup 6 0x31dc6218c53003a45cc37a87a918f2045c07dc73f01f607fa07ec01d200a45ca02ac2b90cee2cca024c67718fe1bfc02a4015809219dc00a8c70809319dc15c80151666012407e40558cee19cc63b40498d76085c02a8677002a11ec35d821700aa19dc33c8015009209f4094808f198d04a633b801d05b245cc3d48117146a09bc191808b179604a441a80a880ab005415c8677166631c43398677002a31dc00a86790cee310c33b8015009209f400e91730f52045c51a920505e21bfc56b8d1a80930abc629401580aa005402486bb0422023c37f8c8c811f191401040558ce61aec0fb801480931aec00a8211044e0abc15c86790ce609f40e48ce71992468c02487a9022e481469180551a522b5c39f82f1203a349a02ac6bb0ce60ae437f81c8806b039c23040158572005459a40298d76197c01440158d76082c00a805505720abc59740298bbe14e4291808f08c100563ef87a900520ae433c86730d76194c32f827d01ce057401591a304763ec42308b7d06962c3429c81eb02f605e487c803500a6176c2ef8611002a18f43bc415d85722cb202ac27d0d7619e415c8055041600a408b8a351d4a0bc456b8b4d01b300ac15c86730d76197c13e8ad716fe2e2c0f591a30f621f9407384610a72177c32286ff172100a615782b90cf219cc33a86bb04fa057401480d904922ddc5ad8b8d22e639443d48117146a3a941788ad7171d05765918b21163e2c9402a802b22e61ea408b8a351d4a0bc456b8b2681b305742a282b90cf219cc35d8b4716e60d4c16c80d90f5505762a28029055e0ae433c865f04fa039c23087df0fce045c3b482d3168a015451a8ea505e22b5c5a640e78d76036626f808f0a3d03568a785870b023a0406a85230a3a10ec3a7875b07ba0f5c84c85df036646ea06ac6451d02051203cc11300f1023e12884df011e091407386430c7e19140ae83db079a19e433b86730cea21fc41a80d50192419c423841701b2012c7ad81d915ae452c3a991e91561039e339867902ba039c6ab424584a2137c04783db0d7619cc15c8677153609140fe86270cf219dc33986750ca619448a78fbf091e47a400784dd22de46947db906707f20654811424589be0ae43228244832b1894740859323264694424408f89be023c35d86770cea09348f485f481fb0ae433b86730d7607f2047c6770ce61aec04782b9229e07f2047c6bb229e065404783e109be2354128825b0746189c15782b90ca6057441a805f0252014c56b806b23b203f484786430c8a04ec2fe425b886e094431384df0ea6057402f8ad6811f065412886bb03860abc15c86790cee19cc328865507aa453c39c825b0db227cc07f9083133a0594047425b8392094e322824a839307245b9820b16f9094626f824d8d7614720cac4df0d7614741e886550ca20652125d1db028a2b5a124cccf04222d3a07ed0f5006a03f2123c645047d09166488b3b031e089c10b8c9b18ee47dc6424243842234c2120c1511d7e080a117ca95151e089c087422b9a1a340c10b8b6884373d1483687528407080c10d821304322df210dcb73031e3482101cb851a72085c69541fd967631dc0fbc2111909079e1088c8c83c307845be8b67043e2e120f0c1e11a16063c68941e18442089c69c419b833617f20ebc1d716e62df41058b6683af072468582171a01072611382111a4106e60b18d128363194c23684dc83572cdc1098b34821f2ce40878b36832f190c122417798ca318c1068c6882c7087c1058d2a829b183c5fe41418b062ac2089c3f11dc104467778714821f087c599410b8d8a0712076c6c5047d037e59a820b166501ee6b0914908a5006600c85d50041006601080cb207e046c2e580cb0ba200641e981ed07ba05fc9088ef30c4e1a9c5588f6d07ee19047898a9724722c2c08891fd08f20712029c0b1032d011e1b5817c807b10f431485d5008e2c2439e4019803200f4020c337064626c201ec01900360c8c1978980803741ac01040198042006c00c8d8d0195006e00c801b0eb2416a00dc0df00320244006843921ba38c43ee906f0c5207f410181c90082440400d85d50a2a10b40d5841d021e190c2fe814105fe0b345388a9721461ae4234401b80821f7421c90dd0392037c314801b0079010621c90dd01be38c4837820304d20c1417d8a711bc61ce46b9870d0edd00f604882bf00a644045068b09047d006e21c86290456437406f8e3120de080c4aa86bd0caa2ac433a8a711ae60bfc089401981be0034718810b087243743ee906f0c52080c0b1801b0a2a06ac00c89551cee380432a846b1562051432185fd0a6e36fc03d4019808241bc21c90dd00361754718810b01be003490387dd0392133c01c803d03ee0f7c00c80f4803706c43ee843921ba010483781c91c62058c314822b01be046c1628d71003606e428f401b8d8a046c1ef80bd0036478c4bd40bd847e00f427140418872037c0068e31021618a411590dd20de07f408d81770baa1454903906b01da010405e835907ea3bca020cd8b207612f402081dd207d02f608d80ed0dca133c50d803d037a3bcc223814d017905de21c90dd01be18a40bb86c503620b147a18413161208fc1cd803908de13dc0ef411382261dba0cbc4ef09b905c63df880682471e44060411f8ca23bf207bc11907161cb2062c51b03ad)) (q (ReplayFast.packedGroup 6 0x1160e5899709ca2e82020c09711aa029c09680411a0e33dc22089f28083010416c82db175901060e689a123d226740f2804080873bac4cb80430dfe3472021c4e5176e2e5c5de91a11761007e00a8021207e007a014cd3d1a66082c68b401f803e0064453401f8d7619d433986770cf2005400e82b10ca23bf4010812b025a025c41a88d5003e19148cc8029007b079410e899b23d2267a014cd0b19a634845f1917719dd007e655919918d6263a00ec0210d76007433b801f0b56191401e80410dfe3a8401440418dfe120a01ec6731d4219dc0fe402983ce2d0a00fc6bb003a3a8433b867303ae1aec33b801d1d42007c37f807100a9007e35d801d1d4202ba00ec0150d76022a00cc0150cf219dc33986750d7609f408d85230a3e183c00e803d0082007c00c8029229e3f440218b1500e641d446a40438ca6010c0228b5516b62d4c3258b44808b01bc039811d044e2ed466c8abf19c632dc61780531d9a0e1c1c28ce48087194c62b8a8b031a014c7f540298092314a00cc0191d421bfc0fe401998c23a8403887ef0032011200fc041003a0ac463086bb0ce60074020811b0a460ac401e86ff17be007c0144041803a1aec08d85230cee1944322804105623bf462b8c550416314a020c6450082315c597822718a5010632287551d42013201ec6bb0236148c33b865106f600f43aa8645009a02d401ec0150d76046c02086730cee029c15886790cea00f2020c6bb008219441bd801d00860126597821118a9010e35d811b0a4619cc33b8042808b01e45a140418d76007433b86730082314c08d85230087147c3078049233e018407880428083010435d811b0a4619dc23d40418ca21aec1bd80f3003a046c29186770ce616ac02280570eaa010402640578b56147c291860f009202ac0688057029a010a068c217166502ae2d58ce11a02467c15886f50455011632886bb06f6007408d851f09be005433c86770cea197c13e820b008a0ac466d8cb90c9633aa022c2270b5602ac02240b581e601061588040815f1d5433b804c8157082c29f8b471b462d7a026c04d166e120c1088c80809b037c113821718e10116026804481530e0c0004049816a02bc282403d8a46147c30791870c8e015c0218eef007a2a141bb8048811719440d4407980e6235203ac02b08c101c60388217044e341a038cb7904162db2026c04d16d6082c5bb40559686120c027c2111a51013610b82271a0901166878d2504222e0200ec259002a007402080a70d76046c8c385230ce619d402080150cf20aec28f860f0c8e0064022805722ca10bc77782290093062c03a82dc808b1aec32881e2808739746ea850480831aec08d85230c8a005433c82bb0a3e183c02080570086035c07a40438d76148c28f860f0ce6194c41a906901a2014c0e38e5c8083194435d80150cf20aec77e86770249007612c86bb0236148c33980f3005201e400e801e805303cc1ca8a1d0081007e00a867300f2044c7e980f4803b1d6407a40158ce60ae40218029002a048459d4015808600741798014803b19cc01482af18b5005633a86730052329c00e827d0cbe1aec33a86730cf20ae400a80291fa2039c8a7856d055e010c328848f00220114024801f009a11843ef811703fe1a6c027404d84fa1aec33a86730cf20ae41578015003a010c014914f1fa2039c328848f0022011454d86530a7215140268c3b17de07ac0bd8fb70bbe0d8c8b780532071013600e85450a7209f435d86750ce619e415c801500523f44073914f0ada0abc0218651091e004402280490cee01540268cd318123a0406a81eb02f63edc65483cd06c60e2c43e882d135901563d481170232013e6548e811921013629c801f0ca2123c008856d0ca6197c76c823b06961c4c0268ca90b323a042c98127177e014c107404d8d3603da024cb2b171a2df47408ca90d361c0c07b40459536197c1138b4b16b22cac5c6802b05e614fc23087df0fce045c0268769009e046405582d304762e2c6548b0d164a0d2c91c87470b263b3410780358c1a0082014c043003a005415782b90cf209f401a8029165a2cbc8d187db009100a601a8043002a3efc15c86790d76048437f802918a22a24322851d011604bc8a784ef09fa3faa014c04302421bfc022801d003e00d413e91a301fa1ea43d881c1022e1f94021801d002a0abc13e804918c2191401440498ca219540ff81470d360df43d98000806b010c00e82af0cf21aec13e8049006a089c6238c5723461ea437a811701f6324a01ac01d057219e433a865f04fa2cb459b8035167d0126024801d057219e433a865f04fa1bfc5a88b93170600d601591a30a7e1ec43f280348093007433c86bb044e1bfc66a80430d76007411382af02421bfc6788045002a3efc339827d23460b6407e87a9022e1bd40a38d4315ae3f44073807100f230f44cb81830152146442a4043803a00547df86bb0086089c5e7801500aa3efc1578bc70dea012202acfbf0ce62f4a024c0150d763f44328848f008600747df86790cee19d474080d515ae2f6c5e28be705b20752021c01d002a3efc15782b90cf219dc33986750d76194432f827d162a2c4c58c8b1b0056468c3d487b1022e1f9424780e7008611843828ea50a7e2c3c06c80d5162d007600a8fbf0cee2f2c02a8049055e19e433b867304fa) (ReplayFast.packedGroup 6 0xcc02c8f8c8067044407180410106311401980e30082020c0138c648067037407180410106320c07180410066009c04a829b01c6010404181db097e3e34009805b183e258c62a4095897e2bc2046c0d1018102163f481710181020e019805d095e028203fc6a300a901f604082071b0901ee02a80a30f9101a61c183c88077038c07d8041034607d406f803f1d42004c88b8105024201a415f803a80d3038c01f80770012093c280803680cb01040f081dd007e0c045ab8d8306c6059c0ab83690d0e01a46ab81090806058403240699c4e064a032c48900ee03bc43f913e80c30194020803f006e037c0fa81c1091a122c0b686511fae018406d80ef10fe02e410d40618916195c2468009002205f4100808d01720182032c041007e00dc06f81f502ca05ac032848d02da03bc00d83de80cb043401dc14f07bd00de01b803b01bd00de020803f00fe3c0c03383dd07b637e4750848f206e0afc32880fb0332067c2ca8de703f2019412b800b006e47e409785fd010a02540bc4065a11e050a01dc03f008207d41ed83dd00ca196432886ad0d621ba415f803b04ae04143908069022e0322034c13902fa03ec09d85a280cb00fc247804103ea0f741ed803f0022002403482bf1bce122c032817d020a040a032c0fb022e020c74f403f808202d46f3807d05860f6c1ee803f0ec607740b291d3019100fe02080b51bce01f415f82c307aa01ec06f803f016a379c15f806501c21dec0df84750276057a070c0b5028e00e4097902d015b080c72c86fd0dea34b410b8b8680f7010436b8ebf1026054c82280d9000e0034004877704f6470c03d81bf01f6156a03ec0ad008202d46f3807d037a1d8c8228d6d04060384620819281c301040fa81bd026e0ba443f81fb1b1e032607f89f280fb010405a8de701c205bc08d80990186032412082030eee11c401c8f091026400436f812f0ffa1b341f8830b00fa1d72064c16f006a379c36b82e91e82032434081b10252037c2a7855d022a0fdc1cd41298dae0ba40ee81a120ce0f7a08dc041016a03840b780b90235038602086e5040605240c940ad808202d4070812902ca08540568154807b00f437f86fd1a6234ec1058d1480c7474c29581db02bd00860318020809b0134010407d80fa00820c2c1950041060e8c980208303094c010417f849600820bdc247004105e60cb802082c708e4010415f846a00820aecf57004101ee03d802082b307bc010415183be00820a6c1ad0041051e0af8020828b060401040db81b60082056c0ad004104f60a280208253124c010412789e20082092c47b004104868d28020823b476c010411ba0ba008208ccf3f0041045e8f48020822745bc0104111a2f20082086d0550041041684180208203362401040fd82fe008207dc625004103e631e802081ef171401040f38ba20082078c6290041039e323802081cb190c01040c58c82008204cc63f0041023630880208103183c01040418042146404b802701320234020808118ca039463340818042010428c8097013202040768abb142a465a040c0210082146404c8097010203b455d8a15190a1bf46414081804204b40468099012e009c10980ed13962aec50a8de708ee1834624919905d21a0406282931292327a020c8370042146404c808d012e02040108afb025a3b3c7508efd0686204c02082f723320ba407c40e58426082c6318f3518d1037e0f981f1012e009a06cc6cb02b1035e01086270876027a06acc9b174a139463a40d19bae37c205ac4cf02a102be71f8df081571aa4053c48f00ef017409e406b83b60442031c5332351004e009881d01561d6c7bb83f31491004e40e81a50c4a172c321801300c6029c2b98a2b20f246a401782310bee034c07240638026207432185cb034a07d408681f1079e1b1406987d3222e02d42e581f10c4a46a40a885f70eee0392009c7d30b9614640d2801303e21d8c0314013903a190c2e58625034a029c118812b011a15cc51591a90bee14cc072801308a1018e0d280770b96207431c85190c8607d40f88151079e0f4c05780b5001e002488b80630402069c0688433033a01aa068c1e913e502d66fc883080ef1b141ea801500ed02be1d08b0481570f4c3ad4077814601dc35e40a787aa009a051c6c5002a364a03cc09f0d8a005421d8d9300f21d2a04fc2630117005436240838d060e72035c1910e863b3403540798d3e40d2039c19b03b101be68a8243171101860d786590915015e34f805580ae1b12024c0490996015434f8057802a1af202acdc900933b3c02180458a360082021cc771936083464240419dfa194477a812d00ba00c425c82550146027c5bd85cb035a040201ec03d02c606e41098d00807b342c69c820d1a41009663b820b1909007e37a8d3719ea335c68d91a117d1007637a8d431a6e082c68d40198dea32ba00ac019114e00540a78015003a04b441a8083012e04ac00f86bb0cf219dc33986750eb614647aa9199132e23543228025007a11ea012c10511aa13940e1899d23d2159c4d08e6f043a06145cd40158042007400a812d106a04ac00f86510d763bf415886790cee19cc33a865f04fa14640218041008a1bfc0248055197e2ecc5ee869d09ca0b6c012877e80ab0d3c16c8237132e1ea42728209022e2ee40ff8b988093337c66291a117c1))) (q (q (ReplayFast.packedGroup 6 0x2aa027c0f1057e0b0c3e0827a809b004c02280a68097004c06a80450086012c10686f518f1012e5d084e518e1011e009804501ee05b40e24041808a08fa01cc12b05ed00de07d80351be500ce32b865114e205cc6e1402d81f200ca013c0f9018a002c00484dd2271008e009812f04661a84351804514e2047406b875d0eaa023c79a804c802f1be40014013808a004c07c8023025a03ec00b914f0149005e00980f9004604b402280168027008c096804500260314052807f002f043c0138221031e31ca009c23300263fd400b81450026014c32b812d0046011402a81c4802f014c32b812d0046011400b80550169005e0a680530cae194c119812d0162008c02291f90916019c8678d930059000e001822b0416005a009c013004604b402280550d460294019c08f00f1004e01c80330bf2008c09680450026235401b808f038a37847f5848b091a196400885370a9606ec0ad403b8dfe1bf40374037804604b4022802d01cd004e01c8033004604b41198045008204ec05a80470076004c24590371e8a194432b817300c1004e0228023025a02d475082330b2a004c09881f5006e01941ef403b808a008c09680b51d4208cc09d809d009614ac2ca813103ea019401d90148097008c09680b5046604ec0228537091a40dc10a806122b203ba023c6550a5a14c409f4041811e0104385811d027a403a020c0e301e6008c09680450a6e004424681c4805f3234017820d04322db201cc0390466204c0228054807301141198813004604b401c848b038900e602282330042039c01985f9004604b408981c4806717f401983fd004604b4022809f045d00ce2fe8007011e1bfc5534023846601147a08ffd1bce00e47218653006a014c01180f90a8e17f410083f7080600cc87a4023808a08cc020812d004604b402282331fc6010459c8c8f042e320a020cf410ca6014c3288e431bce3ff4247823d01f60434295818304020fdc201803385ce03ba018c233008a03cc01f402f9712084468a402b80e234440278b828043023c28f8021102601543728efd005e00aa010c81300aa08fc36b8de72276411475f8783006604c400680090a3e00ac01088130dd6001c247839f006200fc7964033a08a1e0c0de4027804e043a018c0e5011e02647858152805f0dec75082e3025d00ae04780990dae1b14017802b0382147c409803f000e0364750848f0916060c03380770a5600ec0fa8a2701b60f6471380ef0096061a015c8d5005e1b14047802b1672323c0e88027208a2fe2015c8d50a3e023c01780230d8a026436b881301b2001c1bd848b1d42060c097852b23c6390c0b4802b021d00be362808f0f06204c77e823e805b043c013818f005708840924027991e089c63a40238356063c10c8c808043204c02a401784222dfa001cd230456089c5ba400181f6038c000808101ce053c00b40018002000c04d809101c611dc23a811f00c5005e00180870002285c04d809101c6010400b908d01d6054407180410006024404380010136285c00b908d08f2194477e80eb1fda072c07a8878802f0434295851f09d6049a00ac21f0dee345a000c001000600540718041002e008c010809b1dfa009c89580c6804f03344f440238136024407d80e300820f740f985a70b2a01f428f401781f6038c01185eb01ce053c04880230042038c020853301363a8400b80b28047076c04d80fb01c615da010c09b01c603ec295815d03b615aa00bc0d315ea05f200ac0010006026c071823e8003000c00a809b0d7a1a8c63880030136005435e86a30146046434f80e300f6076c15882b9056e004c13e801700022fd462a8c65070615044ec401799ce33e46648c171a46349c17c87db0d25000e001803301c6017404480ec800700cc01380e30382000c049802f002e00846088c0f182620dc10f8c14804315b43118c63019e319a00bc0e3004e000c01781f30126004c01880330ada07040108da90b3a20dc011802b005a011c65a82f90f5e200c6478541002d011e1a680cf0536385c3d787cd18ae01a4000402d805631d4639866f0152314a015cbf917ee087c5f940238046300c603821f1809008e6218c49019e311a010c031188a00bc5fa80e3008200cc02c8093005a00bc009802123e231c4338810118aa32045d082810a820be447288690f6202fc3f280748043009c04980e30179000e0718041014212d42658003190600cc63881c10ada038c013803303b600840d280410142320433280cf018220144148a411816381c34482a10119008667b8cf919f6033c60840038066038c02080a1099612d402c8027038207cc0158fff00a200840018c648043038c02080a1096a00842d2802703e602ec0a583a70046034c023405180a233fc3368d2e80a319943318d04800715b462a805b19fe347c61c8d2f00a20e0429f80c1024620040018dab0459016e348828f011a30dc05787e88057038c02080a1099612d4013856d0382016c0158cb91992332c6608085185900ae0718041014212d4013806b18ca038c0b18033096a01640e0805b005501ae0718041014212d42658c82805716942b6873f0536199c0c4808d19fa348c035802b0bce1bcc6928f1b1a4101ae1118c3680b7038c25a85a50e6e052a02cc0fb01c6010401a852b00b21e3c0ae806b014100ce07d80e30082) (ReplayFast.packedGroup 5 0xa004c013025e002c00280090169002e007801304660114026816d15e6195c38c803680130014023800e800b005402280050ca219dc33e804d015a023c0154005802a004c097800f046601143748477001600340048005005200dc00c823d004a008c02a40298e3247e486386570052023c02a802b80ba009c0204029a29a35a40564025846604c400a800f006a011401881b701e2039c01080ac803300d407c9236802b004c097800f046601140288749002a1b146be80191bce0094017847705d200240028de7006a02e42fe854700b2080a012c2330e92003c01a847115ae0c6405c82051dad0066028804502160056022805700a2004c0978233008a006418282bf1bce005433f802e80330144009812f0466011456b802f002a379c23b91670012013c3ae4015808a02d400a808f0075003e022803d00ae003c1198813008a015401e4017802e00aa007c03d00960064047803d0d660114119800f08e6000c036802502ea1bd46424025804a1bd463c820b192500960128c908007075c37a8002803300a437f80188053329437c8caa803b007402d86f90051016e69a8d190416350200ec6ff0039012e00988371f7e04ba01ec05b009600f40288d9680b70114119800f08e608fc025803d008a08cc0078473011e017402d803b80762e1468982111a5501760138d470df2351202dc08f008a08cc0078473009606ec024404b801e00bc1f4803d008a08cc0108ca2807b0114119800f08e600540108813005e1c0402686f7007900be1198f08802b011400a86fd0092078404780510e0200ba00ac6fd008a010404780151cb1010638086f71a9100fe33f83390dc900f668d820d1a6d009e37f8acc80230fa40e7400f802602e4007865100221d441f88045046605fc04583fb0f121b94782803f007a476407e86530282009c23a82330dca27cc119832d0096265a01fc6530ca208cc022837b1dfa41b42479171030900f601e8e09139602b2008c233008a023c010804d00aa396401f88d503ca2812007c00f011e0042007c00f018a00460288040801f011456b805b020e08cc0078e0d02fe004421d80b90caa004c02e8041025e3a641ff83f5080601cc2c1853680bb3a847a2830908063b3202dc0451bf2016c02b81c5008a015c6fc8041011e016c02e809703da010e0dd897b008608948c4867f18910176095804500ae2b5c6fc8041011e030c0c080c50026001402d843b0172194c11985db026620742c181590bfa3b0426e80b7061204d478f8177037606d472080428083010402dc0c3008a08cc0b7810280b30a0c0c94053808a015a020c04500ae0102028c013008a)) (q (ReplayFast.packedGroup 3 0x8cc0228003000a11f4026807702da3b3c828800101f603dc2958e9d0f1e00cc0af4005800a011411980031576004c6f382e923322692002c045000a05ec022800900ae001a004c0450d4a0152003c0450006001411980210256004c186800703a60ba413a40078072000a002c045000a001c00e8045001a00aa003c233008a204c02a8045002200160028007001e04340018013046601140248813005e3b0c32a86730cfe00fc0bf843b00621ce437280e90f96017c1f38042800b06ec029800302560114013805503a61a9437f801e800701141198015000a004c097800b000600b4004400d81f201e2001c0170042) (ReplayFast.packedGroup 0 0x2000c00d80cb0001000e19789a48003229c00780350026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26745 : (runProg 6 (evenMask 217) (s26745,get4 s26745 0) p26745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u39 := (R (R (R (R (R Z5835 u60 60) u62 62) u103 103) u124 124) u126 126)
  have good : Claims4 f s26745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5814 u60 60) u62 62) u124 124) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z7201 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2330 45)⟩,⟨⟨Z172,Z4816,Z172,Z172⟩,⟨Z991,Z6270,Z991,Z991⟩,⟨(R u39 Z1771 39),(R (R Z7454 u16 16) u80 80),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u113 Z2556 113)⟩,⟨⟨Z328,(R (R Z5146 u62 62) u126 126),Z328,Z328⟩,⟨Z1191,Z6666,Z1191,Z1191⟩,⟨Z1967,Z7736,Z1967,Z1967⟩,(R u56 (R u24 Z2858 24) 56)⟩,⟨⟨Z512,(R (R Z5428 u60 60) u124 124),Z512,Z512⟩,⟨Z1368,Z6866,Z1368,Z1368⟩,Z2217,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z5990,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2395 45)⟩,⟨⟨Z190,(R (R Z4887 u62 62) u126 126),Z190,Z190⟩,⟨(R u24 Z1007 24),(R (R Z6341 u16 16) u80 80),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1828,(R (R Z7477 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2603 113)⟩,⟨⟨(R u24 Z359 24),(R (R Z5219 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6751,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z7777,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z546,(R (R Z5497 u62 62) u126 126),Z546,Z546⟩,⟨Z1395,(R (R Z6937 u16 16) u80 80),Z1395,Z1395⟩,Z2237,Z3462⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨Z921,Z6078,Z921,Z921⟩,⟨(R u24 Z1624 24),(R (R Z7400 u16 16) u80 80),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u104 Z2472 104)⟩,⟨⟨Z263,(R (R Z4977 u62 62) u126 126),Z263,Z263⟩,⟨(R Z1040 u88 88),Z6414,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,Z7513,Z1858,Z1858⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z452 65),(R (R Z5301 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z7826,Z2151,Z2151⟩,(R u127 Z3243 127)⟩,⟨⟨Z565,(R (R Z5595 u60 60) u124 124),Z565,Z565⟩,⟨Z1419,(R (R Z7038 u16 16) u80 80),Z1419,Z1419⟩,(R Z2266 u60 60),Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4784,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u17 17),Z6154,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1737 u33 33),(R (R Z7422 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2523 49)⟩,⟨⟨Z291,Z5077,Z291,Z291⟩,⟨Z1139,Z6554,Z1139,Z1139⟩,⟨Z1931,Z7588,Z1931,Z1931⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z496,Z5357,Z496,Z496⟩,⟨Z1344,Z6839,Z1344,Z1344⟩,Z2183,Z3319⟩,⟨⟨Z599,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z599,Z599⟩,⟨(R Z1462 u124 124),Z7127,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2297 45),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z7210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2336 45)⟩,⟨⟨Z176,Z4827,Z176,Z176⟩,⟨(R u24 Z995 24),(R (R Z6294 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1811,(R (R Z7458 u16 16) u80 80),Z1811,Z1811⟩,Z2575⟩,⟨⟨Z334,(R (R Z5175 u60 60) u124 124),Z334,Z334⟩,⟨(R Z1195 u88 88),Z6706,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1995 39),Z7748,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z524,(R (R Z5451 u60 60) u124 124),Z524,Z524⟩,⟨Z1377,Z6873,Z1377,Z1377⟩,Z2221,Z3410⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z6018,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7306 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2412 109)⟩,⟨⟨Z194,(R (R Z4918 u60 60) u124 124),Z194,Z194⟩,⟨Z1018,Z6350,Z1018,Z1018⟩,⟨Z1838,(R (R Z7481 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2613 113)⟩,⟨⟨(R u104 Z383 104),Z5241,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z6764 u16 16) u80 80),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u45 Z2090 45),Z7781,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2999⟩,⟨⟨Z551,(R (R Z5518 u60 60) u124 124),Z551,Z551⟩,⟨Z1406,(R (R Z6944 u16 16) u80 80),Z1406,Z1406⟩,Z2241,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z6094,Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7405 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2490 49)⟩,⟨⟨Z276,(R (R Z5010 u62 62) u126 126),Z276,Z276⟩,⟨(R u93 Z1077 93),Z6438,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1862 104),Z7532,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z471,Z5314,Z471,Z471⟩,⟨(R Z1304 u81 81),Z6799,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2165,Z7845,Z2165,Z2165⟩,(R u127 Z3257 127)⟩,⟨⟨Z573,(R (R Z5614 u60 60) u124 124),Z573,Z573⟩,⟨(R Z1437 u60 60),(R (R Z7071 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2272,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z6178,Z969,Z969⟩,⟨Z1753,(R (R Z7438 u16 16) u80 80),Z1753,Z1753⟩,(R u49 Z2528 49)⟩,⟨⟨Z295,(R (R Z5086 u62 62) u126 126),Z295,Z295⟩,⟨(R Z1144 u88 88),Z6574,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1948 u40 40),Z7601,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2787⟩,⟨⟨Z500,(R (R Z5371 u62 62) u126 126),Z500,Z500⟩,⟨Z1349,Z6844,Z1349,Z1349⟩,Z2187,Z3328⟩,⟨⟨Z606,(R (R Z5735 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1468 29),Z7169,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2313 109),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),Z5954,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z7239,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2359 109)⟩,⟨⟨Z181,(R (R Z4846 u60 60) u124 124),Z181,Z181⟩,⟨Z999,(R (R Z6314 u16 16) u80 80),Z999,Z999⟩,⟨(R Z1815 u97 97),(R (R Z7469 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z6733 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z7753,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z531,(R (R Z5462 u62 62) u126 126),Z531,Z531⟩,⟨Z1384,Z6880,Z1384,Z1384⟩,Z2225,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z6034,Z883,Z883⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7323,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2435⟩,⟨⟨(R u65 Z227 65),Z4937,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z6374,Z1025,Z1025⟩,⟨(R u104 Z1849 104),(R (R Z7486 u16 16) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2617 113)⟩,⟨⟨Z406,Z5262,Z406,Z406⟩,⟨(R u24 Z1218 24),(R (R Z6782 u16 16) u80 80),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2121 109),Z7786,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z557,(R (R Z5539 u60 60) u124 124),Z557,Z557⟩,⟨Z1410,Z6956,Z1410,Z1410⟩,Z2247,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4766 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u81 81),(R (R Z6110 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7410 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2506 113)⟩,⟨⟨Z283,(R (R Z5039 u60 60) u124 124),Z283,Z283⟩,⟨Z1095,Z6498,Z1095,Z1095⟩,⟨Z1871,Z7546,Z1871,Z1871⟩,(R u113 Z2720 113)⟩,⟨⟨Z478,(R (R Z5324 u60 60) u124 124),Z478,Z478⟩,⟨Z1323,Z6805,Z1323,Z1323⟩,Z2174,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z580,Z5657,Z580,Z580⟩,⟨Z1444,(R (R Z7076 u16 16) u80 80),Z1444,Z1444⟩,Z2281,Z3613⟩⟩,⟨⟨⟨Z158,Z4799,Z158,Z158⟩,⟨Z979,Z6210,Z979,Z979⟩,⟨Z1758,(R (R Z7444 u16 16) u80 80),Z1758,Z1758⟩,(R u49 Z2532 49)⟩,⟨⟨Z299,(R (R Z5113 u62 62) u126 126),Z299,Z299⟩,⟨Z1148,Z6594,Z1148,Z1148⟩,⟨Z1956,Z7617,Z1956,Z1956⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z504,(R (R Z5388 u62 62) u126 126),Z504,Z504⟩,⟨Z1354,Z6850,Z1354,Z1354⟩,Z2198,Z3351⟩,⟨⟨(R Z613 u80 80),(R (R Z5744 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2318 109),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,(R (R Z5970 u16 16) u80 80),Z722,Z722⟩,⟨(R u93 Z1532 93),Z7259,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2383 45)⟩,⟨⟨Z185,(R (R Z4865 u60 60) u124 124),Z185,Z185⟩,⟨Z1003,(R (R Z6329 u16 16) u80 80),Z1003,Z1003⟩,⟨Z1821,(R (R Z7473 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z352 u103 103),Z5198,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1206 24),Z6743,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z2071 104),Z7762,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z542,(R (R Z5479 u62 62) u126 126),Z542,Z542⟩,⟨Z1390,Z6900,Z1390,Z1390⟩,Z2232,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u17 17),Z6050,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1593 93),Z7364,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2460 u16 16) u40 40)⟩,⟨⟨Z244,Z4955,Z244,Z244⟩,⟨Z1035,Z6390,Z1035,Z1035⟩,⟨Z1854,Z7492,Z1854,Z1854⟩,Z2664⟩,⟨⟨(R u65 Z440 65),(R (R Z5283 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1222 24),(R (R Z6787 u16 16) u80 80),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2136,Z7818,Z2136,Z2136⟩,(R Z3049 u124 124)⟩,⟨⟨Z561,(R (R Z5575 u62 62) u126 126),Z561,Z561⟩,⟨Z1414,Z6970,Z1414,Z1414⟩,Z2255,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z6130,Z936,Z936⟩,⟨Z1729,(R (R Z7417 u16 16) u80 80),Z1729,Z1729⟩,(R u113 Z2512 113)⟩,⟨⟨Z287,(R (R Z5070 u60 60) u124 124),Z287,Z287⟩,⟨(R u24 Z1108 24),Z6530,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z7578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2750 56)⟩,⟨⟨Z489,Z5333,Z489,Z489⟩,⟨Z1336,Z6813,Z1336,Z1336⟩,Z2178,(R u127 Z3300 127)⟩,⟨⟨(R Z590 u16 16),(R (R Z5690 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1451,(R (R Z7081 u16 16) u80 80),Z1451,Z1451⟩,(R Z2291 u124 124),Z3618⟩⟩,⟨⟨⟨Z164,(R (R Z4810 u60 60) u124 124),Z164,Z164⟩,⟨(R Z986 u81 81),Z6242,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1762 u97 97),(R (R Z7449 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u39 Z310 39),(R (R Z5136 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1167,Z6642,Z1167,Z1167⟩,⟨(R u104 Z1963 104),Z7698,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u56 (R u24 Z2849 24) 56)⟩,⟨⟨Z508,(R (R Z5409 u60 60) u124 124),Z508,Z508⟩,⟨Z1358,Z6855,Z1358,Z1358⟩,Z2207,Z3359⟩,⟨⟨Z618,(R (R Z5776 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1489 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2324 109),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z7205,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2331 45)⟩,⟨⟨Z173,Z4819,Z173,Z173⟩,⟨Z992,Z6278,Z992,Z992⟩,⟨(R Z1789 u33 33),(R (R Z7455 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2557 113)⟩,⟨⟨Z329,(R (R Z5154 u60 60) u124 124),Z329,Z329⟩,⟨Z1192,Z6690,Z1192,Z1192⟩,⟨Z1969,Z7737,Z1969,Z1969⟩,(R u49 Z2895 49)⟩,⟨⟨Z518,Z5436,Z518,Z518⟩,⟨Z1369,Z6868,Z1369,Z1369⟩,Z2218,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,Z5994,Z767,Z767⟩,⟨(R u29 Z1556 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨Z191,(R (R Z4891 u60 60) u124 124),Z191,Z191⟩,⟨(R u24 Z1008 24),(R (R Z6342 u16 16) u80 80),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,(R (R Z7478 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2604 113)⟩,⟨⟨(R u24 Z365 24),(R (R Z5220 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6755,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z7778,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z547,(R (R Z5500 u60 60) u124 124),Z547,Z547⟩,⟨Z1396,(R (R Z6939 u16 16) u80 80),Z1396,Z1396⟩,Z2238,Z3463⟩⟩,⟨⟨⟨Z88,Z4735,Z88,Z88⟩,⟨Z922,Z6082,Z922,Z922⟩,⟨(R Z1629 u16 16),(R (R Z7401 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u104 Z2475 104)⟩,⟨⟨Z267,(R (R Z4988 u60 60) u124 124),Z267,Z267⟩,⟨(R Z1041 u88 88),Z6422,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1859,Z7516,Z1859,Z1859⟩,(R Z2678 u124 124)⟩,⟨⟨Z455,(R (R Z5304 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z7829,Z2152,Z2152⟩,(R u127 Z3245 127)⟩,⟨⟨Z567,Z5602,Z567,Z567⟩,⟨Z1425,Z7061,Z1425,Z1425⟩,(R Z2267 u60 60),Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4785,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u17 17),Z6162,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1749,(R (R Z7434 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2524 49)⟩,⟨⟨Z292,Z5079,Z292,Z292⟩,⟨Z1140,Z6558,Z1140,Z1140⟩,⟨Z1942,Z7594,Z1942,Z1942⟩,(R Z2783 u120 120)⟩,⟨⟨Z497,(R (R Z5360 u60 60) u124 124),Z497,Z497⟩,⟨Z1345,Z6841,Z1345,Z1345⟩,Z2184,Z3320⟩,⟨⟨Z600,(R (R Z5714 u60 60) u124 124),Z600,Z600⟩,⟨(R Z1463 u124 124),Z7153,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2299 45),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z5879,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z7218,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2338 45)⟩,⟨⟨Z177,(R (R Z4835 u60 60) u124 124),Z177,Z177⟩,⟨(R u24 Z996 24),(R (R Z6298 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7459 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z340,(R (R Z5176 u62 62) u126 126),Z340,Z340⟩,⟨(R Z1196 u88 88),(R (R Z6716 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),Z7749,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z525,(R (R Z5452 u62 62) u126 126),Z525,Z525⟩,⟨Z1380,Z6874,Z1380,Z1380⟩,Z2222,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z6022,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z7307,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨(R u1 Z195 1),Z4921,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,Z6358,Z1019,Z1019⟩,⟨(R u104 Z1845 104),(R (R Z7482 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u104 Z386 104),(R (R Z5244 u60 60) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1215 24),Z6774,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2110 109),Z7782,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z554,(R (R Z5519 u62 62) u126 126),Z554,Z554⟩,⟨Z1407,(R (R Z6945 u16 16) u80 80),Z1407,Z1407⟩,Z2242,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z6098,Z927,Z927⟩,⟨(R Z1654 u88 88),(R (R Z7406 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2492 49)⟩,⟨⟨Z277,(R (R Z5018 u60 60) u124 124),Z277,Z277⟩,⟨(R u93 Z1082 93),Z6442,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1863 104),Z7533,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z472,Z5316,Z472,Z472⟩,⟨Z1307,Z6801,Z1307,Z1307⟩,Z2166,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z574,(R (R Z5623 u62 62) u126 126),Z574,Z574⟩,⟨Z1440,(R (R Z7072 u16 16) u80 80),Z1440,Z1440⟩,Z2275,Z3582⟩⟩,⟨⟨⟨Z139,Z4793,Z139,Z139⟩,⟨Z970,Z6182,Z970,Z970⟩,⟨Z1754,(R (R Z7439 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2529 49)⟩,⟨⟨Z296,Z5091,Z296,Z296⟩,⟨(R Z1145 u88 88),Z6578,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1951 104),Z7602,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z501,Z5376,Z501,Z501⟩,⟨Z1350,Z6845,Z1350,Z1350⟩,Z2188,Z3333⟩,⟨⟨Z607,(R (R Z5736 u62 62) u126 126),Z607,Z607⟩,⟨(R u29 Z1473 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2314 109),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z5958,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z7241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2360 109)⟩,⟨⟨Z182,Z4852,Z182,Z182⟩,⟨(R u24 Z1000 24),(R (R Z6315 u16 16) u80 80),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7470 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2586 49)⟩,⟨⟨(R Z349 u103 103),Z5193,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1203 24),Z6734,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2003 39),Z7754,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2956⟩,⟨⟨Z536,Z5467,Z536,Z536⟩,⟨Z1385,Z6882,Z1385,Z1385⟩,Z2229,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z6038,Z894,Z894⟩,⟨(R u93 Z1590 93),Z7326,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u65 Z232 65),Z4942,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,Z6378,Z1029,Z1029⟩,⟨(R u104 Z1850 104),(R (R Z7488 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2628⟩,⟨⟨(R u1 Z408 1),(R (R Z5265 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z6783 u16 16) u80 80),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2122 109),Z7787,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z558,(R (R Z5540 u62 62) u126 126),Z558,Z558⟩,⟨Z1411,Z6958,Z1411,Z1411⟩,Z2249,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4768,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u81 81),Z6114,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7413 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2507 113)⟩,⟨⟨Z284,(R (R Z5044 u60 60) u124 124),Z284,Z284⟩,⟨(R u24 Z1096 24),Z6510,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7547,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2726 113)⟩,⟨⟨Z483,(R (R Z5325 u62 62) u126 126),Z483,Z483⟩,⟨Z1327,Z6807,Z1327,Z1327⟩,Z2175,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z581,(R (R Z5660 u60 60) u124 124),Z581,Z581⟩,⟨Z1445,(R (R Z7077 u16 16) u80 80),Z1445,Z1445⟩,Z2283,Z3614⟩⟩,⟨⟨⟨Z159,Z4801,Z159,Z159⟩,⟨(R Z983 u81 81),Z6218,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1759 u97 97),(R (R Z7446 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2549 113)⟩,⟨⟨Z300,(R (R Z5125 u62 62) u126 126),Z300,Z300⟩,⟨(R u24 Z1154 24),Z6598,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1960,Z7622,Z1960,Z1960⟩,(R u56 Z2841 56)⟩,⟨⟨Z505,(R (R Z5400 u60 60) u124 124),Z505,Z505⟩,⟨Z1355,Z6851,Z1355,Z1355⟩,Z2199,Z3352⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2319 109),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z5974,Z724,Z724⟩,⟨(R u93 Z1534 93),Z7273,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨Z187,(R (R Z4873 u60 60) u124 124),Z187,Z187⟩,⟨Z1004,(R (R Z6330 u16 16) u80 80),Z1004,Z1004⟩,⟨Z1822,(R (R Z7474 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2590 49)⟩,⟨⟨Z353,(R (R Z5205 u60 60) u124 124),Z353,Z353⟩,⟨(R u24 Z1207 24),Z6745,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z2074 104),Z7765,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2982⟩,⟨⟨Z543,(R (R Z5491 u60 60) u124 124),Z543,Z543⟩,⟨Z1391,Z6925,Z1391,Z1391⟩,Z2233,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u17 17),Z6062,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7378,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R (R Z2461 u16 16) u40 40)⟩,⟨⟨Z247,(R (R Z4963 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1036 u88 88),Z6394,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1855 104),Z7494,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2670⟩,⟨⟨(R u65 Z441 65),(R (R Z5295 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2138,Z7822,Z2138,Z2138⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z562,(R (R Z5578 u60 60) u124 124),Z562,Z562⟩,⟨Z1415,Z7004,Z1415,Z1415⟩,Z2257,Z3503⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z6134,Z941,Z941⟩,⟨(R Z1734 u33 33),(R (R Z7418 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2515 113)⟩,⟨⟨Z288,(R (R Z5071 u62 62) u126 126),Z288,Z288⟩,⟨(R u24 Z1111 24),Z6534,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1917 109),Z7579,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2770⟩,⟨⟨Z491,(R (R Z5337 u60 60) u124 124),Z491,Z491⟩,⟨Z1337,Z6815,Z1337,Z1337⟩,Z2179,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z593,(R (R Z5691 u62 62) u126 126),Z593,Z593⟩,⟨Z1453,Z7091,Z1453,Z1453⟩,(R Z2292 u124 124),Z3619⟩⟩,⟨⟨⟨Z165,(R (R Z4811 u62 62) u126 126),Z165,Z165⟩,⟨(R Z988 u81 81),Z6254,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1763 u97 97),(R (R Z7450 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u39 Z316 39),Z5141,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1186,Z6646,Z1186,Z1186⟩,⟨(R u104 Z1964 104),Z7699,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u56 Z2851 56)⟩,⟨⟨Z509,(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),Z509,Z509⟩,⟨Z1359,Z6863,Z1359,Z1359⟩,Z2209,Z3366⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5780 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2326 109),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7208,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2333 45)⟩,⟨⟨Z174,Z4820,Z174,Z174⟩,⟨Z993,Z6282,Z993,Z993⟩,⟨Z1799,(R (R Z7456 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2558 113)⟩,⟨⟨Z331,(R (R Z5162 u60 60) u124 124),Z331,Z331⟩,⟨Z1193,Z6694,Z1193,Z1193⟩,⟨Z1975,Z7738,Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨Z519,(R (R Z5440 u60 60) u124 124),Z519,Z519⟩,⟨Z1370,Z6869,Z1370,Z1370⟩,Z2219,Z3392⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z768,Z6002,Z768,Z768⟩,⟨(R u29 Z1564 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2409 109)⟩,⟨⟨Z192,(R (R Z4895 u60 60) u124 124),Z192,Z192⟩,⟨Z1009,(R (R Z6343 u16 16) u80 80),Z1009,Z1009⟩,⟨Z1833,(R (R Z7479 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2605 113)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5232 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1212 24),Z6759,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2083,Z7779,Z2083,Z2083⟩,(R Z2996 u124 124)⟩,⟨⟨Z548,(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),Z548,Z548⟩,⟨Z1402,(R (R Z6940 u16 16) u80 80),Z1402,Z1402⟩,Z2239,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4736,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,Z6086,Z923,Z923⟩,⟨Z1639,(R (R Z7402 u16 16) u80 80),Z1639,Z1639⟩,(R u104 Z2478 104)⟩,⟨⟨Z270,(R (R Z4999 u60 60) u124 124),Z270,Z270⟩,⟨(R u93 Z1070 93),Z6426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z7521,Z1860,Z1860⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z459,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z459,Z459⟩,⟨(R u93 Z1293 93),Z6793,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z7833,Z2156,Z2156⟩,(R u127 Z3246 127)⟩,⟨⟨Z568,(R (R Z5605 u60 60) u124 124),Z568,Z568⟩,⟨Z1427,Z7064,Z1427,Z1427⟩,Z2269,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4787,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z6170,Z967,Z967⟩,⟨Z1750,(R (R Z7435 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2525 49)⟩,⟨⟨Z293,Z5081,Z293,Z293⟩,⟨(R Z1142 u88 88),Z6562,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z7595,Z1943,Z1943⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z498,(R (R Z5361 u62 62) u126 126),Z498,Z498⟩,⟨Z1347,Z6842,Z1347,Z1347⟩,Z2185,Z3324⟩,⟨⟨Z601,(R (R Z5722 u60 60) u124 124),Z601,Z601⟩,⟨(R Z1464 u124 124),Z7157,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2306 45),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),Z5939,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z7221,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2356 109)⟩,⟨⟨Z178,(R (R Z4836 u62 62) u126 126),Z178,Z178⟩,⟨Z997,(R (R Z6306 u16 16) u80 80),Z997,Z997⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7460 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2577 49)⟩,⟨⟨Z343,(R (R Z5180 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1197 u88 88),Z6726,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1998 39) u40 40),Z7750,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z528,Z5458,Z528,Z528⟩,⟨Z1381,Z6875,Z1381,Z1381⟩,Z2223,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z6026,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z7311,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u109 Z2421 109)⟩,⟨⟨Z218,(R (R Z4934 u60 60) u124 124),Z218,Z218⟩,⟨Z1023,Z6362,Z1023,Z1023⟩,⟨Z1847,(R (R Z7484 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2615 113)⟩,⟨⟨(R u104 Z392 104),(R (R Z5245 u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z6779 u16 16) u80 80),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2115 109),Z7783,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z555,Z5523,Z555,Z555⟩,⟨Z1408,Z6949,Z1408,Z1408⟩,Z2243,Z3491⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4748 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z929,Z6102,Z929,Z929⟩,⟨(R Z1655 u80 80),(R (R Z7408 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2496 49)⟩,⟨⟨Z281,(R (R Z5027 u62 62) u126 126),Z281,Z281⟩,⟨(R u93 Z1083 93),Z6446,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z7534,Z1864,Z1864⟩,(R u113 Z2714 113)⟩,⟨⟨Z475,Z5317,Z475,Z475⟩,⟨Z1321,Z6802,Z1321,Z1321⟩,Z2170,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z575,(R (R Z5640 u60 60) u124 124),Z575,Z575⟩,⟨Z1441,(R (R Z7073 u16 16) u80 80),Z1441,Z1441⟩,Z2277,Z3585⟩⟩,⟨⟨⟨Z141,(R (R Z4796 u60 60) u124 124),Z141,Z141⟩,⟨Z971,Z6194,Z971,Z971⟩,⟨Z1755,(R (R Z7442 u16 16) u80 80),Z1755,Z1755⟩,(R u49 Z2530 49)⟩,⟨⟨Z297,(R (R Z5099 u60 60) u124 124),Z297,Z297⟩,⟨Z1146,Z6586,Z1146,Z1146⟩,⟨(R u104 Z1953 104),Z7612,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u127 Z2828 127)⟩,⟨⟨Z502,(R (R Z5379 u60 60) u124 124),Z502,Z502⟩,⟨Z1351,Z6847,Z1351,Z1351⟩,Z2189,Z3335⟩,⟨⟨Z611,(R (R Z5740 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1476 29),Z7182,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2315 109),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3758,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),Z5962,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z7242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2362 109)⟩,⟨⟨Z183,(R (R Z4856 u60 60) u124 124),Z183,Z183⟩,⟨(R u24 Z1001 24),(R (R Z6322 u16 16) u80 80),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,(R (R Z7471 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z350 u103 103),Z5194,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1204 24),Z6735,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z2067 104),Z7758,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z539,(R (R Z5470 u60 60) u124 124),Z539,Z539⟩,⟨Z1388,(R (R Z6886 u16 16) u80 80),Z1388,Z1388⟩,Z2230,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z904 u17 17),(R (R Z6042 u16 16) u80 80),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1591 93),Z7356,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2458 u16 16)⟩,⟨⟨(R u65 Z233 65),Z4946,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,Z6382,Z1030,Z1030⟩,⟨(R u104 Z1851 104),Z7490,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u56 Z2647 56)⟩,⟨⟨Z429,(R (R Z5266 u62 62) u126 126),Z429,Z429⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z6784 u16 16) u80 80),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2128 109),Z7790,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z559,(R (R Z5548 u60 60) u124 124),Z559,Z559⟩,⟨Z1412,Z6961,Z1412,Z1412⟩,Z2251,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u81 81),Z6118,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1712,(R (R Z7414 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2508 113)⟩,⟨⟨Z285,(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),Z285,Z285⟩,⟨(R u24 Z1106 24),Z6518,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7551,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R Z2731 u125 125)⟩,⟨⟨Z486,Z5327,Z486,Z486⟩,⟨Z1328,Z6808,Z1328,Z1328⟩,Z2176,Z3264⟩,⟨⟨Z585,(R (R Z5661 u62 62) u126 126),Z585,Z585⟩,⟨Z1447,(R (R Z7078 u16 16) u80 80),Z1447,Z1447⟩,Z2286,Z3615⟩⟩,⟨⟨⟨Z162,Z4802,Z162,Z162⟩,⟨(R Z984 u81 81),(R (R Z6234 u16 16) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1760 u97 97),(R (R Z7447 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2550 113)⟩,⟨⟨Z308,Z5132,Z308,Z308⟩,⟨(R u24 Z1155 24),Z6630,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1961 104),Z7629,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z506,(R (R Z5401 u62 62) u126 126),Z506,Z506⟩,⟨Z1356,Z6852,Z1356,Z1356⟩,Z2203,Z3353⟩,⟨⟨(R Z616 u80 80),Z5768,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2321 109),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z5978,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z7293 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u45 Z2386 45)⟩,⟨⟨Z188,(R (R Z4874 u62 62) u126 126),Z188,Z188⟩,⟨Z1005,(R (R Z6331 u16 16) u80 80),Z1005,Z1005⟩,⟨Z1826,(R (R Z7475 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2591 49)⟩,⟨⟨Z354,(R (R Z5206 u62 62) u126 126),Z354,Z354⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z6749 u16 16) u80 80),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z7767,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,Z2992⟩,⟨⟨Z544,(R (R Z5492 u62 62) u126 126),Z544,Z544⟩,⟨Z1393,(R (R Z6932 u16 16) u80 80),Z1393,Z1393⟩,Z2235,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u17 17),Z6066,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7382,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u104 Z2466 104)⟩,⟨⟨Z261,Z4966,Z261,Z261⟩,⟨(R Z1037 u88 88),Z6406,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1856 104),Z7495,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5296 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,Z7823,Z2144,Z2144⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z563,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z563,Z563⟩,⟨Z1416,Z7006,Z1416,Z1416⟩,Z2260,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4781 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z957 u17 17),Z6142,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1735 u33 33),(R (R Z7419 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z289,Z5073,Z289,Z289⟩,⟨Z1114,Z6542,Z1114,Z1114⟩,⟨(R (R Z1920 u97 97) u103 103),Z7582,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2779⟩,⟨⟨Z492,(R (R Z5338 u62 62) u126 126),Z492,Z492⟩,⟨Z1341,Z6817,Z1341,Z1341⟩,Z2180,Z3317⟩,⟨⟨Z594,(R (R Z5696 u62 62) u126 126),Z594,Z594⟩,⟨Z1456,Z7094,Z1456,Z1456⟩,(R Z2293 u124 124),Z3620⟩⟩,⟨⟨⟨Z166,Z4814,Z166,Z166⟩,⟨Z989,Z6258,Z989,Z989⟩,⟨Z1765,(R (R Z7451 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2554 113)⟩,⟨⟨(R u39 Z320 39),Z5142,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1187,Z6658,Z1187,Z1187⟩,⟨(R u104 Z1965 104),Z7734,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z510,Z5418,Z510,Z510⟩,⟨Z1360,Z6864,Z1360,Z1360⟩,Z2210,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R u109 Z2328 109) u125 125),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3732,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z7209,Z1500,Z1500⟩,(R u45 Z2334 45)⟩,⟨⟨Z175,(R (R Z4823 u60 60) u124 124),Z175,Z175⟩,⟨(R u24 Z994 24),Z6290,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1800,(R (R Z7457 u16 16) u80 80),Z1800,Z1800⟩,Z2574⟩,⟨⟨Z332,(R (R Z5163 u62 62) u126 126),Z332,Z332⟩,⟨Z1194,Z6702,Z1194,Z1194⟩,⟨(R u39 Z1990 39),Z7740,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z522,(R (R Z5441 u62 62) u126 126),Z522,Z522⟩,⟨Z1374,Z6870,Z1374,Z1374⟩,Z2220,Z3393⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z6014,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z193,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z193,Z193⟩,⟨Z1017,(R (R Z6346 u16 16) u80 80),Z1017,Z1017⟩,⟨Z1834,(R (R Z7480 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2612 113)⟩,⟨⟨Z380,(R (R Z5233 u62 62) u126 126),Z380,Z380⟩,⟨(R u24 Z1213 24),Z6760,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2084 45),Z7780,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z550,Z5514,Z550,Z550⟩,⟨Z1404,(R (R Z6941 u16 16) u80 80),Z1404,Z1404⟩,Z2240,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,Z6090,Z924,Z924⟩,⟨Z1645,(R (R Z7404 u16 16) u80 80),Z1645,Z1645⟩,(R Z2484 u80 80)⟩,⟨⟨Z275,(R (R Z5009 u60 60) u124 124),Z275,Z275⟩,⟨(R u93 Z1076 93),Z6434,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1861 104),Z7524,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z465,Z5313,Z465,Z465⟩,⟨(R u93 Z1299 93),Z6797,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,Z7836,Z2164,Z2164⟩,(R u127 Z3254 127)⟩,⟨⟨Z569,Z5611,Z569,Z569⟩,⟨Z1430,(R (R Z7069 u16 16) u80 80),Z1430,Z1430⟩,Z2270,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z968,(R (R Z6174 u16 16) u80 80),Z968,Z968⟩,⟨Z1751,(R (R Z7437 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2526 49)⟩,⟨⟨Z294,(R (R Z5085 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1143 u88 88),Z6566,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z7598,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z499,(R (R Z5370 u60 60) u124 124),Z499,Z499⟩,⟨Z1348,Z6843,Z1348,Z1348⟩,Z2186,Z3325⟩,⟨⟨Z605,(R (R Z5723 u62 62) u126 126),Z605,Z605⟩,⟨(R Z1465 u124 124),Z7168,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2312 45),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z715,Z5947,Z715,Z715⟩,⟨(R u29 Z1508 29),Z7238,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2357 109)⟩,⟨⟨Z179,Z4838,Z179,Z179⟩,⟨Z998,(R (R Z6310 u16 16) u80 80),Z998,Z998⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7468 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2578 49)⟩,⟨⟨Z347,(R (R Z5184 u60 60) u124 124),Z347,Z347⟩,⟨(R Z1198 u88 88),Z6731,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z1999 39) u40 40),Z7751,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z530,(R (R Z5461 u60 60) u124 124),Z530,Z530⟩,⟨Z1383,Z6878,Z1383,Z1383⟩,Z2224,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z776,Z6030,Z776,Z776⟩,⟨(R u93 Z1582 93),Z7322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4935 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,Z6366,Z1024,Z1024⟩,⟨Z1848,(R (R Z7485 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2616 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5255 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z6780 u16 16) u80 80),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2116 109),Z7784,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z556,(R (R Z5530 u62 62) u126 126),Z556,Z556⟩,⟨Z1409,Z6950,Z1409,Z1409⟩,Z2246,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4765 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z930 u81 81),Z6106,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7409 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z282,Z5036,Z282,Z282⟩,⟨(R Z1091 u81 81),Z6494,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1868,Z7536,Z1868,Z1868⟩,(R u113 Z2719 113)⟩,⟨⟨Z476,Z5318,Z476,Z476⟩,⟨Z1322,Z6803,Z1322,Z1322⟩,Z2171,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z579,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z579,Z579⟩,⟨Z1442,(R (R Z7075 u16 16) u80 80),Z1442,Z1442⟩,Z2279,Z3594⟩⟩,⟨⟨⟨Z154,(R (R Z4797 u62 62) u126 126),Z154,Z154⟩,⟨Z972,Z6198,Z972,Z972⟩,⟨Z1756,(R (R Z7443 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2531 49)⟩,⟨⟨Z298,(R (R Z5112 u60 60) u124 124),Z298,Z298⟩,⟨(R Z1147 u88 88),Z6590,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1954 104),Z7613,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 Z2831 127)⟩,⟨⟨Z503,(R (R Z5380 u62 62) u126 126),Z503,Z503⟩,⟨Z1353,Z6849,Z1353,Z1353⟩,Z2197,Z3339⟩,⟨⟨(R Z612 u80 80),(R (R Z5741 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),Z7183,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2317 109),Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z721 u80 80),Z5966,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z7258,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2364 109)⟩,⟨⟨Z184,Z4862,Z184,Z184⟩,⟨(R u24 Z1002 24),(R (R Z6326 u16 16) u80 80),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1820,(R (R Z7472 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z351 u103 103),Z5197,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6741,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 Z2069 104),Z7759,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z541,(R (R Z5478 u60 60) u124 124),Z541,Z541⟩,⟨Z1389,Z6898,Z1389,Z1389⟩,Z2231,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z905 u17 17),Z6046,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7363,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R (R Z2459 u16 16) u40 40)⟩,⟨⟨(R u65 Z239 65),(R (R Z4949 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,Z6386,Z1031,Z1031⟩,⟨Z1852,Z7491,Z1852,Z1852⟩,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5274 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z6786 u16 16) u80 80),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2133 u97 97),Z7793,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3044 127)⟩,⟨⟨Z560,Z5566,Z560,Z560⟩,⟨Z1413,Z6968,Z1413,Z1413⟩,Z2253,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4770,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z934 u81 81),Z6126,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,(R (R Z7416 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2511 113)⟩,⟨⟨Z286,Z5067,Z286,Z286⟩,⟨(R u24 Z1107 24),Z6526,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z7563,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734⟩,⟨⟨Z488,Z5330,Z488,Z488⟩,⟨Z1335,Z6811,Z1335,Z1335⟩,Z2177,(R u56 Z3284 56)⟩,⟨⟨(R Z588 u16 16),(R (R Z5669 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1450,(R (R Z7080 u16 16) u80 80),Z1450,Z1450⟩,(R Z2289 u124 124),Z3616⟩⟩,⟨⟨⟨Z163,Z4803,Z163,Z163⟩,⟨(R Z985 u81 81),Z6238,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1761 u97 97),(R (R Z7448 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u39 Z309 39),(R (R Z5135 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u24 Z1158 24),Z6638,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1962 104),Z7688,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z507,(R (R Z5406 u62 62) u126 126),Z507,Z507⟩,⟨Z1357,Z6853,Z1357,Z1357⟩,Z2204,Z3357⟩,⟨⟨(R Z617 u80 80),(R (R Z5771 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2322 109),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z5986,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨Z189,(R (R Z4886 u60 60) u124 124),Z189,Z189⟩,⟨(R u24 Z1006 24),(R (R Z6334 u16 16) u80 80),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1827,(R (R Z7476 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2602 113)⟩,⟨⟨(R u24 Z356 24),Z5211,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1209 24),Z6750,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z7776,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z545,(R (R Z5496 u60 60) u124 124),Z545,Z545⟩,⟨Z1394,(R (R Z6933 u16 16) u80 80),Z1394,Z1394⟩,Z2236,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z6074,Z920,Z920⟩,⟨Z1606,(R (R Z7398 u16 16) u80 80),Z1606,Z1606⟩,(R u104 Z2469 104)⟩,⟨⟨Z262,(R (R Z4976 u60 60) u124 124),Z262,Z262⟩,⟨(R Z1038 u88 88),Z6410,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1857 104),Z7500,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5300 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z7824,Z2150,Z2150⟩,(R u127 Z3242 127)⟩,⟨⟨Z564,Z5592,Z564,Z564⟩,⟨Z1418,Z7017,Z1418,Z1418⟩,(R Z2265 u60 60),Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4782 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z958 u17 17),Z6146,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1736 u33 33),(R (R Z7421 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2522⟩,⟨⟨Z290,Z5074,Z290,Z290⟩,⟨Z1128,Z6546,Z1128,Z1128⟩,⟨Z1924,Z7587,Z1924,Z1924⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z495,(R (R Z5349 u60 60) u124 124),Z495,Z495⟩,⟨Z1342,Z6830,Z1342,Z1342⟩,Z2182,Z3318⟩,⟨⟨Z595,(R (R Z5699 u60 60) u124 124),Z595,Z595⟩,⟨(R Z1461 u124 124),Z7102,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R Z2294 u124 124),Z3632⟩⟩,⟨⟨⟨Z167,Z4815,Z167,Z167⟩,⟨(R u24 Z990 24),Z6266,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u39 Z1770 39),(R (R Z7452 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2555 113)⟩,⟨⟨Z321,(R (R Z5145 u60 60) u124 124),Z321,Z321⟩,⟨Z1190,Z6662,Z1190,Z1190⟩,⟨(R u104 Z1966 104),Z7735,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u56 (R u24 Z2855 24) 56)⟩,⟨⟨Z511,Z5420,Z511,Z511⟩,⟨Z1362,Z6865,Z1362,Z1362⟩,Z2212,Z3375⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5800 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2329,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26745 ok26745)
