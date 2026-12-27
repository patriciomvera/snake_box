import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 9002803831672416895012) (lf 57349)) (node (lf 1417261) (lf 918841538447507508) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 9150539909450900865052) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885))) (node (node (lf 1188989884648439812) (lf 3547567) (lf 9076689898154307928120) (lf 1188989884648439812)) (node (lf 12953460909) (lf 1080976073842098252) (lf 12953460909) (lf 12953460909)) (node (lf 15772262603) (lf 9371864829330008408128) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 747672312182259720) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626117) (lf 3375485) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 1130534357749841932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124957360) (lf 7674674273965792755724) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 116561118134336) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130500274499485732) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335435) (lf 3490077) (lf 8781541981979301953572) (lf 1335435)) (node (lf 97318390292621) (lf 900819991971561526) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 9298059827641410191404) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1130538759688732742) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932933) (lf 3408207) (lf 114362363281476) (lf 42333143932933)) (node (lf 8929043885775664726162) (lf 136347495546947) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 1144026463994495052) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764498567338) (lf 7674737322161552801800) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 118209782145171) (lf 10469531676) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 112161729380396) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 134149814779916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526040113556504708) (lf 1116978477548462108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 13690847308) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 882796796832153638) (lf 8389402717) (lf 8389402717)) (node (lf 8121131065) (lf 101165002326036) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 936839989206581286) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 963875884313002048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028807) (lf 900815588220796974) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707908) (lf 3490145) (lf 1044949470007853136) (lf 918828892453707908)) (node (lf 101716973625493) (lf 1135023665269669972) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929432590) (lf 738675560167014408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 6051171644292049518604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 466965) (lf 13422362659) (lf 466965) (lf 466965)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1130504671472320532) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 8560027918612425900046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637733541) (lf 954857689941966892) (lf 15637733541) (lf 15637733541)) (node (lf 17114325167) (lf 123159530176596) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 8560027923010472411158) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8560226095687728234544) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1117002666804314179) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3211631) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 1144037461594194016) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 747682759690207244) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 82472767504396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 157234323701774) (lf 14362001475) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 8120967253) (lf 1130500273559961622) (lf 8120967253) (lf 8120967253)) (node (lf 69826975031351) (lf 8560172033800502018062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637880969) (lf 107214061289518) (lf 15637880969) (lf 15637880969)) (node (lf 581699) (lf 139654083887216) (lf 581699) (lf 581699)) (node (lf 139653010940118) (lf 1130512370469748792) (lf 139653010940118) (lf 139653010940118)) (node (lf 14093884496544902398014) (lf 10067214358) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 7305739405685070168100) (lf 548875)) (node (lf 59926403964965) (lf 1008905283517022260) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 9297942734051098345516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 13154607172) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3293509) (lf 127555697705016) (lf 1006739467)) (node (lf 1080969475564880044) (lf 1135019267223158860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 42336231399437) (lf 1080973869248528456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016101) (lf 7305703361494888349704) (lf 16712016101) (lf 16712016101))) (node (node (lf 810733704834072708) (lf 3473789) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322647) (lf 10469621788) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704818709) (lf 738675560569667598) (lf 5704818709) (lf 5704818709)) (node (lf 132506722107568) (lf 7674728317161321299980) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1466531) (lf 810737553593761820) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 136352327729216) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968232630) (lf 7305649324896429572116) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 114360215797796) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 954863187500105782) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 963880284776317062) (lf 9371864818334892130348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 138002668814416) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 3244369) (lf 130855037943876) (lf 95118293049483)) (node (lf 64324987412501) (lf 138551552344142) (lf 64324987412501) (lf 64324987412501)) (node (lf 990906280989769868) (lf 9372081008709192351820) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117659959222418) (lf 13087637548) (lf 117659959222418) (lf 117659959222418)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986667591) (lf 1130534357884059662) (lf 7986667591) (lf 7986667591)) (node (lf 68727329169461) (lf 7674512145478718750734) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10847144912193109418018) (lf 1144000075715338268) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523358271) (lf 131955086458956) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 1130517866820010022) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554745) (lf 108861583835156) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 130853024677926) (lf 10000375941)) (node (lf 105015240155279) (lf 1135012670153392192) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874309) (lf 9371864819434403758126) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 138004682096748) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301723143) (lf 3260771) (lf 13959528528) (lf 5301723143)) (node (lf 134702322458773) (lf 1144030862041055299) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412365) (lf 936833943771676680) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 8781289767206029213708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 13690830883) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 138550143057966) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 936833944576983060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618513108) (lf 6789149494732342476814) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416508041) (lf 1116987276527599660) (lf 12416508041) (lf 12416508041)) (node (lf 11806208975238779568176) (lf 139652204838996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 1130531061630828592) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 96767089967126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 1044931877821808688) (lf 4765048839)) (node (lf 62126769446959) (lf 1135017070347386952) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 6493920521460625080328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1135039060579942512) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 828747552983023628) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913457) (lf 738667311950757900) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1288081174635397134) (lf 15033983072) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 8120967241) (lf 891797948437413910) (lf 8120967241) (lf 8120967241)) (node (lf 136905775538359) (lf 8781541969884674048014) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936279761125512) (lf 1116988376039227438) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630403) (lf 6641602571436743295004) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1130537659237564472) (lf 15101305041) (lf 15101305041)) (node (lf 1148555360443678910) (lf 6494001601647080685604) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 101166076067876) (lf 1204357)) (node (lf 59926672416781) (lf 1116999922052169780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130517868967493702) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3227975) (lf 7674737355146901635140) (lf 13624254603)) (node (lf 7717953587) (lf 1144026463994478659) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 9150548940839411433544) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 7674674271766769500168) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 136349911810076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1130500273023090702) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 8560181039900245147660) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348927598900822020) (lf 918820090991370268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 13422411848) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 137999716024356) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 8560081965106489327636) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 134151425392676) (lf 2483101701)) (node (lf 846773498580074636) (lf 1135007172595253302) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1130537660848177232) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3359067) (lf 9002947965552190685254) (lf 112710479093893)) (node (lf 64324987297813) (lf 963886874261880899) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 9298276022413756923988) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016382146554406048989228) (lf 1044909887589253128) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675913) (lf 12080930868) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 139649520484396) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 16845488142) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 9002677718788222386190) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745419399) (lf 819749701120606252) (lf 11745419399) (lf 11745419399)) (node (lf 516143) (lf 14227767374) (lf 516143) (lf 516143)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933496) (lf 1044916484659019796) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 105015105872015) (lf 918844288233209928) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597698182) (lf 3211625) (lf 1071984262045859944) (lf 9597698182)) (node (lf 9002839869819446395028) (lf 1117010363385823299) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192783) (lf 1071941932593037320) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452463) (lf 6789068428839538032652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1279072875734867980) (lf 1335374) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1007679) (lf 109963242962996) (lf 1007679) (lf 1007679)) (node (lf 712789) (lf 1098963531162615828) (lf 712789) (lf 712789)) (node (lf 9298262528114529304756) (lf 7231952417295469838350) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879620745) (lf 1144008871808360492) (lf 11879620745) (lf 11879620745)) (node (lf 1441187618913452080) (lf 138552827412566) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8523604055) (lf 1130534360165761072) (lf 8523604055) (lf 8523604055)) (node (lf 114852565098911132447113276) (lf 8560117995003019984918) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 11812044848) (lf 13355786375)) (node (lf 1369155862660497452) (lf 112155421147203) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 936859236700815496) (lf 8265042165009354391606) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196226605860044900) (lf 81372987424776) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3557007381) (lf 3277173) (lf 3557007381) (lf 3557007381)) (node (lf 93696104703966975552176150) (lf 1144050655733727352) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 747674511205515276) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15033958556) (lf 16644333688) (lf 15033958556) (lf 15033958556)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 12691900407449786155080) (lf 137998776500246) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440087) (lf 9076734911060837531662) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154485291) (lf 1135014320159031342) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 7379508363183486566428) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 891820488761327684) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 9076680879959936892964) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 1144013272338382900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768226848834) (lf 7379562415175108132908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 138001997725766) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3457357) (lf 108864805060676) (lf 1155085)) (node (lf 16308936883) (lf 117653516173379) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 9371954905720602493000) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 7674728314962298044424) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 712727) (lf 3506559) (lf 712727) (lf 712727)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 1130511268139532302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 9002947933666353479692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12148056197) (lf 954848888547205148) (lf 12148056197) (lf 12148056197)) (node (lf 16980091061) (lf 131954818023496) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440295481) (lf 7231952420594004721684) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 828753598149492774) (lf 4630618117)) (node (lf 61026184060967) (lf 900825483422752832) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 7896026214343152943150) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 127553751580776) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095354028164) (lf 3539291) (lf 13288439878) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 1080980471888609364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465414) (lf 10402881644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 134149546344456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 188425) (lf 12214362166) (lf 188425) (lf 188425)) (node (lf 136902151184567) (lf 109962840309806) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164759) (lf 747682760227078164) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 82472901722126) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8486322024707295297670) (lf 918828892922937388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 16643981390) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 16845684774) (lf 14832804045) (lf 14832804045)) (node (lf 136905574121656) (lf 6125057705276382412822) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 7674737344151785357360) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 954873085252239432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7047028745) (lf 900818886755680308) (lf 7047028745) (lf 7047028745)) (node (lf 15638257863) (lf 16375832692) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3342697) (lf 15972810860) (lf 1543675923)) (node (lf 31339772796967) (lf 1144031961552699459) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 698139315498287116) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 666609717912698892) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14832345237) (lf 14227767363) (lf 14832345237) (lf 14832345237)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 8120885321) (lf 9933119508) (lf 8120885321) (lf 8120885321)) (node (lf 69827109511223) (lf 828740404009959438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637717129) (lf 900815593925050414) (lf 15637717129) (lf 15637717129)) (node (lf 12953559217) (lf 138553498501216) (lf 12953559217) (lf 12953559217)) (node (lf 1040479) (lf 16845766704) (lf 1040479) (lf 1040479)) (node (lf 139104999932092) (lf 108861718052886) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 7674728341350577111096) (lf 11208417415)) (node (lf 132503030849709) (lf 963882476215304259) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 82472499068936) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 1144052856904466556) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 1130531059214909452) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 792710507479302156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (node (lf 4362575925) (lf 139650191573046) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 10403102742) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 130851414065166) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15772000427) (lf 900818892459933748) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 9297969746852769595420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 548899) (lf 1044942876092203076) (lf 548899) (lf 548899)) (node (lf 3326211) (lf 91270471270436) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 9076590807967389319204) (lf 548869)) (node (lf 26941055131685) (lf 98961281540148) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 9298113862040845713436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1098986071620747332) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3178821) (lf 108863999754296) (lf 13490004103)) (node (lf 16174686381) (lf 1117004868713644108) (lf 16174686381) (lf 16174686381)) (node (lf 13758980235) (lf 9372026958916594040896) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 91268592222216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108525670533) (lf 3391869) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 10403020812) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 828739304498331660) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1351843) (lf 774708756574732316) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 117660629778496) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 6125057704176870785044) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597579) (lf 3522845) (lf 9002902910864219226148) (lf 1597579)) (node (lf 103915728511141) (lf 918834390481076278) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497927) (lf 7822338316140471222316) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 13288824902) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3457359) (lf 1044942872938086468) (lf 42334217805837)) (node (lf 1482805) (lf 136352529055822) (lf 1482805) (lf 1482805)) (node (lf 990906280989769924) (lf 9298113888429124780108) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930667) (lf 8560181037701221892104) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145159) (lf 13087506460) (lf 118209782145159) (lf 118209782145159)) (node (lf 66524816023607) (lf 11543363628) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653250196) (lf 1130531059349127182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867061) (lf 6051198666989325418510) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368103) (lf 1116999920441557020) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 8121032761) (lf 7305793440084505690132) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 114360350015526) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 963875879145463872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528713) (lf 7896107279136445759534) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 15570526312) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3514795) (lf 8781695128555888640080) (lf 1171471)) (node (lf 134702591025317) (lf 1135023662652096579) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 1130500272620437512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 6789041407241773760524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 466953) (lf 13423108168) (lf 466953) (lf 466953)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951430) (lf 882790749048438804) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 9002749776382260445198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416589991) (lf 1008900885470511148) (lf 12416589991) (lf 12416589991)) (node (lf 1144019871287656622) (lf 131955623329876) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16980353181) (lf 1130512369932877872) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 90170020102166) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 936845486764720176) (lf 4764852231)) (node (lf 1450033) (lf 1117002671837872200) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 5534653800828964536328) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1117024659922944112) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 1130494775330652172) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 6125057699778824273932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 157236471185422) (lf 14362894422) (lf 157236471185422) (lf 157236471185422)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 794709) (lf 828747553654112278) (lf 794709) (lf 794709)) (node (lf 113038991888536552793096246) (lf 107761669537806) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 828759099600830600) (lf 954858789453594670) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 130851950936086) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1080962877555081268) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 13154345028) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3342661) (lf 12348915768) (lf 2885804043)) (node (lf 1466419) (lf 1135019264605519939) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 1144024264971239496) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 7674638242969750470664) (lf 15638241481) (lf 15638241481))) (node (node (lf 954848892909928580) (lf 3506557) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433429) (lf 747682759824424974) (lf 7852433429) (lf 7852433429)) (node (lf 7986913395) (lf 8560172032700990390284) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 819744752848519196) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 138551351017536) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 8560027921910960783380) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1089541) (lf 3473695) (lf 9076843009546522525732) (lf 1089541)) (node (lf 792728653582860428) (lf 954863182198366262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1035937878814244998) (lf 1080958476085739564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 1071971070926241872) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3408215) (lf 134153572876356) (lf 112710479093899)) (node (lf 31339638464533) (lf 139646433083459) (lf 31339638464533) (lf 31339638464533)) (node (lf 990904631520952460) (lf 1117024657037197390) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 8560226073697495678984) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639541) (lf 131952938975276) (lf 8120639541) (lf 8120639541)) (node (lf 5839052823) (lf 1130537656418992142) (lf 5839052823) (lf 5839052823)) (node (lf 112434528969722038816768052) (lf 8559955861018387841038) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10847144907794593103878) (lf 783720904101576748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309039) (lf 136353133035596) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1130531060959739942) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 936830093601931284) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 7231952435987167510576) (lf 11074117765)) (node (lf 131403519221903) (lf 1135012667535679552) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535120437257) (lf 1116988373153202222) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 138005084799084) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301985295) (lf 3309923) (lf 130855843250256) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 1144030866671910996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843434573) (lf 1044920334828765192) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 5534689831825006821388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 13691543628) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 139649654702126) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 1044920335634071572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513076) (lf 91268994875406) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637880999) (lf 1135001675037114412) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047702584) (lf 123159664394326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 96767426002992) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 7231952421693516349462) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8781695110963702595632) (lf 9597689991)) (node (lf 62126769446957) (lf 1144024267454660680) (lf 62126769446957) (lf 62126769446957)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7674512142180183867400) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1135043456478969976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131955422757064) (lf 882790748511567884) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856716849) (lf 9002749775282748817420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15101075613) (lf 16107462768) (lf 15101075613) (lf 15101075613)) (node (lf 1466523) (lf 12214452278) (lf 1466523) (lf 1466523)) (node (lf 794697) (lf 1130512368188047382) (lf 794697) (lf 794697)) (node (lf 140204444672231) (lf 108861181181966) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936280432230536) (lf 1116999921649516590) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663171) (lf 7379472334386467536924) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1130538758749208632) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443547838) (lf 6789149506826970382372) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 7305793448880598712356) (lf 1335429)) (node (lf 59926403915789) (lf 1135006073083625524) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834058006599) (lf 7379517379178834346028) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 1044943975603830854) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3293511) (lf 8560181070686570725444) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1144026468625399884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 9298122893429356281928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 8781478916191355863048) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087519248516) (lf 3408255) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 138548935098396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 828747553117241358) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 891789699281633292) (lf 16577880275) (lf 16577880275))) (node (node (lf 12148121765) (lf 918841536836894748) (lf 12148121765) (lf 12148121765)) (node (lf 16980123837) (lf 116561655005256) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 792714905525813268) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 6789194543922755797030) (lf 4630585349)) (node (lf 1433647) (lf 1135007169977540662) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 9372026947921477763116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1130538760359821392) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3391835) (lf 114362497499206) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 963886881576763476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523106831) (lf 9150666042126304673878) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 3825393685) (lf 12080144436) (lf 3825393685) (lf 3825393685)) (node (lf 12416639157) (lf 98967723868206) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 698140415546802196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576181) (lf 81373390077966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15503581351) (lf 878301994438541356) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 14362001486) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437688) (lf 127553281785876) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 8560172052492199690288) (lf 13221798021)) (node (lf 131404458746023) (lf 109956397858883) (lf 131404458746023) (lf 131404458746023)) (node (lf 7047094345) (lf 9150404814656219037748) (lf 7047094345) (lf 7047094345)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663))) (node (node (lf 11678113930) (lf 3228009) (lf 1099005860212736104) (lf 11678113930)) (node (lf 9002857884217955877012) (lf 1117010368419266646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 10402988040) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 7231790286609372577804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164998020038557708) (lf 639043) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 417835) (lf 112162266251316) (lf 417835) (lf 417835)) (node (lf 6510272585) (lf 1130537656821645332) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040562678857908) (lf 7305739393590442262542) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637815461) (lf 1144021519279570988) (lf 15637815461) (lf 15637815461)) (node (lf 12953575609) (lf 139652339056726) (lf 12953575609) (lf 12953575609)) (node (lf 778327) (lf 1130537658700693552) (lf 778327) (lf 778327)) (node (lf 139105000128732) (lf 9076626829067826954262) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 130853695766576) (lf 10134610055)) (node (lf 1369155863667154990) (lf 112163272900684) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1044945627757707400) (lf 9371846809433940754486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 6789077433839769534472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5704491029) (lf 3252619) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 1144050653250650179) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 936833944040112140) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 91268860657676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15033958556) (lf 16643981379) (lf 15033958556) (lf 15033958556)) (node (lf 2056347) (lf 131953610063926) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 1130534358420930582) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 114358739402766) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 90068884478223274941366282) (lf 1144009973803499566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115943860034904130) (lf 7527082315773431414812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 1130512371275055172) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 8781397866791225835556) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 107763145932836) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1144013269854871604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 7527172396562072010796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1071965573368102982) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 3490125) (lf 8560226106682844512324) (lf 24740957888523)) (node (lf 12282388627) (lf 117660831105102) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 9372026963314640552008) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3539327) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 891797947900542990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 15369412773) (lf 954870333855924252) (lf 15369412773) (lf 15369412773)) (node (lf 12684992669) (lf 136352864600136) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 792724804284579878) (lf 1810525) (lf 1810525)) (node (lf 8121147449) (lf 7674674278363839266836) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 101166210285606) (lf 2483200005)) (node (lf 61026184060943) (lf 918839882200670272) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 8264961095818015064110) (lf 5436416071) (lf 5436416071)) (node (lf 15369543845) (lf 138004279427176) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3318163) (lf 130855172161606) (lf 918828891447050372)) (node (lf 134702591025331) (lf 1117009266760155220) (lf 134702591025331) (lf 134702591025331)) (node (lf 100948774286038799349235726) (lf 698134917183275016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 135249057988616) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 466967) (lf 12886237248) (lf 466967) (lf 466967)) (node (lf 16711622839) (lf 112161863598126) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205973) (lf 6125057700878335901710) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11879637157) (lf 918841537910636588) (lf 11879637157) (lf 11879637157)) (node (lf 17114341567) (lf 16912449614) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1130504673351368752) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 6493992586751244533782) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 8560181059691454447664) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 1080973869248479299) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 7822320306140008218676) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 16846323828) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3391851) (lf 16375513196) (lf 3422740499)) (node (lf 31339772796951) (lf 1117015863829921888) (lf 31339772796951) (lf 31339772796951)) (node (lf 12396644407632502292552) (lf 666609718919331852) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144046262788341934) (lf 81373255860236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684861581) (lf 14228676692) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 123157382692916) (lf 1548459) (lf 1548459)) (node (lf 712777) (lf 16845537300) (lf 712777) (lf 712777)) (node (lf 66528440148023) (lf 8781478919489890746382) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416589961) (lf 900827139535339566) (lf 12416589961) (lf 12416589961)) (node (lf 12953526449) (lf 139653010145376) (lf 12953526449) (lf 12953526449)) (node (lf 15101321431) (lf 882806692436803640) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054572732) (lf 114359276273686) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 8781532985775163473976) (lf 13355901063)) (node (lf 12953460911) (lf 963882483530252364) (lf 12953460911) (lf 12953460911)) (node (lf 5302231115) (lf 9150548930943806783542) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 7305649318299359805448) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 94568469331996) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309215443) (lf 85221547278348) (lf 16309215443) (lf 16309215443)) (node (lf 132507191877809) (lf 9002803818478277361676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 12765696389844770111562) (lf 16845553686) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135805995245751) (lf 6789077440436839301140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745452171) (lf 900818886352986164) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 7822320292945868685340) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 107762542280772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 6789194542823244169252) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 96768029491236) (lf 90119)) (node (lf 59926672416811) (lf 954862087988478004) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 9298275991627431346204) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3195205) (lf 936849884811231288) (lf 13490004101)) (node (lf 132504104607917) (lf 1117004865827602499) (lf 132504104607917) (lf 132504104607917)) (node (lf 1053954476615417994) (lf 9372081002112122585152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 6789194527430081380360) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 109961632350236) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820741) (lf 16845471756) (lf 6241820741) (lf 6241820741)) (node (lf 132507124760752) (lf 101164465455116) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1368227) (lf 783715955829489692) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 123158187999296) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363734) (lf 6493992585651732906004) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1335443) (lf 3359007) (lf 9076689887159191650340) (lf 1335443)) (node (lf 103915728511117) (lf 918834384642531382) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 9150503889449974857772) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 16845946950) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887652997285959254020) (lf 3539279) (lf 127556503011396) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 138549404860494) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 9150666036628746534988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 891787500258377736) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100065692762246) (lf 11544059948) (lf 100065692762246) (lf 100065692762246)) (node (lf 8120639543) (lf 116559775957036) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 85221681496078) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 6124985643284297842702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30239724199943) (lf 1135014318951071772) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164280) (lf 8560172037099036901396) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 1044926380263669798) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 1080969471201927232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259986953) (lf 8855337970971087274030) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154239499) (lf 3162467) (lf 127557308317776) (lf 3154239499)) (node (lf 134702591025301) (lf 1135023667417153620) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 882790748243132424) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 7305550241306580729868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1261038683465875464) (lf 13422362691) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1116998273120780468) (lf 131953073193006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999917328870719638) (lf 891797948303196180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879637129) (lf 1080958479508570156) (lf 11879637129) (lf 11879637129)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 936845489918836784) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 91269531746326) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 8781587024572645507120) (lf 2617434119)) (node (lf 35737416622125) (lf 1135017068199903304) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147913) (lf 7822338320538517733428) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353741) (lf 792718755963994124) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 7231862344203410636812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 157236471513110) (lf 15033720928) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 696393) (lf 1130504671606538262) (lf 696393) (lf 696393)) (node (lf 140204444672243) (lf 7674737325460087685134) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044936280432230564) (lf 1008901984982138926) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 680003) (lf 139654620758136) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 138001058201656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 134150485868566) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 9002839860469435924516) (lf 1106053)) (node (lf 26941055082509) (lf 1080962874132160564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 7527082324569524437036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 16845930564) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3162439) (lf 130854232637496) (lf 9597722763)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 7896161336625625464904) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 8560081958509419560968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 954862087519248530) (lf 3539325) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1130494775464869902) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 882782500026875916) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348927599370608674) (lf 819740898585133084) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 139650862661696) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 1044925283906158628) (lf 1826971) (lf 1826971)) (node (lf 9372063017957162926262) (lf 9076536755975767752724) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 872488965) (lf 3490079) (lf 127554355527716) (lf 872488965)) (node (lf 846773498580123788) (lf 1008906383028650038) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8486466154191170060422) (lf 8855392013067104190508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130534362313244752) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3424599) (lf 8560226107782356140102) (lf 112711552835723)) (node (lf 64325255864357) (lf 139651063988302) (lf 64325255864357) (lf 64325255864357)) (node (lf 990906280989720716) (lf 1144050653250650190) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792429613) (lf 936823496532164616) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117659959222406) (lf 11677491246) (lf 117659959222406) (lf 117659959222406)) (node (lf 8120705081) (lf 136350985551916) (lf 8120705081) (lf 8120705081)) (node (lf 7986667543) (lf 1130538755930636302) (lf 7986667543) (lf 7986667543)) (node (lf 136905641320661) (lf 666610817424326670) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144912192639614982) (lf 878297596391964716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516151) (lf 138552156323916) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 91269867864102) (lf 6241755165) (lf 6241755165)) (node (lf 136905641238713) (lf 9002947938064399990804) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 7305739412282139934768) (lf 13221601413)) (node (lf 96218744414351) (lf 1144019866924638272) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028805) (lf 9150666020136072118318) (lf 7047028805) (lf 7047028805)) (node (lf 7449927719) (lf 1269868) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105863866925062) (lf 3342691) (lf 134154378182736) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1080981565829988419) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412361) (lf 85221278842888) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735727) (lf 6051198665889813790732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 13690830915) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 100067638165556) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1071941933398343700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618382004) (lf 8781442890692871716878) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637733513) (lf 1135014320024813612) (lf 15637733513) (lf 15637733513)) (node (lf 1441187619047702576) (lf 131955757547606) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794719) (lf 138000521330736) (lf 794719) (lf 794719)) (node (lf 14020088513050675216444) (lf 7305739397988488773654) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 127555160834096) (lf 10134560903)) (node (lf 1369129474381430828) (lf 1144024264971190339) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 128107132035209) (lf 900819986267308086) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 666607518889443336) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1946329107) (lf 3178869) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855654) (lf 1135043453861691459) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131956429430988) (lf 1130511268005314572) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695761) (lf 90169349013516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1573020) (lf 16107044931) (lf 1573020) (lf 1573020)) (node (lf 2056371) (lf 116560447045686) (lf 2056371) (lf 2056371)) (node (lf 991329) (lf 1130517865746268182) (lf 991329) (lf 991329)) (node (lf 140204444672215) (lf 936826795067047950) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1044936280432214152) (lf 1135002774548742190) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1728707) (lf 7527046286976412385308) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 12349300792) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 7231871364596804927524) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 8560172045895129923620) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 1135006070465912884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687948871) (lf 7527091331768779194412) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3342663) (lf 891820485607211076) (lf 13624500363)) (node (lf 12282405043) (lf 116553870327875) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 9371909869724328706120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 101164197019656) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 139648446742556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1130504671069667342) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611185285) (lf 85767142006812) (lf 11611185285) (lf 11611185285)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 8121147509) (lf 8781442893991406600212) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 96768163708966) (lf 1409392645)) (node (lf 26941189349415) (lf 1144014371850010678) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899528773) (lf 9372080991117006307372) (lf 4899528773) (lf 4899528773)) (node (lf 15638241445) (lf 13959913552) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3473755) (lf 1044943972449714246) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 1008922877850550356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 9372063014101892137072) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574827) (lf 1098953083654602760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 188437) (lf 13087703092) (lf 188437) (lf 188437)) (node (lf 136901614297269) (lf 100067235512366) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164807) (lf 738675560972320788) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 6051207674188580175886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 1040447) (lf 15033172046) (lf 1040447) (lf 1040447)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933496) (lf 1098959680724369428) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8781532981377116962864) (lf 1105927)) (node (lf 131403384938639) (lf 109964249645128) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416009) (lf 9150449850652492824628) (lf 5436416009) (lf 5436416009)) (node (lf 16040927463) (lf 15973179502) (lf 16040927463) (lf 16040927463))) (node (node (lf 11678113926) (lf 3260777) (lf 15570141288) (lf 11678113926)) (node (lf 9002857885867424645268) (lf 1135024764781297750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418185) (lf 16845438984) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 7305577262904345001996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537312397) (lf 1597518) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751533025017898) (lf 12080234548) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120967255) (lf 1130538756333289492) (lf 8120967255) (lf 8120967255)) (node (lf 2023543) (lf 7674674275065304383502) (lf 2023543) (lf 2023543))) (node (node (lf 12416491657) (lf 810743601377476654) (lf 12416491657) (lf 12416491657)) (node (lf 12953575601) (lf 131956428636256) (lf 12953575601) (lf 12953575601)) (node (lf 8523604047) (lf 1130538758212337712) (lf 8523604047) (lf 8523604047)) (node (lf 139105000128700) (lf 101165136543766) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 134152230699056) (lf 11208351879)) (node (lf 11879702701) (lf 954875282128011340) (lf 11879702701) (lf 11879702701)) (node (lf 1044949476249747592) (lf 918834384776822838) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196222757368004680) (lf 7674521149379438624776) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5704687637) (lf 3277175) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 1144052854756982908) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 1130517865075179532) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 6789194529629104635916) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1835200) (lf 16644595832) (lf 1835200) (lf 1835200)) (node (lf 9224227824150015983770) (lf 136351656640566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 127552879132686) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745468587) (lf 819754099167117364) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 7822230220953321111580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 936856485035114564) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 9002758795676143108132) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 8560181053094384680996) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 1144021519816441908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 900814488709169196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 3539277) (lf 936856481880997956) (lf 42333143932939)) (node (lf 16308953267) (lf 131954482479182) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 9372081006510169096264) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 882780301003620360) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 100066497421366) (lf 3691175943) (lf 3691175943)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653364884) (lf 1130512367651176462) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306159701) (lf 127552744914956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125906229502117) (lf 963856087936163868) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 8121131113) (lf 8560117993903508357140) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 107763280150566) (lf 4630683653)) (node (lf 25841409253391) (lf 105558351306816) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874311) (lf 8855256906177794457646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099005867796758692) (lf 1071984265065775208) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828892453707914) (lf 3375457) (lf 134153707094086) (lf 918828892453707914)) (node (lf 99517816152213) (lf 1117009263874179139) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364581849158054887438) (lf 698136016694919176) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 69826438324303) (lf 5460875833932270125068) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825377289) (lf 12885450816) (lf 3825377289) (lf 3825377289)) (node (lf 12953526453) (lf 11677581358) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1130500273425743892) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641205941) (lf 7231862345302922264590) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416508069) (lf 94568939372588) (lf 12416508069) (lf 12416508069)) (node (lf 12819292335) (lf 17046683726) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 882802294390292528) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 7231862349700968775702) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 891809490490933296) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 1080973874818842696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 16846340214) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3244397) (lf 16509747308) (lf 10134659219)) (node (lf 31339772698647) (lf 1135030262339436640) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078771784) (lf 738675560435449868) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144045712696983726) (lf 6493929530858903093260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345229) (lf 14362001443) (lf 14832345229) (lf 14832345229)) (node (lf 1548443) (lf 131953475846196) (lf 1548443) (lf 1548443)) (node (lf 991319) (lf 738675561106538518) (lf 991319) (lf 991319)) (node (lf 69826975260727) (lf 101164599672846) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637881009) (lf 918829992434565166) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 136355548954736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1044917584170647574) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 107764488110136) (lf 13356032135)) (node (lf 16174686383) (lf 1080976071694614604) (lf 16174686383) (lf 16174686383)) (node (lf 7181279307) (lf 9371954895824997842998) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 738665112927502344) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 95667980976156) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 137998105411596) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 9076590794773249785868) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 112163071557696) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 7674521155976508391444) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15772016811) (lf 918833290969448500) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 7822338307344378200092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 138001863508036) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 7231916400593078714404) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 7231952429390097743908) (lf 548871)) (node (lf 24741897609229) (lf 954870335466537012) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 7527055302971760164908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3227973) (lf 114361557975096) (lf 109960357789828)) (node (lf 16174817457) (lf 1117004870861127756) (lf 16174817457) (lf 16174817457)) (node (lf 1679437) (lf 963880277192065096) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 7231916385199915925512) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 3441021) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 112160655638556) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433477) (lf 1130485979371716622) (lf 7852433477) (lf 7852433477)) (node (lf 1085498367650955440) (lf 7305793435686459179020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1400995) (lf 878297595318222876) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 131954281152576) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363702) (lf 6789140490831622602772) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597587) (lf 3408159) (lf 108862657576996) (lf 1597587)) (node (lf 6936768500368374268044) (lf 100060793167926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 9298077842039919706156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1044949473161969744) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 13154222148) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 138546787237955) (lf 64324987412517) (lf 64324987412517)) (node (lf 936861435992506508) (lf 9372026965513663807564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 9002902895471056437256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117657878806662) (lf 11543273516) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543157) (lf 117659287601196) (lf 4362543157) (lf 4362543157)) (node (lf 5839151175) (lf 1071941932995690510) (lf 5839151175) (lf 5839151175)) (node (lf 68727329300533) (lf 7305577264003856629774) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10846928735012479320070) (lf 1144003926019784732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 532543) (lf 123158993305676) (lf 532543) (lf 532543)) (node (lf 8389369941) (lf 1130512369261789222) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 107762072190996) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 11140956198) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 1116998271643877440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436416069) (lf 9371846805035894243374) (lf 5436416069) (lf 5436416069)) (node (lf 7047274535) (lf 130852286480492) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723147) (lf 3195235) (lf 1071971067906326608) (lf 5301723147)) (node (lf 103915996881045) (lf 1144030864524427348) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 891797947497889800) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 639588120148426764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 13423370312) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 136351119769646) (lf 516157) (lf 516157)) (node (lf 1108007568553951382) (lf 1130512368053829652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 90169483231246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637815463) (lf 1080971124496269356) (lf 15637815463) (lf 15637815463)) (node (lf 11806208975238779568176) (lf 138552693194836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 1130517867491098672) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 6789194535126662774806) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 114361021104176) (lf 4764917767)) (node (lf 62125695688749) (lf 1135017065582231619) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035269) (lf 9372062981116543303732) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 3408241) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 1135039055815114819) (lf 65424633258007) (lf 65424633258007)) (node (lf 132506252353737) (lf 1130500272888872972) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 7305649320498383061004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 157236471513102) (lf 15033172035) (lf 157236471513102) (lf 157236471513102)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 991317) (lf 1130511268676403222) (lf 991317) (lf 991317)) (node (lf 136905775538391) (lf 8560181040999756775438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044931881714614408) (lf 1080971124630487086) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 1130534360702631992) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443678942) (lf 135249997512726) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 9076626836764408348708) (lf 1138821)) (node (lf 59926672416805) (lf 1116991674574110772) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 8855247897879028072492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 936857584546742342) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3211591) (lf 134152767569976) (lf 11476770955)) (node (lf 3557187603) (lf 1144026466477916236) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162573) (lf 8855401035659521736776) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712081641) (lf 96766150443016) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087049461892) (lf 3359103) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 131951865233436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 792718756098211854) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348923200854310916) (lf 900805692213452828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 90170356236324) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 6789194534027151147028) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 11006738468) (lf 1409359877)) (node (lf 846771849111306380) (lf 1116992774085738550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1035945575395639430) (lf 9298122878036193493036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1098992668690514000) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3277145) (lf 936857581392625734) (lf 95118293049477)) (node (lf 64325255864341) (lf 963886879429279828) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523139599) (lf 9150666041026793046100) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 114358336749576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308769138242404404) (lf 138550008840236) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 65426781003847) (lf 10403037198) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 8781316789903305113614) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282355879) (lf 810742501865848876) (lf 12282355879) (lf 12282355879)) (node (lf 8523341879) (lf 139651667968076) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 137999850242086) (lf 8389369885) (lf 8389369885)) (node (lf 136905708437736) (lf 114359142055956) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 101166881374256) (lf 11074183301)) (node (lf 131403384971431) (lf 918844280247222339) (lf 131403384971431) (lf 131403384971431)) (node (lf 4899512329) (lf 9372062977818008420398) (lf 4899512329) (lf 4899512329)) (node (lf 7986798663) (lf 2056300) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 3178857) (lf 135253889826896) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 1117010366271782998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434569) (lf 137997836976136) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485231) (lf 6493920523659648335884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1279072875734867988) (lf 13691805772) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516139) (lf 105565196386356) (lf 516139) (lf 516139)) (node (lf 6510272597) (lf 1130534358286712852) (lf 6510272597) (lf 6510272597)) (node (lf 9150688575524852891828) (lf 96766553096206) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416589989) (lf 1144008874291871788) (lf 12416589989) (lf 12416589989)) (node (lf 1441187619047669808) (lf 136353804124246) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6376054863) (lf 1071953478740197424) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050138345532) (lf 7674674279463350894614) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 1071953475720282160) (lf 11208302727)) (node (lf 11216124835161333678124) (lf 1144024269602144328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1044949476249747652) (lf 7896107283534492270646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205487820872) (lf 8781316786604770230280) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 29139004465171) (lf 3228021) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 1135043458626453624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131956429430984) (lf 891797947766325260) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695729) (lf 7305658327697637818380) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1835164) (lf 16107724912) (lf 1835164) (lf 1835164)) (node (lf 1400987) (lf 117659958689846) (lf 1400987) (lf 1400987)) (node (lf 991305) (lf 1130531059885998102) (lf 991305) (lf 991305)) (node (lf 140204444672183) (lf 8781587005880947834894) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1400875) (lf 1135002771931029550) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9150368772665060474908) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 16845832248) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 7305658340891777351716) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 9002893903664964468772) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 1135014320561684532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47834057990151) (lf 9297978762848117375020) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 108862053908550) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 116561319460942) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 9150593976835685220424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 7305793433487435923464) (lf 7449976939) (lf 7449976939))) (node (node (lf 450583) (lf 3473791) (lf 450583) (lf 450583)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 882790748645785614) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 936825695555420172) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369347237) (lf 954852741669879836) (lf 15369347237) (lf 15369347237)) (node (lf 12685058205) (lf 123158724870216) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 11007123492) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 96766955749396) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 7231952430489609371686) (lf 2483134469)) (node (lf 26941189316623) (lf 900825489529700416) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 7379517380278345973806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 16846028880) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 3490139) (lf 127556637229126) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 1080980466318344259) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197523471) (lf 9372081028500401651824) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 9127690248) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3825393673) (lf 12215148598) (lf 3825393673) (lf 3825393673)) (node (lf 12953526455) (lf 105564793733166) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1130493676355878932) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028053) (lf 8781325797102559870990) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005875364007) (lf 900827139401121836) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 16107044942) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 1130538757541249062) (lf 15101304989) (lf 15101304989)) (node (lf 136905708339384) (lf 134150351650836) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 107763951239216) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 954873077803057219) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 9371810779537410097204) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 16846274670) (lf 16577798375) (lf 16577798375))) (node (node (lf 95667109314694) (lf 3309929) (lf 130857453863016) (lf 95667109314694)) (node (lf 1499191) (lf 1135024762163740739) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 698136016963354636) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 7674512144379207122956) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12684861589) (lf 14228414548) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 794711) (lf 10403086356) (lf 794711) (lf 794711)) (node (lf 69827109511255) (lf 8560117990604973473806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15637880997) (lf 819750800632234030) (lf 15637880997) (lf 15637880997)) (node (lf 12953559225) (lf 136354475212896) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 11812429872) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 107762206408726) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 106114751783085) (lf 954875284275494988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1044949476249731208) (lf 7896125297933001785398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196226605860044872) (lf 675614718144200712) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 29139004465157) (lf 3342711) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 1144052852273938499) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 1044920335097200652) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488242360368) (lf 7305703363693911605260) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15033958556) (lf 16912769148) (lf 15033958556) (lf 15033958556)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 1007711) (lf 1130538756467507222) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 9530343438) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 9150395794262824747036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 1130517868833275972) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 9076545771971115532324) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 891802893421166628) (lf 1204363)) (node (lf 97318390292645) (lf 864791194952532022) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 7822320301741961707564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 1130537660177088582) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888517) (lf 3359055) (lf 9002947964452679057476) (lf 24740957888517)) (node (lf 16308920467) (lf 136350381572174) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 1117004865827618892) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 109962706092076) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 936833944174329870) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415221) (lf 9396125708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229436549) (lf 1116982328255512604) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091037) (lf 139651399532616) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 1130504672680280102) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 8781478922788425629716) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 108862791794726) (lf 4630814725)) (node (lf 61026049777679) (lf 954868679756505152) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453641) (lf 9371810776238875213870) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 135253218738246) (lf 7527046286980775231620)) (node (lf 103916265447573) (lf 1117009268907638868) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465358) (lf 698139315229851656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324271) (lf 5534662810227242549260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 172041) (lf 13087801408) (lf 172041) (lf 172041)) (node (lf 136902151184565) (lf 116559910174766) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068439) (lf 828747553519894548) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641074869) (lf 7305649321597894688782) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11208532105) (lf 107213927071788) (lf 11208532105) (lf 11208532105)) (node (lf 17114325175) (lf 117661971955796) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1130511270421233712) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 7305649325995941199894) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 108863462883376) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 1117002669690388552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 5239505895649074839560) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3309933) (lf 134156391448686) (lf 12013707411)) (node (lf 65424767508519) (lf 1135030259721961539) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716473473078755400) (lf 1130493675819008012) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 675616917167456268) (lf 1974385) (lf 1974385))) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 136351522422836) (lf 2056381) (lf 2056381)) (node (lf 6510256201) (lf 1130494776001740822) (lf 6510256201) (lf 6510256201)) (node (lf 69826975162423) (lf 7305793436785970806798) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15637815433) (lf 918841538044854318) (lf 15637815433) (lf 15637815433)) (node (lf 565315) (lf 138554572243056) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 891813891691561016) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 127553416003606) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3522881) (lf 7674737348549831868472) (lf 1122313)) (node (lf 132504104607919) (lf 1080976068271767619) (lf 132504104607919) (lf 132504104607919)) (node (lf 7181295691) (lf 8265042170506912530496) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 90169080578056) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 1071941932861472780) (lf 16309182611) (lf 16309182611)) (node (lf 132507124957392) (lf 96766418878476) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 352291) (lf 17046683715) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 12885540928) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 792723704772952100) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 9002686729286012026900) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8633859947400709554314) (lf 918833285130903604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 8855392004271011168284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1071964473856475204) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f922a4c5490b0e152a8bdc07d22f5494e27a8546a4a31c3c31b8618a49f14241fb48c587ce2312926c04902aa486a404c2e9248d0c5645d880886270c4c1b083148f1b01043c651e382f6478a923c17d248d204e4798812a49700440068124a493003409352478c8e01940d652458e1e1ea43c5442787d2109a921c07708550b563b6876f02510b4616a835905a149063de85cb076a1f8491fd0f102c904b623386330d2904a609680190251300606e81088ea71ca43918c008e9b1d4c300874c909723ac425523d8c8a19d291dc63b034148e6185830303c948de2888598a46b1c3c3a552338e1e18dc3a5523185fa0be41ba522f877a0c32916c0dd024d236643988d8831f05ec01b8213031d48ae06e810ea4530414167478d811a02ea3c4c7890c121e32832d06320ca1b848305227830a06e633281b8a39f0ee48e7522587ce16c42d9840ea447246c438c355110221c2910c2ef122a219647d8864a43f1f0c892521d8f0e1e141858544a437023405c44f789ee1c6290cc08d01a1485e0c381f70051485616f81aca42708cc36b521180361862907c65308370f8420d520d87c201a420e520b906e23c647188f0a4130a541ba5207830a198430c52058db6200a901c35d0b3148069008b610e422d5a900c7230e4a2f1a8ffc081106720cc47f880490b323cc42c51fd8ce606ac8fdc6db119d215647e8854a3f347cc45351f783ea095a6f4cde90556354a47cc6190f8a1c4c2cc47fb8ff623e21fac3df07e947d601b803f1da547ce47e888ca3e305ec0c747cb8f761f2a8f7c06d010d47b632a86948e231f1438851eb87be188422483f4a3d3203c41a51e78dae47960fa83748e231c442cc51e38556188c01d8190a3c3188422686748faf1d143eb40c181ba042a05ec0bd001e03028efc5b907f612928eec7c30bbe1e043f551db875a045c0b251d98762032c0b351d78d1a138c38451ad874a46b2398c7410e6218628eac3890d5e1f3a8e9c5e5079a2304461887c8fb31f0c1c985b50fb147462ee91caa39f07d413b825ca39b1f042dd87370fb5239e2d586a711cd472e3e183bb0fd9142e285814e822716fc3ec410d821a004408951c980a210228e3c01f003203428e2c69b090910be03d842ea38717943f191c1a1de22f240bc8fb102d10be1f485410cc610ba8dfc3c10fdd46f63198406a3771ba43208676a373188c0c74513877e1fa2287c50f0a2616628dbc39102dd46d6093801f01a1462e0ba85b702d9001e0038001231546ce14e8374a36316e425451af852a0c3a8d5d1ab019d46b61bf83cca357007c09351a991fa233a8aac14722a9469e06e812a8fdf1f0c3f7486991c621a28d2c3e70306014c01451a389ea16628d0c45d2321349e6948d270b31467e8ca88d0a33b116c8c3519b8c76014c2054889917622228ccc125232f007c067519591fe20ca8c9c461232319648c3518f81be0dd28c6c0dd009e0b2408740978296025a8c5c6210cea451c1fb48af91c622ba8c4c09301a145562cc835f02bd20968aa882488530fa4214518787d210aa8c2c65f0cce09628bdc3e922f545ce8b98824a3071acc12e5181897645fe3fe882aa1fb034400f8124914743f4451517d8f8606e433086650fdd45ee333842aa2f306140dc517781c604928bac0dd0249227e44f9173922222f28b8c10301fa00a28b7c14d02dd45b62dc851aa2d7198c8b4c3e9085d459e8ab85e4a2cb0fa4333842ea2c7061433381b8a2c316cc27084a4a2bf13d42904887910e203e479880e91bb23cc46e515d8e1e1d228adc7c10fb1221647f8884a2b3206c45f47fd8ffa228a424c9051091455e48188bea2ab244448048ad8ff622b28a9c27b07b9454644488bb1071453e1c79122a29b1a4c23b514b90be23ec40e514986861a4c3db47e98f861fa28a3c88511fe23428a2c14b01a1450e1348b38a2831c8c1c287cc91cb239437a513f90be23ec483513d83ea096289dc6570d2944e60fa8197045144de2fe8786a26b182430786d2a26717f42ff86d2a2630f44485512f8132448a896c65d0f0d243e37b88e5921e2444472512ba21e1aa448486f511d31ff4474510f870e443a894d0ef120144761c1911ca24f0c5c1b48260a24b061c0c48374a2431ef42ea83a90d6e44841e5512383ea08b2873c7bd21cd44863ff87e2a1cf1adc8735107a20e2e6287fc7bb21fd447e03980d0a23b1eec2d787230f99446e88183caa23321dc40dc9051035445e88183c8a22b064c1ca822698430dfc1bd8c2090bb241442e511387d60fb42cc511187d2197c03d842aa21f16bc35487cea21b0a54885c1f5072a0dd2884c5af029d441e1358b1ea20b1eec194872307921f2c881c90310ed44060658b90a1ff16bc3e648c58c6e103243fc8310db723f441d46d98ffe0d1a06ac6d90c0e1b6a069c0d3002e0352400c80110fd214e40088528fe71fcc46285faa1fb23ac48b484f91d6213a87dc4f50a39239e37a87cf11ce240e4828902a1f301ac06850f790ea43d64888824a1e7059c878c919105b230c41650ef9222243a876c099045943ae1ac830ea1d30e5411450e7875217543f190e5879a1ffe487891110e90f463ff8820879f13442e485e4868f0f441a383cea1c7168c1be814e994b17341d38164993f327c65284c91955438619083a3079d327e26884d7193d) (ReplayFast.packedGroup 6 0x194c80e4ff1a0523fc492781e122f93fc6814920f1fe24b7409d92e29fe33fc4976c04700e2021a92ac41b24b619da807cfb900c23efc92a8fba9027401c7c3900b201e4b12005c8130015223e447841ca373146c2c784a49fe346e403891411fe14bae13590e68cf3233c33bc6790bda19da337c8cf0cdd408625a84b320414ba628b88c4a49f01c4214500fa49e403c3cb900aa5cf01c48a052e38876402296ec43b1f7d4b0e24180969b1736246c58598a24f0ef4893520f80da47bc00881269fe3114c22390149e830b5c8d34f3fa1ea0592453c8a71e823cfc79d86f32586483a453d2e309ba229c36d91f325ba40749078ff0a5bb4acc7f792dd0c8a106a959c06125654b9632381aaa5c746ac3798ff123324ada96dc6210ce54b0e8fc84dca56f483c94dd26524dd4a2624691eaa4f31ee438787b6a4ab194c11b91d5a3aa483a928c61f0f3e19e2927c79b0f4640aa90ed2e10ca608dc8ea51fda26a1e128f6d13323d9475644a8845035546e6223843b202546ae7ff86f32039466616b8128a2fb114c21d901c885b199c21651418cb210b2285c5a30a1544e632e9254a257199490e48e78f76239a887c7bb225543f632391fc91ff187447f49118c8e4b0a327c64b0c9d2416039919891fb01cc8d548fb80e643f247ac18522f923ce1f392da91d701e493c48e388824ada46dc6e52511233602d926c91970f9c92848c980d24a6a461c17b237123063dd91d48faf1f043eb47d18f761f420c6c17b031906460bd819087e70f7c1f943f987be0fe20d3c17d034d10761f0841c835705f40d541a982fa06a23efc7bd0fbd1f963de87e48fc31ef43f048bb84ea44e245cc7bb221d22de3dd91408f9b1eec3e6441f87c2107a3e7c7bb0f9d1f8e3de87e291031134927482f910220ba411c8811045216e461885a9137230c46048739186226a149c87305251fe643987f8901721cc40547f791761fda449c8bb1125205645d8814902322ec408489991d6226242fc8fb10bd1a664828698908f241442347f5920a1fd2436c91110d921864888860916b238c47a48a991e622a23f8c8fd0fe11a6646d86988bf723342fd48b3919617ea458c8c90bf515ee45c857a90df22d42bd486d916215ea42dc8b70af5211e459857a86ab21bc1aa47f590da0d52149c85b052507ce42381f280171fd400547f18fe2002a3fbc7f700151fe63fc800aa5c3194c03484b308354b7e32f8426a543018c950526f80d249ba940c4432501490e1f49242a477060c91d44f78f8a13da0c7c629031d483e034920ea3eb00ec8fa51c587d64712089c7c1022547662eb91d8a3930f9c8e451bd87ce46f2074c14901d11c663e2871883ff061c0ff47e78f861f9a3f5c7c30fd51fb63e187ec890b0fac242415f828e057a0d0c183034110261f38408881f0f9c20746a18f8e1a823eac7c10fa91f4e3e087d2885b0fa421642a183120a82280c3ed0a011f6e3e087daa1ff0e2c87f440b87ce102a203c3e7080d231e33188c6a3bb0efc8ee516380fa458a8cdc3e723354b7603180691e754b6e250840aa4bb0da41b1830e883319141f0925d08314b6627a8542a5af1b7c36952c5889a4b12960c70f0f1d08c63318303248906b6323817d258206b2115c22b06b608c296ac071230d493e01e924ea5a701c4968c65f230d46a618481249077191441d91a9247944361de910c904320841aa88c310dd49e606e92d0911b0a8c087484590e6211241dc17d07c220ec44681ad24f21072968c30b02554b3e02191eea59b120c25452cb80d6021a8fec17d04721ba48fe52c9a3f619ca963c5df237d4b1601e91e1228e493a961c799242a4b068fd8674a36b01b48da52bfa4b619ca93fc7a924fd493e1ef8621249d4af688c83c6a56b0f8495a52378a2a48da95dc17d047e06aa1fbc3df07ed4ae60be81aca51f05f4323928e8c9f05f4950823f0c9d06e603c8185061606e295bc61f0f3a48f295ac52b083949660be9258a567191c93652b18c4219043748672a55f23f441d9246a4ff1c3c31b927ea55b01f48b248d990162364339528591b2202a47fc6ef0ce5238629d9284918f0fa403d854108591b0e34b86c30bf6238447f88c6a55716e428e51c38b96470a954c14d254f0f140b652898422189c2489288a54b10c404352a3808e021a435c91110d60d52936c17d24d94a8632584b708354a7e30786d6a53b0e64165529b85ba49ba94cc043010d10ae1f4865908ca10aa47bc76311ee2112291c7750625147e28f857f0a454a2e034928a881b0f9c20652978bfe1b5a94ac58f0b12150a42ac85510754a4e1ad8256a5230104043528f85ba06b2946c30302514a2e1129265242b05f490a52898d2e1ac2943c15502d949969328892a50b14d42cc52838eca1862940c05d044923de43988f6a4ff145c162874ea4fb055408552158ca2485293dc3df00660fda93cc52505ae04aa93bc81b104d49d60fe8374a4e700cc92b527182fa194417481aca4df05f432981aca4db08dc0d5526b8466035a327c89324ca06aa112c3e10c9e14a420e4221844a08841ba526982aa05da447c885111d499e3c4878b0cba4742932c8bb1085498e2c484a2a4c3187433a525f8cba1e3c30786dca4bb19d492dd1f3119d496611c81aaa4af0f7c315850707ed49563c386cf0c31152e5dc8bdd0d6e)) (q (ReplayFast.packedGroup 6 0x1f329b8c39d22b54dbe1ce934aa6db175c1da9346a6d71ae43f153698eea151a9b3c295059d4d962c484a8a6c7216c4855117a22e1f329b0c755022a0c4a9afc5d9261d4d7635383c926b7440c3e753598a3a4d5e2c784a890e721cc249535588f6124a9a9c4f10a314d46146913ea69f068c176513f870a44fc3e6534d90ca20a29a5c5b522b54d2631b840aa68f1adc3f1534592061f329a1c7570fc14d062eb80cb02d14cfe0c982cca67b13d42a2533b8e360b3a99cc47b097d4cde03a8028a66b1ae44725333858a1d32998c07b22e9239647287e2a65f45fc25f53158f7a1d841469314a65b0ed487987e0a657198c21348a3914612e2994c6c10fc54c9e078814ea27f44fc15b532585a64c8e1b48228a64313d428c531f86c608a298ec5a70e421f3298dc72121fd4c6648984f1108d4c5e42d8918a62b488c3f2531387720972988c7610fc14c3e1d7930d8eb21f82985c2a710d5086e153821aa6130e042d280a301f2054a983d30302a54c160d1825890a7214c45253039132207a980c66325a921ce439890aa5ff12142cc52fd8d5e230405192fb9212226424b4311822a1d5418852f9835e095a97bc07b08514bd63179018a5cf119497351ff8ca606aa8cbd1ff2031037e06f82a0825f0b5c1198073232e04ba977c073024d095612a80d6a5d317743f552bf80ee4b4295bc50d25dd4a7e304929e9feb00bc2278ff4a4ab18ec92a52b58df204b2256c62f09594abe3119018a51f18ec029840ea4ff02448e252698c8a1114018862324894966016805701014956029840ca48b236404052398932166290ec45b11e5407632086e7096240728fec63308ce23ca8fdc05125d123ce02688f2a3d718b480c51ab8c9a49628d0c07d234146661569198a33f01ec8c850218cb24082811c64d005a408a8ccc62d032145f624086a0a2cb0a54188502b80e6033a812c0732431408e11f8081240a06aa810c461248520363f8880d014d407695f841aa03300dc10691f0a02f019416e92b8a01b00fc21b8191233e48f2805c295077a0c42804c57d0a8d401e2fe9186a0070e548914ffda4da47ec8f04ff7a32a23443394ff58a120fda7f9c06d08d6021a7f8c03f0c463fc41fb8883110a1b6c46881ab04ce19ca7f8c44d1f7d3fb60aa816e9f8301140434fbf8c5e47c48a883f69f17488c3ef442b80e210aa7c3c071232122362318086895b00fc1fb81910a062232253c4a70b0212b27a3c65300d21b6c93581aa84631e3c27f871501d1019e03392b483ff3d1c11881cd046207240ff4f85876e0f7279ec847117d07fe79e900b03fe40a4259823102763f045d98529028240ac4758f8a9e7b40a40ff84b300c63fc42188645083647cc4678fbf1f0a3cf433b4f35852a0b2a139c32104e507fe11881c9046201bc81481ff1fda01bc3309169204d13762ab8bce83ff3efc7f88431205207fc80e91ab1f0e19dc46988a91e6a13727f7c1fd0c313fb68b290209fd314b43b14fbf838a08c27dec2ff02513eee28b840e83ff08c40379164811f1a7404781fe9f7319748fe4f8d8e7e1462443c627011200e410880a7110e0fd27c4c519021d3e1e80e87a320113e163d190109f07122c8f54f458b6617aa7a1c5e302dd3d062da87d29e77178c0ba4f358aae2eca791c06d24593b8e32f9168914f0194947481390da2062118cff1086208c423281df1ff23d1c81490051026409a118c231205922462d8851a9027018490e42319e8e40a47f8881303ca08c4453843100be3b8c7918fe91fde1bcc259864508362244454856d09b93c8e7f8843120521e5c3ce846f1e764014959884311264b84811927f026a3e22771c43108be3fe432387970f3a3cf477192b30db6233c7c64ee38c8e3ff4801900125b6198c92288cf05ae4aba453c4311e8e3c8c7fc42319e8e40a47f8881303ca3b8c11884311f7e3cd47f48fef096615b44534f35886240a43cb8f3502513cee0309025243a400a79ac2d72472409425992b68463020c218845f1e823cec79a87970f3a3d141188f429e833ee43cb879d1fee08c47fa4f3b8c8e01843cb879d1e76188479e867311a2233c44286db11024acc95c8f851e823eea79ec6f320093cee7de90190462405a771c1e508623b8c7a38f231fd23fbc37984b300c6191492a4f23a00e4012771c083010a10c422f8ee31e6a3cec79e86470c424b1479180dd234e0b5c19981ad021e140c0034ee39f0e3ee47f48ff31fda1bcc33b88d111a622144549289110213747718f830bc6469c19b92689f0f401c7c38ffca00f4acc37986db0cf13e1e32380610c42478496281ad119e0b5c36d92b31f76469c7c248139026076c09d901090273d1c7e18ff10862204c7fc917d00c240a47c3919925713e3696d901a9f0f210c44992e1204d204e0ed8ff1010610c422f8f8d1fd60184916900b0c8e401c7c3881311024b1433188830f221e7436d900d25721c3c16b878a9f1b3e340a0922d1f153e367c6814125ed3e360308141203618847c692f49fe712d48b4865f1fe53e3648882d7025603742178f8ca5ef48b47c152f58c421e8c0d652f381fe03a23cfc61f0f3e19d2944c03925114bc61db83dd06b20c32977c62b07ed403e08c811718dd3efe7df84b3201d3fc67f8920f1f8604645ca400b80160332971c04725bb18cc205517d8c8e) (ReplayFast.packedGroup 6 0x216446d8987019e345a4c3c23b04e1237e023814b1b0e1244603823b019e3422313cce51b2618a467f818f106a20e440788890c4e011c0288cd1027e3532313ccff0056165c0a38585095637fc2488c0717da0fd41fc862719a2010c0798d4c8c4f165c2c685850b2610e42258451014e386c7158e3d018a408469344f389120d741b7822d0b2e05240a385850296469402784ab09e637fc67f8d4d092208445f6819901e23032279c5850b2e052c0a491a5095612241ae836f045a1b940278045029605248d2802b033213cc1088627198a350c46f8da110ab08e4326805b04e221540d548df829605248d281bd027a376a313c211028e124431388db180e2fb460688df047222241fa83f901f234e465f81c108a2352a279c04f008a052c0a491a519d632ec66c862709e64f5467044f38472193402d81ab107a22147fa448986ba0dbc116814906ca052c24484f30306062c8d2926b00520fa44dc898704224f7467f8ceb19de33849ed82590dca08e467b89e703b21a4465d843913b5261e1f485850b2e12ac1b7814706ca33ec7238dfb1c2e32e412c8dad0472277c05189869973192c01c81bf0382333471c843900ba0204374928525b526e61ae836f045a13cc0a581490306342a279c48906ba0dbc116814906ca052c2798cb919ca26e412c81851a1724a401449b999ca052c9ec89b91c8e08ec0678d2493734f640a580d70292052c4dc818500520f9c9f14ce599ca4f5c67d4cb989e612241ae836f045a165c0a483650b0a052c25583e70052061412c85cf13724f646728cb919f5339610682111b1d26e64dc823b046e36c24dcc5970b1a16142c98d0b0472349a2e7c14b01ad13ce244835d06de08b42cb814906ca16140a58dcb19ca373c6bf85cf042612ac1f38029030a09646cd93d9047e035c687448986ba0dbc1168597029216140a584891b9633949358d7f0426173c25583e7005206143068d9b09e6063c6e088310ca601a436d81ab0466035c4de80cb1a1d173e6bf82130292052c4dc848f092237146de83e70052061430285cf081549ae6728dcb0b2e05242c2814b0306469401484ab1b7a12444a74cb999c2335c66e8237041e4f62244c48906ba0dbc11693e10292052c65c820f042233740c180290422052c0a4820f19ba46942c28597095633841b78365228a095c66b926b046e1abc4ef526b99c20dbc1ae83650b0a095c66b823722b627c265cc35d06de08b49f08489197216142cb84ab228a49aa9f2c3a7079526e60a4814b137226ec0144cf399e6123c2458cea99e733cc2488df4a4d70dbc0a483650296095c9ec93e3005226f493589b8a7c726fc4dd926b8196345c2488cd699730d741b7822d029605241f38029137a0d948a293cb27b2032c69744898292052c67d84890052060c6c7820d06ba0dbc11689248b9f119c23481e689e7461c22f845d03cd12261ae836f045a4f846d68cfb0d66052c1f383e91bf6385c01c865300d212246c7820d0c5e47c42798830891336b41f48e1700d2194c1f38dfb0072052c2448e3903b2333421c8081100613ce36d926d24d512266d683e91c2e01a432983e71bf600e465c836f028e0d9421b862127c6222444983f707ea4a2420d841d0b4a122427985cf108e228425f80c3046e095c4c380a313594f8e03486530296210c959926b835649ac69253e18292052c0c280291c9a4f742c2859707ce12ac10789bb1a060f9c9efc4911c114f761f483e727ba084449453dd8292051c6758cef19ba189c0de81bf038233a465d8cf70066114437786450ce6234444283f70a0604f40858cd8a7b733fc67d861d06ba0dbc1168ce502920d940a58ce104b208e49ec820f19ba060c8d2802919d60fa46778069086e43f29ecc149029626b44d58028a7af083c66e53d5808a013c65d8cd9027a06f467441638232058a3ebc5bb07321f5a9e9c0a302a1157e2af856117351d0e264859f014605449818742a7a3168488d87ce90f3219443c53cf8f8e4f3634d8598a797061c0c28256a793168c99353c78b961ef42d18846a78b13d428d53c385924ed29e0c3e707d6128a3a1c59f26f51cce39987430c314c361d7930c8cfb19f4210846e869702c40af421d8b1e16242a34217843a0d2c10b53bb84fa4eea9dfd09b1d5610e485653bd8b7a1cdc9dc53bb835e096a9b1c7bb26c54ee61cf87daa76f49fc2cc538b876a4e2a9c0c5c327014eb61bd826527594ed631c81a0a7671a3c3db53b187824ebe3b6825f8bbe1faa12dc25f06c6096a9d6c1f104314eae0d78312a7531b349d05363a6c61f3a9d3d25d04b14e9613586ab26ef132c9bb53a38bba4e861e087eca73f1ffc3f040e989fa03a29cec0a31e3d4e6e1c9915aa73315fc2a35397918e10b418753958d724e4e1da85d90fc5214e2ef91ca848b032c1228853097d4cee075933aa7070e1c9848729104624349c153918b561f3a9c7c7bd0eb20a3491187e0a66b099c99a538d8e2a037a9c5d0f102d1460e0619182a7131ce4166485190a209129c3c76f0fd5214641688508fbf1ae43ef530d8b964c329c2c1f104ce08629c1c6af0b561f429c0c39f22b523062d588c0a6ff0d4c10182b4a6fb1a3c0f6537b88f6125a9bcc7390fb54dde1d486b70baa23929a1c5d126854dd61d487e0a68f17549a3531b921a4c6a9b9c3850e52))) (q (q (ReplayFast.packedGroup 6 0x1a465f464f80d2193a66bc65300d21b6c90981aa99a300fc31791f0999b01d490c4cc1803a484265fc65323a932f607a80f315fd32ee0c1804b005132e611981aa87eb18841fa4c278ca62332612d1670f9d23660a4814b11b1308e32e86d6982b010c0854c119632028c5a94c0f86de0d740a3814b017202f40258228981b05240a5818500fa00a2125c24b01a5301e2ec816697db18743394be98b5e0e2c3e749e7a3b2278687b83ca93bf051c0b649b98bb24d7c87891da930f1db42a148dba2022ce246cc6030c0a00a2443c4b713c1215622f92be900f2e3c58280a3163d00b601680808b9f173c4038b1d04ce2e1a403c26504d22caa3f8c14702dd173e5a28b1704d62cda2cbd1e9014d161619a82ce89e721fc0d54489809e4f0a200c0a3162d0dae02e926884ab0144600419980b6020206bc05d083902960a48147009e042a04ec14319a5015e1f383e908e500ae32187970ce900166eb8e4d09120d741b7822d0b2e161406b80051a06084401580470956066402b84f3013a11b42318df9014a37c20ccc5930b0a011c021851b0b2e12ac681821103321244611836b04aa4b446a2436b828e03cc5f641998b26161402380430a360844279819919e6306c2b28c2283334b446f880a51bf204f637c84ea814b18a4377864508820662015c35d06de08b424480d7000a340c10880a5027a4b44663802b092213cc662862900a2063c8ca88d106d6332c3778645088219ca1b5c4870b0a164c8de88550a3900ae00280d709120d741b7822d1a0604f49688cc7042200ac12a84f3031e20d4407826f228a32f2137c089014d09562cb858507de10d42558c1a827b12240028d03014a165c2c2825507de1244255813c84ab10c42798cc50c52119c22d8ccb198e1bbc32281999fee063a09ec431091200141ae836f045a340c1089145197a201c09e40a584220d741b7822d0b2e1614052413d828e2fb46628051197e10040798c22814b12a4664848f164102766798b2080af084413740059a06035c244802b06ba0dbc1168005013a015c05280ed228a3482076c05d0dde187422286452489029602e83e1042200ac044813d033237e402980511b1a352c0bd818f106220d43f8880f01da02920ccc439100d04f6377861d088a191446c925880af00ac02b82111c261bbc0cc883d10ae09c4119825500a235142e78d1b25663694098813d0cc245e46b482ff1bbd09562cb8585095609bc6f841998c3a165c0a4858d0b0a164c0a58885232a063c6c591a51be2124422883f480af165c2c2865f230e10c422d84ab00ae4514108826f1a2d015e02b88071bf2066411b92e5240a49620ccc0571bf23684377861d24b2465c18a8d8711ae06f433b87a31bb50276002821109120d741b7822d0b2e16142548987091e33cc71380530dde40a40bd92af106220d442c82710466173c68f8057110d001610880d7091200ac1ae836f045a165c0a3858506d606640c5817b0c52406441888db04aa12a400283e100ba465c21c843f1bea38bc02882d31a920ac45f48c0d013a03b43f840058b2e16142548629203220d4407883102f60844015835d06de08b44dc8431000a221e015814716422bec493848f19e6027402887f101da3522002c00500ae029c2478886937318a480c8839062a20d44078211232e496400280a7091e33cc68f8e0f08ba4afa12ac1990c52406441c831501ae1224015814b232626e48cb925900ba016c68d82551b4926e62218e2291b718a480c8835101e1954108802b0c62236c05380050112465c21889870df21a543d684430286377c95f8d12930f08441ae836f045a165c2c284a91641236e314802b06ba0dbc116848f27be014446d843108ce11748cb805d1c1d236e247821110aa04fc6a448879a3e4afc7074855890e46f432a835d0df204b43d6873f239a221c6f682ab1aad066606b821109120d741b7822d0b2e05242c2814b10aa365c8d2804f0c6a06640eb84ab11b6261c2488ddb027a350a4c3c35d0b0a456c0a38bed181a03c4606836506d6350c69f8987184a1d2c18f870f061e30524c3c693089e306a46dc5850b2e12ac1ae81470b261f6c29088db181a2fb46138c230e5203e46a848db892233cc6ed8e031a861be41578887981e1a9c60848558382365a403c491110d189e8ca885689e713cc0298047198113ce66280451b0d09be2488b2081af0dbc1b280d7228a097206bc48906ba0dbc11684f319ca189c372826f01ae330440388551af9201e279826f01ae33041ae836f045a122431386e519ca00ac46d9179100e072c0a18d82900f00ac3728cc111b607b46c682ff1aba0164403808108a204c46c380511a69201e320861d0dca165c2c685850b26201c18a885911ae261c3398d09086211149218d8a91b718fc333865b1b12363402e861d088a491206bc8db06ba0dbc116848909e6189c67286e5031e20d442c89870296035c69748db84de0d741b7822d091213cc3138ce50056337465d862923e220c436d88db19c2237e02d91aa91b71b9466e8629005647c48ca88d111b633dc0e5814319d1236e32084590ce509be1ae836f045a1224279862719ca236c66e86290dca00ac0a391f1106a21642e78cd704764a9c13748db8b0a165c244804709560d741b7822d09e6189c3728ce50296237c0c7883511ba) (ReplayFast.packedGroup 6 0x51262de9448a89724043e743118bb20ed487a90ef06214e1e1df9386a8630b2c31c82ce85270a4c2fd522983e250c27ddc10524520b4414c8fbaa893041487d54478b561a9c3e84355905a0d5240bc3892639051641488170289511648c87e4a8871a343db5441850e50b2a1fc919105a34e210cd32d043150f61d483cca8771a343dc5439a2060f32a1bd10321fd50d62dc84a2a80703cca0154338cc61e1aa18c6bb10a150be3328786a85b0eec1ee542b8d1e1c22a05c8232815085e40f884b042d3e2e32a8f8a8f6319943d85429a2320f2aa13c1f504ea08a2a11c5a9284550962d4837d284703cc0a74fed872a0a0419e83dd03260cf414083951fd9508698f83dc8fbf0eac3ef541fa70205baa0ec3b904ee0f729e9c755022a4f4aa0dc6b327251fee1c591088f4b24543fd83250f491c6627d87670e5e1c62a0cc5df274148fe1da85d9247e4e4aa0bc4371d414fb61da93eca82b0cf41ee5413852a0c329fcc09927f150467478f9702623f22a07d0f527b54f0e1c585af2785503609a8e70a81724343e8540980da0492a03c67f0c313e2e32b87ee85b30b647c5501d8b7a4072a02c6570f0d500e1c591092637208c98d5401905a24646be53ff8ba60ed46a8811f247d0af615e8374a7fb218440c4f8b87560b7c11e8f8aa7f7242c1e88d5ca7f30f4468753f780da04aa9fac3b907b94fb60fa8257227a030c35993ed180d06760ce8d169fdb0d841b182cb1fda44529f9c4310ce94fc60f681e500de489a9f7c3c502e94fb68789392a7d7141c83e53e9815e089a9f3c11705dd48462de9210a7b717648ed475d8b56123c3e7466f8eba1d7c3f9866ea7230a549c8910d0f8a4f6a9f1c3a306420f2a9acc5b926b1482e905872aa7c30da416953df86fe1f329eec7810fdd1ce639c8da08fbf1d643ef53db852a44341de87c71f7d4f6632e878ea75b1d5435987e4a37f1b448df5373a75a0dec4249372a653175499444f380ca13ca9ebc6930f714f568f4891aa7a748fc6be43119afa0c440b253d18d1e1c029e2c189256d4dfe1d4937ea3074e4c8c18c06a7871f3c8988d0ea6cb15f49b253b986c20b2a9dbc7c703f20dd29c8c395033a1cf4166537f9202243417091e88eff02d43bf537390ee0f329b5c19d0e7a0b4299fc71b1b9d4cee87b8164a217052414b910aa66b16bc1c59335029d4cde080834aa66b44c487f532d9096207a993c3fb278905760ae80b5276d4c963a482ce81f703ec0808028a647175c8ed5311a2320f3297cc5b924254b961d3832d13c234e2914c39724514a5e2fe9296a5c70ff491d52c986d20d6c1b78feea58f0da41ad82cc98f3046463c471985321c6295ec76d258d4ade14b8028a04716e41fd90230a3121468ec83b110a11dfe2e0815e8ef31dfc3bc5283a4760034023916908e93fbe8928fef06e949ce03b8472a4db0f9c1f4846e8f1718042fe878a9f0f3e1c16948f580f223d2935c9e123b549a687b83c6a48b1c4c30c523b88ee11bc0389168a4270fec2515211820a057a902c6d10c311de63bc8618a3ff07e48be51e990020f2a28fd0ff01d61c6c28f47038d2209f438151d5874e059a8e1c39b016a08b28e0c11702c1459e08f91458ba60592882c39503260a0c99250238b1e128a80ec395020a02d40af500d8d4e4e427fac1051fe93ff613e8e2f0e013fd61fd851e9f7f186471e81b7061d3eee0cd86189f0f0da41174e47857a08ba71ec7690ee6186271cc19303d938be36386cb0c3138ae1d993349c37191c7fe4e178f7a470a179c43705e533ce3298cf299cb10f46724bed8c8e2fb2707c37f27a11d0e1c387429c070e049bf4dff8c5e40326fdc0612045161639f85849beb0ecc9b54d498b7a3522675c61f19d533a63168ce882c7174c0b14df18b7e12aa6efc5d92659375e1c193269b9f0e5499f4dcb807e3efa3dfc06124d91a663df86988527060414941f382fe07ca6e2c3871b1135f62ec8d7c9aa30ebc6a84d2187323482687c38b1a1d370603491fe9b7b169c9b94db1889e49ca01ec03d256d36b61bf91049a1318dc6844c0d87d230326d2c393269536862e193b89b3711ac971442d80fa10b26c9c053247536361da90f521de36326c7d36d23820f3a6c6c5d91afa05943aa81150a8d362e2cf84d70bc936262d693d29b0f16b495e93d29b0716b41e5911927a5040e081815e8b0b0a5408285849aff1764480890d21ea43bc4008167272608ec8d64d7d876a1f826b4c38b0b5e206c481814f267643fa6aec5a701e60e2c0a74d57835e48ba6a8c5d1262135362ee83bf0fd5352e2d984e50bd50b862ec90f521de059417087e09a9304146a2c73f0a39350e19683469a73174c08c81649a6b47043f04d25877a4be2690c7390fa9347e1b48359032608a268dc25904ba023499b4d17872a4c8c99f4d1386fe4c72687c5af02a11fa61e086cd0fd10d4e2eb87eb0fce0e84359932f02cd0d363b5928284830d4c1d183c705b20902179c64500661884179923d0ace157444783f685e700cc46888cf110a47cc1fb855101ad0bc6179834d05e1342e02d92e4895b22148ca84ac9a1301447dd4cff88d63e1a67dc06d234d33ce0339265202d32ee0a4814b197533be32f86d299d7190c3c9867499d30ac40c84ce580d24072670c00d230d337696481aa99b31b4c3b6932a997f)) (q (ReplayFast.packedGroup 6 0x153c567473387321ccc3ed55598b82128aaabc183030a07a2aa6c1832a99555620580130c314bce495826512490a5e14b92f2aaa70e9c1e6554fa336553aaa8c5a10b3e2eb2aa7c51b0592146226ec56d09b955360c281e2aa97206c6e255498922306a8b9d17302c9551e03980752825551659d82651641550e1bd837f1395550687a91daa56f0e5c0a39125256e0dd2a9fc89b0bc954f688183468abf157c5e28569172554ee30485fd0e9150e61bf943927bd54e6689837f223554de2e683a7264b17948b981669f1f50c49924e859d0a04fc7c755358ac62e4aa99c37b06fe2cbaa98c32516c908f61d8823ca9171cb4a45552f9b8a4464a29474f8c2a180c3a747378b761cda10bc0a30d56085c6e24d8981461aac6c4552d876234e2a95c81b1a1e02641154863a7ce0a34a818862a91f1c94a4751299bea44a4806423da1ea21844358161047a0baa426c6b90bb20a341d787bd04ce540c0f88913104e2132a94d1290f9d5446a4688b8909b21343f2951104850bd61ba82f504ad4e161c8938498f3045c63c5507875a541aa93c6390e9554967ba87a31eb953d619b833d0541033ea7a80cf0c31497619d81af24ba34929f4c39129d106560ca93e8aa4716f428d551d82663eba183c3072a395486007800d01a1491688992450b31033e6608023019d547e8e382a0aa3b038ca5cc71505414d361d6934c8eff0e6c3bf5491822e5242081c5bd073602bc08154b180f245daa2ec3af28b90a961de94b0840f0e0410382ad054a52e20a2c3af0bb2045c0a28164aa371dd409355198726533e1db94ceaa2f0e4c8e65515847e40d215bc379056d544e0278226aa230ba40b2550f8ece13ec2a1547fa8fe4a42a86c23505d523e633188f8aa1701148f75509a7b61d64a83c8292a0b21949f34c7d875a0ed463e550383e20e043fa53e7851a0c749f3543f876a50fc9a153d3863a0ada424c1cd0f6d0a9e1de81af076a17646ab93d3061d085642487f5054e0852a80c7750f6553fe3888750a9fb0e740894879837a089a176c28d0746526443c82eca9f70c6c93453cb8042006c9e554f9873a0dd2a7bc19703c9501e3439406a91f0e0ca47949ca9eb008400d80ce8127024c24254f38eda494aa78d2771bad53be18e82eea9db17fc3a5514ba296375aa49c37503160a2c1c180f12926375aa75c049021153a61dd94c0a9cf1c5c27e82a0a95f09dc1dc838f295d51c61da9470853b0a7418753ed84ea06bc1de93eca9cb09d40d783bd2279519e1d49466a5831edc96087b8a8a351440f154e38c1a184c36954e1803e004405c54df803e02e28c1d0f521de460aa6ec7290b4e03d489f54db871e530aa65c379299551762e8945ca9b30e1480654d7a93a44c46de51e9871647a2a6ac3272852375a8f4c913123635448f454d3830606140f254d18eea1edaa67c33907b9523e07c948e81670654059822aa99b0e3c14094bc81ef046c07b51099036375a154c90110320e0c88482a921fd52cea598874a9970ea4a63c32907954d3e3ac934ea8fb43d48778c072726030ca634df187ce0faca3e8df0a9931a4438454c78d6609829a7c3af063e0a342ec8d7d1bbe4e3c48a80c303de21949a78256a98b1c3c3c354c3877209eca60c34307b952fe1c987daa7bb0efc9ee54bd876e4e1619b83dca65b196430c47378e6e1f4a6c4d385265a3622410c28d10423622a5dc1af224d52a634981eaa74f0ef40d7827b066e52a441689191afa4e4c3aa86b3274d52a619b827b076a1764603816501860454910d2211a4952461d6886121ea0bac0b081a30186095a910c3691aad35461c594908407080c43547f9a952528a07bc3af0ec248846a840ef81de03dc3fc54b990e224343e554b7836a095aa5ac30504ad13de14e872d09ed52ce87a8c06a96343d4877831106d2460aa57c1f5225e244c4139182a95b18d411554ab833e163c8ef54a99046243488e54a78e761cb490254a58c621d42a51c5af1bad52868849011056243faa4fc73b0f7152761c185a901f2053aa4dc87729330e8c1e5512f903644ba8c1c3b52305525e0218108a2cf0eb48b354958bfa1d2a897d12f1a1d524e40e885f0565524640d890322120abc87f534d823e174c177934d02c94fd613f93f4a91f452c15b548d92160f446eb548b8e761862a05c5af0716502c687548980960124165548787524d1a902c6cf2409521608b8fc8a90700340855481a1e24f6aa3fc017001a02eaa3ec023002a02da170c3af05c22062a3dc5d9076a0592a3cc3b505c1301e1da8c06820f1014083916ca8ef16e4255858f0a4119e636d84310cf151d69258086a8e7492c8f75471879643dc9ed546f884211d2a36c1fb01564b0aa35c25904b607ec87c54698d66030c12d47b189ea067e1fd916c820304040cf82d08cf719ec3d85467a7aa1f8aa32c187030a0962a31d34d05d543ce9c983b50bb243ca666c25d199a09629e5c0d1279551860359218a8bf06cc12d545d8ec21f9293ac2950e7a1cbc7df522f8f8e49d2126c24d245d516e27a85b907f61462a0dd0ef28361ef41d690f521de301c17380c310d607bc12e545987720e341ee42e7875e17646be82e702c9515e1cc9378a34716e48d153378b820e5c99b545589fa1662172c2e50fe9514e1bd83cca8a31a4c043544f83060624166544d8e7e) (q (ReplayFast.packedGroup 6 0x10c4023840d0b72140c0ef81d9093e1a3c02c87a70f2210ec85e812f204e0ab4316883f106220dc36d88f10e5617c480b8fd9102214fc2f690fa902310ec85e881102823ea2408c431204e0ab4316883f232e011c2068503102120fe0c6820f2171204641888370db623c439585f1202e3c8c7ec45ed8862465c023840d204e17b42dc92370bd6127485c822b0de2083c61584cd186117b671a843b1c4514ee02c826f0862231c09d8fdb08aa33fc73c449f84de0f9c21880590d121eac3d3865706be1f143e38e5b1c6e186422a843b03060614a278cd51c4a36646dc92e7118e0ab43ba8d7b05ba27d2137c3e70d1e10c4344865723fa09bc810853b093e0d9c1af87c506e21f1c6988cd90c32395c0c18185045e36646dc82611c9e084c11f89aa893f09bc21888c700b2127c09d8d78893f10c4137849f04de10c432b8ce08a7747f402c843104de231c09d8ee0893f144434487a70cae1034205849f093248dc6d845118a764caa137d1fd0862016434487a711d6144402381d903be09bc7908f151dda3bfc78f8ef3055a18b4107818d10621b6c46491ef1dc109be34484310a22011c6cd848703b2077c02c88eb0bda40d47fc9047006e08340c78835101e09bc9658f4a8bdb14446cd848703b2077c023843100b217b409d883e8bdb47bc043806b25c2145409d8fc28a2b00dc106826f0a2a20442f6883920314b8609d8f38907f47bc7e445158f7e09bc407883e8a231a2402c84311ce20144206840b0a22145424c814319aa334c09d85991cf2179c29f82d50bc1496616b926e91d710c40e68e7100a2103420585110a2a12640a18cd519a604ec2cc8e790a7e23aa8cbd1970886115485951979d5e10ec7544e71828605047384845908a42cc2239098a09f0aac1568fb6a077113c84c4ff3827639e26e5c43508863a7a422c4110876574a097ccff20bd0166097843100b21eac4228051008e3e8474a84432106231c0988fd4908b10c44228e950886420c46395d4908b10c467f81d903be07348419011209e40ec21d8653210e47f48458f05031e20c436d87bf25963d72097c7ab00b204bc74a8cff210611ac02381cd207601a43298dcb1faa019c44a8845010e077c03581ab209e08dc7ae4dcb80b21eac0978e95008e3fca097c7ab025e57526d8d0fb084d04be02c87ab025e420c22e88c6919b1dd4092412f8f560174466812f2075233602c87ab0f4e423c34981c70d1e070482790110c5a00c48cb8f0523fa421c84586f1173104be02c87ab119a201440191950db647cc0978f0523fa421c9708f5d00e602347a3412fa41a149432987ab1b62413c3df926f1b8204bc7ae4db18f56074c845818f202123364668895241a149492c90871b9636c292cd20d0a4a4b846d8cf5d00e604fc9168fa0919b194c02e88451b623d74466904f24b2074c8085259806202026e5d1fd24b23c126d8c073108a04fc9378fa111170b5c8ba40598f5641f43d3908f1b963a546d8888b101600ccae7808100ba01648418fd50d26231aaeac1391fa94f5609f8fa09b971eac6e581df209d4836329920c9b97573c3d387ab27aa41f40ec90111b96083c84555cf8f5641f432b84312b9d574e85084352165574683e813b1fad454601f91509f370ac47cd53eb80e2464a9cfd31121c517461d485d1273e55aa9ead3eb211d4dd69ea9374ab9f10d42278e9525aa420aae6c5b10a31572e81f8435207916062c785810a3157262ed933cab8f161c2f555c59732134c5d455c3871a56041ee4d358b9634d2ae0c5b90a3156fe26c8b8eab7b40a486682ad210d520e00c9482a8430e3ca1055bbab76050c227907cab773a7c74a843502763aa44638e78ab730d8c1ee5151a2a20fe2931c5b324c617aaadbd027086a406a3eac3930fa956d62db815eab6716c487d4f87872a064c7c352778ff649dc0b255b19bae49dc69c54b3a9660d1aad7c26b28a556b61bf826b0d524d6ca2943c984d60f22ad5c393022555e62d1859d161655e42b68737162156a632c8426ab4f0ed49a155a586f2531aad1c0cb265d488e3de81f1244637d2ad0c383029d05a61da8168a8cb0a1438042f380ba0bca7fac73f1fe94ca61d993288b0b0e5c2c24ce9807633a29e4c38327914f161b7835d045920ee034883a9fe3191c7f84d1ba8ca346a9b1c37f26c54c561d79314a71f0ebc9c74d87870e361a612c5a118494e5e03d939681f70e5c07d93c505a5567e17d821cab2b0df4aca419d8c620672acec7750a8535fe1d28d7eab370b348fd82caab330e243e649a58b42168c4d25597870e0542acad42902a155ce3199572ab27206c6ae440f8c6e103aac8d1311181563e1d38d38ab1b01e491650ed9ad2343c1b490ecab17230458e5589802e003405b5173a2e61792ac3c3b51c2d56162b58557172954d62b59534ab07163c2c0851c9a6b34d42f2558186c20d5c166557f803e004405d557d81c2042aab7c1832add55ee1d48e16aaf316842d18b12a4230e5c90855778ad655da14bc4f9052d55de2b68b9a9b070e1c6c15575929e134c4a35573809a1032ab8c37d02a155be0c38228aadb16842ce8ac4aad70dfca1e5569916a1d8aab3c59f0b3a2e8aab2d54516f9558e319840caac343dca29555f875250e2aaec3b70772458aaadc59f0b3a29da557d55b0aaa1584557555b9576) (ReplayFast.packedGroup 6 0x9ce18788fa834b1e640df81d103aa2fac00386d511a6216436d804506e20d9c12b81a504e64acc69682df1a2909ce6cf82731b52118c8f742738de609ca0d2c1a510a91e661b68367037e0754187800103a22fac00386db0f8e0dc43e1879904ae2cd442a92b3047231b469448558f8e1f0c686823b18da36ca3ccc36d06ce06fc0ea830f03a22fac00386d511a2221436d83710f3206a44828259257e21542318da31b523e0c6d74c6d8cbe1b723ccc23306da0d9c0df81d5061e2412003c6db06ce0db46ce8dbb0c8e229c6b08cbf11a2221467c830f1baa0b7c90a926f035201846e18d111b7637543cc87c3000e36fc22f885518e637443608c6c800f000402292c5000e495c69e85031ba60b249154cf98db636ec65f88d1110a229c6b091f30f8e16541b9858b0b06060c67c8dc307d2198c46388f911fe118c31c8dbf1b8e37341f98dd299f336ec4538d610f863704937920d04660b5c292925f1ba2193c8da8d1097d707540e881bf03b2233c5f58dc91b3a36ec65fc6470f4649846e64c1d8dce370c32f8dd0983746d412b4beb83b206fc0ea88cf0daa39124a1c65d0db923fe3e387c503060f9c31d861887e71894283848b07e51e7e11986dc8dab1f1c2ca87c506e6162c2c181830daa0fa43cf863b11f2186431f865f17d623fc3d191bb1c911e7e3e387c30f3e367c6ee864725624b6c6f386df19dd1e7e1f487c70b2a1f141b9858b0b06060c3cf88f90c3218fc32f89431c02381c3cc91ba9287188495886750f32394a488ce49256237f23cfc6390f3e191c6d78db50dde49423cfc8ff0f3e392a36ac7c70f86250c60d8cf70daa08cc6f789111b46307496d865d25ad24467128dc11086224c90685251c1a01a43e1862125b6372c48886df0f223ee472e46d599ee1f0c36a8ddd197e4b6a67bc6450c8e369a36ac7c70f8633dc32e86d50dbe4b6c7064cf79cba1f0c3cc8677197f1b7c06a4c1d9b4e368c6db87991b95306e3e387c503060f9c31d86190c7e197460d88ff1b5d306e5f588ff21ba4a2c70c4beb9bd600ac30e8de49287250c6f08e1d0f4646ea4a1ce570c8a46ec37486730c3a1e8c6f2489d847232fa24bd1f30db64acc6d992a11b4d0dae310861f1c090bce92a84e1251d054e32987bf10fe3342076c4e50df202f478e80ed09ca02f473284e5017a139c36f92d306d6054c03592a305e622747898ef11e1a19143108496913b02f4179861d1e2a3bcc32284978ce6233c0358f47001e021a179c06b2546125a0c6c20f23e1054e1b584e725a6139405e815305e6063224bc441089a3c1a179d2d305e5063627280bd09ce131436f889d0c46250c32384970ce63b1c468820f232a06324a1c6231de23bbc10786451fee063244ec4e509ce1b7c44e8ef11d8e3ba424b919b0c423c3244ec6df0c3a22747778ec5092f018424b489d8c3a139c36f8645113a3b040228673119e47cc8f780671d7d227630e86df00c63bcc24bc23719b90dae27392d309ca02f40a986df037e0bcc78a8eed0c8a02f426286230ce623448ca818d041e3c7a0c6cc1b17d630740c691f119a211ec2d6838300764c1c24a42f388823c520a9c6fb1dfd03b627280bd0df63bfc1b584e50df21bec27384c5092e110c4a1807f017a2c7c5c88b8f160a11ec1c381e723360bcc2d684951e1a22740768823005e054a4a1c4e50df202f478e449789ca02f437c84e7092e250c32f92d1084e005c00685db238a116467c8cf7089e3c2c204840b246e3b5631b95b292871164788449786d601fc27280bd0df21bec27384c51286251c58f8b91171e2c1423d84970d5e2e742da915b1b4a1f4c1ab835b07322dec5a882651672079c36386cb04ae122439892bf1daa03e45c944978b5a125c44e88231b890dae27280bd09ce45ec78a84e50df61be405e86df1e3a1914222836b1df2187433988cf23e63b9406b852500ba0894033813f1dfa3b74767830100f2469a772c1431de90dae27384e50df61be405e8f1d088a1b7c1b58b1f171e40ec0de8ee901da1abc019802f173a3b9476685b523f61f4a81dc07f03da466c78f80ed00663c3a7fcc33f27e93a0e26b86a7184938d671a8bdf0d5e2ea271ac6ab0d522eb26e5c621086e48f26d8c6470ce933fe3d3923499bb191c66e4cd9874e0de414683c7047a21d2618c5d907664764360882d288930ae1b494b491d71ae470b483f874e17348e94811819648a2315c3890d5230922f8c5cd0b424c922f6c3990b6a4de229fc323293109be1dd87ea825f0164218812f04de14fc0e695cb118e04ec7e2453f825e10c43d595ba8a77372c81d8ea884df1eac02c812f04de10c4add813b02823f5c9678fa684df1e9c02c868f025e10c4227843504de231c4228ea9217a076431585072b6e00fc8cc883911120fe424fc48709d509be09787ab086209bc24f81d92b7509be3d3812f0f5609bc21a844f217a43349f58eb8893f016421a849f02763f6224fc79100b204bc3d5826f0a0e18ac227849f007e0ab48cc813b106220dc7ed8e790db623c481081df0e563ce47e485f10f7d127e218865725aa39fa137c431098a211446384472ba104be137812f093e10ec29d9197039a40fa29dccff08aa4684741449fa08607348d09196825f09bc21880590a76465c023812f027647bc7ed412f84de14ec8cb8d9b0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x162c2c18dc71c2238c447c865f1c6638b43c986e90ce100b661e8459005905f636f8273034e3892017c61d0c3e392a016cc3d0aa600bc0168e0d006619a2016c553039e30f40178dd902fa08d402d8553039e30f40178dd911ae0c5401688cf23564acc68582331c023464676808d07ea20246b38073007a3d1c6f943f59c021f1c3e189431c0d08d62a981cf187a00bc6ec817d11ae0c54019819882fb0dac02d91ab0c8e4ae416b8d0b0466338c33986750dbe1e4434c8ceb0e3a00cc1ef8d0b04d208d402d91ab0c8e4ae40be8199100a0c5444283f508fa49ea38ec7c50f86381c8968e008d331f0c06a8e5088fb1f043e187250e421c74459847d0d32244c3ef8c85067a31a2334c6210f8a1f0416186390ea2549c281879107ee451c6d8402f8aa6073c0178dd8858318ec3e287c105861d4428b813f1a7900be02d8c3d0c8e154c0eb91ab187632fc71686f30cd20b0c1608e511a9e187c0178673250a0662334c05b23564acc694863b07ce191c95c82d70f8e16541b9858b0b061f0c0c186691ca623e470e8803005a34047248bed119e47cc906811b1ae601cc677480390060c548f988d7241a19dc29287910f1119a602d91ab256634a447f87c50f821d5440486691ae601dc6778d01005a0c5446b8ceb0cee39443c8952699df016c0468e49234a2fb406e88d71a9e0c540178080997f30f461d8d0b04661f0c06a855303ae073c3844c3b80b646ac61e92b311fe342c1198647197e233c46b8315005a33bc32f865d187634747108cf1101202348158d6a987723fc61e86472566016c8d58cbf119e235c18a802d19de19748f992b905ae4834292864700ce04fc9408d771aaa30ec6964cefa3e618ec6948d01243a023470e8f4700ce01cc6b94cbf80b646ac47f8c3d0aa6075c6718cbf0cba392265fcce300b646ac47f8e490cbe32fa671c6ef17d932fe47f8d0b04661f0c33480d50dbe2fb47274c6d8582364a61ec55303ae391261dc073234d306e3e287c30f0a1e1c29282d70f312fae8e392ee91fb1d5c72e479f8bb24e2a3ccd29b24191b563e387c507d24cb231fc1431bdd154e6f78143000233521f9cc470d6e31120d3c7c70f8633ba0d2c61d0dc219c2003c6b71cad00060df81d103aa000421881a7000e069498083f2892f018470d43f386da0d9c1868431008a0dc43e2858b0f8616442a283f30f1e18ec205865d04b2125c2208dc31b4e35ac70e82dd0dd208e42298c3d1872384427285531875125e2208de0834b001c0d3800103aa06fc0ec81a50b1616442a6836d06ce0c3421883f3088249546f08da71ad6388424b82dd0a5a04cc63d8d470a2e1ed224bc7970f4637aa1f9c441089a37ca139c6e91cad069e0ec8e44834b000403884311f8100f63e387c318d9001e00084312a1500060ec8001000e00f470a4007800207645f586db03aa378c0df8dab03a237240038d6f23e61f0c03486531b8249bc90691ab0f7e08cc16b82730a4a497c71f403d800207645f586db03aa378c0df8dab03a237240038d6f0f8a1f0c01e8d23046e01843df81a7242a18fc16b88fd1c8100f60ec81bf03a207540008dc917d61b6c6f18dab000e35bc2178798800f1f1c3e18065202e0b748d5863f034e1e7c71f400197d61b6c0ea81d1037e1f1c1b387c306da001c36a88d1110a0004186803d0c8e4acc0d287c50b161f0c2c88d651a0e01ac24b8d7707e635ac2a280690f1e46ac32e8d7287e71f1c2ca83730b16160c0c183e90cc623e447f86391ace35c46ba83f31ada118c92144978b1616443aa82df2516151c0d48d6b04723b8c6b941a580ca405c40481ab2356379c6f58233128500f600081bf1abe075409d8d9e800306fc0e881d517d6001c36a88d1110a000431f8647007a33da000c1bf03a207545f580070db61f143e18001034a4acc0d592b904660b5c13984970cc623f62a0878e892f47cc36d91ab25720b5c0d58233256616543e2858b0b061f0c2c884970f1e19744828d26892f149420e89051a3909ce16b81d504e6241468a427397d61b6c90a89051a59069600081bf03a207545f5800723e606946d3841d0a4a125c13987c706e20d9c3e1865d10ab306c36e4497892e46d46864273837e369c5f591f3044a36da0d2c1bf03aa367c0e88beb000e1b544688885008a0d9c1b681a5061e00f413981411a7509ce0368cfb0842021a01ec1bf07d201143e387c50b0616440c188ff0c32368c31c819b1b6a00f469d80dd1f1106961f487c70b2a0dcc2c585830306198c46388f911fe118c31c8da31b5236bc1f98db4800306fc0e881d517d6001c36a88d1110a1b6c3e385950f8a0dcc2c585830f86060c00081a504e60fa4331854111f223fc3c7863905ae21546d192571b69215695981a9046623f468c92571a5509ce0d28001037e07440ea8beb000e1b5446888850db61f1c3e1827300d2215465f8ce30472250c70e4ce383520b5c4824cbf86e20d9c12c865d11fe37cc31083f70a06220492b8d47231a387a139c1bf03aa069400081d117d6001c36a88d1110a0dc41b3827304b2197447f8da307ea197447f8da31b4e018c686806d2432338c2488dae84e7369c03180d31a1906960df81d103aa2fac00386db034a09cc42a8da700c6343242ad2b300d23472139c36d06ce09ca0d2c1a50f330db41b381bf03aa) (ReplayFast.packedGroup 6 0xdfc9724d55871a35526b3c28d063e1d6c9a64d6586fe445a68fcd1f1b9d358688c814e940f1c843918a069abf42842488f1a9aab0a5419882ce9a9f0dfc9f14ac5876e0c3255ac68d0e11266e55a911306ba1f6c1f38e09028e0fb428c8507158a21144cd4ab587ce38340008d99007e0fa471283ed0a76001c28c92570a0e220c52c8ab523e615b42ab8abf241a36e49eb8693039211ca6a3c3eb07da396472d85989a7b25548ec892e8e871abc3a149118b8202d425540079a7a24440034d2d81963de2678d3931301001e0039381000e326e6d2816c953b16d447fc5dd0bd5001e00388ff152714ec4bd851f124523fe0a385b711fd23be13b914e84e72a4c46089d2800f25bc54e853b000e184430586d312aa253c4c08273099623ba54ec53b1936001e0038cf11c9a34b4139896e800f184430586d3153a138452e8a55000e29ba54ecd4f14e62a746a38aa89a9f184430586d307d200740118e251cae12dc0688d309a8f1a9c7274d3d8a76251a69dc5db0a852a063a887b8938f34ec54086af138d34ee35386a9137534b627089469a57176c2a24d29a0ba3ffc1098ef684db083413692f49a4f0ee48fb487f90fe47aa691c5b51a3b176c2f54cd1841e3342671c2131a39189e00e802301a109b6313826c8a77338c29d4d1d892226ea68cc20f0dca271a68ac44308b2113c8494d0d8bbe1662685c43508823a6a683c38d2859285e5628725142d34063018015183a53a41c681a08a770f9c1f4853a99f311347514cf187d60fb46784cf78b9a0eb48b948f38d1e09f438048458a3e45bc47983e919ee211421a8e2299ef23cc1f484351c4921161f483eb07ce0fb44228cf18bd2179c2cc48f387d20f9c47984c5108933be43f919899db1144a0b4ceb872a064c9f09114987730ec3fd4ce388622ab2644d5911b8930761c7828129d12ab600e8015010d2a6e0bf81810fe92a1e1c68ff894f709a48d648f98b5e21cc5f4451f953623e428f4987a7f62fa228fc51f12b524461f483e709ce1a44237451f9222147c4b448ef8d6e431a2e3c71b2669147e47785af0b8e261c28f8a9b07ce22fc40d8903183a1fec68790ff01d6026438d947712b5261e54d8987117e206c4818d0f09222fa24c3c8ef0b5e171e64485e48a3f23bc2d7851f150e17942e285c68a3f2a6c1f388bf183a147c53b45c787d20fb42f285c70b9629ec4c38a929537338c47788f30b5e0f9c5568ceb0a3e22fc54d896899d733ac4ad4a9b95361792675caad19c623bc47985af12d22a6c2f29593117d2ab647785af0b8a2ab42f288bf103635741f385c511de16bc55685e5117e147c4ad4aad91de23cc4b44a9b87d20fb42e385c90b962a6c4c38aac950f15b45434a978b922a5a671c97511de23cc2b6896891e7338c2f488f299c70f9c8504cbf81d61fea477c8ef128d2ae62e48aa294030ea41e548ef898a0f9c1f4846f0d2223bc26283e707d211bc2388cbf03c207644b484c5029a1f243018027002a1854488810b0e920b4464d8ab914ee535c5004cbf898a0f9c1f4869308dd326e2d993c0957325bc265895491df13141f388ef117e206c28f8ab91a1e02642538d5d14ed32262e48954956715b42ab8ad28aab2acc2aa8abe95730e2c40d89030eba343a477c5af098a0f9c1f4846f0ac62ae44778c6d0d1a30f62b68c3c98db31b453984d7153931b626484d1150130f654384c91545147e40d89030a3e1fea55cc4c507ce0fa4237856d157e1a3455c83cf152d30ee8988be8983b206c48187fb0a1a43fa488c3e707da16c4488851b17db1c6c075933492230f9c1f695cc91ff1f0c2ee911291f3141c284933491e70f9c7048e0d0bce444a477c3eb07ce50d2476c4e324d9203e3d6874a900b0b7c11c81a88ce7188c339480387121aa42d087ce8fbf011c462471d8a364d2428e418d8c520632358d15b270216d40b84699807e0fda334c5b5297d18fe33188ca8aa714ac6bd447d8716446c5f443f588be493a01ec233007900be92b9147005d0dae33086dc862b1a3493642c3895613b2160c7c50f861994180878684e725ec353894e814f029c35d86c11935029e64586b91911002647688ef0fe6203c00480a6846b1a5c37086b0805b0fa471240018002335401681bd0c7d069e3e287c30cca0c2c3c7402d805a36e20bec7c50f8650ca016c001005a3352017c79d23c100b661e8553005a20f4442817d046a30f401686db119e00bc2228553039e05f46ec8ce306d6069c6758e4a834f30f401686db119e00bc22286470ce61b7c91e879100b6154c0e7817d1bb243f467181a721ba197448841a78f8e1f0c3698c1b1ca505f62a981cf1bb2154c61e802d0db6233c017844502fa338c4718e4a82fb18ec3e287c1034d00be01686db119e20f44428c3d0c8e154c0e787c50f8205f4139863b005e069e16187510a2e04fc6ad402f91fe18ec1f38183005e069a0bec17d04e708d41b58273058200cc228856707ed0b063ce8e0484e711646d842358f8a1f0416186390ea2140c706862108a249ea0bec7c50f8208d401782c32a4e0b043c8817d08b219da11ac6470f8a1f0411a82c32a4e0b043c8817d0ce108d611a827308b6370a139c2350862116c6718e18846b18ec1b8835f0b06164492a88f30a3a08b463641a7834e115c33986f31839069e3e3859506e6)) (q (ReplayFast.packedGroup 6 0xe24460931d14ed009e4db8a6914c6205c52c40158e9e00b46e183ed004e001c4b480150bbe155200ac00712d20fb4ab6802d0e9e370c2e28057098a179445e90ef21ea0054131802704f617844f5896f088a274a0acc5e515722a5a00ac007004e0fb41c8805707d618541f38015067a0f741b08f8f02aa056416140158c0618543a48273002a068430590df20ea40c468c90da804f001c4b483ed2ada0e4402b84c5005a09cc1f483eb07ce258c3a785c11b8612ac2e284ef110e0ee40aa86270bca22f445f90ef120609ec666825b06d20d0c34981af08e6009c0df8755059635f450e48878e9e015c00383ed12d200b46e185c52ada1314491474f800e13b402b43ed910e4e040a3802d0b7a444c003896900ae1d0c2e284c507ce0fb42f288bf1206146438d874e928f0ed469c48878b7a0fac1f384ab02aa35c23c6c28706864df23a7c92912f61684acc45e192de18ac554881113e1009e1f48027003a04942a485e08aab15542b0854f15a5193e1d992228c230e4ca60460b939a2bbc5088729157d111600389691bea4c344d693a71365015e02b844500ae005401180b707d60f9caac444587ce129a18ac3872845015e003896900ae55d41f38315213a0fa4857844500ae18440e6860a8c230c541f3909d0c2240a43178273218e0fa48578445208201a432781df20c608e48d5883d232a406478b878d1eda096c443464f87ce0c5484e83e9215e015c3054611862a0fa485783e7213a111402b81d90c173ab421c8946888b0c5402b83e907ce42bc84e90c1086e251a18ac05704e60c5437f84450c210c5613983150e0a015c00389690c16180c4e386950726545c4b194c32ab6379429d80a713b50c5614389c703a60c548144611936e29443558a5c862b00541f380232702432405f8d5f13763c6a02bc057062a001c4b482730c220e4c3ea939b0afa16ec8e5874f0c9e23b61dc91528c9f253c4c0892912de24bc2e586ab1c5518464e390c880af0a1c3488056862b001c6db896880af09cc383402d800e25a429d802d00ae1844327831514e638a2327c7c12aea26dc5348a510d5e38a2308c02d0b064f0202bc5832782266a016c53b0f821f0c0038969098a00b432784ed07d60f9c2c184ab000e1844262896907da015c70488ed02aa173428d895b0b3a248a476c62706e20d9c139825d038a0982327c9b714d22a4c537402d8c4e0fa4139853b005a29546988a8d1c4900b613986110f8223b40168d311cae393c25b89be8c23189c32781c70c21193e29d827307d234c47128e570c9e36e2308c7c106be162c1b385830c06185430883dd067a203a559ce4f041e3762549c5cb0c562972546c4b71cad29ce00a8023017600043e083e7137e29cc8148df719c633d24ddc213137529ce264894e937f2aa453986af137d266e3e0858318da271c714499386e2380249fc0cb125d18464cd8d4684e709cc28fc00712d109ce3598a8d15f233c4139894f152624fa139c61115660ee44c98cf11c6e178c3f88af90b962a3428f86b31bce4e041c8874327ea179470391e504e50c5618a8c3c99e32a346db4aada4d2563a222caad08892be6559851f1301264e559851f13262602574c38d1ad9264e5468993098a1accac34acb841e3bb24c9c7432702264a50ecaf9143a36f45654a938b3e55ea308cab30a3e184430586dc8e9f0d0c19e874e951b2a4c5468ab32702147c35985cd15d216844bd4ae98bca22f48778cf0952734045494a8d87d60f9c2628da72ab22a4a50bd5292725281e1d395ae939b281c50b49c7938e2ba44e686ab1519382600a83eb07ce008c05b84aa9c0f009c30a94f499af335c4188cd09c0b0a0471c4e01800208a26f9c387042205426f8c00702dd36261c38d88957317942b08ab8956718443058ab30da509ce45e88bf21de240c9c9827315f137ae1c883dc9a4f09dc6934de79326561a6f2c00712d214ec5378a5d14a20ed426b8e169567001c4b4896307d20fb455985df0a86001c4b4896307d2009c00e83ed156615143c081249bc70dfc8064de186f20c9ca4c4dd5ab1e43dc9f24dbb871a36ea636c3eb07ce13142518c6c92c7371c49f83bb275e258a6e9c96f09a2255241fc5a306fa20fa6e4c5a106fe20fa676d5c509ae56fa222c3e907ce33b49df8437088a3a62676c3e907ce424467690ac8a3f147c6e3c3c51e7535d61e08d749b6b552c45f4d01a9fa37c24d1c4c90bc921164d1884515dd2a8e35984b893d72a8c8ec89ea8e8716842cf8a8c8a3f147c49f874312f624d62f1941e9247179445e90f51a791d0e6da8955126a253c1438c1d27d224a43a18922926b34042718dc7126a0e346e44d01803a0054043828706861a3c68081ec9b8f0fac1f394351b8d372e1c88dc9850e53a26e3c2a30f92180c01380150c2a1d44087895b01ea1ca47d64dc3828e17048894dbf876256c228fc51f1b6e1f0c49181470b82444c2ef89638aae258a6ddc33f07b9147e6db893f2b562554266851f12f536de6db894e9a0f0cc46834db7899225524c9c5a30b3e264a6dac56d12e936ce9dc83dc9b5f132c23d92fa9b571bf42774da9821214826d3c5bf2781368e19383ca9b3f0fac1f389109b2707c4428c0cb10a135de265937a9aeb1b3412e4d73a2064f926b8c3e707da548a6b7c39f02bd35b61988f849ad7) (ReplayFast.packedGroup 6 0xabc69b412d9bd20ab41588d4080cf00040338d8119ce084c6e640d78dc62fa2053c0870086057a033c001014e019c6c840a7841e083467e40678422337a01ec0a707e63102015c067005639140968e25007a110c0f08cd480cf00ac722803d01ae001c01e812d1c4a00ac722806703521f1c3e287c30332395c32a81dd1bb2069430c81a714d506a63d585291cb9069e29287c50f861e1447e8a5e834b19540008d990f8e18cc3438e0d19ae393a0ccc0070d66068c0158e45025a389401e87c706e21f141b387c303ba376412c8239113a276462386b7280e311206bc1cb1b71019e0158e45025a389401e80011b32072c0f08db919aa4834018889510160662015c12d1c4a0f8401e80011b3205ec2c587c30b22188c220802b1cae019c72e85430a521e5c64a8c9108320cec35b86bd0cde31ba033c02b1cae04b47128441007a1f0c03382c11b72035c3c482d70606154c3cc40d7825a38940158e570882191429281a52419019e22086450002366431187910f5219d472d88d1119e46548f98ce900ce4a846ad8d7b1a6203741818073107604ac6dc85250392035c66a402b825a38942208645007a1f142c587c30b2200ac6dc8661034e44ac18081c90f521e3c66a8e5b0a4a035c92d88e2834f001c3e287c7025a38940158db9240e19840c284410cd600f418c858b0f82164472e85430a521e5c6498c910f5e1cf438d948b0c6e31746468e0d0a0a142489f828d067631ba015c441000236643118069034e3974015925b0449069e03480011b32110432286230cba306c3c88db1035a233c16b91f3035106960008d991126235c33986e11c9d05f60389290825b05f472e858b06ce0db42c8812d1c1a06946bd85470a5a10b46dc831705d231bc226844f1c8a4b9c66a41a5825a05f472e81a5233e39120d2c0011b3238343218797089a4b148f08d5b11a2037425680490a3d04b60be81a50cce1964722812d034e116466a81ab808e47ba0d3c17d034a199c32c812d00f636e416f81ab19a904b672e8e450f2e36e42c5836706da16446bd8547062e14b41748c7b026a04b43d741a582fa39740008d990b1616440d38e450c46069401588cf0db60c2c6bd8547101210b46dc430b82fa39740d38e450002366431181a5005623448ca803d00f606ac66a803111860b7c6dc81c315650b7e0008d991cba3914311802b119e1b6c321805b027e4ae44458d5a835701ec95141a582fa39740d38e450f2e190c01e845919aa01c496892431cae393c69881a50392233c6dc86db047e01840d541a78f8e1f143198cc1230d05f6331817d25aa33520bec8c7027235ea096d1fb1ab500f66f7803d0286335201ecdef06e2162c1b3836d0b2214ec6ec803d00d601bc038806d1a62095c6dc8e251af60c3411b82dd0bc239742a68531187100f601e8db922f6001c0c280011b3237bc29d8dd906be0d9c1ee87c706e21f142c587c30b223894096817d034e150c332912b061618640e687910f7218dc7228e4f045238341078dff18260c6c60c41a79c4a04b40be8def034e39743cd8529109232420becdef027635ea096c007030a1f1c3e28441086a3914706865b0c66186201ecdef0a7600f46bd812d1c4a2324679883d232a180a096c0071af637bc16e836706da068c18687c70f8a04b40be866305be04bc3448a210c310b7e0d1800103c904b60d180010b1616442a3914103c900f60d180011bde14ec6ec836706da00f442088b5025a231c72e830f0f36194416f81e5000e1f1c3e291410cb214943b1870b1cb618c449b8618825b37bc29d8dd9007a210c449883d232a068c1b383711c4a15540968e5704b2180c95080d31a61180e0008d990876110421a8e371c8a38348fe8d05031e393a2f0c0010f8a1f0c61b93f1025e50122aac1a31bde162c1b3836d0b220c3c2a18cfb0282356a096c0690ca6068c3e3837106ce1f0c32e81a905ae04b43cc852510a904b632e843b088210d471b8e451c1a1be4097812c835319743e287c3225a1e3c292841d088204bc722403d807a3894329926f1b821efc16b8233120a34c201ec8c71cba194416f8805035200f472b453b8a76077c7228555089a4a8c706455583be391429d80710882389229dc53b0aaa077c72245559bde00046cc86230c8e1e8c33a88d1119e465436d91e3114e356c9678d7a8a7707146dc451f9c1a393c0008d9906e216541af85831a0a08bc25582132a9113b61938dd48297001c1de81f5052a4434885814b278a52240149547296d11160038cbb00090fae008924887cf4ca487891d8800f001c28f427390ea4f92003c5e3000e05d20acc3791b45008e2ee87e6803b0df45004015877e1fb2003c15912de0054003896904e600741f583e70046374c4aa80d1239e24bc49f86bb1ede13b44888df0805b0edc01643ed866246ba1f4c3b311d50b0e7a7951520e506861dc82772279056600a815904e61a3ca324159800e25a40ac81a102b20b0c0038969002a367c2e683e9117a43d400a8273003a008c06891cf1a790fa66db85e48587005400389690e86367c4d241a18ada21120acc007283d015e14394bc802b001c00a816e805b0cc48b24015802a009e2e1939a802b00541398027050e1c02013c0150d1e001c4b4801507da55b402b84c50a76056445f8903004e138c4ba892912f6))) (q (q (ReplayFast.packedGroup 6 0x1c33484a3139e26bc4e489b113861d6498695051229128e003812d12e21c6c33483b9076e0eec1ab84a30fb616ec29085cb0c9e1584502464f87021c944f189db1451148650c8725158d128e5708a2d13ca27dc5044007825a23f430b83bb076e18343c383b9000e276425183890e0a1aa486e8a1d141e2bc44f4828d0bb2193a251caf5142628c442689ec800f0eec1db83b90a420e842518923000e280436e89d30e0a21c450c872315e11c16517872313e91b76309860d09ca1b74382487187120ee44f0872313d207c443849e18ad2283a438c7bb07421c8c146887112364ca454f40078a42128c4f8871b0c2618343028617000e4c844f08af5142628c44f68ad5070217640f893150d822a924f0c6170c1a1e1c50886af21ba28745788a2f0ec22b3a290c9f10b7216c42de89d30a422bd45758a13146227b42e5838113b5148630b860d0f0e284435788c121ba242c50e83d11b8a267a251c9f10e36278427183fb138a129c2c7852102aa128a4f0c6170c1a1e1c50087bb071228442d586af21ba28745078a2f13d20a340f889e0943b1c8c50c875913e9284650889fc94032bd45758a13146227b44fbc3810bb2276e0f8938e938b138c90948cd822a2332096c9c50c0a185c09687c113b61d2c4e68e5a93b70d0c4ed49e190d6512a4edc12d06be0f724e2c12d06be50524dec33d29a504b60c38189025a0e4c4ed412d825a061c00d818907ae2802096c9f713c2288409689c491d71f8c37185e4825b272c1c889830b5e0e344d7818311d6272406889c3025a22fc1e789bc91d7272c1c686050c2e1e44475874b14392886a69838d1396181430b868f0e9623f450ec38d135e0e444c18183266a423c81880eb209d27864f089f694231c8c5414a0b94162b943558a8894171abc3548a7c94030dd40a38a01000927861c889e11402060c5058acb1dfe282e0c18213042240124fcc9f9042608448004a018026008405b49f99dd6083c77d49f7830e06244edc9db06e927c64f88aeb14261c9456044a3802600942dc83fb0946163c6d449f193e228143908a0e93c339344f0912493e31c8c3948aba93c30e441c689e093d752343e849e1923e25dc49885af291a2fa24edc013003600840a380b7000927665058ae30e462b924e9cadb14121c8c56e49cd92e225dc3918930938f0d0c9eb49bf864e44824ddc5b109ea43ec3d4854692f70c6c1a348d7877a4f2a3dad52b293504b6481881b070a3544a5040d192ea18140098187004a185c0c480d102d604243da875113760f6c1ec83d511ae0dd43e1812d143228145098989076a17644bd9277022a045c46689f4937703444dbc34313670614009801b03065144a6947b5804a004c068816b021225d449887b502d625dc4af891f0b5e56c41da83ad12fa1d0c49b49a58b5e56c2466c18503122b123dac5b10bb613d446685eb1366146a068c7b512ae26942ed918b127605b446685eb09ea051c2ed86130c1a06140c3801b030600844d989b70a3605540ab80d1230e10c42708463090a08bc2cc87c306ce538c13092f30512330c6738d111b3a37ec6e849b78c1a006c2739186919b176c00d8025267a233433a49b38c1a006c8ce45c781e2171a4d6c19f02aa477a276c37909d92696498893b12ea25dc1c284ed12bd266e14694dc8f6b266c00980250a06043c302861712ea1d4400d8931135a292439489a513663dfc09387750aca28dc19d86930f6926ce0c281150232290419d8522934b006c0128125134a287a4d6c977129f0e9c4a78dbc934b045c7bf499b81ea24c24c0c5b10bd525ee07980f5131125d69c08c9a92df13842f5496989ce17aa4b1c11528f5256e6f7912492ab0e0ca6a494f921a20040ac493f8bbe53ca497c31d064227da46bc013003600940a3892f0212235c092893f022e358c0a08d32927f009400d88d7024a004c0a3892f0212262c4fa80f11a7e04ec69948d786ca061400d80250312235a497c013004a06240c182cd05961cfc0854929828e1f041cf91249247297c4fc872314c9244643a85731e7d23f64e488eb935e1c8c4e548d7861a546c18748c9851a53ba461c4cb2671136626c8b9909a22e4226cc4d9099a2eda453cbd717b61d645b8489d9c6a2c8459586a7165d22566858e968173005c00680b891171dd492e488793c2059242ac5b107f645842c7851a909307f48be48458d5e202241ed0f723b120ee318915c902f1df43bb82c090174fdc00891ee90130dfc9ad83cc900b0ea40ac426f8bba09ba3cdc37d1ac2007212ac51d04aa14623ccc5df0fcd1e161bc85af29a91de61cc87da8edf568c8ec4763a852508a3a7c4cb11cd147e3038335052a18242fe851e8e871dbc6a6473380ee10a2398c68f0e0d1af68818d4e8ceb176c96c4007800e555207dc00701f519ce00387328cdf001c95b4627800e522a30cc00724e9185600392048c17001ca534603800e3eea2f0c0071fdd155600392c88aa7001c9c8454d800e1de229dc0071a350d36003834c8a3f001c7df4509800e38ba282c0071ff912b60038e3c8833001c8b843f3800e44e2185c007242d0c06003920685bf001c39842c1800e1862014c007005108961c68db2835b461c30384848353177c3b687e68013002439541a7866a46ba0d2c047081106661909470825b00040968d851b2a) (ReplayFast.packedGroup 6 0x21dc43e881b11363714a4e894b12ae23944a8860d0c0a004c00d80250212215447e495192ca55e41e7895093171f048928ded12bf260c4b5895f127609ec140892b124a27944a8495f863224a40c280130312060c1e28a1112be262c1cc82cd0e8a03044b8830d064624da4c1c92904c609f414382831276260c507831904c609f41438929050624ec4c18a0f002600940c481831422257c1cc82cd0e8a042a508c93b064e24c2507c93b12560e941e38a0990ea43d4502d1d912a1239647281768fb70dfc0cc45bf8b7e1f6a005c05f0112002a110c2210175280614d80e893fb195495a49f98d12527a4fbc5ab08f615ea048c09109364712097c7b3025e1ee24fac279224527ce270943482570044006812a93e30e24135953d0f9d24461d395af122256b24f6c37d10ea21dc87a881b194a04d40a742ed86f20bb230cc3350c31275613289d482fb118c0be461d8886342a11ac61d0469203e318880e93d30d8461549e584ce20424c5c3991315278e2d88d1c93c30e3ca0e43ed876e0fb24eec5b12641276e3188cfe82d317640b4455586c615524c9c35f1325276623192d293af00046cc42bf857e055c086421587020852103c213040d0b6611f82d885eb0ef417a415d828e0572120c34904810bb618d82ec8c330ef430c49d5874a4dca4e9c3ad2a11154e19a8552939f0edc9c249c9875a4f9a4e2c287298115561b885549387177c40b87ea93830eec9d749bd89f2146a4dbc1f52385128e1c7956e846f098c2518f79046e41224d9c18703121f0c1dd837493634a9c49d49ab8f8253e24d3c39b2add267e1e083748e0b1c149f2423b980e08ec9c94997872e4a9a2cbc34101a100de01b859723e1260e1bd837d1305262e0c48183271124561998914931316b4aca4985874e53ec8b346d984d21b649ca496386fa4e7a4afc18903064a72497c5b50bd5248e87a8962923b0b141a249159372287a47ec695010e555a472c5ed01a1235e2d08808907f134441f488f8d6e132c47245fb8e4e1c7c2fd484d8e362132438d3990bd5218e0c4818310430b345f682ca8f4b11f410895948ec717746a547498bba4ea2382c87521ea43bc09646bf86fe0ca46b988b68c5f17348ed45818b424f7a290d4370795080e1be8762825b301ca349392800f04b42908333126e2494003893b04061c6c2c089771a9e21d443b90f512061afcacc4581825a14841a0897104061d142b389568a43001c101812d0e0a14843a489708a43181430b87910e960d1449483bf077a25f449583e712a1080e2c0897104060e9c2c0812d000e1c14410834510c605d43d283a7063214846ea895e8a4324c449285bd030656cc99085db02aa055c43889770c5e1482438c147030e1f0449492372462567a431c203025a0c6443148218e0a080c0968319072e20841d3886392ae54e46d08976909b03acad948218312060c08282d28f4b0de41bd89ae8b0304b41a080d106760c64003893b124a24c449b817712ca0e8c1468da112ee168470794dd2b5a1abc4ab896b129616f42c0474981a205d22c0c1850026006c0c1868f03ce021c4e283fb0b011c16003816c8dbb139438446bf8ae6476a34cc3972b69193e2d094388c5f235c97945218e4627e46d6412d800e04b449d4203800e24ea096c9b3025a0cb44b8412d9366080c4b8954d29a6001c0c280130036060c043869108d61194096904b209a3fec819862f0ca601a42b3855d111e1a62101d54d0026006c95241798b8635ba096c93b124a09ac4b540bf925e02fa088c9b5064226c205fc9f5064e287a003c9b7025a0eec4be8007067a060c0968357000e062416580eb059a1c6c05f83a10c0a185c4de866b02221d2408285d902f22bac99a899e82f31d643d287e08223553400389bd030604b41ab818905960b3430b83bb076e18343c38013003600943a28125021605ac043846512ca152455740bf825a0edc49b4007800e04b41dd897c800f001c09683b9017e26dc09683b7074224dc3de8971126224943ac8862817f26ac1db83b913ae27543de801b004a049408b80bf104e51ea05fc3b70772275c18e828d07020e8442e87f51c060f4c7e34007825a0ee41db83bb074202fc00389cb15ea284c518864f13d9001e088812d07720edc1dd83a10f7617340038a19139e28d44f9838503e20a343fa882723b5001e09683b9000e27541db83b913ae006c0128125022e0c741e98fd4800f04442e680070f2204b41db83a102f2006c01282030fc24e4c38586490d7e24c439381250a42247445885572ad114860c28521206a0ba47e44521830a08e408b8fc489471acc161823b04723d2a101c12d076e520449b4111800e034409683b9076e0eec1d089c315c228b44f2864f141102fe38d80071b42004c010812d06ae1f6c2df80bf0b360094a8b811107720edc1dd83a10a42080c50c8a3513e62a3c4d38ac707020a340f89309014603e440c8cdb10d5080e01280130222080c4fa89fd1312028c251959684070e043de8203132e278c5148a7503e22082101c3810f7a060c10189d71446262c0f89309014603e440c930b1d99080e1c087bd03060a34327898513ba527407c80a310323b341018ece8c9f0a343de9503104e4f6a290c12d076e0eec4e789af136227044c1949d0947503c40c40078e3604b41db83bb0742)) (q (ReplayFast.packedGroup 6 0x12e449089272a962282475c39f269521f61f083e30bae46040b345a98b5225fa40bc14d02d916a643e8817092616d42f5858910fa17643de83e507c62534089839f07324be4490893312b252742d4881290fb124c2da88eb0bd6176c43e8960923f16b44098dc490fb17641da87bd023221f448a85ad0b4a24849de895891d7139c465c95312da17641f083e31195228e45194869197132c9b688a38d6e228a43ec55d12e5124e43e84e1129a21f427384e1098a25e424985d712a5124e465849290fb21f44758979123e16c42f585dd12fd247e3dd83e507c6247c4928ab1133a169c6ae881910da175c54c49258f760f941f185d30232154456489990b5e15744368915157a20641d687431249247e3dd85b702d617ac2e285dd15922b6452685a702320e9c48a48eb90fa23ac08c896091d717641da89790f7624542cd85af0b5617ac2c4891f11d64be44c848eb8bb251ec41488ad10fa25e43dd83b5122a16bc2d5859b0bd6161c2c4891f125624a44168919268605ac4d688eb147524ae4ce89ad14f124a61f283e10ec214ca475c4ed150a23ac4ff491f92f21eec2ec83b5122a169c4ac487d8bb617ac2db859b0afe278c4bc887d123e175c54a85671541247e3dd83e507c621b42bd8819105e476c49291dd123e266456487fb026a51ea48fc7bb07ca0f8c43688191aba159c4d0487d8bb625e43dd83e507c6247c43e886d0af6206441791db124a1dd42a3811528f62b246ae89a8924b26346ae8a2a923f176c4bc87bb23ba27049d7876d0742151c08a89150bae28f44ca8a95144e0c84101491587ca0f8c2bd882f02c923f608295b291d716147fa8a2491cb0dfc9f248cd865a54e2465c3e507c6232a437c5b312dd124e3dd83df07ca0f8c2d5886d112e124c3538a4502d621ba465c96d129a16ac353936291930dfc3dd83e507c621b443a890127ca1e849ef48a5a62e4d1a43ec5d70bb22aaa437c86f0b5e16ac4c8486f8f760f941f1886f0ffa254c431c3e107c612e435991d112da1adc4bf483f8d4e2fa241ec6a711f1205e270894c8e97175c06583e107c6131425d88a5105e4762397c1552a26043a36ac1f506b20a6c11489f5009600a2339c3bd035e0964382836906320a9a31fc28303264fc2314cdd727fa2322313c3e307ca211a30cc5b9266a43fc075890b27f246e230bc68d09c611da30ac31d06423152085c04929be042a1e4c2751a490676340819321d2067468b81f90e5e0442105c37b079108161a7820b040a4c440a8461384d620fa306c52d0a523f32305c1411cd1181643e889b10ea43bc1d485cb0b4223ac46b401b8d4e006a301cfcd0a523f4a2a9c55301e203d45fd455397e203cc62d42b18562154a2cbc70b0f2a3fa22a9d20b032115363118670800f001c4e1451f800e205a284c0070a3d052e003814a8a0b001c31f44ad800e1b5207dc00701f5128e00386728833001c92243f3800e189a1eac0070c310f0e003861486ef001c305434d800e180a16fc0070aa50b66003854c8583001c1a64273800e142211fc0070a09081e00384ac8313001c20c4187800e0fca0c2c0071195060e00382de8223001c1604029800e00a2032c06524e1004e2ed9168800f004c00381110026269a088c013000e4a9c251893a81a320f48d640bfa3b643dc87040b78d7634b2012c379130900861d195ac803716ac4044013816e09f400980b704f624ea009cdc7016e259405f827b016e0f043e180251276004c0c3801b00424a9c103866f01a224944b589770d52254205fc97d12ca02dc13a8025047e02dc11982630c2618340c280bf03b607742cb81110056275c6dc8e4f19aa3914218862900b6337437086d31cad044618c8111077a0d140c18915148d060e1de9543033224da088c9b1028e18143068617031217841bb8111030a061ca3e83b510ea514c49d4111830a061c4da947d04e502fe012823f1362051c30280b70c1a004c0c3801b0c2e06240c18021078604442f0866f02ae056c068874b017e3e8484790111e0a422c1588213135d02fe0c482a7017d04467278def0056162c4d885b7022225bc505411183120a9c088423f84f602de05b828111c9081e0a3839b2249033e2d88968816f0094309860d0c0a061430b80cf11ca0f6c1ea83d911fa25dc492892b0f760e241d880b71366255c892897d1b720b6411f8937119a48fa05bc7bb124a004c0c18021028e365c6f680b7123e340c4318207126123f66978d3122492396012826312ee24ec4958a0923590f0e1e1802504c623f449d954307420f3443a90f511c923f61e0897c878724ec49480252a860e8413183cd10ea1f740c283c321de43d42ec88fd02c924a601295430742098c1e6887521de43d43de818503060ef449489cb14621764a3c81651afa0b9c174886b1fd6082481c492984fa0e841318357124a252c4b586a91251255e1ea83d912b5252e0c4818305960b34431871b123e051c08289570b4e252caaf83a1243e25f24a8c6050c2e1d2c4e690da92970dfc1e68877120606240c185a71b7a344ca1c893112e21c6c1a08997059924a64988dad12e2034446b896491fb4d846be48e5940a24aa012c02507aa3cec4b285b506ae456a012c02507b624a40b6402592be260c4b58929123e098c009802113160f641ce83991276249405b8931068e) (q (ReplayFast.packedGroup 6 0x17cc2f785f5074e0f2caa988c900110d460b884950b9a135417785a307ca0f8c57b87bb0716204c2bd885b0c4e03ac411890b117e054487f85e501321d7438d850b098a2a449ac8ac882e318640b883510bbe13d42dd87c10fa6456c3a0835706ba001c9e687ec86a305c43eb85bb0c3212542e684d505de286c4558af30ad229b41a880eb264e2a449cd915b149a0e74194892113a10d4617784d50fae286c1c185bb092a168c1ef83e507c6053c40c881b10da21dc1a88e0b1ab2531c28b94bf149922ae26a81710a061f244ad44938c6e101a0b8c2ef029a124c0b8887d89aa125445589448c33125443e8619092a1cdc4a646198ada125226ac93d092a172c17785a307ca0f8c9e388bf0bca13142b6856b09aa25145308aa113462a1430c95ab15d913561da84d4914b1dd401644d5892a0bbc2d183e507c61ef42e5856b0ac624f49e388bf0bca216c48589130fc613544528a5714b6545c3718be914cd229626a88cb07ca0f8c24a82ef278e244c2e587e30b461ef42b189611046375c45f8557127a179442d890b12661b8c5f488a510fa545c56b48a585de12542d1855712c2208c6eb85631196135449988a50ad624a454a873f140524ce5668a0d14fe2adc39f945a89ab232c1f283e3092a0bbc9e389130b961f843aa85a30f7a15ac4b088231bae24f41e2885b121625b438d90ff12661352465c3e507c6125417793c71226172c3f087550b461ef42b5856312c2208c6eb893d10b6242c465896d0e3643fc4998a572a2e299a499c93d07ca0f8c24a82ef278e244c2e587e10eaa510c19f893292db125417785a30ad625844118dd7127a1ecc3d7833f0d1a27ea49ec93d092a0bbc1f283e3278e2584411887706fa0ea41e5814121c500261578df30011060e2dd81830fa5259e39f8d5492c30bbc24a85a307ca0f8c3de85cb0af50f861f08ae692b72b2439b8af692b31dc43b3811090270bbc1f283e3102525461be811f0ba6221a490c5ad01460e9caca431f851a0c7ca4742ef85de12520fbc1f903ee4bfa177c92105de158c4ac487d8ac6155c55840b18a3e001c3cc83c10cbe1b5a055c0ab016200a2396caa709a21cb443e86b3257a27ba177c95105de4ef44bc49538ada2bb24a8c56d12e525362ab8ad0928b158c2b68abc9157158c2ab8ac913822ac244fc6a913e119f619388e485df0bbc33e472d879e227c455467d8ada124c0ba897f12e6155c4e0896085df155c17785cb0b421eec1f283e3076a21b442388bd1226209c2f287e312a2301a177c56b0ac615b42e585a10f760f941f182ef1e7a1792177c95905de131427a8953099225cc4a2896d129a516c1fd89ad0e5a1cec33e897092a312d454c494b876e24e61c889c4926f170c27a8745020a1472494ca71152a516c529492795ae270452543e18bbe124c56f83e107c64ea40d48aa713de0e9c35985c90196130c8bf816691570f841f185c90971218e36481a885df13444a9424184820bba26aca39149e56ac533449592ce124e4a58863092a135452184930ab628e226ac4d502d625fc3ec897910c622ac4b0491f84ee2ba2455c26f0eaa174c3dd83e507c20f8c08c85331156211c2d7892089ab218c24a849309aa28e42ad8a4289ab247c431849302d6135248fc91f124e218c24989371252254452b493790c6124c4ad8a609253545c49485af12f124a63de886307ca0f8c2ec83b5108e209c69c8960924f1574431896090fb0ec443e491f892a24f247cd393096a301a431c495127a05ac4318937125224e449083df07c625dc47c86af124e25fca5783b5123d24e68ee8938925324dc4318921125225de6d28978926f218c24989369273124c49c8937926e251249cc96d0e9224e41d6891e92e31204088493b83d20f6c0f348638bb625347a2849310c624ec4ac4863898a176c6a589710ade218a4b8c4931289218e0b5892112e6254ca8b85d710c625c44bc48138ff616bc4094971909a22824b7cf8b0d291256249849512892136481881b0ff6213487f44958ade12524b5c5db24a525a614a82a6924b0cb447244d5933a156c4c7449589aa12542498945129a352c2ed855b12c1228e015859889ab25b4249894512e6254c26788a312fe1d0c49c83a3092625144a984cf07c20f8c48f85d709aa476c4bf882b0bba24924b2c5d9017d228e2ea84d587c20f8c451449589aa12544b6495f884e10a42fe800d0815255620589dc925b01ec8c34495892a17749d48493125925462b2855b156124b64a283a712a624b4263887c923f254c43e892c892b12544bf48738b5a255224ac7bd092a2544249936f0bb22514493891f277a21ca48fc3e507c6247c490449592a225fc2498945092a24de2638952892b24dc44b887512be0f141ef83e3092a02640b683a92422056449949378f7a257c1f283e3126d257e2d5897892b7156c2b78ad092af1024203800d200d25464ac894b892624ee2b28944926f176443648738ade25ca26ac4d510e625e447592a692634e04953487387be0f8c43944d5892613544a2492b899612e2452c7bd07ca0f8c2ea88a492530f7c1f1883c90fb032c43e49258ffa2a8c9d0487386fe16ac353887320191d2e2ed85b70bd518661fd86190b531c6c811449389260f841f185a9153a1314270894d12a6175c3a5892d27464d2c359839f073a) (ReplayFast.packedGroup 6 0x7cc5d282e721ea43bc09681af16de506c1ab811285cf206443a949d29962efc39b8bce840b03bc5e880cd16b2036c5c18b0d04c653f45d285ad040a2efc2dd9370840b03e4a4e879b10320c6418d8204819b03bc5e88b0d01b62e0c1318399019a2c9c0f98113174907ce1da8d831b8a028c0f98319103208161528b6e81df2c3406d8b8306fa098c2ec83b501de2c9c0fa80cd16b247a43f186b3040a44bc6a88357003a460c43a4205876a209c43b8c070796030c18d825d077a2dba077cb0d0b5e036c5c1837d04c60ed43de850b21ea43bc09681af16de4dfc1738be9040a21aa06dcb0d04c60f945e880ef161a2d641c183b9274e184406d40ef961a0f945e883930772098c077453b9e862f2a1f2c3b904c60e2ca578b2707ca2d64285941b16de1fe45e783390549142e2d78819120237cc5f443e58772098c1c680ef8ac20f7205fcbd3017e03bc29d83e50a1517be0fa827523850f964ae823316b22e0c2f78bcb0bb20ed41bc83cd10ea43bc3f186b321ea301c43b89030bea0f945d2900d0b562f3445b827927a22f3a2facb5917060de459388c1174a2ecc97584b5179a139413e90668bdf000c2ec83b506f20f3443a90ef0fc61f8432490f5180e193c46b86051b921c7c39385ee8a772f4c13d93a70a7517ce07e819e8a9f07d413b91c286bb2f3c45b890306b914ee5b7812929090a5e13f85a1077217640fa89b723062e9445e89a3176503be05f8b5917a617641da895d161a0e0c7a18bcb052e2e0c1e6887510ee43d4877881b28f6301c3f087e3293a017c3248bbf01de2f4429d85f3179914ee2ec83b521de1f8c359936f164e54bc5d281131092139437f835706b6060c32d947c81df000c1c183cd10ee206c2d794391012343c3fd8697011203bc2fd4297961a02fc5ac8bd30a762f4414b8bcf16b2274c2fc453ba95e2c9c2a785af077217641da827f01e21fe46eb9277179e206408b918316de0d6ca6742978726530a06dcbcf269e2dba05fcbd30bb20ed406d8147072e17d45e585b7017e2f443e085ed179e26e45b783bd052a44349178b2702d62e0c6a1832d06f621d4a599467110e43bc06186b3022a1f843aa9127036e128a05fc5d9076a05ac5c1956b06fe066443a887716de43d48778903077a0a54a3d87e10fc60c4408a87550d660c6405f8317179e06d4a9c8bbf24220a5c0558ba5118240345938bcd03ea09e4081853a8beb036c5e985e30bea2f440ba8739179e26e42fcd3a716dd17d62fa8bcd0bee2e0c302956a8bef15a459388031202240c87a82ef27b62dba2fac0030b4208cc2ec83b512ba1b7c2bd8b831b922024a1c956b0c4a21d487a90ef180e1f843f1870b0c9217be25a86c28af72a1c26e40db97a62c340668b27070e3d0c5e580db17a215ec5e685ef170617ce8738bb28bdf17b45e787d7177e26e4a118b6f10360bba2bdc0db17a20e640668b27076a0a4c089857a81b7033459382a312ba036c5c182930a9f2f3445c890121de4db45d94293871a2a1c2a793f481b7000c2d783870bb20ed43de9453101250e443a86ad0d4a081487a90ef10d651ec3f087e301b60b9c38686490525168e6da8d8a8af72e94a978b82817f0cd419f8b6f017e2e0a2b4c27728b2158619f854f86622f3c4dc8b6e85c3064ca1341f38b5a0ed44c482e12ae1022e119826b164e4fb45b7808b023b2d64066c193072a509a045c5d90f7a0e9c1bc828d28ce4f9444386b50d6e21d408e90f510d6301c04580cd102a07ca1f1c3e30a174e045e843e3874e0dfc1f18bcf0e862dbc08b8321092a221a1f1c3e316b20dfc1d3832d2a724f945df8877020a40744818ba50b5640343e68bcd0e36441226ac0d117650f8e1bf84d5179e0ca49f2887510ee43d442e890307c513561bf874316de0c6c9f2887521ea476c24ac5d717650f9687790f5073602d45d991d9290e2d044fa8bcc87c70e6c1c28723116e16ac5d280b50efe03ac5d982b923b2062c5a083e183ea08ba1efc35706210d765ac87f9161a21dca65856d17060d460b58bca85df209c4898d7d28f61d5408a802c82e30a14a67400986fa4f8a001c4950b9a0bbc2d183e507c600240b887bb071615ec42d8823121643fc3e7850b000621f451f417180120d440b8849505de168c56185610a9e2bb41ef8ad6801305c424a80090f760d744a9817115ae0d4424a82ef0b460f7e493872d07c10d762ab8494801312542ab82ef07c60f9424a85a30b9a216c48583df00121c6c87f857b100220bc1a8817115ae0d741be83a7079632941968115127e2bb21aec17105de0f8c1f284950b46173442d890b07be002438d90ff15ae13d431388bf06a2249c576856914ce067c1ae43df85de12542e685a307c60f942bd882306a205c4075881321c6155c2b6892715d9002617784950b4617341f183e50af620bc0b8800906fa0e0c1c58a4b142a35548ed8a3280130bbc24a85a30b9a0f8c1f2857b1046054404c95830c4e22fc2f284c510b6242c2818171236200245f4835d9516268c553400985de12542d185cd07c60f942bd882302a2189c45f85e502e2123c5458003147600241d68a251aaa4f244ff400985de12542d185cd07c60f942bd8823029e04d448a400385de0f8c1f284950b46173442d890b21fe189c45f85e50af6208c0a8848f029e20042fc85f70006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5861d38321022e0584415882921ea213c43288750481184e2ea94668c0b18942fcc72b11e217e2102c7c52365002e102840c8007000c00545fb800622ca2fcc003116117de00187f28beb000c3fb45f189ce23fa2ddd589252116a614291d686b309ec19b94bd06b2355a2c0c6ef1c8515ee2eb84dc8ad30e3c14294bc82e30e3c0b84561850a50b22a7cccd10f114ee2738ab489bb0eb408b80f324ed13562d984e111fd1256237866324750f961fd861687c709e44db40db84ee036a1e7c33d1c090e76140942086bb0c8493543518b521f32176c2951ad102fe19880be85cf0d0c7ea402d805a56341f642db8ed6008a157c82710521fd4432950c854f175c15342a98d1e18fc3db42a78d76032c8ec917f11850a5e2e584c9052711ec8ec80cb0d824cba10ad50723b508160088500823b0e540c98295104103be1d4837b2652099487240db867e5162064c4d10c55022e045938101de022c1ce934b0a75022e24a8bd101de022c1028bcb01920f8c0b58b82819303bc58680db17060e9c1498bcd042a2d0408e808b07824ba45d98755019104761c5882721ea206c48188750ff6343c87f83cd07960abc04c826320062d62064c0ef03ea022c1e083a7071608044ae816702ca030c06380c9019a21dc1e6826304ae0f240d18b6f05da047210ac26909a9036e58680ef01160e3c10a8b4104ee44bc41380db23b62f3c5b787f915d22d6210ac2151619036e3a180da85272c340458749168208562d780ef17664764413881b12061fec6878dd721fe03ac04c8b590e363e1a102c20517a1031602f80c5019b206c48180cc840b1684077808b1e860e6c1028b4103ea2ecc10a8b83074e0dfc1498bcd09a23a0c8e98ba504c6470a149c1f507821b3413c8ccd13e9085604583c101de0e6c0a387c303ea0dd41458bb30b4209dc4f08319042a2f341e788bd117e52444818b6f221a533c5ac88b7179d08561e087c306ea1fa46ba82970e2a48c4a8f4205842a16841498b8317660dfc1d885a123b2032c41390f52a6e240c43a8205099a16041e58bcf172a1c6c18c93d6852703bc1428bb323b243d445e84dd2b0a179434684c50e1108565e68bb302e70ec426880cb0be103be077817317a20e7c153934b179505ce3dd8b2702e62e0c1bd83a701de022c1538bcb0b6e0a4c5e6826b2b5e1aa4ad6887710f6169c48188e9177e1f2c10a8b410bba4e8c35986f5098a17aa10ac1f113aa085404c921116b10a4e1538bcb02e62e0c593808b0e920a4c5a042a782e63cea102c87512020f2c3d0858082e7022c0b987d9179603bc1c8856309ba47345df417381de05ac5e585cd02e62f345938bd10d520e2461284d1176505ce077839101162ecc2eb817317a21f64ad58da117962e942cf89a3117a43d48ec8b4127ea1fa43d484dc82e7022c077817316821d245e5820509b90a5e3a4857b179505ce5938bb30bae03bc8ec882721ea240c45e816b11822f2c5d285630b4217945df95992b0a13142d440ef892a0a5c5c183a701de2c34593808b12ba05cc5e695af10ea21dc87a881b02ce05941538b4105522f2c9a593a307321b3c3688b59293a060c5df42a980060e9cad78877103609acabc861312c6565c06c809f00150a9e5938173179a27945d94173852e2e0c593808b17660a9c5a0874902e50a9e1d382652ac2476214bc0ef161a2c9c04587d917961734abc87d9179656ac5d28bb31b8a45644d140ef961a2c9c5e880ef170612542d783a72b5a2f34045829316821d245e5829713da514a14bc5af074e56b45e6808b05262d0436687bb070e098c28590f502ce05940618d75277607bc5b7886b05b61e92149c26509a903be5868b2717a216bc24a80ef16b20a4ca888bcc85272f4458680ef16b2535c5df8c89174a022c5d9829716824ea42c382930b5e206448087fb2b3203ac38d92aa852f1eec1d891d9104e43d4154950285272ecc87a91d9052d03be5868c89174a022c0778293179a22e4354890b27860f4404c87fb01d60a9c5e591d10d662ecc8878315099e2efc42a8b94854f22e4485889b0b5e0f3c5d94293961a022c5d98293052f2d043a4816e85270e343dd838704660ec40f891d90196034c4138f4f0fea0f6c1458d6881df022c131850b21ea03ba0a8c33d11d903be68380dba3b62dba045cbd301162d041f38bb2819b000c1c585af0ff6054480680d9006a203205fc38d052a35a4177408b97a602fc04593810199022e5e980bf019a098c5e8808b164e0e240778b5901b62f341358b8307220ee49d38b6f269e530c5e740db964e03bc5ac8389019a098c2ec82931706036c5e78329025a1c140d78b6e81b70e2413180db0bb20ed419d8673054e1acc1b487e31a4a2464061882d180d0a4e5ac816b179616841ae8205877224e2077c0cd01de2f341358b830bee0d42077c5d905262e0c0778bcf025a2dbc0f9c29506660a9a077c29317060e241a0896901b5022e5e88bd3017e033413180ef16b20e140f98bcd040a2e0c9f6808b06362dba102c1f50772460c480900d0a9e2e920f9cbd117a602fc0778b59070a03340f98b8327da036a0f9c29706a103be2ec8569170603bc5e7812d27da2dba096c37f261e1ffc29f40ef8ad22e0c1bf80cd028e0b7c06dc19916dd03361318b0d01b62e0c1be80ef17a203345ac8205164e) (ReplayFast.packedGroup 6 0x198611c82f08b53371458b455f8d822cea222c7190e7a0442116c1d50c7906860f28fc103d502b62f18f3b015a09dc0d081f5238605ba0d0c22d015a068449f8f3b04ee0e3c1dc83dd0bc61114061816f004e157a222c38f1342349a116c0ad29b63cea0d0cf3b015a09dc1c794bd1e7602b411680c30bc61fc4a6d838f077207d48e381a110f626ac2af422d9e7602b42f187f11fda349c8e7866104ee0e3c1dc83dd03ea25740de83e1088a1b4c3e185df0fd621ec0ae822c836b07d40da455faaa226a41da893310190f4e60793c487432bf41f38b08850b2ccc1f38b54815b3cec05683d3050a178c1d08ae909d2157c27a87c30bbe472c0b7815d242113a6a26816e87433cec05683d309ea0a141c785e3074213a4a5e855e89d30a143e185df2396267c0b7819702ba08aa1f4cb4b01962ef21d0cf3b015a13a42d483e9138217341c78285299e27141a1914907421d544938b63042a2de2274c5e302de3cec05685e3050a0e3c4e28363238613a449e455f8abe26a41f38b6b13722ee24d8c56d109126a62b68be492c72f9c5bb89b917c5249e1428ab5288613143aa8d34911b19642a143d387a61d743ffc5630ffd02de05b8b4a90fb158c59f4849968e032c5dc43d39e760a5e4e0876a846f2d1c8ec8bb882e72ee45d88b6b16120c7c5aa40b7a3b22ef2056c0d30bc605bc2f18f3b1fda0a5c0b9838f050252f41e980d5016e53f43bf876b01fa516c08183fb015a108c041847313b6157c2a48079046d157e59a8b4713722d2a05bc0d509ae02da1e9c147071e1f0c2ef83bb0fd61fb43be884909fa21f214bc1731e760e3c14094bd1382258c49383e909ae0a5a0b9c3d329fa15ac0b943d399da3cec1c7828107a60f741dd89b087a7178c3f889a919da3cec140838f07a605bc2af84f50b7a22344d8c0d5016f0a5c2cf8ba9167602dc5d0488d8bbe1fac3f6899d24fe22324d4cced1e76270414b83e9aace545caa84297936226a41f48bb7052e2ea2074c0af02aa03a20b9cb9916722e440b98b9c8ef71dec14e49b1968a26be59e8d8f169526a65f08bbd054e2eba4d3d19b045121f60ae887c934306f4a1341a193c20cf41c78277297a0ee4a5c825f034108b619e827703ea0e3ca5c94e10459267e362854e8c9f1aec65a42c38c9e3f5211bc237058521263f588490fd9265e19e95b92229256e6558c4d0d8232d217cc77b0f060be236ac9970a9113ce83390cb1fb63c6c862904320524abc320823909e5107e329841e8a9f0eec003444583f208a2156c2ad1f3506d60da86d5088a0dd20d0c3b904ee07d41c782a1226a153c0d0404b84ee07d41c7804a85f30be44ad499d8f8634324cdc5df27b926663009136932f13ec3c3499589ea265c4ca8086932f011c021851a90fb21f436b499580da01c499e4991837215124c7c57f0afa1ed49808544931b02bc0aa898b82422802461c1eb1186078a4bfd24b017225fa4c4c19703cd012e477804b045126164bc85469307543c088497fa9be04924bece7127aa3a524bcd19f0a8501d603a806b03d5182e74281430c1525de832897321821ba486349738dca1bbc86149718292463a4b6c0b9252125a693c8a8092c70d0c8a493d70d264fc431c895892c315fc3da93310a85148e38894a4824706d4091852292bb1644a738374812f00a4057809692b74edc08842238d0e088a4a9c28d01e24f4a4a6c459089a3a62154c34105511e661f9879886a711ec0658352928b13d47c6493f8bbe4ea249ec283285524e61d183a5166924ce40484c9125315b45dc492781aa47fa490cbaf09922ef2368c7470da1245627a854300f6494a3ccc76d0f5e1a343cc48f18cb2152246bc7212871232ea2d8bed0f6123265a884cd16a91e6627a85df0eda24fc3cc91110a851bd63b886f4918718d434a404b8096486a3d2d2010f4922de45b8bc88f4b1e945e248b7962a2d8ca6b8be691670dfc1be8b128d9b0524a2a40ad8d9a02b401448b1997a2c2c0788b5689af135c26884c91751135e5db84d7174122ae59b91d916fd2236611887d83f208b243dc7c303ea267a43cc3a72b49216e196953090931ddc3e1884905424edc28f4855975a353c5b448498bfa18042ff82a123cd204e0399174901b173499240938d36024a30ac8130c2a2034635482198461fb2409c6151025205609181210051204e196832718a520361958c50901315b45d547ff97620f9c59f47f79a9e2de23f9cb4907ce2eea3f4c15916991f4e27e815c8f6b15fc80447a597c61ca45af476b8ac615b45e247658ac62ec23aec5631791185619286148e830da47234739852a0c5a366c6cd00511cb63c1877b19811cae24181888c47188c67247278f5e0b143db42bd80020af238fceaf027e3eba389cfd502723a52386c4fb0a8d1c160d685988deb13d41f989590da3100cae046cd86164b0a0cac1f504ea0652361c01f09fa4bfa0cac39b032902be05480ae8d6b01c444646ad83ea09e411346a5884611c2339c31d1335006600c800d021d196e7d78141210d193e0988fa08a1b3c64784850d1dad192627083fb08e118fe0da9126815f02bc01445f38eca0f0a27cc4f90be5189e38980e50a01189619187b48c330dfc6a893e48bf702e490c45f58bea17ea30bc5a10bca455c4604241903643b2111c28329ed087e10f822306e9)) (q (ReplayFast.packedGroup 6 0xe8458a44d390fa13bc3b5833f0b72134ca9a45b9aa6a1d74a2183e70eaa2dac08b924089df02b42f189c10bbe472c4cf85b90ed50a5e2f1816f052e13bca26875d07ce1d92277c0d501a602b42f1876b020a1ec426c84ef1ee6432c065873c852f02b42f1816f0fe2177c3e1829709ea468c9088105093a45b22dcc5b90e8e100c8af810502dd26468b1899094af0cd4a684169a652244c48b8919109e20b40b44a5597760f9c5f34a5381962eea528c7190eda218c0d486c5088a0444341c6830f5d293e8ec8827103637cc6c94a4d9692545c59f487d966629041ea85e310fa05ba525c141027649da43ed44d10f929263ba93b2948f27041ea4a458aae270a521c38d067a5102520c56d168d28fe1318d1e8e2f1824a4a45278ffa149a150c71705411c863908bf4858739c416146858d0a4b8a51ec33d059d28ee21787b68eb71d6c5bc47618eae1d845ba463d892a1eba293c5270971066e0cd863c8c9f193c65644f78ed213da51cc3a71559284e1d89340819b4764413881b294503161d391ad10ea21dc87a8167018a0592063c3a70b5e56b202fc0c700be03324a6ca39129a284a51cc44708a6115474d4a379d5611047504a3580a2102a44fc5ab113d28ce941840e946301ec0934a2fa53e4a5c3a84a2d945a05040a18e6e945b3e7c09f8e92825704ac6004a2ba9e24f6a0b4c3b50f7a07c436080cb0fea05a4123423b9226209c11d499d8cbe461a149c5d905251e6e27a899c84ab13d412a40d9a3b60854413879501b115de08c923e81b3217416340a182ca43d443a95ae803b21d42bb9540800717641be83a90f7a0074a3388770d6e2a6c2ec837d0b5a0ea400e9595110e1e6c43a80a101b243d400181669453132c9aa418187161ca4a4e9131288d05fe0bf818110d5289e35b8a1685c70e649a5416985c605a2122c4cb0bae09121aac35523b128962ec87bd117e3632511c5b10a3927de4fb916694434cfc3e642d985b2353250fc4e729912876a9092ca8e671ccc21342db8d920b6a422c5ab1089286e2d686ab014637149818d7694330b643f74a1582160892509d09b089e3aaa399c7330cbd225668a88948cbf197c8bd825a942341f4782848d210d283e18c88e4908b09941d28844941b1c8c1948520941704543c0896a94131c6c47e4a05828e0e6c43d4a038eda008a316c77528f617d608a896a8a170e5428542b18c5a0ac220bc41717e603d45fe441781e203cc6324415882a105c2fa4a01923220b44a349ff81d6259a176c33505d90f1e1938379078d15861c7856093f70d6c1ee49f7905a2464a2e49f38e7e1ee24f8c26917bd27be199941293db375c5b049db86623cd24d8c02702dd24865858dc51649230608c8fda90972d3c1958b888a17064c1f04509815a0f562ab808a86e7230458942bd8eb63f9a091c8750a16514a090c2df06e6212a080c775077a051c1cb83350a120a5438c8921024648bc088812107aa50c40808029059a07ec15e48098d6e48fa1aec3a706b902b62f180ad02e90ecea118ba2815b3d0c1c883b3298602b440442198d5609ac10c48bf89e221b240fc37b06f22c621a7c6b3133508661bd952f069e086230bc27d0d96517a2d1d1b7299d02b645f83b30bc602b40ba85df13824ea42b68c9e8b3f27040ba40ad917e178c0ba85cd0b3e179445e90f523b6177c1d993a9103e02b42d186171356009c8ee8b00935747745bb40ad815a477458d481fa3ba207a499c3a92b5d22fe45f8f430766178c49981749347562c5c549338722530a45fc9330bc622fc0ba4963877a482245fcf43117a43d42e691db004e0ecc45f8903015a258c9d389da926717344d18928836b00040da4921866a402a425c3350295207e45e90f523b62dca2e4c117075a26ca122c26703e20ec423d86bb0489135e5978b1b163219cc59244c98d5e32da10ccdc50146086210dc3890d5e1eec6e280a31032207ca05886b1096086a1d9c3b316763cec26b84c88b370f6c7ae44d78b364e6caa844d38eea26c2264c3b31e76134c264892113822022269c3e7174113262e683b1101a179406588bd194243d48ed89aa87670ecc26b85c9076624d426984c917762ef4460890123ba43d43178b6a89a7172c2e483b30992134c49a8f3b17762e444608901126643d487791db1afa2dac3aa89b18672510a2e4c3b3099202b459143b3815a24d41d98b49162e185c2e48b3c876724d44d88f3b138202b41d98be71662173430b43b3815a167c2e583b31c2e1b0459186171775258e4b188c11635276e5f388c1166126c62cf83b113622032161c2c31d291a7e34f8484932326442a145a98b522bf24ebcb091b8a2c8a200c40115f9275658a80a31661274635b8b448d3f1a7c1ba45c3a736170c7a140978616025a4a8c3ad12a106761a0819c93771eec4fb49a38b3e268a4b9c5db1375254e3788972858f0e0c4a942bd858e0af23a0c3950e8103262e480c8939b0dec97549cb87f627ca182c3052961270e056808a9077117c97643c983ea0f223d3c7a7107514261de8508936f0c6c66c452186fa1482443c3a7110d26d62268ff082970e540a5402f889a00ba3ccc799035126ce07892768f33218c36287989357477463a495d81b2000a120c395048124fe1d2826528a5079634781e4924f30cc3538c348e7b2edc59e86b91779) (ReplayFast.packedGroup 6 0x31f23adc0ad16e11cae0568b4289b702b426d46a5815a2f5231fc0ad170918be0568ba689bf02b426f4571815a15c2315c0ad18e117d60568bc08be702b463f45e5815a2d6a2f1c0ad165117360568bb48b9702b45eb45c3815a2f6a2d0c0ad193116760568c96869302b45cb42f9815a317a102c3b50bb2213448988271afa05943aa85f4836b17641d38321022e06648ed834928c502361c5838515fd01d6035927280e709d4039912307360e3c0b64073879202342ce8147073601cc45d81b480e71674102807506760f2490c807300d605541614205877a0e6c0fa8147040a539445d83c280eb0f2481281af077a27bc13a859d139e01d404582f909da0f2406193ed190a320c64094d9104a058a17cc76f27da31a46b58c6680eb16741cd81f5028e06541e4808d04ea539440a924d131a01ac899822900ea075c161407580ee01d417c85488b3b17ec1e445798f02298a2b6c77d237d15ae1fd87b101ba45d4a0486a48aab09cc2aa825c8ac720b42ec94448aaf1f143e381108a1304e47e444cd899a13661e092e8899b17cc9d1405f80be05921ead40128f50c2e213932b0cb21eda113c39b061602bc113438193e22d221a8c4110a890c362d395ac852f09d4a54427f815a2f62133c7610eb5090e0568bc117022f1c3ec8bc88313461492140c9824a13a2056cf430486178c2e68175052e0f540648b63015a14241f18b1907720e442e1827f16c2155c2d083890116158c5ab8189117a24042f284c506a223220c4c18928362d32121c2430b42032414b83d516c6099c5ae42438bc64fbc26640c99b8e0c3405682431e760e0406483850ada158c13f8391077213644e285a10a1202b45ba8117283633dcabb89010e551366056827f0a122f148eb953487033cec12185c3015a14241f18b2f070209fc1dc80c90f7a0ed41868b77063a0a343178117104e20a491f87f510ca1acc0f7930505d512d687a8946831343bc87a85c1180e51ec9c98d7d01860454359875528da18fc0c4898b11950c360568f3b274e0322121c5090aae022c06485631386133425a83850b4215ac2e5830d176e2e64a2d871b04861f32186c5090aae022c4e184cd0b4203242b184b5061a13d42e5862b1006131426c89011b1a16244d644b58b422f0c2bc84b51005133679d80c9015a1674266951717be2eec35b923f022e4e9c5bb44cd8ada0f54056854b247e045c266459d9e7614242b195ab178d13369d38b7486371adc5d8430d87aa226a13cd43f17110326064856307aa14245e4830d015615ac5cf40c984f21f242ab80c884f30f545c68be70ac62f24a8b89a8836b07d41de820504e609e40fa83bd063606d411442439202090c48542679b1e2d52064c3d50192270c5984243901a54fa056cf4304ce090c056856d0a122d1c055856b167102b649a82670486155c04580ad0b3a02ac26683e70ad62e42266c3d517ce2ef42668b9e8b3b0c341f38928861b0f544d442678ffe0f543ae4243852e0f541218b4b168a0c344e18b1704ce16742d08b3d139a2cdc5268a40861b0f545a5887d04ce16742d084ed287e2cdc5268b4684cf0f544d7424394ca0f9c5aa8a6514ce0f9c5db89c307ce1ef41d885cd1bea1ae448989171232246c91f884f105a200408a8b2327b6201413381f12a062dac455824305160edc0d183370619299e53283e7176e15de35c857694cb0f545f0855713862cc44f28bbc94c720542a34a6196ee378c5b44a4584d20342062c0c7018915e62b18b2489a3046404543d59e76170c52285791e860e44a6183d514c213444944a6187aa1734530856d17c529862b6862b16590f561ea8a60948f032c5844579948a291c1ea856d0af129862b68bdc94bf2c3c3fc8bdc8e5713141a843d587763d0c1c889c5052e0f542b68b5e87ab0eec1ea91dd0bbe1fac3aa85cd0ada08545ba44f981962d521f2cb0901962bf2055c68d09c60f941fd84f908de01c405591df0e5652aa3adc75b17c9297614393d094a7294c5a44a5b9ee214a47b2499f80da049a2bccb4717ba2cb44f28bb8863709e489e42af801a45e2012d167023e0de4012831b051a0aba25cc57909711dbe62a943f18ad001ea0c86cf000d031613480c48e5f0dfc9ae43ab8bae1dba10fc001043d0a861d3899e81cf039c15042af87560aba17ec72f02190be617e82f894b30e6c4d049618afa258246bc5a711ad1b0e0a486c2856300ec15848f986b64c4a44dcb3111f22caa25ac5cd1202242c87a90ef1136301c9c985e5096a2ec252ac0eb24ed27463548ca881932ef45f080c917cd267e1da83b1187d23e66c78b22901b43d487788f8899b16841d880cb099a203249fc9d5175d086e0f8821a8d0b1cf436089d087bf17f434242ed87be0bb2493d0f7127d24864938c28919702ac0af489592422e8a39ccfdb0a5a433a0dbc1b70e710a5e2f181750546054414b461d912a345430e8cf88fe33f6c29590b28ed715fc9ab45e184b6095c32a855485771d1c15d85e0869b1d1c1a6476583fa097236acfdb2a3a421a337d3370cdd13be199922089d31b542a24151871a0542083c4f5020d134e30085fd0f1d0a5e2ab829683770fb457481bb059507b634981ec852f0a5c04543739b8a0dca14bcf3b10fa0a5c43e84ef015a56ac2f184d314aa1d9427495768ecb1ec446581050b73))) (q (q (ReplayFast.packedGroup 6 0x63c109883511ba08d20c2c8c50c6e061428784810815155630b85549197232c097493587ce1732494c5d70b990aee39a82ba8ebf0e344ed46058e161a5c3af8604924332fc4b348cb93ca173204ac09506e923268a582c690d705d44d8827e86d30cf4013c02702dd07be1d6886b03de5242126c3690499197e32f92d4917b045c08c8c768e4b30143928c02914f50044a346e3a0d21b8c83548a5914a04fc09a8e62914b3b2c09c8e609137216c4aa487d8c9a4aea436c7af03ba1eca42dc9dd00a256ca2dfcb5d01e216fa412cfc9026a3e5a410c74d021a22c43d28fb68fb7216c5c4832116e91d6633a8307267916762ce85a10eb218aa3bcc5af01461de201ac38b0fb600d2001c6d9000500d62ec87bd0b5a1a9c1c58a2700690796094900f03c9205608c9276901b3f3c09c8e909007200c22a845308763a8a402c6a7130d200e51b8459088642b2058d3cf0161183630690808fff0efc50c47db8bb244a23bcc6a71b5e20fa352cc4b0d6e313a317c0cb265e284a0fbc36f03ed171e2e9835c83f317741b181f503f2208497445bf96ba03d45ff42e787524dd211ec2e7047a022c2df84ed170d16fe11e808b0ba60b9c35285bf17c209bc3aa821516e61d0c31745bf847a022c2df8bdf05ce0ed42e389a5161d171e0b586a4847b1a9411e8b87101a171c5b98117075a08f45c385bf17be0b9c35285af01e218a493b87550bb209bc5f0474589ea13f408745c7847a2e1c35285bf17be0b9c3a28775067205ac3d985c7161d1d1611e8b8705ce16fc5ef86a502d6297a11ec6a50bb616fc5ef82e7074e0c9c11e8b7302b2253c43a8bc309ea36345f087430f022f744b581150d6108f617385bf17be0c9c08b86b117ba0a341c287bb03324f8c5f08875276208f45a246b18e461f2a2dfc5bf0d5705b41cf86b08c5f15745ee45bf9b4a1a92173cb5d05ce2f742df8be113722dcc0f9862e8b7f16fc38d82e717ba2d7435286ab161e05ac1cb8b87065a1de43e58bdf0e8a20123e5c37f11ca221c3ff88768ef30cb41d386a5022a045c08c8b7301161e049a5896b17be54e45e146ab8b7e1a942ee82e717ba2d749548b87239609bc355870f168a0f0c2b38747178519ce2ae808a8b7f2d742df87cb170d16fe3528b5d0b7e2f7c1d382e717ba2d74352837f25522c3c19692e52a7219cc04545bf8b6a1de2173cb5d0d4a0b9c3a183350b7e2f8408a811901161dd4805862f968a0f9c5db42e796e618bc1738be10eda0d042bb87b30d261cfc5cc856517850b9e35285ed17be0b9c3ed8b868c5f1a942f68bdf05ce2e1c1bf808b0ba604642df835d16e516fe1738b87066a16fa173c62f0f962f841da85d9067e1a9440182e7101b05ac58742e78d4a17b45ef927701d603cc5e1873f05cd200e08b811916e62294045462f822a1f2c5f083b50bb21a942f68bdf0c5e022c0948551178605ac4b38a55161d18be3e58be128f6209c40d83b50bb21a942f68bdf02d62c3c93b8d5d01d62f0c39f95b28b7f16fc5f0947b21ea21d441389030d4a20345ee85ed10062f7c045862f161e16142a88bc2901b16fc5f0947b21ea21d419688e517be1f5c402c5671785200e1e282950d4a17b45ef862f06fe55ac587858502022f0c2e785a7144116fe352874317ba0b8c5ef87cb170e0dfc19685bf110d1f2e0a88b450d571a942ee91cb0d660eec1c6833d07ba098c1408b2b1b262eda339c8fd178518be9548b87017e2dcc31783b50bb2209c4168903123243fc3f0935f0e361d545ee833f0f6518be9ed8b728b7f175c5db457786821eda264c44320b900d63538034895f1acca5d43db96560f6c2f185ed185e12bc9ff81f3182d12be2f185ed185e15dc60443db81164ffc1ed956b096a21d21edc3c50b9e07cc58d42ed866a0a5443a82ed10ed0b9e16887b903b2079200ec11712f600744db42b58bc61a9405686a904fe0e4c2df412f84f61cac13d812f1b4a2d22097c27b050204bc58b42b39db20504781412f85660a04143827b04c604bc0b580d30d520ad42d982e723a20eec97485dd0d66308c7268f77279e13c435487bb167e2cf457e85a70bae2fa48878901095e21b2173c3890d522d2c59f86850b4e285a097c27b05660f6c097816b0d52422c0a181411d6e30ec0ef8bef0f464352097c16b025d0ad635480bd1e3e100459d412f87121aa4097871b0e7e1f2c48583d115fa528c599412f825e4f5c59c42b384f60a1c5a2425f9f663f7c099908883cb07940a181411ccd0796739813f1ef5051649081450d5627420a2c4c9194d02b644e8da50c5e178c35586a4813b02746f64027815a009c13f40f78aa2022a056c5e50eb602b41dd85cd0bae097c1738dcb015b0b9c3ad85e50ce617d42de831d022e0e1414683ad0b861764a3d821501ee209c41480ad0116217443282eb0346051407590fb0e360ad40c58287068607920a2c28d022e0c74a3d882710ba0514159807f03161e32173c75b022e1a9417385c3101217323ffc57326890b9e1dd875b0bca17342eb82e704bf172c10a8d670eaa097c04542e78eb60c7408b89c102520b9a0bfc6330e11059e3538c3a806b0e2c41f8c3b2786240401a90f502fe05944ae81668feb254c4bb86eb0de643423b7c5d702c911ae2358047081906de1de8783036d02b605688a68ec302b463c475d815a) (ReplayFast.packedGroup 6 0x16cc101858f0b2613d46d294fe85a70ce41db82a301de2c1407882f906721dd43db80ef038e0734a5e838f100e02f41a5810d05a63b421a5d17b0ce90be63ba87b70f6618c43bd82f909d6278a17cc0ef0aa61d42178c2a301de0bc408683490be62e6c19583371f410bc627a91dd0692176c40c8d8d173d080e19c8775130a1eda0dac203036a19cc5cd41b5840606d41a48743173e022c25a8818840706d4101833914910b4e0a18e60840703bc58282031046243488e8b9a856f176c19c87750a8e08743da85930a45080e0da82d3173906d65b38349103221840d4826f0eaa27220d4c81921ea060e9ed82f923b5052ea7094ea80bf26e402f40ef803a05ac1a440ad8b824ed4244834a803b00745bd405f85de2d9a00ec0ef173e4a9c00e86df27de0bc400e805f22862e6c196834710ea43d405691d9172103ee4f1808a815b017c59c401d80be4fbc00e80fb015a1d8c62240ad83062e6c196814b06fe0e940d4401d83062e6c196805f01de2e7c59c81b5015a2d441bc801d14722d9c8ee808a815b02b4582820327022e72101d3ef030602b458281b500be2ce41d28b8f17360cb42d595391ad635945c98a09011506d602f8b39074a4fbc0c18b9b065a099458f936f173a0dfc0d4c9e7172102b60c18b9b00be0df459c8b8f074a06a45ce8a0d108a2d4458f81b504c602b20dac1a9173a017c59c818317360e949f788d7235a2e4c43b884d1ad6022a0d4c05f16720e949f78b8f03062e6c2da936f163e09946c3832922b60e645a84183a54e03ec11e81a927dd02b608e81930c4a2d9a02fc14b27de03ec3a4805f04020e9c11e89112b5a06d408a80ad0ae6169c43a8b9321ea25ac8ed878116cd052e9f783c5173a23ac0b640fb81de2e7a02fc0ef173e4fbc02f88eb0f860e9c58f8b9d06fe03ec9f28159079a4f8c18c8b5104c6052c5b340fb940a0a2c9f788eb173a1d2411e83a710ea21dc87a885d120634e46f1808b171e4ec43bf80b5173603ac1968d13172648445a88723056d017e1e093ef0bba2c1402f936f05c61fb43f58c0b0cba1b3c07d8877103652740c18c1e81f74fbc6f088790405017e582837d27de1d2402f8877173a16bc58f823d03ea0e9c1e6826301f62d44173c19321d103ee35f8de117364ec407d405f960a2e749f78749120643fc38d837d12822c7c11e83a71722017c87a887511ca18641e68319147e2d4202fc5d7074e017c8ea420397361d0c5b340ef85ce2c7c5c880ef16720f54610847d16a207cc101447d85ce160c1ea8c2108fa4fba2c1c3d517390476199811c8a43139449e42e787aa4fbc5ce837f05ce11f64a78b9307cf0ea40ac887521de0c9c2ec84ed1afa17b444342e787aa2e741bf8201078a17641ae8b670b062ce41f38b90840706645b3412d86420ea41bf8785040611f4290812d05ce1814a3345238f66148c3db4639a87e022a2c1c2d7163e2d442c18b7a8c5717641da90f521de51ec3f095a70bdb04543aa896b0115160e5b3802b221a051c9548b048aa717b42a9810d26de160a2f9c16b0aa516862bf95c68b3b176c4384583817a201c76d453d8f923694435449da2b60f5e2da941e87ab25d4a0f42db946648ea0bbd3810faa3d040bb41a98ec60b6c2ee87430b6e4e0447f819707aa2e720cbd3a90f861db40d48a5107ae1be436286fb093a492c3d786c323de04940f3807b276a065c4c143d78eda06a42a485470df21b1437d917b25aa13ec3d781110c72079a1eac5b711fe13143b185dd27521d0c5b383210746022c5c7837f147234e42e9826310561a3c3fe87010d662ce4880933917210bc62db88ff09d64e04178874316ce0c8459c93b1011617bc610910714710bc611e8b9d148a2e42175c01b04790b4e1c9805685774954acd424f8cea245496840ad811602b408f8b66836b0e9c1bf86df220e0f3207dcb67015b022c1d3802b06fe1b7cac78dd509da43d418c8875079a098c883914302962d4203cc47b0755019e0e48fbd03960bfc03c82eb038606f407d847508ee14f429b80ad06da1f042c1835f0b2a155c1fe83ff0c6e264c8ba812505a655fc8aa806711622c945978b190e52354a056c1b50396072407d84751f7a14f47a281cb039203ec23a8fbd05fe01e409291c722ea45dc92581b505e214f423b82eb037a070c8bc83d5057605b4aae833d06860f5c1ba85eb13c60f8412785b5081e22c438387a5015a3ed215dc01f0b6e56d4366835705750f564bf957f02b6509a1b4cb890ace2e02178d24b18190aee242869b0ec906d617f836902e903ee0e481cb057603ea0d1c40b1daa102207dd17b05fe01e407d8fbd034604540da875505e20f5463942f186320bc4433882d075a51ec0b282f98bae322a175c1c901f63ef40e582ff00f2068ca3786670cca200c0dac1150632049407285430b8a176c2d0862b0eba476c414886505e20bac2ce828d05f20cfc0da85f281f73ef417f849d039203ea24ec5df00f226440728124860f2ec42b38bb8857745ec40140fb860e0bfc03c8fbd067a072c9259175024a03943e183c12216052400f81750bbe15b41e087c3068206f40b6918b0d3203ec1cb859901760aec24e894d08ee23665c9856717350c1e7de88350bbe0bfc1dd88f50f8601e41eb93a10fd6093c36783070a3e0dd492588d8906b05d48c588fe846b)) (q (ReplayFast.packedGroup 6 0x72219c4330039114e22c801c888f115c00e441988a60072209c66d00390dc613e855486530ca435841f786e207da1f8c5d70c5d0fb62ef857887bf0e9c93b43c389c60f7a1d2c5db0eb10186030887c87330f5c25143918a72189a1b7c63308d50d362ef856c85c70b8c013434b8aae10621a4d24f2b5207920cec6331469065e1f58c00830b16c42ed896b09ea56cc331851b230e00340c240b18eda27042ef819d0b3e1d0c50193b1275e0d8c1b283490b6e065c3b184d501624a7c94b801d27021d443d987af10da19540f086d723864f3c11e85cf06963a3c26b86a909924b4429b801928210d2e2b28bc6832f0d240cb93810695065e2cf85df069216dc2f5874310c617c40cb434b8b3e4ec4501819d0eda0d2c00e86930f5e02c4517434b8b3e177c1a485b70bd610c42754349938205b2058c59f275e0d949d88a030bbe1db43cc85b10cea13d494b80b08657111c00e4325898215d425e431b8bae17220cec19d004d06d60da880c83a7494c27a8978833b177c3b68743033a074c4b085ea83a71db40ce872714a21a4c50193af06ae0d849d885df0f8613ac2d992970e320d042bb86810f66044439f91fb0d3612ac366948924f906769d7835706c229449d889c10eda074c1a08577059606740ec85cf0c15074e1a0857703a60b2a17cc565003903661d6811705f215cc06c42f991921e5431442f18f3e4e4a169c7670e19093e127823c857b1a7c2cc42b7856e28ec15e87b8856f01b406e8125245a0ceca68425581ba1a4c12a834302d6525c4f98c1484ab095415b82bd88e605a42708d08856f0374217807b0f6e0ce409242558f720ce419f816b0257043409585b104a90ad618d8bc88533126c8d140538c76014c8bd845b004e489400985ea80fb1fd44bb86e312ee1b9c376906e8027199c03e801284ff304457f426190960c9c1968b5e84b32eac1968b7c849f1a1439e86bb1695093608c880884971a9435c864e836b050c0da4203840604d409f8e74845342140a08faa84073df409c8e6a83cb253423b801c836b04ec73a41a98002466c92a84992345061e209801c83070ef412c825b03f6447c126417f9326524c114417586b623b20b7cd2902de3b9c1078f1282df0834108901e82d311d40b1c803003903be0bf840c81b701ec771405f8c3a007201ec3f10039009e0ba816f004e00f419883b7072e017c09783dc80bf017c04580db126a170a06dd1dd0079017e02f855d0b95017e0b78027007a1614077403d807a036c045403d8eb600f402f89c10c7e507c13f837f12520d72082c6bd1bc5036e06d80ef8aa217d206dc16f0a4a017c01e8027072e041439f817507760cfc09482c305a207441ee405f82ea172c02f803d01b61df442985df02de009c0a385670bea16f427a93cf0a9e0cf41a640db8eb6009c3b08129064a0cf47ea405f807a0eec3ad87eb0bbe022c3b08129057900f62e18175283e09fc0b780270eb600f42e5805f0bea169c9ed88271206036c2f183892b321f3c38d82b5150e1cac0b485cc81b7009c01e85cb01b624d4395405fa89a4ffc045403d93721d6a013c1750b9a179401e85cb0656009c09782330196034c2cd4027804e0cdc0b78027076e37aa01ec03d0502168c013403d807a009c0b783910bc6533c465823c807b05bc4a58026803b00741a48da500be00f45a8405f80be03bc58294a3173900f601e8163069216d4a2b88d882c700f40778b0500be2e746ae8b9282931ee40e982cc807b052401e8ae906620a541c6805f01de2c143fd892101d62e6c6aa875f28621cd405f8349173e47441e181d30496236ca92403d81de2c1402f803d01d61fec0a4c7d7173900f65b383ad0692060c01e808b22ce20b448c8163173e4d0c5cd403d83060d24ad987350e7e16c427a851b2b66176c4f1818702925314a178663267a492c0d18d4b093223ec01591a306ca0dbc72a8261007905264f185b109ea146c2ed896b122a492c09281a30292126401591a2830f176c896824e83070d242d885dd04de47440b181832b6613d43bb87470a3e061c06993cf11b634ba0c1c26f071a499c39a82991479058e2d8873f067e259c87d87b905a207640f2405f83522d441a481630fb22e7c1a481630b6a515c5cd881b00bd058e5ce8823121a03bc58290ff103243d40c1808b2a5a058c0d48c5902a231020b1c81921ea022c8b38b67036a06a4411890d069203bc58281630e9208f45a888b9123e2c7a0b1c81921ea476462188db02c5060e38d8349036a47441018183173603bc4f191dd13ba56cc42d8b6713fa0c9408b879d21123f7c19e8c00836b2e7c0da820303062e6c0d4881921ea206c1a480ef160a251c102805f18b906d60da8c9c84072e4c0778b05173a060c98d8b9a836b060c5cd81a91036017c63041838692206487a8203103243d404589c1036a060c5b341b586721dd43db81b515d2071c1f641b58eea27041a481a9103243d4631947b022a25ac15b41a9903243d41a481a9036a022c101d167128e2d9c3a18b9e836b06a41a48b9b05a6080c3ec8b9f036a206487790f5128e323c9b68c8685a7208c48680ef223a2c12101c55d192506a60778b05103a217c1018b6703522e6c16383490e361c8c3348b9c8353270410181a916cd080e1a485db036a0a8c17883390eea1ecc3db863105a6) (q (ReplayFast.packedGroup 6 0x373a030c683047218cc345802700c207348bd85f480c308e410786830d0e1a2c3448635205218cc31885fd0c36428482195bd007e064441886db0ada018494b82331b8242cc96a861c80c34e8c86580d300c23dca2b6c6db0c6243348648635205205ec2fe861b23da432c326869700c217dc7b9870b2486433c8599259133108e631a86890d62077c2b686b9041e5084a5681cd0d161a1c11e82390bfa4b5431986310d961b9435d91330d0a4a5a35dd13d211a437c3d0869e8adb1ac4343823d047217f434592d50d12077c319856d23da1b2c37290bb086a42a22b6c0270d6207342b686310d161a1c2758487047217f496a81df0c6a18cc30d86cb0b9e08cc34286bb0d9e426485e90270a0e1afa367c4351b8242ac80d887f1e1d1b2e82b843520bd1a16358868b008247bc34380270d0a07342b681df07824b2c01386311e82083c31a86330d12488412b878b258e27743d287db211d1ae61ab931e847318c486d820f21161a1c35881df039a1ae48239071046608e494b90d88d731a2c31986350d6207342fe92d5208e429c85c902f0d72370235fd15119a11ac634586b122f618cc2cd46bd88d62122358c68b0c66166c34385fd041e1a2434588c31b5618c47a086350c6656a48cf89dd0d621af43d2958113de1afc00e85071d2a1e845e246bfa07a41f43d082dd16e91af675c801d21551aee81e8435207d1ae601f8cee8d633f5c00e8e788b37166c221801d21311a968258435209915b610786350d0e1a2c8e8929704f623b40f18a1d0bc90fe62f288ec841f0fe410781e10d16127a284c6510ad9127e00e8eb687f31a9410786b10a12078431a86310c3639fc75c803f19a2141c41c8889093e0fe2352c20f0d160072107c633214e1a2434386330c6a077428486b10d724084345901b041e072c11e86e5215211ac94b86a516591ae635c81e10c663a7c84c868b08851ae6345801d0a12078431a86310c361aec73d8ea71d4a00fc66888391112141c35c83f88d771a2c21a449f8d0e1a2c24f46b9890e1a1c358868b09d5107e034841e8d630784319868b0c3917d62fa8e9908864242284c1dd03c21a2c28446a991c24caa352c5e511751a7e5c48b4704d208f2342c02309b24a5a341c687047a1a2c344847d0cef11ac5dc466d8f6e15041614667946a48dc332c5fd0cbb121400b918688a3428475784512189193e1bc8a388c7f18fc219843f1d3d18fe754844b213118ee96f932b0fdd18be3928bf88c4f4cecaa94095812a1662312c605214512162ff84030909187630e90a108aa3a7a30ec32b003a3aba0d3c775034d186619a873f2a0110e621c8e948c1b061c25d4605889a10d485a46038b5a4bf22f6c579088617b22faceaf087242ca2f9c499246d17b67548453216d130622184351d0d10c6260844d086117961ab92928bc73f24295905e8bbf188401c83f683070cdc0d781828b9b13d40fb42f589ce009a025c38f132627840fa804b05e9172e07294088b87176cace42ab85563eb22e0c13b1d7d16f647d82c28b6b408437c825a8b471ee487d819d13b9167e05a816c8b373a7c21a8ea88b273acc2268e9e8b07160c7af844d1ecd160e21a84411ec115e675984411d5115de2bb8f11086a3c2a2bbc441089a3c1a157d2552ac60abc0f142d985b21b1400a45098aee467c2848e8e8aef417c2218e8e8aeb15d4745844320b115d621d84551d1115ce2ed91a28ae3011c20585fd25a915be2d08d2a829705540a5456d80ca0ba447b44bda3f212f22b2c1552905156e006840c8ab30f2c2aac62b10e9154e301852b0c19153e41390f5048221d4507452f90ea2392291c16b004d147e1618d0903c9137e2ec84dc89b7500c57d42a997c62eac5888bc527062cb20b8ca8702e20aa2261c0270bb6022c261851f09b62e0429184df160602ac22c4523804e176c0458b7f0bba2e34126c24d0479130e01385db0116130c29185278aba2e22291cb7d09b62e04291802716fe11ec2ee8b8d0f7a176c04585c5047a1adc265936d1226245c29388468a4716ac2d68b8b277a2c0a261c4c30a3f2e2401385db01161774a1f8b8c8987009c26d8b810a3e139c34684c30dfd147e01385db09c7116404544df87aa2e2c2d780270bba2e341da85db0116137cad88b4e89bf009c26d8b810bba2e341da85db011617142be85871a8a03ac40a44db8a06009c2ed808b0aa22e02261c0270bb6022c35985dd171a0ed42e284db09861d5426b44db804e17745c683b50bb6022c2e286b317121d5c26bca010fc9130e01385db01161acc2ee8b8d13ee2d945bf83d509ee2e2c1398b37098630c2139c6c70d9609cc1f986828987009c2ed808b16fe17143598b371156032c415882f0ffa130c5be926307f61162261c47b137614bc26144cf8b561cba264c4c9087610d484f44c9a12e0cac85844c78b621c720c2c5db030a4cf2260d053086a416a218c44120a102062188080897b10c426d44b58862137a1fbc43107ed128e2188570883b10c420e441b8862106a227c4310ced0076227801c88a3114400e444d889a007223ec4cf003911de263801c88d715bc00e444b88960072224c4490039115622a801c88b3156c00e44578ab20072221c44300391106220801c887f10fc00e443d887a007221dc43b003910e621c801c886f10dc00e4435886a) (ReplayFast.packedGroup 6 0x7bc5d7829116d223ac5d68d6b0652282c045431b8ace0b1a172c81702d7009c0b58b0705ca36945d642e58ff20b1e16383d517590b1e5d5802705ca2ebc3a180b116d2022c2e985c9160e0b1c0b58b7c85cb0e1401382e516fa253c1f38ba285cb009c172808b02d62c1c10294d717450b962ec83b5004e04644d9816b160d0b1e5838291a7022eb41bf82910b8e022a148d381175a0e8c1e282d7004e02c45d587db2a722e8c08b87cb06521c6c47e8b52851f4dbc590409f902e009c3a4816b0fb22c1c521809e81430e9c050428d9fb214b485f4265a10609940a18ea884cb420c0a0813b1f524b3c7ec4247a9064a62116c0ed00c20f0489d86350fcd07c6347827d0db9060e254876b094e087424085051a5504260ba8b1d0212022c596802703e254cc1168b25065a060c59883a90ab1060e8ee8b1b0a7e21d487a8182845b159c59641f182ea1aaa0f7c5552995072e691802682eb009c0ba8da5165d05d60ba8b25165a009c0b584da82eb0424045802702ea2cc40b591dd15f62c6c42688270307476c2eb8b2282eb009c0b5820515f504262ae8b2c81db01844b740cb875a470205ccb6b01962cd202bc057004e139400a84c50172148c07680bd048e0424069817503e23b242af83d503dd05d608480d3004e02e42728523017a015c0c1833702ea050c76141838212034c01380b909ca148c05e805705ea0cdc0c181751d86050411685c082eb0cdc08482f502e9060e01383370212034c05c84e50a4602f402b82f51cbe05d622c86bd1492022a084c0270172148c02b80ed050e060c12380270172139429180bd00ae03b414381750212072c12d410980fe54848e388fb021222920e5c28726260d6c9fa81cb0e0105d61dc80570172009c29180ed050e0bd41328a1d28d64c4c0e4817484cb009c05c84e50a4602f402b8e64848f009c05c84e50a46015c143801505ea13145748151017a034c19e81f11d86050c0a085c11cbe08b69678ebc83e30fa4326817f27b6209c40d89d7052616a205cc027045a091c272816b0bf602e413281f103260cf41ce4265871e0a1c17a81f5262626744d386f900bd091e27282f502d625b2116c38f004e0a1c0b5822c80af009c143809902d6015c1c7822d845a265c0f8422d871e27d20f8c02726de139400a84c50ad207c40f7c1ef177a2d8c58a8be706362de20f8c09f160d07be2ec817f03de0a4c5848b550b922eea0f7cafd16921724599417f96d60a4c59a40a3968e0a4c5dc4057804e13940b58015127e0a1c0bf80a3160e2c841c38c07104e206c42e81ef04fe528c04d866907261c6c02b82c716d107be603882b109e209c5d083b50f7a2ba40a88b691676157c0f88c3105ca091a051c17f004e13940b58015127e176426281ef0b5a028c6038b23104e20ac23d881b0ffa375c25f8b190d82054458b41ef804e05ac584847b09ca005449f85d9098a301c41587fd097e1acc3608afd02a24e9c13f8b0113a62974588417f804e13940b58015127e1764143817f03de291c57e8151274e09fc58089d3042a2c443aa8343276507be3de85ad01462c8c0658b17077205449d3827f16360e0c6eb831d051a07bc40c417f8bb22c1c3268151274e09fc5b485c907aa026e5d68b1301462cba00ac015004b1d240134015804e026c00a816b004a058405891dd27022dfc5dc8b6b0fb62eec1d39539022e1f2c5048bb082c30bd4271407986420cb45b5874317710096013809b002a05ac17a8b7f167a2d54012808b016219da012c32706f2177451c826516464dbc5dd87bb1ad600945dc938716d5005611683a7002a4c8c8ec8d3902fd0056116809b05ea43d443a801508b2022c8ee9381166a353c5a44015a1ea21d4116809b004e139417a801509c647749c08854802b032c414886510561ff41168027013605ac2ee82f5098a01e41a981730d661d54045801501624e043ed828f16ee045c3308160851f43d4297422d804e026c0b584e505ea13144558b3716fa20ac3fe81730116086e058846b1711026e04d816c82ff022c8ee8b3482e7174c065847b0c19026e17a84e3098a009c27291d10d66026c3ec80b123ba290c341809f02e601e459f8b4716660c7c59a40cd834a08b204dca43098a009c27291d10d661a0c2d883bb050e1f642ee809b14a619343dd85af019a175c23d80790c062ccc58b838f0ac20f4c18c94a302fe206445f81f6819b16bc2d883bb050e17745aa8b3d0762086c591838f0ac20f4c18c828e8137131401384e523a21acc34185b107760a1c3ec85dd01360e3c2b083d30632027c2d680cd16aa2cf4147cdbf02fe173404540cd8b5a175c23d8079097e2ccc88488a0813f2e845a98b3b019a2eb204dc4c5004e13948e886b30d0616c436286c904de1f642ee80ed04fe0e0c2008ba1167625245d68b2123b20eac1d881f10f7616bc527809b013e20ac23c847f06aa39343fe879b06960a4414783250116186c20a44018802028c03c8b228d072c1c57e8079161119365d080cb16750fc608b83f0886f422483e8437210510e6841843920f9029e94880a68c6b195494b86948c4b15442ae8bc4857b17544474095812a0af22afcba10abe2eba302d4870d6e243a0b7c16f185917de24c8051246e558a2b6cedf02763c0a11cc0310101083e3028625088242520c8c2d10e82))))) (q (q (q (ReplayFast.packedGroup 6 0x4292068c0612275033e0678e2708a63322067c4550832332a052c63f0be9027e025809f014a00d406785671791033e013874901a6009c3a48a43029a22c43d2874d021a3cc406780d90171033e2b38b56814b009c02b89e30ce5027e0258027006a02545f28b750bba47443a486b3168e2ee423d809f019e11dc1f8409f806a2ee42bd8bc48097012c04d823d006a015c2ec8027013e2dd426e93ff01f62f1204fc0271372500ca1f80fb16d9012e04d823d050e009c01a814d15d2015c1da804b104250fc07d404b804e015c1438ae9006a02542d6814d16be528cad88819011643d44f182a907a6012c11b409b823e025201ac0352a2e027c11e80950b5a009c04d80a5076a047c0628b6101e25684ad88819011643d431640c586720e3439f829502922ba2052c09b0672009c3a180352a2e027c11e80950b5a2f9c1c586a7014a022ca8086190e3627ac5b140a5812a027c11e80352a2e009c04d874317ce1a9c19c85ad029a174c08c80a513c22d2c1d88dbf24ee27fc5b140a5817a24fc159856d04aa116204dc027006a545c2d8809f047a026c04a85ad16ee047c5bc91d10162031447f808b169a174c6df80f12b422cd441184cd06ee13ac5b583ff26a626ea01ac09f047a026c01380950b5a029401a8b6d169a0e0c07c814f030220645bb90f50fb20e4c5bc89470116530c0138d23098a05fa01ac027012a027c11e80a5067205344588da5004e1d0c2d6812301a215441da808b006a176c3ba8b610f661edcad086310ea2206449182d282472f245e3811f876a00d2052c09f047a009c04a838d067e348408f8743299e02fc04580a50aa22f1a05fc38d299e0edc0d381c714ad02961db838d017e1a9c1c58263052a16b45e48d5d104624343e8871b26ce0b340c580a5043e085c598411f9a42027c11e809b012a2db44028b76823b0a1c063c53b004d027e14380572855026e013809f0136031c14380950b5a0eb402b89e30b42022cad8811d16c627dc3598730823b16c4143833f0e7e048caa795c28137031c04d809f07aa05345e48bc7075a045c9ed85d924ee209c458881b02e2225204fc027023a545c2d8823d018e025408f838d067e1cfc3dc87b3013e27744f184670b45027e3aa80950116027c5f389f70d6e2eea08fc0270b620b5c2d6814d075a045c08f803516c656c4464862901161c6c3aa90fb025625aa08fcbe714562d8208ec23d0136031c04a85ad17920eb401a8bc727b63484413910916ad03465b1818117cd026e07980d11a420cfc1c68503018e0b5c013814d012a054408e8171138a02f41b08123057600f408f8ed313aa137c04d411fa906047a091c2870a75047e3478287253206843c69179091219ea08ec0c701a234840a8811f067e140c0a68095047a04741408193142a08aa08fcb4b09be2d2208ec11d1b12137c597411d9b122cc2068c3d5018e02542d680d111921c6c4e382f881a32d8426f8b62818f02c404583ad018e02542d695b11a72209c40d8dc5183a2c62063c0b10116009c3ee83c5012a031406385510485031e1dd80271b760a1c11e833f071a02c4045826f0eaa027a062c33f23a2177439f89810f721a4c09e409f8716046c1d685d322ce49dc41380eb1206511c38d82cf0516292c9a64095812a175c5d0409582d62d4c013809516fa027c5d787d9175a09bc2918b07018a0cfc3a180b105aa2da445e8fd5075a292a062c09f175e2eac0628b6923ba19ca062c027012a2df404f8baf0a462c1c3ec8bad1756500c5d191db104e2134339409f82d62d4c04f8bab1a422eb40628b69012a2df401385d90a462c1c9ff808b040a13745d1409f813e2eb406289b916d103160b58b53012a2df429180bf160d027e0b58b53012a2df42918b070fae2e8c4dc8b6915d20bbc40d831505022c8204ac3c502d62d4c0628bad1a42096404f8095160e05ac5a980c5175a34845d5837d004e4f9443a88770c56206c1d940c5813e176404a8b07129203140968b68818b03145d5809f012a2c1c1be83a702d62d4c19a82ed079a098c0638241024208ec59d40c7812a2c1c1be83a7013e03145d5816b16a60bb41e68263066a2c84aa282a50245031604f83c50f220964163409f812a2c1c1e2816b16a6009c5d782e3175a027c11e874916762e8406891d904c6153cab2409f813e05ac5a982e3175a025458380c7023a2c8204fcbaf012a2c1c0b58b5316d2027c5d5832312a2022c06282e31759031604a8b0706fa4f9443b83a7004e54e44268ba2813f0254583809f047a05ac5a98949004e34840588bad0116031c2e9811f164203144a883df16760c64075936b099902560138095175606dc5d7874305222da20dbc16b16a602545d58d21175a0dfc0cc8b69052a0cd40db90f50622301c1de864c836f05ac5a98095175634845d6837f03322da42c28ba30b4e0cd414a83a7078a21d448083cd0f9a1c6c0f98dcf2ac90256013832d012a2ebc1638bad036e21d49f2837b051d06de0b58b53065a02545d782c7175a1f044dc8b69287e022c1cb814721ea51ec08a82e512c607f40db839885cb02545d790f50c9a301a163c3a7004e54e44728555174502560b58b53004e0cb41cb85b7028e0e9c3e185dd05222da414a83bf26962eb46b5953901162e8c27a809482d705ac5be82c7004e0b94583831b1746) (ReplayFast.packedGroup 6 0xa06497802684eb1334013426f89b2009a12eca1f004d09662f8802684a7135401340238046009a128c8ff004d09264b580268483272c013423f8d32009a11dc743004d08c61378026844f19d4013422393ba009a10fca9d004d085ead98026840b498c013420385e6009a0fed5b5004d07ce6a5802683db1f6401341eb8bb6009a0f1c5b1004d07062ee8026836f139401341b389c2009a0d0c5eb004d06562f4802682bb179c013410f8b6e009a074c5b3004d039e195907681c3114c2268e8681bb278c01340af8962192c0964083878203b203bcd3b004d01d612b825d22660c02033c0271a9613949b24053804e01d40d881af00ce01dc04187490736025ca1780af22ea13ec0d994c504ea065469580dd044e043c02989dc81bb009c03a81af00ce01dc04187490736025ca1787c50c1e176c1f185b70d8502be01387c50c1e176c1f1839b0b6e56d436180ae812f1a3c3b380968107009c03b85db00ce01d40d881af032a0e6c04195b5015e13f42a1802704ea264c0ae917b09ce1c0a041c0270bb645d410b4077804e019c3a48075036606bc291839b010601dc35681c1037a04a404592c10c2a07f203bc07700e9025e45d823e8107009c3a481b3035e0e6c0fa81470f121e3c3e2871506ea094c47940778a460e6c07081af02520e6c4d0809080cf009c03a81af00ce04a404181b300ee06c4291839b044602bc45d84cd250e08c2048d2870585019e13a839b2246065403a81b1012e039c06e8275035e0e6c0fa80b500ce0244a1381bd199a0d84074917512f9039e13a899281bb009c2ed839b0b6e051c2cc86cd0e8a02bcada409787360382041c075036209d40d781950736020c06e809701c306fca1340dd804e176c2db81470efe264c8ba8745043a166204bc0770106019c27580750d26025c06e839b07c206f43db40dd804e1a4c02f85db00ea06c40d7839b015e13f42a39175134219b204bc0270736116c33a80dc80cf009c03b827500ea148c1cd80970d2645340b4805307c207b494380dd00ce25ca04bc07504ea0e6c0fa89a703ca0704a134083804e020c03a81af025201dc26c81b303624b04349914103e5020e52c807480ef01d40d981b1035e0654291839b03ea051c30a834500ee039c070858f0b220dd4128809709fa039427f878f01050386013807500ee06bc291819503620384a1787c50f12176c30785b7034215148ba81250efe1b0a0d0c02700ee01d40d787890bb6148c1a281950b6e15042f586b501bd038601383450c2a038409491750bb6150c0d086b512f906863a5802681c3038401340e7804e01dc03a81af0a460d1430a81b3036209d41cd81f506c20db40738305034225c49c682fd12d64ab410241a1804e0e6cada80af053e1e1c070c0830bb6151a041c1fd011501de0138075035e0e6c0a3887b01ce01dcada93a3004e17743e1815c80ef0e6c1e087c300ea06c413a81f512e202bc89140758342148c03a8345010625f401380770342148c03a8345010607ac0308195036e038423080df08ce04a491585db0e8a150c91a89dc81c3009c0d0852300ea0d1404185b701be17ac2ed812880ef06842918075068a020c30a80771d2a11548434077804e148c0418075034218541a2807704ea078c0a380df02524cc42ed81a9087101de0d080830a4601d41a2897c80eb020c03a897d004e0684070924b2456080c2ed9175122a1d1403b80750b6e051c4fc8959279e09d412d40e180ea020c06fc71302863fca03bc0270406176c03a808303420e6c0fa81470b7a204c16980df043e0dd4124807701c213d417e4077804e176c2db81471a5601dc2cc421f810601d414b802a840706840948523011601d4041839b028e0b0c101821f27fe251c1da90f510ea1fa45b2421f96c613b45c64203804e13649c6887a80eb009c04181a1073609d410f95b50efe080c11d81e7048201d4094824b8486503473c4243827e04e47c04075804e00041cd85b70bce56d403a82f308b643ec3d4867480eb017c03a842304b61f4c0574241804e09d40f380011312179c1cd81f5134e017c2758733047e23cc27d815c84771a4c34784ea8407080c8a6861c8407009c3bf839b04ea07d44d380dd0d2650ac4f1808b0252080ca088119047a1bc43798fdc844709d41cd912280eb01d490c421f8a4609d41cd92872245085e3a2854681bb4a3ca13408384ea148c04181a1073607d410b9123284e51840ea81d904ae0f0406e80711dc5037606e87b724f24f6210bc39b04b6518489140dd8c2a0812041c027034203742db85db0106010c3a285450d6a17aa041c275004e0e6cada85b728c21dfc2ed81a101ba07d40a3825b04ae49fc1b0836701d2166427d80710106085c0ea9426842f009c12d856f09d604f4111823e81bb009c1cd81f50252172ca0482750bb603748e395b504b6095c1b3815c836f06dc0134205811604a43c4855283fb099c08c8fd283d709d40f541f38a92138a0d0c027034206de1cd85b722b5069e9b7802680bf11cc02f41a1873601cc13a80b52245062e324802683033f54295908282ff018434a417182e2130482840078782001a0b8c4c1003a3a220b5c7690539052600692dc80ef01dc8c4412d897a106a095c10906e60252091c45308323a2a07dce8d08aa418207cc24b12b503c62c98453003a)) (q (ReplayFast.packedGroup 6 0xa7c17c8b3e853f161415d8b32843f0cb418f821f079509662628b3705262dfa0dcc1b9162d0826a66810883ff0d140d241c580ae05b20dcc2931645033e0f280cf02d104760f5808a81ff182449682d2819356a42cd40c7863603fa055c1eb0191023e34882f50e120a1c41a406780ce09641f880c680cf04742008067011e0ceca1d408f85ea0a3c0b680ab0802161406e808b02da1714200868d07aa0bd419d87b70e121d543b9849504c609f414192831a12034c9da81b90a3e117c0e2808e83731d542e2842f037205a4047c1ff011e0a7c10483e314a50a7e1f4820983e208240a08f551e923d5c3118f5284133ca47958f250c463c9a0f8cf2f02823d6a047c08f080d056e1da8563128d023e35983a7011e135c5f3408f8ba20fa40478b310d5e082465088511891023e7ac81411e59019e20083d50d1a0ceca6887b70ee650ec17a816d23160b6c0a381a107860a7c0f880670b1625a438486ff250e056c047829505960dd40e8830905850b6e34682f523160c0416d4317802645a403d8316880f043c29184c303411006200852305ea043c0d084c307aa0c04045840706fe0e9c2e281190c4e098c063440797ce4ffc5bb4401823a05b21f8c28723150d4e09a8fd086970d2c1a99098869710d41a543e5876a2dfc5dd8bb906fe0cb4a9c93e51762087e1638874839701e400d84c50396087c5de41cb80f2025400d84c5076a0f9458485ad0396022c2a895b117621f5c5aa43e580f2006c1eb84c507ce50fc5dc93bd023f15445d8407987ca025200dc09507ca131403c823d17762c2400d811f063a2ef401a81c11772500c1478bb080f308f404a83e51776006c291831c80371a9c2d5837f1bc60e9c486801b10021bac4728a1700f22ef21f3c30101150f96265823c87c7174426143e18896112475943b39d3e111c852410783be073450e825a81ff07940d980f08053088c39a84f503c63e3407f86d1020e07ac0d981b7132a0c6c02f802911460ecc229801d1bf10ece665844d198900a62408483022210940144387806a0f9211cc23917c90c060f581a085d30a1c14542b1946204a414d939684732c440258be2831b00c40c68833047101960328eb7088642e20cec5f703390a5e0bf84eb076212aa032c49f00c904c6246809480cb0a5c15883b30602429c1f0917b208a03a47268455218212641c390dd00ca4bdc045852d1fb901963288e4d03d6166429b8fdd05d2019442088b50262165c7d891fb21a50f86853829705620ecc72695a923220034ab182cf093203721d8c1eb05a612043448110853307ac14c8564852f0ac41d98e4d214e06b64af81eb0762068c007800d230e06b42fe84070a1e0a5a1d9ce3b1bfa18cc256430185623a7475886330cb20c04670840a860303a43198ccf1c9a56a48c881eb001a1034167849903410ac672684531d3a333c20c8ead05623ad48fd8e6d060203a424c838721ba0ecc0f585990a6e04d473b43018c6e124c205800f001a257c0d68300856310647568ccf1c9a0ac486e83df8a220e1c331932b0762461c00681a2870f03a424c86a8856310647568ccf1c9a1c2c15880e9093245ec74083b30a4a07ac2cc8537070e39da1d9c08b25ee14b473b42b18f3a333c726919b1cfa255c28182b11cda257c0f583b0870f1e4c1c343b18cce47221d5c429084e17f42ad436ba442250c910836b06250e9627a957c873b0e7422a844321650e76754843b1d5d0e1e385850887070fac1254377870e0ddc1c14399886a41ea1c3c37721a90e0e86c86e920e10dde1bb86e10dde41ca1bbd0d70dca41b21b9c5fd0d1205fa1b6d1bd0bd90d9e32a817e86c30b0401143558c0e17f43ff9174865f008c137929e863f2cdc5a48b3f074e2332172c6e70de64152168c5cf051210c2070c0e120a600747464077855601dc22c808b03d605268c581a0819f033c0a49190819f0ab44af802b09ea07ac0f180cf0b3219942058a35001a0b92156d1bd080e069420485fd19c205a2155c477012901de1e28459011607ac15680a5065607840ec81df03de40a41a281a10afe0f5c087898f00ee25b403692cf0f4e021c16882ab23ea13240089199106e21a48d4924b07ba0b5c1c7832f04fe0c7a1a2c1eb06890ab60f582ad02d206941a2c1e313290ab606e91bc8107070413a808285570ab4155433f9f4204d47ea432b8656106419f432b868a10ec1959092868b0d1484d4353889a42da01dc85710b246544698355031a00ec7d283531f450d5680a901306a71914338434b888242921a2c43521590cfe220844d2121066e3b88959088a066a194c7f317cd0b960f182e5019e003c38243258bae20240508b8c864711f411e431f9e321e84780431d812a08f42658b7e863707ac0bf80d111190c5627a82e286230ea400d937717750c160bf80d111e10c060f5850e83df07bc073c43b01cd07be83c843520fd009e0f7802683e307c401341838306009a03cc079004d0bf6ae4802685e715bc01342d985b2009a176cd2b004d0b96263802685c7224401342cf8ae6009a166c5c3004d004e009802684ab09540134185830a009a163c62b004d0aee1f38026856f0adc01342b39446009a154c86f004d0a7e29080268347068c013429d874a009a14bc89b004d0a462ce8026851f260401341f983f2009a145c6dd004d) (q (ReplayFast.packedGroup 6 0x3c7ed807f0066017c1018fd91af235ec46786db02863f540e781bd1f923f140ae88df184e48dc7f180931e71016e0278fdf089a11042298fd71fb215c473c404f801e3f6c008804f08da13aa027c04f03ba037a027c00f1fb600442758fc91cf2003c7ed84611fb2017406f81d71f8606347f0400f80b6072c0318691098a003c7ec80af00ae12cc79c80d304fa1c22007cfdf015e018c0278fd708be016c36f824b1a12003c7f28ee10f3a113c46988a9096a123c7f040af80b6072a031c06300b6013c7eb8d791af6366c0d68e79087e3f6202dc05b015e10ec7ec40af815e016c0278fd7098a04b68c895a9001a0374ab140af80b6018e0278fd71fbe111c21e8e7925da3f6202dc0e9090e013c7eb84c5029a02bc7ef812d1cf20fd47ec864500b63ce487c94612599016e031805a825b0aa40578fdf0b1203a4262807f02d212a403f800f027e3e02057c04f1fae0fec243836f08ba39e47ec805d025a02bc7f1412d809e3f5c15481c1029a11747ec808b0a523f9c1fd812d0d263ee2096c0670c49013e02783ef098a081202dc4b30259013e04a848b1fc10126770924d1e7100ce73c813f1f0239e4229845b1fae06cc0078ee11fc2124404a400f809e00cc7e292ad1cf2114c0d9845b001e3f9c29a8049032a055428c810a809f055433581e51cf23f6c223804f1f8a016c0a683fb290604348b58fe11dc61c9c7f386ed0dfe1e5c0b98cb280b7191c73c8447249a342406f8f391fca1e7430f805b27e600c44678fc30db6073c3df8fc8809f055400981a10552078c08540339cf2114c73c86470366116c7eb8033005e3f94024c0df058a052a007c4611fbe0574231845b1fae092c32187551cf200cc0178fe500923f1495687b50a8e037c00782c50e89012673c80330c421e5c02d400f838a11847ef845b1fae118c73c81b301be090c6bc8d7b001e0034024804f1dc23f0c0f781f703863f9a0fbc8e122d507be00891c51fc63f84370823c8387188401986430f2e4fcc468919525ea3f240e1805b1f8907160e2883b1fae11342158fde838b35e46bd8e79003a114c7eb8fdf033a092a0dcc07b245906de24c87110c6e1664287800a836306dc22081b0836f332c2218e128363114c66341a382aa16ea0cdd26f24ca107a0c2c115247d05360d9814c82ff08f415a923f179105ce2ae8551195d0586424875707d1055e07481a0829b03a418041238efe05b207dc12301f5029623880a4827b0cf4143822503b21c2203bc07700ad04763a282ec820f0c9c327405b8c8e016c9f98081a50a020207ec0d106ce008a077c65902fd033630794ec816f18bc3a9872117ed015e02b87910aba02dc0f18306816f00441f340ab802206840f981e3019e0ab4927832a80af2ee402b814d0d1e00440b682870e11015e0088057021e068408e8bb900ce116204bc52500ce025c1d5868f0022019c0b4804701de23140ed87b8812f019c00883490d1e0caa02bc16d0a462c22026c3e51779010606f82f908b211ac0208047009a138c1a288c50f722f12026c36f068a022a020c041089a10d4026813506a610ac7e6404d808210d4226908300e24a642158f9c808311647e58ddd1bb604d47cc804325324b2c038806f1ea207bc21b9077206e00440ca81df0ca61a943df88431126107c25b84eb073219540458299052d005e1db90eb299d00561b189fa8023015c00b8011002a0bd402080f105ea45ec37e85b480830bd42cd403b821e455200bc01700a200ea00bc1b705ea005c4af801125ba17b201dc01700220e0a00bc1b705ea005c0d1804d036e0bd400b81a302da051c00881fd047e05e41af81ad06da13d410b8185044e492c1669232802f05740b6810f028e0bd40db801502ae47ec8e48a35289213d407e80170b320bd401540178bfa1654242865d252a005c0fd933d053a46a41ba401180220bd400a81b7027a041a008c2f5036e02e401d82f509c6005417a827d143a197c2188617004a01040439291002215dc05583c902120844107404185ea0d140f5827d0cbe185c01281b7036201b412d85e5131e13a42a486c706d613bc8ad872d0e9a033201dc01505ea287413e865f036e1a3c05b816103d600ec04381b100da096c2f2898f0a921514363809702da066ca3f874502bd00ee00a82f5143a09f43c8868f016e197c0b0888b03d6543c0b98233036e1b7c0068041008a010c9258577131e05b404a80a706ae0dc430d820f0422124401d8270816f0bd43478025036e069402381ff081623cc300873b016e09ca0b9c1b705ea10c405cc1ff09c502de3dc833b09a5028e05884e2802b06dc04a8057002a05cc05c80a3166202dc4938b4a814706dc04a8057002a05cc05c82a1038a0bd426280a307aa0ca40dc8095108a087a051c1b7012a015c00a817307aa028a0b9c259171902e605c81c50736069c00a81b7012a043c06982f5098a028c05b8be7177a2d2c41590f5105e175c23d89bb0ffa21d427884bb02e6104404581eb050607dc4d38293124a2f92149c68f0b05028e60390f510ea209c4818015036e025426283291bbe23942d5875506320cb49ef80a30e361eca05cc1c5034e005402b82a1036e025417a84c507d2294c2ec825906fe0d7405c821f05260f9414f8585057613e214fc2f91761087e2ec8a5306fe0d7405c821f1092) (ReplayFast.packedGroup 6 0x24e9078032811300043dc408188ce46f203fc129007101be08b8b7480d7043c5f583eb024e48b417f8257003e057c0fa80ba80d34a1c125404f800246f424987b880632cfc1348b808003013c000803100770d2c0d5801c8063000402785ec8003000497b801c800307ac1a18149002213ac074833b03d601ac00084f50062092448a8125266226f42508499007500c60008343002213ac4ef87a90dea088c3e383de80030044275804f0002076c0184001800201ac1a181eb002213ac07489df06760d04027806f00fe05e4034930125aa51cc3d7821d0bfa53fa03fc04f094205f4070406f80d6004427580e9068201ba000c06b002213ac0748341000201be00c82bf014e01a2000c26300d60d0c00884eb01d2277c8bd8341009e1dfc2e7806f03fa05f424d81e7000202b447087ae80df45ec1ab835b03121792035c1eb002213ac07f833b06820d0c027806903b60d140ea930125aa05f43d785fd0ea253f400e8071253227641a2801109d6121c47d865f0b9e0ddc80285bf1f2a3e4476782351f2501a6027801109d600c60f580e9034200ac00e80f10a6e1264018859880c313ac067404f809e07ac1a189df00c21a042ab833b0f5a0524034819d042e558c925801c80d30784034404f8676013a034c01d233e166a031c47b1255017608c80a080b7035489a83bd0bc101561d282ec80a311441f083b2809f04a400e40458a824a32020c00f0276003c02082f3008a0144020804f0082007400781c90116178c295811b0aba1bcc81f8679248d0146020800f03b604ec179804f8302022a022d0b70a56022a020c00f09a2006e007801d08c6119422f80dd029a0c04087804f00821e441eb813b026a159c3ce8055008a042c508933300a2006c866405597fa4cd4651405183b60972027d0c5214a014408581311e39010600e8463029a11940078041218a072c09d80432111010600e84630602043c1eb8291029a0374292845f08ca0074007813b026a0104022c33f1f5e076c12e81ca8083042c02090a120fa072c021c1db0e110106310804127e6113c32386df0036421c0e490428083234446a8885115e128c2838041219a421c3d493328083072c94480671e0a4ccc790402f83961ce200ec045007e00bc00e800f0082076c0ea8043104a0d2c4ec80712522014402781351db5014609a8fb2809f013c957919511a2014422690a880a31904374846b0a99013e226901a8087010c35a834a8093003c09d833e808b00740f08041801e04ec020403f805e0074007803f03be07640e681e1008a4a64038806b009e0124073404fa53201ac03890b3214240a483390431ee6054c100820d03463c6a024c049213240f47b182dd096604640cd404988660992022c01d007e0784017800f0daa10ac07381331f5210cc7d3403f803a00bc1958071010e4a649488045007e1b5496981db039213ca01fc02f001e00741958071253200fc0998049089241f496981db0e0e0b9411e4049805e007419580712532097c96981db21ae1c1c83686eb047900fe7d384491f6500be00e883b005e003c17984d08073022c01bc119001d00be00e80b9003a011c043806f00aa4b2c41d8487094200bc27182fd0406103430d8011003a003c17c813b0082076c1158037088200e40b740379e3a43547ba902d0112084c01b40398882104c78a903f204e42e40c78235106242ec36d8cb9252d00be00e883b005e0dba00ec01d00670e7430e812d0066431422a8eb28067114c20c8eae8063334c2298e42803b007407880110056003c12591fb00a2116417c846b0272022c759857919a63ae40f581a907be187c73f8ebb0f5e151c929806502ee05ec321870b195e32c43a286a3054617e200ec01d0822166c12580512ac600be17e84e2803b003c017801d001a464a00ec011003a166c07780c903d6092c06f87ab0a8e0d043a2401d80220074077830501a20a34045401d801e0074017c1391d51007696e9563093200acad481eb03a60b3c02c813719a5003e6bd8d79001e3f6c008802f036600c47ef80331fb219648c980ef085656a40068e7903d60ec48d1801d2ac63f5a019c00f1fb600bc0d98033088639e2019c0311fbe003c7ed802f0366121c0ef81d9039a3f247e18fc5086a3f5c8fe80471dc24b2c28a8f388063003c7ed802f0366113422084531fae3f6441d8e78805f003c7ed805b006239e42348fd7009e3f7c2318fd90c8a00bc7c08881110a23448f080311cf2013c7ef800f1fb6016c2348fd702823f54440888323e6118c7ec86450aba107403481c91f8900be0188e79008600bc7e1805b001e3f6c2318fd908d23f5c0278fdf00661e8c2b38fd50392076c7e28fc900d226d2019c03f0c8a18848f08dff11a20a8c442811d01ee0fda017c04f1fbe016c0078fdb006239e42318fd90c8a11a47eb802f1fca07547ea87a302823e0416481bf23c23f140a588d1119e01a4770888523e6177c2a8841c805f00c473c804f1fbe016c0078fdb08c63f6432284691fae1e7401792c51f0100be0278fdf0f3a016c0078fdb006239e42318fd90c8a11a47eb81bf03a200bc7e28fc90072125c024403180fe092c0278fdf001e3f6c03f80331fb2017402f805b1a123f940318fc3006202044714063809e3f7c0078fdb00fe00cc02f8d091fca3f64471804f1fbe)))) (q (q (ReplayFast.packedGroup 6 0x440b1405b8ad604a202cc0e9030501560c98190805300a418a4025804a020a027c283051501260088708808b1a1c1b94041801e023c8ee82d90d0e02aa01fc00f00220a0201cc0e9095500de1da83a71719005e00781f3002d00b60398108803f003c0f9401b801e043c00881a0802f003c008806700020a3c347801d009e1edc463834a802b0d0c0078523002e005400f81292496006c1549473001e0aa414781e3005602744be85f3128a300200dc00f002a0a3c0088017003e04a400d84ea803f003c00a828f003a00e417e846301bd006e12a831508d225f200ac017003e019c01687b724f200dc00d83b904f6054400a861112d20b5447d85ff00e9006e007801f0552148c1c3802d0f6e00dc00d801f00ce005c16a890501aa093c0f840378092006e01687b70f72007c00b8523021a520c1648151244e07a404282550a4600e400d8054805b1a4c00fc523003e520c00b91750039007e00b801d28e625f200bc00f003e1dd43db914903a6003c00f87750f6e452405f86890f66005c0e395190ea203fca874017803e1dd43db80bf0d121ecc1db816b002e1d441ec849c803f00e4016806717d608ec01a8beb01160354291824f003d00b6907802c806b09ec0d783f8805b25f41f58523032e0314060401f801e007c292803707d604a4060833903e228b4907802d05520e1a016d4c304f623e200fc00f0a4a0a3c1a1803703c604a40628197145a267c90784691379004e154801c801f07ac045800f0026004414387090d221162007c0370026148c01681eb0b0e0fac094800f008a15745888551076a056c5e28755003e30045af95b10b5a02540cf8458801f0454009852302ba08f40168947104e20b44818919006a003c9b6803f247e2c2406b8040806b154400995170726148c58581130069003e009852303822c4c01a855108b2003c0bf4045805a0704a1f854a808720245dc4041918207ac009812904aa0ce432d400f8026161c0cf8255001d00be2a88bc8805b07040f58013011600b45f284590aa22f240178523162900be0098589048200d2016c1eb0ce5007e00981eb005a0a541c683310375004e02c8013008a010c1da801f005e07ac04581c1023234e44168919008204a43c487db04ce3f4a02cc05b00b2010a020c5c527764eb4020405b83d6022c08c80450086007c6ef8f391eba016c0a08f6b03723cca009c0690026010c01781eb01164ffc5ba4013808607ac0458013114d01a602181eb0c71016601781eb011650fc42440138086007c01781eb011607043aa875700b2004c189811514620a6c18783bd01f22124178405980b20454021923f008607ac0458757005e07042a5405b83d614a40454059808607ac04587570eaa011400f802f03824eac06a80f9109201642988f6880b3070406a80f910923cda022c1eb17d600e2021c1c1005e07ac045855d17c901060d7827d077a07ac9d5830f17d627a201fc1eb012600fa00fc01f005e07ac312808a803f007c020815d008a1a44021404582da16242c3804102ba26b40e5802f003e076c0e481eb0116419c2ae869f0232003c0948beb05f601b42f2806a8083057400f81eb249e022c0f0920f0081007e034815d03d60fac5f5801f02520bec17b830300b2011417f802f014a4b7431981eb011607040ee86910396016c52d825b02c2433a022c1eb02520bec17b8303003e011402cc1eb0cb20c5a022c18b02ba00ca00fc1eb003e01641fd92f70089007e02c81eb0b0e007c159922d00f6011202cc1eb0afa161c28d81b900bd007e28b801f008b05740b4401f83d60fac31b840b02520c0c17b82fb005e28c406d831708b6007c0b6871f03961c1c19980b902f21c5a017c1eb00fa011402c81eb005e493c1fa8463092a1eda017c045005e016451d87b90586145c0ae81e4808b00bc02c81eb0b1215f42c38659085656a422e916900ce118428c807b0f5a02440da91df039500be02c81eb005e0114038865908561eb422e916900f60202038c059005e16342c585890afa025c0fb842f0f5201c406f40978f6e07ac03ec0ad00d307ac01c404583d60004185402f80b207ac01795a9011100be02c807d03d6022c04b815d008a196422e916900f602043d5806903d6022c2c4857d094a00ba040c1eb0116025c0ae85890afa02440da84a50395011602c81eb01161ee43d78045006d01f60ae81eb249e10ac1fa863c80b3057403e81eb0116010403e81eb01160164007852b0519016603e800f0276016203ec16d02ba028405781eb0d260fac237808100fa103a040c0a1015e07ac349812906761ee203ec1eb01020284057869308de0ff44cf801f0252019c19d81eb1e4601b43db92790612081c03e93810ea101f62c583971e6a19bc0e8869d00fa08f2040c0a1015e07ac09483eb017602043498168810306cc040840f0f5e0c0c3dc40bb814202bc0ae8470815f07ac1f5920f015e057405240afaac6231404440a182ba02849de81eb02520fac045858d0b0e019c0578f23133e1a4c19d819f05c6007c071846907fe1edc3aa8309040e03240fe93b7017503260e581c10b120d6c1cd86a10d66056c0a28228817316342c58220815f07ac09484f7277a161c6a4857d015e14740ae8475101e25f2057c1eb02520cec34982b6815b0cec094404182d201043f840a183d6) (ReplayFast.packedGroup 6 0x8e008801d25ee008401181ab0696034411d880a8047007497b80210052008c0d5834a805308eca394023802200841b385131015007600880190042001c1e2823d01620424135801d004601b40438047005203f40088007003200841e2826f05a100a6008823d000e006401080b1021209ac1e280d10f0210c43ed81db086d008e008800f000e0f140108019047a02c4084826b003a1f0c074802301a214e400bc01702d1008e00880210162008c1b385ec8047003c3f38020803b004400787c301d210bc03d919f0a6e461c968834d13361fbc144836528ea03ec2cc849901c1006601080290032006e009842f00f64b4401140198022006c01480210f8603a400c8251016207e400e80330d1209d40158655253e0444240859b001e4954ab9800b240608ba019c00f01d20d2c04481b1036d007600c801b005200741a587df0111007601481df016647bc00e402ba3fe0d8200cc00f002200a4010822d005217b4019802b003600a407487df006a02d43bf839b014e015400c403380520d2a015c021005200bc0078011007203b200dc00f002200a4010802b006603b400d803983ae077435c401b8022003c0108029005600cc00d83670a26074cad4808b000e0f143ed81290aa500ce007802b0052006c01087c3000e0f1400080230fd61ecc32a836507e61204287859f007100ae00d8029005600043db402b801e001c1e280210052006c019808b007617b431d83bf078200ac01e90f510ea1f6c1a3403d8116115c11b403ba49e00ba019c00f044e494c48a918725a20d54091401b80221d54014802100861314019803b0cd60344022823b01620b0413a808b23fe1acc00389390052004c08a8011000e08f42e99145105620a43fe88e9115a1bdc00d8269167900ce014932b085e00ca01dc029005f00ec2f6402b8022001c1e284570d3d008601080348027003c0094021800e0f1401b802b177a175c0178011047a001c010901d1662175c1e2832500ba0102017c011000e08f45b1802f04d609a45988053169500be00383c7020e21d404590f5007a0592015c0110042001c11e802b005e0dec4e682bb16a900be008802f00a6093c0248327050900be40f82bb163100ae0088007203a00ac084944d07b500ae008823d04d624cc4e6887512ca0b1c5b585851771008600383c5005600840b6402b8022001c015881f047a00fc0178b23137e2c62017c011047a001c01f8933139a21d487a90ef0332301ca3d8d7d272a4e4c5b580c3022a1d542578b3c80430044015803f000e0f1401085cf0512034c12780d51e9a00bc690953314a600441d4823d21ce2ec41868b22805f004411e8109139a0c1a010c011005608f4003803f005e0f14010810904d60dec87393810099008669081012a660084008823d0d6e273430983211635010e00781568057001c1e2816d000e00a4015804b03ea010c01f8147073653f40298963002208f402782f90569013e2ec923f28ce045c1bf8b768097010c008803f049e001c2ec90f328ce0dfca7e8a528093004411e85d90db2519c1bc8b328087004401f8043049e04ec91f4043800e0f142f7816c8043004411e8bb117762dac59185a7004100fe5e48007078a00dc01f8b31002208f4003830d12622f9a01fd4fd179200fc0038be7116e2ef40088395047a29141708b4a807f53f45f38011016a001c11e894f16c6142c5a58a45177900be045802f023e0044126808a806b4a9c003402f805e022a014c00f0551001e00780070552138a003c14d0022001c0148035171a08f401f8b7e806b001c8ee808b000e00a411d8526805300a48ee808b0aba004400a8029299a042419b91dd047a2ee44f28b47006a2fac1ac4029802a00a45dc8011047a00540148be50d6e4e4c48c882d076a34e44048041811600f608a8032805300a43394007807a0104003807f00530534235401780be06c491c4007802a2f94007801516ea01bc1548011001e005407e8523162208c43aa81ed17c616bc1d6862916be472c35987c3047a2ee42eb876f09ba49dc4158829178a03ac3fe88ad0036022c06e8029068a085c24c84030a1e01940038581079e005a020c03d171a01045c4825301450106339803d171a02c402081b3171205b42b38b8128b6016c3d8815500b1010601e821b171900fe00e8115101100f6008803d16ca2dfc2ea83af047a1adca4087e2807b004411e8015007a01bc021403d807a04544dc801e807b01fc019c14d0039007e008823d10122daa00dc0110646061c25c8532802f004411e8109168e20445dc4011801e004400b869100920a1c0a44017801e07cc0088069002e037400d801f085a01fc19b83b705624bc200fc01100ed005e01f80690a46005c5e38b0b0096027c0208bc880370a1c0344017802e006c008820500ed005e00b867f25aa0044019401b8a06005c00f91bc802f006c2818051002e0694174816c802f015c00d850300a2091c02782ab00ce003c0088281007a01442818017002254ec96a832a807b013c07980f5003601444b680570556140c1238017002201ac14181a719d6105c05b803d213d01ae281801100ae013c155801b00a225b4123850d04fe04f40b6404f803601440278011094d019e0088fae809f013c2dd40518a06014492a806722f624ec034c01b02d90146008805080cf)) (q (ReplayFast.packedGroup 6 0x43ee87c90472026c4dc8b0105de206c481812b123e16e2002c0050016001c29e8be6800f004400280010016025411e86a7000e2de40048b15107e240487a93c3013224fc06588ef07d10026291800a800f002c2918011000202540028bbd001208f40058b150ef20822002c011000a002c29181ed000200240038175113a02f40008095273a2c22003c00f0022001400591cb0d66148c0f683bb0002025411e838f03962eec584838b107e239c485826307a20f74a51833d16a90016008800b001a003c00880130016472c3598523046207b40048005002e1c6c066870f2a4e308c11980190bae001a00cc0110002025423d8079000608f45b08aff0d4e0234a05883d0e9e09b4817400784621d5429181ed042a157404591dd16021fe45bb40058022002c11887550a461f0c000800916be001c00285d7042a0e3c13b81f913c20f4c9188b74802f08c429181ed002e03ac00c8b1316c2157406c89ab0115006600887550002025411e816715fe175c10a855d16021e040454017842e19ca009c00b0a4607b400488210022002c006c3bb0002025411e838d001a0f74153812e801b0cf4005c00900062e34001800b0a4e022a005c0110002025400186ab17162dfc23d831d047a002c581883d02ce0fbc00180eb062a03cc5c0400b80060da40088001012a000c3558b8b0b5608f43538b7f09ea175c0058103001a02640548d7707da225caa08b64801b00440018001012a08f49088053054e2cda005c011000613d400080950d562e2c2d5823d0d4e2dfc58e89a307120914483890910be22646bb8a2901320fbc908822305c62d3c130871b01d60ae49a8826d16ca0d3c3a74009800600545c6823b0015000e95393810005001e0088001012a08f41538b46800b00440008095047a2c4450d810880070f1440b800700220014004837f047a000404a8de3120243d448688010026000c9f18a7b001a2dd45a38a0700590036008823d000202546f1890d1002240487a85ab078a29ec00b8019047600dc0ac95ad001a2c6200cc011047a000404a8de3121a20041bf93e30cfa2d3200bd44d2b1e022a009c01100060f1411e8bc516160e9cac7955302b24f8c045803116ae04045b64009800a000c5f18bc700122ddc11d8be700262c4c2c28b6106f20aea009c01100062f8c0048b7704762f9c1d48005178e000404a823d10e608645b08b2f0e7e0a5419a8dce8013000c5f18005178e000404a83a3002622cc58985ad10e600245b0887510ee1cfc87a881b029e03ac10b91670115004e08b800317c60b5c0058be7064200145e385d927fe221c0458379289a2d82005c0b100fd00160088003047a000404a8005284a208c4868de317c6206c43b837d043200245978b77047601cc5f38381287900160028007802208f400080951626378c48688011166281c9f18a7b15f62c040398afc800b002c0038013002208f400080951bc624048779487121a200487a837f0b4a35fc0cc95532b1e35f4472826301161d5418c8005054a2cf2009c011000e08f40a38003000202545f18bbb06524e944048b2f022e014c16f8b768017004c1d3800a8027000c5f180b101ed002e0088003078a000404a823d06fe378c4868801001608ec18683cd0212004c34f400b802208f400080951bc62434400837f061a0f344a78d4f14f62c6c1318b4d166a07d417340078022000404a823d17ce378c4868801000e002c135826916622d2c03987f68017004400082eb0129001e1e28036800700440018001065a08f404a800700160dfc6b98de28027000403940078022000c000823d0f2202542b381a7093a04241cf82191615000e339800f000e000427a80130032150c3c1877d16f2000c007801309ea000400c85430f06005a00cc011084219641a2806080270f144ef89310026005e0088007047a00041968b7714c2242444c80950b561a9c3c883c516d628a41f78315044624748454013801e004449884f503c6477400985990f8e393c36980191cad004e0088001065a1e4404a823d002e004c127801929ca04241358311113e2f9a00cc0110002072c04a823d0d4e1b943708bbb0c0a2f9a009c01100020cb411e809521b21a9c44e8bbb17ce521c309891b116620040098346802f004434d86d2800700440008007065a025411e8003004e2c0449b8b4c800f24c4003400b8ace2f1a003c3c50f22001c084801702d9001e00883a3065a08f4135820b0016001a00bc011000208f404a810500264384003c87521ea001a009c01107360e041708052801b2bfc0298b3280170044000832d047a133c04a4007a6462eea002c011001e17643de8001012a08f400f8b6b022a11eca4393190a8d000600782a90042028c002800109c6004427a8345018d00060078157000e0f144ef800f000a100c01087c30be6002c000801b005d0006008800700320f1401080fd004a00042e782890c15002e002840523de004a002c0130032008400383c5003a4bdc0118017005200ac002826f0022173c1448170800b004400787c301d218ccab19573004a002c00685cf0512001491c8574805700441974029801e004400383c50042006400e92f70046005c3e180e902d206c402f84990b3203941978500802f003c3e180e90722005c00880d10d12195c11d800104ea173c14482af02e1) (q (ReplayFast.packedGroup 3 0x17643de8001012a08f423d86b726da06144898917108e1ff4278835100c50026008800f000e00143de80030002025411e8009170216942ec8b7f08f64db44048913022a045c08c884716ca022c278936880130044007828f000e00143ee80030002025411e873717161a9c2d58b7f0d6e00dc91f8259142e0af408b83850712098c5b28b4f02422c72003c011001e000404a8523001216b40038015000a1f7411e853d047226e4a1f8b7701162eec194847b143628940ba8819123e27b2004c015162200144dc8b01274e0e82003c0110002001404a823d0d4e026c2d58007011a285c35b8b08800f004411e8005002a) (ReplayFast.packedGroup 1 0x3800316fe000c0038001000a025400585ab0d562e2a002c009000e001400182790115002e008800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32808 : (runProg 6 (evenMask 217) (s32808,get4 s32808 0) p32808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7509,(R u1 Z3 1)⟩,⟨Z1095,Z4436,Z1095,Z1095⟩,⟨Z1753,Z5175,Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3620,Z7703,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1238 84),Z4608,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z1905 109),Z5724,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2663 84),(R Z6813 u118 118),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z502,Z3873,Z502,Z502⟩,⟨Z1395,(R (R Z4756 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2133,Z6088,Z2133,Z2133⟩,⟨(R (R Z2888 u118 118) u128 128),Z6984,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4048 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R (R Z7187 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7535,(R u65 Z29 65)⟩,⟨Z1124,Z4474,Z1124,Z1124⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6596,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z265,Z3682,(R (R Z7747 u64 64) u128 128),Z265⟩,⟨Z1304,(R Z4639 u103 103),Z1304,Z1304⟩,⟨Z1963,(R Z5795 u103 103),Z1963,Z1963⟩,⟨(R Z2731 u118 118),Z6848,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z554,(R (R Z3979 u8 8) u72 72),Z554,Z554⟩,⟨(R u12 Z1419 12),(R (R Z4804 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨Z2958,(R (R Z7035 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z934,Z4179,Z934,Z934⟩,⟨Z1553,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6410,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3068 44),(R (R Z7247 u64 64) u128 128),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R Z7607 u118 118),(R u65 Z62 65)⟩,⟨Z1169,Z4530,Z1169,Z1169⟩,⟨(R u44 Z1826 44),(R Z5543 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3762,(R Z7803 u118 118),(R Z299 u72 72)⟩,⟨Z1347,Z4666,Z1347,Z1347⟩,⟨Z2002,Z5974,Z2002,Z2002⟩,⟨Z2807,Z6887,Z2807,Z2807⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4009 u8 8) u72 72),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u84 Z1454 84),(R (R Z4820 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨Z2989,Z7089,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1019 84),Z4342,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1594 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7314,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7661,(R u1 Z100 1)⟩,⟨Z1200,Z4579,Z1200,Z1200⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6714,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z4706,Z1370,Z1370⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨Z2841,(R (R Z6931 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4027 u8 8) u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2254 44),Z6248,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3018,Z7131,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4392 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4900 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6500,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3234 u64 64),(R (R (R Z7391 u64 64) u118 118) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7513,(R u1 Z14 1)⟩,⟨Z1102,Z4450,Z1102,Z1102⟩,⟨Z1760,Z5429,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R (R Z7722 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),Z4614,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1931,(R Z5764 u103 103),Z1931,Z1931⟩,⟨(R u84 Z2669 84),Z6820,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3877,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1405,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1405,Z1405⟩,⟨(R u44 Z2151 44),Z6114,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2892 u118 118) u128 128),Z6993,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4138,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3048,Z7206,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R (R Z7545 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1143 u118 118),Z4486,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1813 u103 103),Z5480,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6612 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,Z3691,(R (R Z7765 u64 64) u128 128),Z281⟩,⟨Z1317,(R Z4644 u103 103),Z1317,Z1317⟩,⟨(R Z1974 u118 118),Z5816,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2749,(R (R Z6855 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z3992 u8 8) u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1426,(R (R Z4808 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 Z2197 44),Z6156,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2965,Z7045,Z2965,Z2965⟩⟩,⟨⟨(R Z958 u20 20),Z4187,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z4872 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),Z6420,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3082,(R (R Z7264 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7629 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1182,Z4546,Z1182,Z1182⟩,⟨Z1830,Z5558,Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z6676 u118 118),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u15 Z318 15)⟩,⟨Z1353,Z4671,Z1353,Z1353⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨Z2818,Z6897,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4013 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2239 u108 108),Z6202,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2993,Z7096,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1023 84),Z4358,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1628 u64 64),(R (R Z4888 u8 8) u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2384 45),Z6472,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,(R (R Z7342 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R Z7673 u118 118),(R u1 Z104 1)⟩,⟨Z1210,Z4584,Z1210,Z1210⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨Z2626,Z6752,Z2626,Z2626⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1380,Z4716,Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),Z6058,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2847,(R Z6954 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4032 u8 8) u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1493 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2259 44),Z6258,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3029,Z7141,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1039 84),Z4410,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5089,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),Z6524,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3259 u128 128),Z7489,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R (R Z7521 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1111,Z4460,Z1111,Z1111⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7733,(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z4619,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,Z5776,Z1943,Z1943⟩,⟨(R u84 Z2673 84),Z6831,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,⟨Z1409,(R (R Z4765 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2171,Z6124,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z7003,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4155,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),(R Z6384 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z7232,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R (R Z7565 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1147 u118 118),Z4506,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3733,Z7773,Z291⟩,⟨Z1327,Z4651,Z1327,Z1327⟩,⟨Z1983,Z5850,Z1983,Z1983⟩,⟨Z2757,(R Z6869 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z3998 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1440,(R (R Z4812 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2209,(R (R Z6168 u64 64) u128 128),Z2209,Z2209⟩,⟨Z2978,Z7050,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z968 84),Z4322,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3100 u128 128),(R Z7278 u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,Z7643,(R u65 Z70 65)⟩,⟨Z1191,Z4556,Z1191,Z1191⟩,⟨Z1834,Z5587,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3794,(R Z7833 u118 118),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1357,Z4683,Z1357,Z1357⟩,⟨Z2038,Z6014,Z2038,Z2038⟩,⟨Z2831,Z6906,Z2831,Z2831⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6222,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2997,Z7118,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1027 84),Z4367,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z4892 u8 8) u72 72),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z6480,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3183,Z7347,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R (R (R Z7681 u64 64) u118 118) u128 128),(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4591 u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1866 u108 108),Z5667,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2650 u20 20),(R (R Z6763 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u12 Z471 12),Z3847,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1384,Z4726,Z1384,Z1384⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z2856,(R Z6966 u118 118),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4038 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2263 44),(R Z6276 u118 118),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3033,Z7150,Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1044 29),Z4416,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z5117,Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z6534,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7529,(R u65 Z25 65)⟩,⟨Z1119,Z4466,Z1119,Z1119⟩,⟨Z1786,Z5454,Z1786,Z1786⟩,⟨(R u113 Z2521 113),(R Z6584 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3675,(R (R Z7740 u64 64) u128 128),Z247⟩,⟨(R u93 Z1287 93),(R Z4627 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,Z5782,Z1951,Z1951⟩,⟨Z2705,Z6840,Z2705,Z2705⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3885,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1413,(R (R Z4800 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2183 u108 108),Z6132,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,Z7013,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z923 84),Z4163,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1533 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3061,Z7238,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z7583 u118 118),(R u1 Z42 1)⟩,⟨Z1155,Z4515,Z1155,Z1155⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z6654 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3741,(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z295 u72 72)⟩,⟨Z1333,Z4660,Z1333,Z1333⟩,⟨Z1998,(R Z5935 u118 118),Z1998,Z1998⟩,⟨Z2796,(R (R Z6882 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z4003 u8 8) u72 72),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1446,(R (R Z4816 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2231,Z6182,Z2231,Z2231⟩,⟨Z2985,(R (R Z7067 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z988,Z4334,Z988,Z988⟩,⟨(R u93 Z1581 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7307,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,Z7652,(R u1 Z90 1)⟩,⟨Z1196,Z4564,Z1196,Z1196⟩,⟨(R u44 Z1838 44),(R Z5609 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2604 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u1 Z408 1)⟩,⟨Z1362,Z4691,Z1362,Z1362⟩,⟨Z2047,Z6034,Z2047,Z2047⟩,⟨(R Z2837 u103 103),(R Z6912 u118 118),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4023 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1485 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2250 44),(R (R Z6231 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3006,(R Z7123 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1031 84),Z4382,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1646 80),(R (R Z4896 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7369 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7689,(R u65 Z128 65)⟩,⟨Z1231,Z4599,Z1231,Z1231⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R Z2654 u20 20),(R (R Z6778 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,⟨Z1390,Z4732,Z1390,Z1390⟩,⟨(R u109 Z2116 109),Z6080,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,(R Z6977 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z830,(R (R Z4043 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 Z1501 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R (R Z7169 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1077 93),Z4430,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,Z5125,Z1737,Z1737⟩,⟨(R u49 Z2504 49),Z6546,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3327,(R (R Z7500 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7510,(R u1 Z7 1)⟩,⟨Z1096,(R Z4439 u103 103),Z1096,Z1096⟩,⟨Z1755,Z5176,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6558,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3632,(R (R Z7704 u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R u84 Z1240 84),Z4610,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z1906 109),Z5749,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,(R (R Z6817 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,⟨Z1396,(R (R Z4757 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2136,(R (R Z6098 u64 64) u128 128),Z2136,Z2136⟩,⟨(R Z2889 u118 118),(R Z6987 u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4130,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z7202,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7536,(R u65 Z30 65)⟩,⟨Z1132,Z4478,Z1132,Z1132⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3684,(R Z7754 u118 118),Z267⟩,⟨Z1307,(R Z4640 u103 103),Z1307,Z1307⟩,⟨(R Z1971 u118 118),Z5800,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2736,Z6850,Z2736,Z2736⟩⟩,⟨⟨Z558,(R (R Z3980 u8 8) u72 72),Z558,Z558⟩,⟨Z1420,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1420,Z1420⟩,⟨(R Z2188 u108 108),Z6148,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2959,Z7039,Z2959,Z2959⟩⟩,⟨⟨Z936,Z4180,Z936,Z936⟩,⟨(R u29 Z1554 29),(R (R Z4869 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u44 Z3072 44),Z7248,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z7611 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1170,Z4531,Z1170,Z1170⟩,⟨(R u44 Z1827 44),Z5545,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3763,Z7804,Z300⟩,⟨Z1348,Z4667,Z1348,Z1348⟩,⟨Z2003,Z5984,Z2003,Z2003⟩,⟨Z2810,Z6890,Z2810,Z2810⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4010 u8 8) u72 72),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u84 Z1457 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2236 u108 108),Z6194,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z7092,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1020 84),Z4350,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1604 u79 79),(R (R Z4885 u8 8) u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2365 109),Z6460,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7319 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R Z7662 u118 118),(R u1 Z101 1)⟩,⟨Z1201,Z4580,Z1201,Z1201⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6715,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z4710,Z1374,Z1374⟩,⟨Z2068,Z6052,Z2068,Z2068⟩,⟨Z2843,Z6946,Z2843,Z2843⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4028 u8 8) u72 72),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6250,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3023,(R (R Z7136 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1036 84),Z4394,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4901 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7516,(R u1 Z18 1)⟩,⟨Z1105,Z4454,Z1105,Z1105⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u1 Z206 1)⟩,⟨Z1254,Z4615,Z1254,Z1254⟩,⟨Z1936,(R Z5767 u103 103),Z1936,Z1936⟩,⟨(R u84 Z2670 84),Z6821,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3878,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,(R (R Z4761 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u44 Z2152 44),Z6118,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2895 49),Z6995,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,⟨(R u29 Z1510 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,Z7209,Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z7555,Z35⟩,⟨(R Z1144 u118 118),Z4487,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1814 u103 103),(R Z5484 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6614,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3718,(R (R Z7767 u64 64) u128 128),Z282⟩,⟨Z1321,(R Z4647 u103 103),Z1321,Z1321⟩,⟨(R Z1975 u118 118),(R Z5832 u103 103),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2750,Z6857,Z2750,Z2750⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3994 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1429 12),(R (R Z4809 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 Z2198 44),Z6160,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2970,Z7047,Z2970,Z2970⟩⟩,⟨⟨(R Z959 u20 20),Z4314,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z4873 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z6428,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3087,(R Z7267 u118 118),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7633,(R u65 Z67 65)⟩,⟨Z1184,Z4547,Z1184,Z1184⟩,⟨Z1831,(R Z5563 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R Z6680 u118 118),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R (R Z7814 u64 64) u128 128),(R u15 Z320 15)⟩,⟨Z1354,Z4672,Z1354,Z1354⟩,⟨Z2033,Z6006,Z2033,Z2033⟩,⟨Z2820,Z6901,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4014 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),Z6210,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2994,(R (R Z7106 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1024 84),Z4362,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4889 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),(R Z6474 u118 118),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3180 u64 64),Z7343,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7674,(R u65 Z115 65)⟩,⟨Z1216,Z4586,Z1216,Z1216⟩,⟨Z1860,Z5660,Z1860,Z1860⟩,⟨Z2628,Z6756,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1381,Z4722,Z1381,Z1381⟩,⟨(R (R Z2079 u72 72) u103 103),Z6062,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2850,Z6956,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4034 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6260,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3030,(R (R Z7144 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1040 84),Z4412,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6528,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3260 u128 128),Z7490,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7522,(R u65 Z22 65)⟩,⟨Z1114,Z4462,Z1114,Z1114⟩,⟨Z1770,Z5444,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6578,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7735,(R u65 Z233 65)⟩,⟨Z1278,Z4620,Z1278,Z1278⟩,⟨Z1945,Z5777,Z1945,Z1945⟩,⟨(R u84 Z2674 84),Z6835,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3882,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1410,(R (R Z4766 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2179,Z6126,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R Z7004 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4156,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1530 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,(R Z7233 u118 118),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7567,(R u1 Z39 1)⟩,⟨Z1148,Z4507,Z1148,Z1148⟩,⟨Z1819,Z5505,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3735,(R (R Z7775 u64 64) u128 128),Z292⟩,⟨Z1328,Z4652,Z1328,Z1328⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨Z2787,(R (R Z6873 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z3999 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u84 Z1441 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨Z2979,(R (R Z7052 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z969 84),Z4324,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6436,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z7646,(R u65 Z71 65)⟩,⟨Z1192,(R Z4559 u103 103),Z1192,Z1192⟩,⟨(R u44 Z1835 44),Z5595,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3795,(R Z7834 u118 118),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1358,Z4684,Z1358,Z1358⟩,⟨Z2041,(R (R Z6026 u64 64) u128 128),Z2041,Z2041⟩,⟨(R Z2834 u103 103),Z6907,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z696 u13 13),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1477 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2247 44),Z6224,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2998,Z7119,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1028 84),Z4368,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1638 80),(R (R Z4893 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6484,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7351,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R (R Z7684 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4592 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1868 u108 108),Z5671,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2651 u20 20),Z6768,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z472 12),Z3854,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1385,Z4727,Z1385,Z1385⟩,⟨(R u45 Z2084 45),Z6070,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,(R (R Z6970 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4039 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),Z6280,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,(R (R Z7151 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1065,Z4418,Z1065,Z1065⟩,⟨Z1733,Z5118,Z1733,Z1733⟩,⟨(R u49 Z2497 49),Z6536,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z7497,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R (R Z7530 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1120,Z4467,Z1120,Z1120⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2522,Z6586,Z2522,Z2522⟩⟩,⟨⟨Z255,Z3677,Z7742,Z255⟩,⟨(R u93 Z1292 93),(R Z4628 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z5785,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6842,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3886,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1414,(R (R Z4801 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z6134,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z924 84),Z4164,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨(R u44 Z3062 44),Z7240,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R (R Z7587 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1158,Z4519,Z1158,Z1158⟩,⟨(R u44 Z1823 44),Z5527,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2558 113),(R Z6656 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3756,(R (R Z7793 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1337,Z4662,Z1337,Z1337⟩,⟨Z1999,Z5954,Z1999,Z1999⟩,⟨Z2797,(R (R Z6883 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4006 u8 8) u72 72),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u84 Z1448 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨Z2986,Z7082,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1016 84),Z4336,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1583 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z6452,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7308,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7654,(R u1 Z91 1)⟩,⟨Z1197,Z4575,Z1197,Z1197⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R u113 Z2605 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3803,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u1 Z420 1)⟩,⟨Z1363,Z4698,Z1363,Z1363⟩,⟨(R Z2052 u8 8),Z6035,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2838 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4024 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z6232 u64 64) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3009,Z7124,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1032 84),Z4384,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1649 80),(R (R Z4897 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2409 109),Z6494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3209 u118 118),(R (R Z7376 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7693,(R u65 Z129 65)⟩,⟨(R u84 Z1232 84),Z4600,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z1873 45),Z5695,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z6797,Z2659,Z2659⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨Z1392,(R (R Z4753 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u109 Z2121 109),(R Z6082 u118 118),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2876,Z6979,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4044 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6292 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3041,Z7177,Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1082 93),Z4431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z5150,Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R Z6550 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7501,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R Z7511 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1099,Z4442,Z1099,Z1099⟩,⟨Z1756,Z5190,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3633,(R Z7707 u118 118),(R u84 Z183 84)⟩,⟨Z1242,Z4611,Z1242,Z1242⟩,⟨(R Z1920 u103 103),Z5752,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,Z6818,Z2666,Z2666⟩⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,⟨Z1400,(R (R Z4758 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u44 Z2147 44),(R (R Z6100 u64 64) u128 128),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z2890 u118 118) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4134,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3046,Z7203,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7537,(R u65 Z31 65)⟩,⟨Z1135,Z4479,Z1135,Z1135⟩,⟨Z1811,Z5478,Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3688,(R (R Z7758 u64 64) u128 128),(R Z268 u8 8)⟩,⟨Z1309,(R Z4642 u103 103),Z1309,Z1309⟩,⟨Z1972,Z5811,Z1972,Z1972⟩,⟨Z2743,(R Z6851 u118 118),Z2743,Z2743⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z3990 u8 8) u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1423 12),(R (R Z4806 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2189,(R Z6150 u118 118),Z2189,Z2189⟩,⟨Z2962,Z7040,Z2962,Z2962⟩⟩,⟨⟨Z953,Z4184,Z953,Z953⟩,⟨(R u29 Z1555 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3074 u64 64),Z7251,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7618 u118 118),(R u65 Z64 65)⟩,⟨Z1172,Z4539,Z1172,Z1172⟩,⟨Z1828,Z5547,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3765,(R (R Z7807 u64 64) u128 128),(R u15 Z314 15)⟩,⟨Z1349,Z4668,Z1349,Z1349⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨Z2815,Z6892,Z2815,Z2815⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4011 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z4822 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2237 u108 108),Z6198,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1021 84),Z4354,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,(R (R Z4886 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2382,Z6462,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7331 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7663,(R u1 Z102 1)⟩,⟨Z1203,Z4582,Z1203,Z1203⟩,⟨Z1854,Z5618,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z4714,Z1375,Z1375⟩,⟨Z2070,Z6054,Z2070,Z2070⟩,⟨Z2844,Z6949,Z2844,Z2844⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4030 u8 8) u72 72),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6252,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3026,Z7137,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1037 84),Z4402,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4902 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6516 u118 118),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7396 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z7519,(R u65 Z19 65)⟩,⟨Z1107,Z4455,Z1107,Z1107⟩,⟨Z1762,Z5434,Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z7729 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨Z2671,Z6823,Z2671,Z2671⟩⟩,⟨⟨(R Z508 u76 76),Z3879,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1407,(R (R Z4762 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u49 Z2902 49),(R Z6996 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z905 u20 20),Z4143,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3050,Z7213,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7556 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1145 u118 118),Z4494,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1815,Z5490,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6616,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3719,Z7770,Z283⟩,⟨Z1322,(R Z4648 u103 103),Z1322,Z1322⟩,⟨(R Z1976 u118 118),(R Z5836 u103 103),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2752,(R Z6858 u118 118),Z2752,Z2752⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z3995 u8 8) u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1432 12),(R (R Z4810 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 Z2199 44),Z6164,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2975,(R Z7048 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R Z960 u20 20),Z4316,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4874 u8 8) u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2338 45),(R Z6430 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3093,Z7269,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z7634,(R u65 Z68 65)⟩,⟨Z1186,Z4551,Z1186,Z1186⟩,⟨(R u44 Z1832 44),Z5581,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2588 49),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3774,(R (R Z7816 u64 64) u128 128),(R Z323 u8 8)⟩,⟨Z1355,Z4679,Z1355,Z1355⟩,⟨Z2035,(R Z6010 u118 118),Z2035,Z2035⟩,⟨Z2822,Z6903,Z2822,Z2822⟩⟩,⟨⟨Z671,(R (R Z4015 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z6218,Z2241,Z2241⟩,⟨Z2995,Z7114,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1025 84),Z4364,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4890 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6476 u118 118),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3181 u64 64),Z7344,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R Z7677 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4587,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1863,(R Z5664 u103 103),Z1863,Z1863⟩,⟨Z2634,(R Z6759 u118 118),Z2634,Z2634⟩⟩,⟨⟨(R u12 Z460 12),Z3842,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1382,Z4723,Z1382,Z1382⟩,⟨(R (R Z2080 u72 72) u103 103),Z6064,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2852,(R (R Z6958 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4035 u8 8) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6264,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3031,(R Z7147 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1041 84),Z4414,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5093,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),Z7491,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7525,(R u65 Z23 65)⟩,⟨Z1117,Z4463,Z1117,Z1117⟩,⟨Z1782,Z5445,Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7736 u118 118),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),(R Z4623 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z5778,Z1946,Z1946⟩,⟨Z2675,(R (R Z6838 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1411,(R (R Z4767 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2180,Z6128,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4159 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1531 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3055 44),Z7234,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7577 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1149,Z4510,Z1149,Z1149⟩,⟨(R u44 Z1820 44),Z5508,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2552 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3738,(R Z7782 u118 118),Z293⟩,⟨Z1329,Z4656,Z1329,Z1329⟩,⟨Z1987,Z5870,Z1987,Z1987⟩,⟨Z2789,(R Z6875 u118 118),Z2789,Z2789⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4000 u8 8) u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1443,(R (R Z4814 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2229,Z6178,Z2229,Z2229⟩,⟨Z2982,Z7054,Z2982,Z2982⟩⟩,⟨⟨Z979,Z4326,Z979,Z979⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3102 u108 108),(R Z7284 u118 118),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7648,Z88⟩,⟨Z1193,(R Z4560 u103 103),Z1193,Z1193⟩,⟨(R u44 Z1836 44),Z5605,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2602 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3797,(R (R (R Z7836 u64 64) u118 118) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1359,Z4686,Z1359,Z1359⟩,⟨Z2042,(R (R Z6028 u64 64) u128 128),Z2042,Z2042⟩,⟨Z2835,Z6908,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 Z2248 44),Z6228,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2999,Z7120,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1029 84),Z4370,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1640 80),(R (R Z4894 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2396 45),Z6488,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R Z7686 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u84 Z1228 84),Z4594,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1869 u108 108),(R Z5672 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2652 u20 20),Z6771,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u12 Z475 12),Z3855,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1388,Z4730,Z1388,Z1388⟩,⟨(R u109 Z2110 109),Z6072,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2864 u64 64),Z6971,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4040 u8 8) u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,(R (R Z7162 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1070 93),Z4422,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,Z5120,Z1735,Z1735⟩,⟨(R u49 Z2500 49),Z6538,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3321,Z7498,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7533,(R u65 Z27 65)⟩,⟨Z1121,Z4468,Z1121,Z1121⟩,⟨Z1789,(R Z5465 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z3679,(R Z7743 u118 118),Z256⟩,⟨(R u93 Z1293 93),(R Z4636 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R Z6843 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3927,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u12 Z1416 12),(R (R Z4802 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2185 u108 108),Z6136,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2949,(R (R Z7026 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z927,Z4167,Z927,Z927⟩,⟨(R u93 Z1535 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3066 44),Z7242,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R (R Z7596 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1160,(R Z4523 u103 103),Z1160,Z1160⟩,⟨Z1824,Z5528,Z1824,Z1824⟩,⟨(R Z2574 u118 118),Z6658,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z297 u72 72),Z3758,(R (R Z7795 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1341,Z4663,Z1341,Z1341⟩,⟨Z2000,Z5958,Z2000,Z2000⟩,⟨Z2801,Z6884,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4007 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u84 Z1450 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2233,Z6188,Z2233,Z2233⟩,⟨Z2987,Z7085,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4338 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6454,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7310,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7655 u118 118),(R u1 Z92 1)⟩,⟨Z1198,Z4576,Z1198,Z1198⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z434 65)⟩,⟨Z1368,Z4702,Z1368,Z1368⟩,⟨(R Z2055 u8 8),Z6046,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2839 u103 103),Z6920,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4025 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6238,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3012,(R (R Z7127 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1033 84),Z4386,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1654 u128 128),(R (R Z4898 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,(R Z7383 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R (R Z7696 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u84 Z1234 84),Z4606,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z1879 45),Z5701,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2660,(R Z6801 u118 118),Z2660,Z2660⟩⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,⟨Z1393,(R (R Z4754 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u109 Z2122 109),(R Z6084 u118 118),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2885,Z6980,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4046 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z7180,Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1083 93),Z4434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5158,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R Z6552 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7502,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,Z7512,(R u1 Z11 1)⟩,⟨Z1101,Z4444,Z1101,Z1101⟩,⟨Z1759,Z5422,Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3635,(R (R Z7711 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1245 84),Z4612,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1924,(R Z5762 u103 103),Z1924,Z1924⟩,⟨(R u84 Z2667 84),Z6819,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z505,Z3876,Z505,Z505⟩,⟨Z1402,(R (R Z4759 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u44 Z2150 44),Z6108,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2891 u128 128),Z6992,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4136,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3047,Z7204,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R (R Z7538 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1142,(R Z4483 u103 103),Z1142,Z1142⟩,⟨(R Z1812 u103 103),Z5479,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6606,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3689,(R (R (R Z7762 u64 64) u118 118) u128 128),(R Z270 u8 8)⟩,⟨Z1316,(R Z4643 u103 103),Z1316,Z1316⟩,⟨(R Z1973 u118 118),Z5813,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2748,Z6853,Z2748,Z2748⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z3991 u8 8) u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1425 12),(R (R Z4807 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2191 44),Z6154,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2964,Z7044,Z2964,Z2964⟩⟩,⟨⟨(R Z957 u20 20),Z4186,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4871 u8 8) u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2335 45),Z6416,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R (R Z7256 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R (R (R Z7626 u64 64) u118 118) u128 128),(R u65 Z65 65)⟩,⟨Z1174,Z4542,Z1174,Z1174⟩,⟨(R u44 Z1829 44),Z5550,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2579 49),(R Z6674 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R Z7808 u118 118),(R u15 Z315 15)⟩,⟨Z1350,Z4670,Z1350,Z1350⟩,⟨Z2031,Z5994,Z2031,Z2031⟩,⟨Z2817,(R Z6896 u118 118),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4012 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2238 u108 108),Z6200,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,(R (R Z7094 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1022 84),Z4356,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1627 u16 16),(R (R Z4887 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2383 45),Z6464,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7332,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R (R Z7666 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1205,Z4583,Z1205,Z1205⟩,⟨Z1856,Z5651,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6748,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3827,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z4715,Z1376,Z1376⟩,⟨Z2073,Z6056,Z2073,Z2073⟩,⟨Z2846,Z6950,Z2846,Z2846⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4031 u8 8) u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6256,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3028,Z7139,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1038 84),Z4408,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4903 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z6520,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3258 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7520,(R u65 Z20 65)⟩,⟨Z1108,Z4458,Z1108,Z1108⟩,⟨Z1763,Z5439,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R (R Z7731 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),Z4618,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1940,Z5775,Z1940,Z1940⟩,⟨(R u84 Z2672 84),(R (R Z6828 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z509 u76 76),Z3880,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1408,(R (R Z4764 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2170,Z6122,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u20 20),Z4151,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R Z6382 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z7227,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R (R (R Z7560 u64 64) u118 118) u128 128),(R u1 Z37 1)⟩,⟨(R Z1146 u118 118),Z4502,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1817 u103 103),Z5497,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6618,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3729,(R Z7771 u118 118),Z290⟩,⟨Z1323,Z4650,Z1323,Z1323⟩,⟨Z1981,Z5847,Z1981,Z1981⟩,⟨Z2754,(R (R Z6862 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z3996 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1435 u20 20),(R (R Z4811 u8 8) u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2203,(R (R Z6166 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2976,Z7049,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z967 84),Z4318,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1566 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),(R Z6432 u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R Z7642 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1187,Z4555,Z1187,Z1187⟩,⟨(R u44 Z1833 44),Z5585,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2589 49),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3793,(R (R Z7817 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1356,Z4682,Z1356,Z1356⟩,⟨Z2036,(R Z6012 u118 118),Z2036,Z2036⟩,⟨Z2828,Z6905,Z2828,Z2828⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4016 u8 8) u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2243 44),Z6220,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2996,(R (R Z7117 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1026 84),Z4366,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z4891 u8 8) u72 72),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z6478,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3182 u64 64),Z7345,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z7678 u118 118),(R u65 Z117 65)⟩,⟨(R Z1223 u20 20),Z4588,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1865 u108 108),Z5666,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2649,Z6760,Z2649,Z2649⟩⟩,⟨⟨Z465,Z3845,Z465,Z465⟩,⟨Z1383,Z4724,Z1383,Z1383⟩,⟨(R (R Z2081 u72 72) u103 103),Z6066,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2853,Z6962,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4036 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6272,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3032,Z7148,Z3032,Z3032⟩⟩,⟨⟨Z1042,Z4415,Z1042,Z1042⟩,⟨Z1712,Z5112,Z1712,Z1712⟩,⟨(R u49 Z2493 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z7492,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z7528,(R u65 Z24 65)⟩,⟨Z1118,Z4464,Z1118,Z1118⟩,⟨Z1783,Z5452,Z1783,Z1783⟩,⟨(R u113 Z2519 113),(R Z6582 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3671,Z7738,Z244⟩,⟨(R u93 Z1286 93),(R Z4624 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z5780,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6839,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3884,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1412,(R (R Z4799 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2182,Z6130,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R Z7011 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4162,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1532 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3060 44),(R (R Z7237 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7578,(R u1 Z41 1)⟩,⟨Z1154,Z4514,Z1154,Z1154⟩,⟨Z1821,Z5522,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3739,(R (R Z7786 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1330,Z4659,Z1330,Z1330⟩,⟨Z1996,Z5871,Z1996,Z1996⟩,⟨Z2795,(R (R (R Z6877 u64 64) u118 118) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4002 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1444 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,Z6180,Z2230,Z2230⟩,⟨Z2984,Z7064,Z2984,Z2984⟩⟩,⟨⟨Z980,Z4332,Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z6444,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7291 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R (R Z7651 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1195,Z4563,Z1195,Z1195⟩,⟨Z1837,Z5607,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3799,(R (R Z7839 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,Z4687,Z1360,Z1360⟩,⟨Z2044,Z6030,Z2044,Z2044⟩,⟨(R Z2836 u103 103),Z6909,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4022 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z6230 u64 64) u128 128),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3005,Z7122,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1030 84),Z4374,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1644 80),(R (R Z4895 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R Z3207 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7688,(R u65 Z127 65)⟩,⟨Z1229,Z4596,Z1229,Z1229⟩,⟨(R Z1870 u108 108),Z5674,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2653 u20 20),(R Z6774 u118 118),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z476,Z3857,Z476,Z476⟩,⟨Z1389,Z4731,Z1389,Z1389⟩,⟨(R u109 Z2115 109),Z6078,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2865 u64 64),Z6973,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4042 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1500,(R (R Z4847 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2304 45),Z6288,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R (R (R Z7166 u64 64) u118 118) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1076 93),Z4426,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,Z5124,Z1736,Z1736⟩,⟨(R u49 Z2502 49),Z6540,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7534 u118 118),(R u65 Z28 65)⟩,⟨Z1122,Z4470,Z1122,Z1122⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6592,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z264,Z3680,Z7745,Z264⟩,⟨(R u93 Z1299 93),(R Z4638 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1961,(R Z5793 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2726 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3978 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1417,(R (R Z4803 u8 8) u72 72),Z1417,Z1417⟩,⟨(R Z2186 u108 108),Z6138,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2953,(R (R (R Z7030 u64 64) u118 118) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z929,Z4178,Z929,Z929⟩,⟨(R u93 Z1536 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6408,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,Z7244,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R (R Z7604 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1167,Z4527,Z1167,Z1167⟩,⟨Z1825,Z5541,Z1825,Z1825⟩,⟨Z2575,Z6660,Z2575,Z2575⟩⟩,⟨⟨Z298,Z3759,(R (R Z7796 u64 64) u128 128),Z298⟩,⟨Z1345,Z4664,Z1345,Z1345⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨Z2802,Z6885,Z2802,Z2802⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4008 u8 8) u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1452,(R (R Z4819 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2234,Z6190,Z2234,Z2234⟩,⟨Z2988,Z7086,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4340 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1592 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z6456,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7311,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R (R Z7659 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1199,Z4578,Z1199,Z1199⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6713,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R (R Z7850 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1369,Z4703,Z1369,Z1369⟩,⟨(R Z2056 u8 8),Z6048,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2840,(R Z6927 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z722,(R (R Z4026 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1488 93),(R (R Z4835 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2253 44),Z6244,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3017,Z7128,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1034 84),Z4388,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4899 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6498,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7697,Z141⟩,⟨Z1236,Z4607,Z1236,Z1236⟩,⟨(R u45 Z1885 45),Z5712,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u84 Z2661 84),(R (R Z6805 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨Z1394,(R (R Z4755 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z6086,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4047 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6354,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z7185,Z3043,Z3043⟩⟩,⟨⟨Z1091,Z4435,Z1091,Z1091⟩,⟨Z1752,Z5174,Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6554,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32808 ok32808)
