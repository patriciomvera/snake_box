import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s30952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 129754184122416) (lf 57349)) (node (lf 125906229502117) (lf 783712103512260636) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 105560633245760) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 1153022668266995739) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778629) (lf 10201096216) (lf 8707691955289546227748) (lf 10268778629)) (node (lf 130304007577771) (lf 819741998700740638) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745161) (lf 891797947497889800) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880275) (lf 6789077433839769534472) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 13087719478) (lf 8781478938181588418608) (lf 29139004465157)) (node (lf 16308936883) (lf 11543314476) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 1130511268542185492) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 8781623031379431981064) (lf 2056435) (lf 2056435))) (node (node (lf 10330428896601853558792) (lf 783709902878392344) (lf 9445705852119044259910) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 105565196386356) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9445525680646158417940) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3309923) (lf 134153572876356) (lf 1597587)) (node (lf 1035923583015338118) (lf 864776895194464284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664705601592) (lf 917576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1130538759554515012) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 878300893987373086) (lf 9445777891021384646692) (lf 10537246859)) (node (lf 26941189316623) (lf 1144001175227007006) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958091) (lf 10403020812) (lf 1958091) (lf 1958091)) (node (lf 69826975031351) (lf 7231862342004387381256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670533) (lf 116553870311491) (lf 9002983982254581809200) (lf 117108525670533)) (node (lf 103916265447589) (lf 11543642156) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 1130494776001740822) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023743041) (lf 7969786150348663422988) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 7969822186296669536392) (lf 819738701508034584) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499739) (lf 12080513076) (lf 499739) (lf 499739)) (node (lf 843811) (lf 792724802137096230) (lf 843811) (lf 843811)) (node (lf 3391797) (lf 118757322850326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 135255500439656) (lf 11074117765)) (node (lf 3825508361) (lf 9371900838335818137628) (lf 3825508361) (lf 3825508361)) (node (lf 1614019) (lf 14227865684) (lf 1614019) (lf 1614019)) (node (lf 69826572574827) (lf 1130538760896692312) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171591) (lf 94568939356204) (lf 7305739406784581795878) (lf 1171591)) (node (lf 131403384971407) (lf 139648580960286) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1130533258238197772) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 9445480638052814864392) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 917539) (lf 9076680890955053170744) (lf 100615582834835)) (node (lf 65424767508503) (lf 864786792409727022) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 1153059503383511062) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 9445480641351349747726) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 954846691403137048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 12214435894) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 9445525681745670045718) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 9076545771971115532324) (lf 4765048839)) (node (lf 11745452171) (lf 9371720695450234617886) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 698139315229851656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856946225) (lf 1153059509289091182) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1450125) (lf 13087653934) (lf 8560262118987189125158) (lf 1450125)) (node (lf 4362477613) (lf 7822239236948668891180) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 1130522263255973902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 9002839845076273135624) (lf 17248985273) (lf 17248985273))) (node (node (lf 7895918115861830975622) (lf 711652308840333336) (lf 9003083065844430651448) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9371909855430677545006) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 14496784472) (lf 1663131) (lf 1663131)) (node (lf 3326229) (lf 134150351650836) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140077751713934) (lf 711654510547943452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 105559559307328) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 1130538758212337712) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 135250937036836) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 140749300564016) (lf 286739)) (node (lf 1026919682631049378) (lf 7822230220953321111580) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 891820488761327684) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 878288799225069596) (lf 7305793448880598712356) (lf 2885804043)) (node (lf 130304007577765) (lf 9371765731446508404766) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123517960) (lf 1044920334828765192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1675403390463279188) (lf 96766150443016) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86321931657363) (lf 12885426211) (lf 7305793455477668479024) (lf 86321931657363)) (node (lf 1482805) (lf 11543347244) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1130522263658627092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634747966) (lf 8707908112678497615880) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 84122774184073) (lf 95667712540696) (lf 8707908156658962727000) (lf 84122774184073)) (node (lf 12416639157) (lf 12080185396) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 882795697320525860) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 8781478922788425629716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 127556637229126) (lf 1409359877)) (node (lf 3825524773) (lf 864776897878818844) (lf 3825524773) (lf 3825524773)) (node (lf 106115557171377) (lf 14227767372) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224444023324234301610) (lf 1044943975603830854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 878307491057238046) (lf 9076897052742051069988) (lf 11610988677)) (node (lf 61026049810447) (lf 10603823134) (lf 61026049810447) (lf 61026049810447)) (node (lf 1630351) (lf 747682759690207244) (lf 1630351) (lf 1630351)) (node (lf 13798732086115580952630) (lf 8707601867903835865096) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822230218758660702340) (lf 963886874261880867) (lf 9445777897618454413360) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 810743596881182766) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210304249880) (lf 882790749182656534) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249059008) (lf 7969822179145682452492) (lf 17249059008) (lf 17249059008))) (node (node (lf 237595) (lf 7822284261949826400280) (lf 237595) (lf 237595)) (node (lf 516123) (lf 7822284278442500816950) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 882796794684669990) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 134150485868566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3342709) (lf 134156391448686) (lf 13221798021)) (node (lf 7046897713) (lf 85769423945756) (lf 7046897713) (lf 7046897713)) (node (lf 1613893) (lf 14362083414) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 1071984265065775208) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480971) (lf 94565516541987) (lf 8781478932684030279718) (lf 10671480971)) (node (lf 8781505959783715651750) (lf 783720899605282860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 1153006726154289164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001717) (lf 7969786148149640167432) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171548823) (lf 139651063988336) (lf 8707755016679445807160) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 954858784151896110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 8707745986390446866446) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 83570400690200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 963870382258569270) (lf 1400987) (lf 1400987)) (node (lf 7852630117) (lf 1130504673351368752) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 9445705825730765193238) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7305703376888051138596) (lf 13355786375)) (node (lf 26941055131661) (lf 783713203023888414) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430036103) (lf 10402988040) (lf 14430036103) (lf 14430036103)) (node (lf 62129722695729) (lf 9445363544462503018504) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 107214464221236) (lf 9076770953051996094502) (lf 1543675923)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1098963530759962638) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248887001) (lf 7969876220142187741192) (lf 17248887001) (lf 17248887001))) (node (node (lf 7896026205551422750854) (lf 9371657641756916432920) (lf 8560181070686570725444) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 11677859886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 16846225512) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 6789140490831622602772) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 6715389547731715719196) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 963875879145537600) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 108862791794726) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 127555697705016) (lf 1204357)) (node (lf 1368103) (lf 9371756723147742019612) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 963886874261880904) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266164902) (lf 1044942876092203076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 864776894858919964) (lf 7969885242734605287460) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 864777996316704798) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 1130534357481406472) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662549) (lf 118756383326216) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670547) (lf 116561319460936) (lf 9445615768031868780592) (lf 117108525670547)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358953199) (lf 9445831918823750402056) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119309428007063) (lf 810731502253277208) (lf 9076897093423981297774) (lf 119309428007063)) (node (lf 106115288703129) (lf 954862083492184116) (lf 106115288703129) (lf 106115288703129)) (node (lf 12987084341976450695256) (lf 1044925283906158628) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375405) (lf 9445795896623801139220) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 140750776959046) (lf 4630618117)) (node (lf 3288653833) (lf 10469572636) (lf 3288653833) (lf 3288653833)) (node (lf 1153027620231151800) (lf 786508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110016382146554406048989228) (lf 1130537660177088582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750411) (lf 963877533244899358) (lf 7305703377987562766374) (lf 25840603750411)) (node (lf 91277957880799342247591950) (lf 9371900839435329765406) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 6789149491433807593480) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 117660831318102) (lf 9076897059339120836656) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7896026214343152943150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 1044920335768289302) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 91268994875406) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 105563317338136) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 9076536757075279380502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3309943) (lf 140753998184566) (lf 1543577607)) (node (lf 1400875) (lf 139648446742556) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 917600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 1130538761970434152) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 11544059948) (lf 7305793449980110340134) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 7084360466799689891884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 16845488142) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001705) (lf 9076590792574226530312) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615985488019) (lf 17047249022) (lf 8707836081472738623544) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 1144009971320029230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 16845766704) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 6789077440436839301140) (lf 3293453) (lf 3293453))) (node (node (lf 10551960965571011592206) (lf 1143997876692451352) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 100063075106870) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 1130522265537675312) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 101166076067876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 878297595049787416) (lf 8781442902787499622436) (lf 11208417415)) (node (lf 59926403915789) (lf 6715425577628246376478) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577312605488510992432) (lf 6493920521460625080328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 864791188510081078) (lf 9445795906519405789222) (lf 14161207443)) (node (lf 105564995961004) (lf 864785692898099244) (lf 105564995961004) (lf 105564995961004)) (node (lf 103366625961301253300994070) (lf 1130493676355878932) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913527000) (lf 9445615746041636225032) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48929945346069) (lf 774702703623634968) (lf 8707836088069808390212) (lf 48929945346069)) (node (lf 35737953558581) (lf 819754095744565300) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 15973179502) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 774704904257503260) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 954868680561950784) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 1044936279022436408) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 130853024677926) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 140749837434936) (lf 1335431)) (node (lf 127005875364007) (lf 7896026204447548293148) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 14362001480) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932933) (lf 13087506460) (lf 9002983975657512042532) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 954849988058873886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1130538755527983112) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443416757) (lf 140746616209416) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 589891) (lf 9076689893756261417008) (lf 99516071190661)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 1153006726691160084) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099197104318) (lf 140746884644876) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119309428007049) (lf 7084369463003828371480) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992472) (lf 117659824472116) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585337444088922200) (lf 1130533259848810532) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3359023) (lf 96767089967126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 135254426697816) (lf 10000343173)) (node (lf 7046750217) (lf 10469605404) (lf 7046750217) (lf 7046750217)) (node (lf 565315) (lf 963886874932985940) (lf 565315) (lf 565315)) (node (lf 15906717868) (lf 1130533263338471512) (lf 15906717868) (lf 15906717868))) (node (node (lf 10671480971) (lf 1144021518340046878) (lf 9002803832771928522790) (lf 10671480971)) (node (lf 105015240155303) (lf 86868935573534) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1130522263121756172) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836371475) (lf 1144031966183538774) (lf 7969876246530466807864) (lf 47830836371475)) (node (lf 1499191) (lf 9371765740242601426990) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1098963531296833558) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 140747018862606) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606868) (lf 963853888912982040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 12214403126) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 7305703369191469744150) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 7969741127546529169444) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7895981169550786134046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276495052932) (lf 698134917183275016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718383) (lf 1130537662727225452) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171593) (lf 864786790262095907) (lf 8707755006783841157158) (lf 1171593)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 828747553117241358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798329) (lf 7969822176946659196936) (lf 16577798329) (lf 16577798329))) (node (node (lf 118208171532423) (lf 702645112269930520) (lf 9445705844422462865464) (lf 118208171532423)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 13154607172) (lf 1728715) (lf 1728715)) (node (lf 3326223) (lf 96766955749396) (lf 3326223) (lf 3326223))) (node (node (lf 855771350710796430) (lf 7084261378811794538524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 1144014369366868022) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 1130533260654116912) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 127554355527716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 878307490654584856) (lf 7231952429390097743908) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 810734801861902366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986913395) (lf 9002677715489687502856) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 963870386754863158) (lf 7305739412282139934768) (lf 46731190509587)) (node (lf 7717953587) (lf 94563100852268) (lf 7717953587) (lf 7717953587)) (node (lf 122610110881991) (lf 1130500273425743892) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153056760108089528) (lf 9002902895471056437256) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 31337759285257) (lf 774702705234247704) (lf 9445795923012080205892) (lf 31337759285257)) (node (lf 35737953558553) (lf 864790089602433076) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 16510050422) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 9002758786880050085908) (lf 3408159) (lf 3408159))) (node (node (lf 3557072901) (lf 6715398554930970476572) (lf 3557072901) (lf 3557072901)) (node (lf 4228309023) (lf 963875879816708160) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 1130534360702631992) (lf 7986798631) (lf 7986798631)) (node (lf 3490135) (lf 101166881374256) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 130853695766576) (lf 155655)) (node (lf 125905692565637) (lf 783712104586002460) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 12885688384) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 1153022670079524920) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572078723204) (lf 13087473688) (lf 9002839860469435924516) (lf 83572078723204)) (node (lf 130303739125925) (lf 819742000042917918) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098123534404) (lf 1130512367248523272) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577880243) (lf 7969669054559328321544) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509573) (lf 1144021519950659638) (lf 9002839867066505691184) (lf 46731190509573)) (node (lf 12282388627) (lf 1144008871808401452) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 891797948303196180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 9002983960264349253640) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988180) (lf 783709903146827800) (lf 9445777909713082318918) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 954862082686779444) (lf 4362543129) (lf 4362543129)) (node (lf 8523603999) (lf 792723704772952100) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 7231952420594004721684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 135253084520516) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 864776895462899740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806492703664705601584) (lf 139646433361992) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040960235) (lf 1153059506470518852) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 819741998096760862) (lf 9003074047650059616292) (lf 11610988683)) (node (lf 61026184060967) (lf 954849988058906654) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663119) (lf 9396248588) (lf 1663119) (lf 1663119)) (node (lf 13798732086116386390102) (lf 7305649318299359805448) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136348821) (lf 1335372) (lf 9076770958549554233392) (lf 117110136348821)) (node (lf 101716973625493) (lf 1144008871808729132) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 792718756635082774) (lf 53332287234073) (lf 53332287234073)) (node (lf 70927023611969) (lf 9002803818478277361676) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 972878684850667656) (lf 819738702581776408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1007677) (lf 1144013269855240244) (lf 1007677) (lf 1007677)) (node (lf 942187) (lf 828753601303609382) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 140753058660456) (lf 13221601413)) (node (lf 7046897701) (lf 963856089681149980) (lf 7046897701) (lf 7046897701)) (node (lf 1630403) (lf 14227996756) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 1153059507812696152) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745353871) (lf 107213927055404) (lf 7969822193439333613606) (lf 11745353871)) (node (lf 131404458746023) (lf 783720897994670124) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 1071941932861472780) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 6789194527430081380360) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 1335408) (lf 9445615772429915291704) (lf 118207768879251)) (node (lf 65424633258023) (lf 864786793483468846) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007691) (lf 11007123492) (lf 1007691) (lf 1007691)) (node (lf 3482023) (lf 9445525677347623534606) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 116558433779736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 7896161326730020814902) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1153012774474874918) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 7969822184643240591382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9445480653445977653284) (lf 9597689991)) (node (lf 15772016811) (lf 6715398556030482104350) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1130484879457419272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 70926084202601) (lf 1153059509691744372) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1450121) (lf 1144021519413788718) (lf 8707836071577133973542) (lf 1450121)) (node (lf 7583703085) (lf 7896026213243641315372) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 1044920335231418382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 9076626821371245559816) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026205551489900690) (lf 711652310450946072) (lf 9076897063737167347768) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 95665028595758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 14496522328) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 135249863294996) (lf 3162391) (lf 3162391))) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 12885491776) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 1153018272033013808) (lf 16443547845) (lf 16443547845)) (node (lf 3342663) (lf 140748495257636) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 7896017197248293535772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 116553870311496) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 1130512371275055172) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 7969876235535350530084) (lf 9597722763)) (node (lf 103915728511117) (lf 864777994706092062) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 1130531058946473992) (lf 1925323) (lf 1925323)) (node (lf 1675403390463148084) (lf 101164197019656) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 99516071190675) (lf 12886237248) (lf 7969876242132420296752) (lf 99516071190675)) (node (lf 64325255864371) (lf 1144008871808434220) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 1044920335634071572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634616894) (lf 9445777875628221857800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101715094462613) (lf 9371729699350954491928) (lf 9445795934007196483672) (lf 101715094462613)) (node (lf 106115288719513) (lf 954862082686812212) (lf 106115288719513) (lf 106115288719513)) (node (lf 2089183) (lf 1130511269615927332) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 9002839851673342902292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 129755660517446) (lf 2483101701)) (node (lf 2617548809) (lf 105563585773596) (lf 2617548809) (lf 2617548809)) (node (lf 141300197695665) (lf 1144030862041055308) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 1130531063107223622) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 107212987531294) (lf 9445831934216913190948) (lf 11611119757)) (node (lf 61026049777679) (lf 1144001175227039774) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 1130494775330652172) (lf 1958031) (lf 1958031)) (node (lf 17114783987) (lf 9002749773083725561864) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957683957892) (lf 14227767331) (lf 9445795912016963928112) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384981) (lf 1130511268676403222) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 9002839847275296391180) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 7896071238244798824472) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 7896071254737473241142) (lf 1007679) (lf 1007679)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 135249997512726) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7231862348606289805445) (lf 3228023) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 10469769244) (lf 7046832137) (lf 7046832137)) (node (lf 46734412161093) (lf 14362214486) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584176538450182190) (lf 1130534363923857512) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745222795) (lf 94568939651116) (lf 9002839861568947552294) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 783720900679024684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762089264516544363790356) (lf 1153059502712422412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896681) (lf 8560081958509419560968) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615582834823) (lf 17046683683) (lf 8781541992974418231352) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 963865983540854830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 9445804900524521013262) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 10201333784) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 963870383332311094) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 882802294390292528) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 9445795897723312766998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 13087146019) (lf 7969786163542802956324) (lf 10134610055)) (node (lf 26941055082509) (lf 783713204097630238) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777927) (lf 16845438984) (lf 15503777927) (lf 15503777927)) (node (lf 70926084186161) (lf 5534689829625983565832) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10134659219) (lf 12080144436) (lf 9445705834526858215462) (lf 10134659219)) (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254295) (lf 1153059502846640142) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248886969) (lf 8560172030501967134728) (lf 17248886969) (lf 17248886969))) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 8707755023276515573828) (lf 1253401)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 15838961772) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 7231862348601457147924) (lf 3522841) (lf 3522841))) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 12885524544) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449944167) (lf 1130512370469748792) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 118758396592166) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 129754720993336) (lf 1597573)) (node (lf 3691372583) (lf 819740898920677404) (lf 3691372583) (lf 3691372583)) (node (lf 17114325167) (lf 116555749425224) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 107212853313564) (lf 8560262117887677497380) (lf 1155085)) (node (lf 6936768500368374268044) (lf 864777997390446622) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1098963530357309448) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 127552476479496) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 117660831105096) (lf 7969885249331675054128) (lf 86321931657349)) (node (lf 64325255864341) (lf 9371900847131911159852) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 1098963531162615828) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099734106334) (lf 101164465455116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094446217) (lf 810731503327019032) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 116560312827956) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348696) (lf 1062939679260966939) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 9076897043945958047764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 127557845188696) (lf 2483200005)) (node (lf 7046832167) (lf 1144000075715379228) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231151792) (lf 917580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13429720636300764741676) (lf 1130538759688732742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603750407) (lf 107212987826206) (lf 7969786164642314584102) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 963857188119035934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 891797947766325260) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 7231871349203642138632) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 14362001475) (lf 9445831940813982957616) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 819750796135940142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374647448) (lf 1130531059885998102) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227907) (lf 96766553096206) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 954846689523990552) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 954863182198407222) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 6494001593950499291158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3342711) (lf 6494001601647080685604) (lf 2617319431)) (node (lf 3154485291) (lf 6641602572536254922782) (lf 3154485291) (lf 3154485291)) (node (lf 125358554259650) (lf 139646433362016) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114718439) (lf 1153059508886437992) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879440525) (lf 11543273516) (lf 7969876236634862157862) (lf 11879440525)) (node (lf 1450033) (lf 810742496027377708) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 738675560569667598) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001689) (lf 9445525674049088651272) (lf 17249001689) (lf 17249001689))) (node (node (lf 118208171532435) (lf 6346382606463792283672) (lf 8781623057767711047736) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 11677564974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 12349300792) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 139648178307096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 12214599734) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 1044931880975925296) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 107763145932836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 878300893584719896) (lf 9002803831672416895012) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 810734799177547806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242032) (lf 6789068426640514777096) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 9445804913718660546598) (lf 7748434236364146507923)) (node (lf 1466419) (lf 864785693971841068) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 747682760227078164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913526968) (lf 7969885227341442498568) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759301641) (lf 774702703892070424) (lf 9076770969544670511172) (lf 31337759301641)) (node (lf 3825655861) (lf 100067638165556) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 16846274670) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 6789149498030877360148) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 774704905331245084) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 954868681635692608) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 1130531062167699512) (lf 7986864231) (lf 7986864231)) (node (lf 3359063) (lf 134151559610406) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 108864805060676) (lf 1597575)) (node (lf 127005338427527) (lf 819740900531290140) (lf 127005338427527) (lf 127005338427527)) (node (lf 70922862534705) (lf 1144031961552699464) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638249700) (lf 1098986071620747332) (lf 15638249700) (lf 15638249700))) (node (node (lf 42334217674757) (lf 1144021518205829148) (lf 9076770951952484466724) (lf 42334217674757)) (node (lf 8707709974640019669132) (lf 86867861635102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1153059502443986952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1103514964915290292) (lf 6125057697579801018376) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 1597512) (lf 9445624775231123537968) (lf 117108257235077)) (node (lf 101716973740181) (lf 9371909854331165917228) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 1153059503249293332) (lf 48934106505241) (lf 48934106505241)) (node (lf 9408965512754617893054) (lf 7305658327697637818380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 819738700165857304) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 9371909858729212428340) (lf 516157) (lf 516157)) (node (lf 1585337444088905816) (lf 1130537657895387172) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3408175) (lf 101165136543766) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 140751984918616) (lf 11074084997)) (node (lf 3825606693) (lf 1144000075715411996) (lf 3825606693) (lf 3825606693)) (node (lf 581699) (lf 117661971955796) (lf 581699) (lf 581699)) (node (lf 130307833233580) (lf 1130534362850115672) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 9076590809066900946982) (lf 11745222795)) (node (lf 97318524477583) (lf 10603986974) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309182611) (lf 1044920335097200652) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 8707610875103090622472) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 1335392) (lf 8560172056890246201400) (lf 47832447049751)) (node (lf 65424767508531) (lf 864786790799114286) (lf 65424767508531) (lf 65424767508531)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (node (lf 3318163) (lf 7969732108252646506510) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 83570400526360) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1144014369366540342) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 1098969578946330662) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 7969786155846221561878) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 11745468587) (lf 774706003769131038) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 1144045712696983726) (lf 1153059509154873452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1450127) (lf 878307492130979886) (lf 8781541983078813581350) (lf 1450127)) (node (lf 4362477615) (lf 9371756731943835041836) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 882790748645785614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577667257) (lf 8560117987306438590472) (lf 16577667257) (lf 16577667257))) (node (node (lf 118209782210711) (lf 85772107743256) (lf 8707908139066776682552) (lf 118209782210711)) (node (lf 135802102669479) (lf 963865984212058158) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 13154345028) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 101165002326036) (lf 3178773) (lf 3178773))) (node (node (lf 999886538786652302) (lf 711654507863588892) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 139650191573046) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 1071953478740197424) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 129753378816036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 107212584845336) (lf 7305739405685070168100) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 98966650126366) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 1130504670667014152) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577896691) (lf 9076464691784659927048) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 963877534855512118) (lf 7969822198936891752496) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 954857684640268332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 828747553519894548) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153055660596461752) (lf 9445624753240890982408) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 48929945329673) (lf 774702706307989528) (lf 9003083072441500418116) (lf 48929945329673)) (node (lf 3825655833) (lf 7896071253637961613364) (lf 3825655833) (lf 3825655833)) (node (lf 8523620447) (lf 16846340214) (lf 8523620447) (lf 8523620447)) (node (lf 3440927) (lf 9076545763175022510100) (lf 3440927) (lf 3440927))) (node (node (lf 29140078338053) (lf 783712101901647900) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 963875880890449984) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 1130537659237564472) (lf 6912794663) (lf 6912794663)) (node (lf 3539287) (lf 107763951239216) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 134152230699056) (lf 548871)) (node (lf 125906229436549) (lf 95667980976156) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 12885819456) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 1153022668267544632) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 1144021517937393688) (lf 9076626836764408348708) (lf 1006739467)) (node (lf 103915728511141) (lf 819742001116659742) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101460469257547055112) (lf 972862740790706184) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224480056519836713138) (lf 90169080578056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 963875879145439267) (lf 9076626843361478115376) (lf 46732801187861)) (node (lf 16308953267) (lf 954857684640301100) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 1130512368053829652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 9076770936559321677832) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560988168) (lf 7822203197156533583896) (lf 9445795924111591833670) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 963869282075738164) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 828752501791981604) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 7969822183543728963604) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3178857) (lf 140750642741316) (lf 1089541)) (node (lf 8486322024707295297670) (lf 7822284264148849655836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664705568816) (lf 17046683720) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906726091) (lf 972886381565771846) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 878301993499017246) (lf 9445795905419894161444) (lf 95118293049483)) (node (lf 61026184060943) (lf 963857187447865374) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827015) (lf 16845471756) (lf 1827015) (lf 1827015)) (node (lf 13798732086116386258998) (lf 7969732104954111623176) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6641530511650192507012) (lf 622659) (lf 9445705840024416354352) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438565912) (lf 1130500273559961622) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70926084087873) (lf 7231952416195958210572) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 972878684850651272) (lf 100065759117336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 139650057355316) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1130504672680280102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 129752439291926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 135255768875116) (lf 11074183301)) (node (lf 7046733833) (lf 117658213859356) (lf 7046733833) (lf 7046733833)) (node (lf 1663171) (lf 139652204838996) (lf 1663171) (lf 1663171)) (node (lf 69826438324271) (lf 1062977065811017832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302671) (lf 954857684640038947) (lf 8560118003799113007142) (lf 1302671)) (node (lf 131403384938639) (lf 783720898263105580) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 1098963530625744908) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 7231916385199915925512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421443301511) (lf 917571) (lf 7969885253729721565240) (lf 87421443301511)) (node (lf 65424633258007) (lf 105564793733166) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 11006861348) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 9002839848374808018958) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 963853889584152600) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 1153059504457252902) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 8707691947592964833302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 783713201413275678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 698140414741495816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856913457) (lf 76974940848136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96766553849992) (lf 878301994975412276) (lf 8781623047872106397734) (lf 96766553849992)) (node (lf 62126769446957) (lf 819749696624312364) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 9445561702846107680776) (lf 16443580601) (lf 16443580601))) (node (node (lf 7896026202252887867526) (lf 711652311524687896) (lf 9445831945212029468728) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 11677728814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 16846094424) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 140747421515796) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 9371657643955939688476) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 1144019866924679232) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1153059505128341552) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 96768163708966) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 108863999754296) (lf 1106053)) (node (lf 1026919682161262724) (lf 810733702350274588) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292319) (lf 6443073608) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 972885282054144068) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 819740898585133084) (lf 8707745998485074772004) (lf 13624254603)) (node (lf 130304812916909) (lf 864777994974527518) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663115) (lf 1130533257969762312) (lf 1663115) (lf 1663115)) (node (lf 13724904574675183108148) (lf 107761266884616) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 12885450816) (lf 8560172052492199690288) (lf 117108257235091)) (node (lf 64324987412517) (lf 7896161321232462676012) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 1130531059751780372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186097745982) (lf 9445795890026731372552) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101715094462601) (lf 6715425574329711493144) (lf 9076897081329353392216) (lf 101715094462601)) (node (lf 12953526455) (lf 98963563315252) (lf 12953526455) (lf 12953526455)) (node (lf 1826975) (lf 972867689868099620) (lf 1826975) (lf 1826975)) (node (lf 3375401) (lf 9076626827968315326484) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 134153707094086) (lf 4630585349)) (node (lf 7046750245) (lf 9371810766343270563868) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 117655261069388) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 954849988058832926) (lf 6789194543922755797030) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 7896161313535881281566) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 792718755963994124) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880279) (lf 9445471630853560107016) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 14227767363) (lf 9003083061446384140336) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7084369475098456277038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 972862741730230294) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 9445561705045130936332) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 864774697781821464) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 864791190456238134) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 140747555733526) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3252619) (lf 140753461313646) (lf 1105927)) (node (lf 7046897673) (lf 10469900316) (lf 7046897673) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 1144031961552912470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718443) (lf 1130537662458789992) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 107213927350316) (lf 9076626837863919976486) (lf 10671480967)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 698139315632504846) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896665) (lf 8707655911099364409352) (lf 16577896665) (lf 16577896665))) (node (node (lf 118207768879239) (lf 17046986878) (lf 9002902921859335503928) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 95663954657326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 11812429872) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 9076897040647423164430) (lf 3326217) (lf 3326217))) (node (node (lf 34636696838159) (lf 1143997876692320280) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056347) (lf 117659958689846) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 1130511270421233712) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 91270471270436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 8560081973902582349860) (lf 11208351879)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 738675560167014408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084153393) (lf 81372987424776) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 13087703092) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 12953460911) (lf 7822284272944942678060) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 698140415546802196) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248755897) (lf 8707745983091911983112) (lf 17248755897) (lf 17248755897))) (node (node (lf 13745439023113) (lf 6715389545532692463640) (lf 9445624786226239815748) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 819754093328646196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 15838699628) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 9002749779680795328532) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 774704902915325980) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1144019866924712000) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 972878684984377400) (lf 7986815079) (lf 7986815079)) (node (lf 3375445) (lf 127554489745446) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 130854232637496) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 819740899189112860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 14227767368) (lf 17114325151) (lf 17114325151)) (node (lf 7047274569) (lf 1130533261996294212) (lf 7047274569) (lf 7047274569))) (node (node (lf 42333143932939) (lf 963856087935901724) (lf 8707836070477622345764) (lf 42333143932939)) (node (lf 8707709976289488486564) (lf 105563719991326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153092) (lf 1130537656016338952) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443547861) (lf 129751499767816) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 13087146056) (lf 8560181059691454447664) (lf 99516339658901)) (node (lf 64324987297813) (lf 963864884700430380) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 1130537656821645332) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099734106302) (lf 118756651761676) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280490633) (lf 98966247473176) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 963869282746941492) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450695256) (lf 1062939682415673380) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457325) (lf 90170020102166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 129756868477016) (lf 4630683653)) (node (lf 3825524745) (lf 954848888547278876) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231119024) (lf 139646433361996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906717924) (lf 1044953871208480856) (lf 15906717924) (lf 15906717924))) (node (node (lf 1215997189164187654) (lf 10603749406) (lf 8560081975002093977638) (lf 1215997189164187654)) (node (lf 91277957943850287122137102) (lf 117658348077086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 7305658325498614562824) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 14362894422) (lf 9445840948013237714992) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 819750797209681966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1130533258909286422) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 130851414065166) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 83570400493592) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 963870381587365942) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 6789149499130388987926) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 6789149506826970382372) (lf 4764803079)) (node (lf 3020251147) (lf 6715389548831227346974) (lf 3020251147) (lf 3020251147)) (node (lf 116561454579844) (lf 17046683744) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773452463) (lf 1071986464089030764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171597) (lf 13087637548) (lf 8707745999584586399782) (lf 1171597)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771093) (lf 1130494775464869902) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249001657) (lf 7231952413996934955016) (lf 17249001657) (lf 17249001657))) (node (node (lf 118209782145171) (lf 6420169582758764707864) (lf 9002983986652628320312) (lf 118209782145171)) (node (lf 101717107957927) (lf 7896161322331974303790) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 16845832248) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 90169885884436) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 6641539521041959993372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 1144014369366736950) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 1130531061630828592) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 108862657576996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 878301993096364056) (lf 9076590807967389319204) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 810734799445983262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 792718755695558664) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161132323209264) (lf 7231790284410349322248) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1220629) (lf 954863182198366262) (lf 9076897053841562697766) (lf 1220629)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 1130494775867523092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760913395896) (lf 8560181037701221892104) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 9445705851019532632132) (lf 48929945346057)) (node (lf 31339772813337) (lf 9371765743541136310324) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832795804) (lf 16375832692) (lf 14832795804) (lf 14832795804)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 3557138469) (lf 94568469331996) (lf 3557138469) (lf 3557138469)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 135251071254566) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 118760409858116) (lf 1204363)) (node (lf 819750800901554310) (lf 100066027552796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 7516979272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925227) (lf 1130537660042870852) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 878297595452440606) (lf 9445705833427346587684) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 86868935376926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 698139315498287116) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023543) (lf 6493992579054663139336) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 139651063988296) (lf 8560262124484747264048) (lf 117110136316053)) (node (lf 99517816152213) (lf 94565516967980) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 16845553686) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105473) (lf 7969741114352389636108) (lf 2105473) (lf 2105473))) (node (node (lf 972861642219094152) (lf 7822239225953552613400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 98963563479092) (lf 499763) (lf 499763)) (node (lf 942181) (lf 1107975678689460260) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 107762206408726) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 129757942218856) (lf 13221568645)) (node (lf 3288637449) (lf 7896161312436369653788) (lf 3288637449) (lf 3288637449)) (node (lf 614467) (lf 9371909876321398472788) (lf 614467) (lf 614467)) (node (lf 15906668716) (lf 1098997066737025112) (lf 15906668716) (lf 15906668716))) (node (node (lf 1171595) (lf 878297596391964716) (lf 9445525690541763067942) (lf 1171595)) (node (lf 131403519221927) (lf 10604118046) (lf 131403519221927) (lf 131403519221927)) (node (lf 8929188018558074372242) (lf 1130531059214909452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 9002758780282980319240) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84023517546404981246148614) (lf 786499) (lf 8707746009480191049784) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 7822284274044454305838) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 1107970730551590934) (lf 1007711) (lf 1007711)) (node (lf 3326211) (lf 6789149494732342476814) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 10201169944) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 954863182198439990) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8707655918795945803798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 8707610890496253411364) (lf 2617434119)) (node (lf 11611234443) (lf 774706004842872862) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 698136016694919176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129856946281) (lf 1130537662861443182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879424137) (lf 963877534318641198) (lf 9002902911963730853926) (lf 11879424137)) (node (lf 7583703087) (lf 7084369473998944649260) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406036) (lf 1130512367651176462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985321) (lf 8707691939896383438856) (lf 17248985321) (lf 17248985321))) (node (node (lf 118209782145159) (lf 9371648634557661675544) (lf 9003074058645175894072) (lf 118209782145159)) (node (lf 135802102669463) (lf 963865985285799982) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 16845930564) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 107762072190996) (lf 3195157) (lf 3195157))) (node (node (lf 999903581552459926) (lf 7822131141761518780444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 954868679756546112) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 1130537658700693552) (lf 16443613413) (lf 16443613413)) (node (lf 3227975) (lf 130852890460196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143286557491204) (lf 963877532842246168) (lf 7969822192339821985828) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 9371756724247253647390) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 882790748243132424) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662547) (lf 82472499068936) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 107214598438966) (lf 8560118009296671146032) (lf 46731190542357)) (node (lf 12282405043) (lf 963864884029227052) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1130504671472320532) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 8560262102494514708488) (lf 1040507) (lf 1040507))) (node (node (lf 48932092846101) (lf 94568200896536) (lf 8560262136579375169606) (lf 48932092846101)) (node (lf 4362543157) (lf 864790090944610356) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 17181139072) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 6789194534027151147028) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044026257412) (lf 783712102170083356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 1107986673805738040) (lf 16040927463) (lf 16040927463)) (node (lf 3211609) (lf 118759067680816) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 135251742343216) (lf 155659)) (node (lf 810742502000967812) (lf 9371729701549977747484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575583) (lf 1144019866925006912) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 1153059505665212472) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 711654507528044572) (lf 9445561718239270469668) (lf 2885787659)) (node (lf 97318390243469) (lf 100066161770526) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527523827993837576) (lf 1130522262853320712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 107215269527616) (lf 9445561724836340236336) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 94565516804140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 972862741596012564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70927023792239) (lf 9445705818034183798792) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10330573028832560971784) (lf 783709904489005080) (lf 9445831952908610863174) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 98962489540660) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 1130504672546062372) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 8707691946493453205524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3211625) (lf 118760544075846) (lf 872488965)) (node (lf 3288653861) (lf 7896071240443822080028) (lf 3288653861) (lf 3288653861)) (node (lf 11806492703664571351088) (lf 116555749425228) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040943787) (lf 1130522267014070342) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 864777994370547742) (lf 9003083054849314373668) (lf 10537246853)) (node (lf 25841409253391) (lf 86867861667870) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958087) (lf 738675560435449868) (lf 1958087) (lf 1958087)) (node (lf 13798700558169410289718) (lf 8560027915313891016712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822122132367603810436) (lf 1597516) (lf 8707908134668730171440) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 7896017207143898185774) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 1130504671606538262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067201) (lf 7305739392490930634764) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269787) (lf 864774696171208728) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 864791189114060854) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 882796796832153638) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 130851950936086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 140753327095916) (lf 13221666949)) (node (lf 3825606665) (lf 9371909845535072895004) (lf 3825606665) (lf 3825606665)) (node (lf 1728707) (lf 117655261151318) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 1130533264412213352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433743) (lf 963864884028997667) (lf 8707691956389057855526) (lf 1433743)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 1107970729880502284) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 7305703361494888349704) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985504407) (lf 1597552) (lf 8560181064089500958776) (lf 100615985504407)) (node (lf 65424633159703) (lf 9371810776238875213870) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 16845668388) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 9445561706144642564110) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873420) (lf 117657945423896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 9371900852629469298742) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 828759098861748272) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 9445561710542689075222) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 7231916400593078714404) (lf 11208302727)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1130485978969063432) (lf 15503909063) (lf 15503909063)) (node (lf 70926084186217) (lf 7969624018563054534664) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 963877534721294388) (lf 9002983976757023670310) (lf 1204243)) (node (lf 7583834161) (lf 819749697698054188) (lf 7583834161) (lf 7583834161)) (node (lf 65426915254343) (lf 1130533258372415502) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 7305793433487435923464) (lf 16443449529) (lf 16443449529))) (node (node (lf 7896026205551489900678) (lf 86871619387416) (lf 7969885260326791331908) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 1144009971320225838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 15570526312) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 6125057704176870785044) (lf 3326231) (lf 3326231))) (node (node (lf 352291) (lf 6641602571436743295004) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 954868679756578880) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 882806692436803640) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 101166210285606) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 118759604551736) (lf 1138821)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 622664) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 1130522266879852612) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 9445615761434799013924) (lf 11476787339)) (node (lf 130304812884133) (lf 7896071241543333707806) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1071941932593037320) (lf 15772246155) (lf 15772246155)) (node (lf 1675403389523623988) (lf 108860778528776) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 99516339626131) (lf 13087801408) (lf 8707746005082144538672) (lf 99516339626131)) (node (lf 31339638464533) (lf 954857686519414828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1130533258775068692) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 9076897037348888281096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119307280507017) (lf 810731500911099928) (lf 9445795942803289505896) (lf 119307280507017)) (node (lf 12416639129) (lf 12080218164) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 1130522264732368932) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 9076680871163843870740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 135253218738246) (lf 1409392645)) (node (lf 3825606695) (lf 963856087936204828) (lf 3825606695) (lf 3825606695)) (node (lf 9445602264933595545776) (lf 14362001484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162339885) (lf 1130534361642156102) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1171471) (lf 963857187447529502) (lf 7231916401692590342182) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 116558836432926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1130504670935449612) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 6494001586253917896712) (lf 16577880247) (lf 16577880247))) (node (node (lf 17044108140563) (lf 14228676692) (lf 9445804919216218685488) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 7822239238048180518958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 1130522263792844822) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 9076897039547911536652) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 864774698855563288) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 864791191529979958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3522871) (lf 8707601875600417259542) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3277175) (lf 135256305746036) (lf 1006706695)) (node (lf 10920940896786848186376) (lf 1144000075715706908) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 97926681115941660810297348) (lf 139652339056726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203773485231) (lf 1108013062084804712) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 11543085091) (lf 9445561719338782097446) (lf 11745222791)) (node (lf 8781505959783715618958) (lf 9371729710346070769708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237829) (lf 1130485979371716622) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577896633) (lf 9002803816279254106120) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782161559) (lf 17046683715) (lf 9076689898154307928120) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 11677532206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 11812167728) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 82473304375316) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 10201464856) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 9371909859828724056118) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 96768029491236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 783709901133471768) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 59926672416781) (lf 9371729702649489375262) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 1130493675550572552) (lf 48933166964805) (lf 48933166964805)) (node (lf 111225898279995991999184944) (lf 6124985639985762959368) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013723795) (lf 1144021519816441908) (lf 9445777892120896274470) (lf 12013723795)) (node (lf 12953460909) (lf 7896071249239915102252) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 10403086356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 9002893888271801679880) (lf 15638143161) (lf 15638143161))) (node (node (lf 31337759301653) (lf 7084324427007554584600) (lf 8560262135479863541828) (lf 31337759301653)) (node (lf 1515577) (lf 819754094670823476) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 16846258284) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 9076536755975767752724) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 7895981168451274506268) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 7896161332227578953792) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 1130522266074546232) (lf 7047274567) (lf 7047274567)) (node (lf 3391829) (lf 129753513033766) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 135252279214136) (lf 1204359)) (node (lf 100617059360903) (lf 7822239228152575868956) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 117654187327560) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7584161865) (lf 1071964473856475204) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888517) (lf 10469531676) (lf 8781623046772594769956) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 86866519457822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052438445024641036) (lf 1107970729612066824) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443547829) (lf 135249057988616) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 589859) (lf 8707755012281399296048) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 963864885774172204) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348809) (lf 1107970730417373204) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099733975230) (lf 135249326424076) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007061) (lf 9371756720948718764056) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 963869283820683316) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922204) (lf 1062939680268189732) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3506477) (lf 91269531746326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 130856380121176) (lf 4630814725)) (node (lf 7046897703) (lf 963856087936237596) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620096901296) (lf 17046683724) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307833233580) (lf 1130531064315183192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 8707655927592038826022) (lf 9961448981879698046982)) (node (lf 97318524510375) (lf 9371909846634584522782) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 972862741059141644) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 7969741112153366380552) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650327059) (lf 1144031961552699427) (lf 7305793459875714990136) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 100067235512366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1130534358420930582) (lf 761939) (lf 761939)) (node (lf 3285391) (lf 135249460641806) (lf 3285391) (lf 3285391))) (node (node (lf 10478164980977407000588) (lf 10201137176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 100062001168438) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 6789194535126662774806) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 7305658340891777351716) (lf 1543626759)) (node (lf 7181017131) (lf 7822194193255813709854) (lf 7181017131) (lf 7181017131)) (node (lf 125357547602052) (lf 17046683760) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911023) (lf 1130534364192292972) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879440521) (lf 878301994572759086) (lf 7969885243834116915238) (lf 11879440521)) (node (lf 35737416622125) (lf 810742498443296812) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 1130500273023090702) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 7305739390291907379208) (lf 16577798361) (lf 16577798361))) (node (node (lf 100615985488007) (lf 7084252369413516525592) (lf 9076770962947600744504) (lf 100615985488007)) (node (lf 105015777091751) (lf 954858786031042606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 13153894427) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 91269397528596) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572064459407374) (lf 6715326497336932417564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 12214730806) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 1062946279485440048) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 118758262374436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 864774695634100248) (lf 9445525689442251440164) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 7896017198347805163550) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 1130500272620437512) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132188991536) (lf 7969660047360073564168) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 29139004465171) (lf 954870335600754742) (lf 7231952435987167510576) (lf 29139004465171)) (node (lf 3557187603) (lf 9371810775139363586092) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748167) (lf 792718756500865044) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019664322756792) (lf 8707754990291166740488) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48932092846103) (lf 7895981166252251250712) (lf 9445777908613570691140) (lf 48932092846103)) (node (lf 4362543159) (lf 864790089333997620) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 16846323828) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 7969741118750436147220) (lf 3359007) (lf 3359007))) (node (node (lf 3020201989) (lf 9371720694350722990108) (lf 3020201989) (lf 3020201989)) (node (lf 4228309039) (lf 9371900858127027437632) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 1071957876786708536) (lf 7986798663) (lf 7986798663)) (node (lf 3424599) (lf 140748629475366) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3260771) (lf 127556503011396) (lf 1597579)) (node (lf 1035927981531652258) (lf 9371765730346996776988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96718788228421268288241712) (lf 786504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 810734798842003486) (lf 8707908128071660404772) (lf 9887797121270128132100)) (node (lf 1433647) (lf 10603790366) (lf 1433647) (lf 1433647)) (node (lf 1663175) (lf 1130484879725854732) (lf 1663175) (lf 1663175)) (node (lf 69826975260759) (lf 6789140484234552836104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626117) (lf 116553870311459) (lf 8707836077074692112432) (lf 99516339626117)) (node (lf 134702322573477) (lf 11543511084) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332377) (lf 738675561106538518) (lf 53332287332377) (lf 53332287332377)) (node (lf 70927023743073) (lf 7231916387398939181068) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 972878684850667668) (lf 7896026202248525037592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 12080382004) (lf 499755) (lf 499755)) (node (lf 942183) (lf 792724804284579878) (lf 942183) (lf 942183)) (node (lf 3277107) (lf 108861718052886) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 130857453863016) (lf 10000375941)) (node (lf 7046832165) (lf 116558702215196) (lf 7046832165) (lf 7046832165)) (node (lf 680003) (lf 116555749523540) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 1130537661385048152) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 810742494416699427) (lf 7231952430489609371686) (lf 10671480967)) (node (lf 131403384971431) (lf 1144001175227334686) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1062934733606715404) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 9076545756577952743432) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 87421443301523) (lf 1597536) (lf 9002893914660080746552) (lf 87421443301523)) (node (lf 65424767508519) (lf 7896071250339426730030) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 1130538756467507222) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 7231871352502177021966) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1143997876692156440) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 100063074943030) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1107976778201088038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 9076590800270807924758) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 9002758795676143108132) (lf 4764917767)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 1130481580922486792) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 70926084202605) (lf 1130538762373087342) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1155209) (lf 11677491246) (lf 9076689888258703278118) (lf 1155209)) (node (lf 62126769446959) (lf 819749695013699628) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 972862741193359374) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985305) (lf 8781478916191355863048) (lf 17248985305) (lf 17248985305))) (node (node (lf 6715326495144419672198) (lf 6420178589958019465240) (lf 9445795916415010439224) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 117659421818926) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056395) (lf 16845946950) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 118757188632596) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459918) (lf 711654509474201628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 963875879145504832) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 1107982275759226928) (lf 15906676933) (lf 15906676933)) (node (lf 3260743) (lf 134151425392676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778631) (lf 107212585173016) (lf 8560118002699601379364) (lf 10268778631)) (node (lf 97318390292621) (lf 7084369466302363254814) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 6493929528659879837704) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 12214362166) (lf 8707691961886615994416) (lf 46732801155093)) (node (lf 12148170899) (lf 94565516771372) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8707836055084459556872) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846089) (lf 9371720692151699734552) (lf 8707836089169320017990) (lf 48932092846089)) (node (lf 35737953542169) (lf 864790092018352180) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 17181925504) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9076590799171296296980) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 7895990175650529263644) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 9371909865326282195008) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 1130538758749208632) (lf 16577798375) (lf 16577798375)) (node (lf 3277145) (lf 127555160834096) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p30952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec1b444e38312020a26fc4df0a92138a3e7c4c3006a149c3fe880110b2202c3e78851089e167435352bd8e761a3295dc03901054ae635d8508a56f02d43ab87dca56b15cc0e152a18f9e216403092a0a56700d426180e9089e04f43e6876390ae1d8a955c44125551f563f087d50d4d4ac614f86488a531f3c26188590ffa14a2318c61f0c614abe15d920aa55b16d42db8022a557010c22b52a98bea1182953c6ab0b7d4a9602a9296a547162c38d48538f7a214a40ec859103a16923eac80b10a11cee39d87d48d531aa403e52a18fb6493a94fc35b044548160c5920488b3110422c52458e5a1de2131c263079d1aa692287ce8d4b06fc095459f8d52167c352529d805a142a22cc04708b14a6e3019210a53307b41115297887617dc2738462a52b10542c781dca5270a2c13f83cea52347643ed528f8fc24a3c30c45b98b72196a947c80b10514a3691d88248a1710e42e784c1089d142628485510a154a2e29692898966141a943c4c3089d4a1621c805f08e213b49419285027949062f184d124814a163b287dea50717dc2768462a503063c93fc06501050dae305806908d90da61b483bb06d51d5e4268756a4fb0044006815ea4f700340b04765906e1d9219bc6b30d6a058a199c33707660cca93cc1ab0dfa15ec200870b0efe074a8ebc07523ad49de0a485890a0d49d608b857309b9478620991e0a4e70f4c1ea8ad8a4e315342a3840f0e2d059e0b38f5b02f6403a0b3c17902fe3d7a0b1c167002e058a907c6b5241d49be93792711fb209048085271848a09347e8526f9d263a2c1218e84a4db07ac0208206a4d70fcc2be922a8c7b03ac09246398c7a16a431c4795907e1e52934c5e7041d1336266856281930324011526781d6058292dc5a70b52196a3c9d25b0f2549960758128a4c716142b1525b90b62182088c11124b549860f682258c1a089224ec40509391eee43483af0f961eea92fc34d24bb218c3d4c8550f51496e2b9842683bf10440ef41c7835a071a92cc7db24af2164421525583de09740115253880a10b2928c0190b7d493e2fd846188761182926c43b00c2118a925c785108b20dc422524983da18242df52478c12019c110524590b21d223ecc7d910ae1d1a921cdfb061e34523f8c8550fe14906220803d08b11a062df87010d02158a91fc3f1083d48f61eb8420889b10e4226445d8876117291dc8570fb148e691c923b1fda089c7ec523b847e08cc7e652399f9e3ffc1168fe48cfb1c0433e8562a46f03ac09352358b1e105438c51ad881a46b2915d22b0b2948ce37f85870d8a1c5a918c1ab07f204c40e9522f88121bfc35587270e2d48b62cb922b884614e640a88170f8d07760d781dc893b096c17482cc8933126429c849ca453159c28e8590a44f102438c52258e821dea911cc0318a21c8462a443783d600ec2f28325041910d621b83b10869488602384548e6312e425485048e5f002c398872ea43f1bfc35587170aa21a1290ec5970e1a473e8ce880c8ed30ba48e3400590aa1da2000c0050002473a90dc4130e3548662ec8452a42f176c30d474ba3f21d2a90ac1ed044148460f692109367110c4d9521383da183c110521186b2088a907c40f0e2948361b3850705fa12cc095520b83da180c11052098d321bda903c4430c0211b23ffc2fd06c91cde39b87ff0a4d19fe0d6867ea40b03ac0b2471b8dfe1c6a10ec1ed0439480e2208458908f11040f5804900451d7600180010eb920c642b88308e771cec42344ff893e129427f8562a403179c0248456a3ff202c3ea475d820e1d7429351fd89ca149a4d9c4fd08d91d8626189b28e7f1cfc3b04091836602428fdc2b9056e0f3a8e7c527239e113a8fcc8370ffd19fe2b183b903910c7e18f85e50cfe1a6a8fbc4a9094e0b328f2c3b505991dde8f28776a3eb18fc16651f3901a165a8f8c6ff044a1824306871aa3df183411151ed83da08928f5c0eb02bd47a606882cca3cf0fa40e251e590be20328f1c1210222008a08dc10d0236008a0e2c5730389077e2c681af01a2077a8f0c6ff0b16196438c51df83da183c11251dd87c610ca8edc7d10e9f21343a751d3835a474a8e6c7d30ebf20dc3af482d909a20b23aed1cd0eb9476642c87cea3af183c11147f390be1fca8eac72d101d1fe642d87928fef205c3fc47418e821fda3d6c7f9102e1eb28e9c3e3038d474629391cf8f9e473642c87fc8e2b1bfc38a51cb8f9e216441351c9907619ca42ec25b059120f60fa8fd09077217442f883a8e871d0c41e51c787c210b28e2c3912331470e0f781f1079d470612d8298a35f08b47f0431b833a0c6c0d1478f87de46ba3b7c7c10e5b216c3b742598e5a1e3c12c51bf87aa2c023d0c85b0f4146f622284470ac546ee25884f2a3730bf48da51b787ae28c28dac25b07ca0f3a8d9c3e7022a109a8d8c1c703860f9c09451af85ea0d328d6c1af028e07728d5d19508491f26434841f0e8b1d143e4481b8e5a206c2d251a990ca1e7641f879c8f33217c3cc51a781d6008a8d2c1af03bd468e25984dca3431efc8cfc85f0eed1dfe43388170efd467642f885ca3370ecc1b2519987be10b28cbc423232b217442f87be838b06b408b81c4884f06b40e24425884e0e6c212459b835215ac1eb81b88b3306ac2be83f303a514d62cd85350b31464e1bc83ef0849) (ReplayFast.packedGroup 6 0x100c1c29198a713011410341d78802075c3859387825a1a741b353858bb608229c1c209040e169c0069214a703100c1c58430a6ff102c90d82d0a3a305f4261803523a2113a9bec5db26f700ec10551a780d6469a97bc4c725ed1a9601f86a50256470c42b53798f621e4413c5377805211f499b53758082082a9b9c5e504114dc62fe861aa6df176430d535d808a4d729b6c58923491a9601f86a4a6d7179c0249332a6d301142f2832b04194c36021845485870b0c98651cb8bce472a9b3c4032389189e3138264a6cb03ac1918128a6c70c9410651cb8092480a27cd1cb089913de24f84f909ee158a9b0c4d324414d7e2ec92aaa6bb176c9adc32304194d66300861aa6af0bf41b353558c060e2410f5353a6a2088c2d3820d04160c6413e91fb079e0d5c10e5351850a0c84103534f84fa0f3a9a6c0270fb3013c95487d900f94d2e0cc8082a69300ec94053478fe21eda9a2c5e504194d0e17e840b06cd4d062a38506a67f169c105533d87ca470299dc14301e54cd601d806726694ce62ed820aa4c712cc93153378986113a99ac6030bb64cce94c9215041a46e410553318bce0832997c3e1085a4cb61de8298a657179c10553078b8e4c1a994c28704154c9e0b89325897a13a439bc7370fbd4b5e0748085005e10ec96b84bca64700ec1035321806a10e4074883725894c7e2c681dca63b1e9c1a6531b81d603249335319881a0d9a25ec05f09794c5e33c850b0d4e201c3e95315871610b2989c403085d4c462ca87b3101d4ade02d92a9054a4ada987c60d24294c3615f83cea617209c30c528fa51e1182984c5b10c694c1e33e9305a3961862981c4070865476e2e58085006209bc04f91db08994c0620783cea5ff1cb42cd52fd876a071a97dc32709b114a6294867ca5f3163c8d252f78b9e113a399c73301694bd601e92f38bb2115a964c3e3084d4ace20381d8a50710340ec524785fe03ca42ac85520fe415411990648e671d5c3995207857a491a8f8c8250c3146c60349206a0db16340ed4fb1867a0cfc7d850538baa186a42fc6fb0cf61be242dc5df08ad215e050802290ab2154836822f20b5215611b824920a5213e15e8609242920fe2c68415234920de3af800a904705840b2840d0b1a4692410c8350c91207e307846c902f05c495940f1a37a03c240ac1ad2361202e0f691f09013198496447cb88764a0a0dcc1a90371073e0d581ce83ab06ac0ea41fd83c607f20ddc1a9037506f60d481bc836f06a40db4451887211423c7c3710f1d075e0d581d683a706ac0e941d18356074210ac1e50429118e21d84628e131bf4384470f8dfa1c3a385c6fd0e15119621d84648e1b1bf4386467d88f619f23d7c7cb0f5d1e063e587808ed71f2c3b547eb902e20523dec8170fd51cf63de873c8eb31ef43ac474d8f7a1d3239cc80b0e711f8640587e08ea3202c3a847e9907e1fa23f2c83f0fc91e8e42a87a28f67216c3d9473590b61cd23f3c85b0fcd1ed642f87b48f4b217c3d242fb906e0bea403c837109d1cae42b872a8b4b208c2d2480590421692401c81f0b49151640485448f6f201c2a247b5900615123d9c8050a890ebe3da83ae8f3f1edc1d747358f660eba17dc79f05f5002e39a800a8e671ccc005472b8e56002a39cc73900151cf639e800aa56b06b495a52a980b64aa21b5c44306d54a9623b92a4a4d307ac934524783da491a927c061249d488622092208ed310143b452278dfe489a90cc441243148460389210936701cc4d952f18c06485a079c1b101e51a16380868484cb07bc13247138dfe1c4a38bc6ff0e2d1c6637f8718843f07b410f41c1835a07020e1c1ad038507260d681c8841f07ac107420d83d60832104c1eb0411082e0f5820a88ab110422a46298e0618a2236c44308d90c1e0f88306840f07ac10341db835e076a0f0c1af03c107660d781d888af110422b44538882114a8f7c07123dd21662c588588a03182c280529b80e24a6a957c06d255d48ce2079232a46b1bfc91a51df80ea477a900c44124014bbe1e183bd06c9088601185b504414bb62598502a5d704fc01147b980ca1ee2974c065031a020a14ec06703da0aec1104297852e0ed414e52e781ea067a972c65d0c3119f601a867ca5c7177c95551b9881646e23dcc03d01051dd63ba83af102e1ee2970c6650c314b7e033929e8f171ef43c552dd832a00e496d521b86aa0f3a429c58724351d9e35388530ecd4b6e0338082a3df07b41b091eea5b31b4c21a52d78e5e1f6a96ac5590a194b4e1a084ed17694b4614f80b4a59b07b41ad860d043d088e0f6822304420d548fd529f83da4a7a943c80f0fdf216c3f7467d8872171c94344d78ede107225ec43b259903c633e856301e212f2266c4d70999113e21c844e844b01c40f6836104494b3e2f78460a57707b495d52cd89d2118a8ebc1ed06b6475a95dc35923ad02360468562a53f183494f48598cb2486a0c9c1932575140622180730a0211b2421c85910861a22003c007016948762bd921ca5971aec400482b90b220aa426c5cf098e1a323a9c8570ea520d64268834a59309bc2e584930c614b1e0ca92ba88b3176426984588f63217c3d883aea58b03a40b892c3898600d408352c182f6131429352bfa56e4aa222fc07d0e9a1ef43f1843b08bd1f3e21c817d0f9d20060f691d68ffb)) (q (ReplayFast.packedGroup 6 0x32243728c928cd709ac01e8d59007a00e401d826f092619ac24983b7078a129c57c8d0308e2342c37183350dde33ca335c03d007600e433581ad13da02044b980fb01fa2b4c34c8b048cd706b44f683b70a9e0f142ae833509c22b4c0828b0484d7316401e803b007209ac653823f1976232c64e8cb10a9e15742538cb30dba1b8c6648cb709b619ac23784c31825232e64e8ca719620edc2a783c50aba331419a84e111952bce65088bd04da2bcc6618d19049612ac6714d198496346470880491b1308f46c84d1988e635c2661c4a7049638a2579c23d1985106e90c83b7077e1b743728699085e2b6420d8e030cd62c8220dc41b061e346220dc66b08362bca679cb090926379c70d8cff06262b62661ccc300f2515c137826d076e0f2414c81b10a9e15740d98847008a176c1238d8928aa13841188da719e636ec24984c7160936261188da29987091c45e826f25e2330a6b8c49323b5330e2fe9299076e0f2414c85570aba361494d929f1a3e36743778d8d0a0e13ac0ba838f12ed32fe3498330919b20bc8ff844c917b0f241df88bd018e0b32465c4c7062a2b52460c8c1009200f463648c198fa00ec6c448bd917a230446588cc995315f4a1f48cd98da515c12592150c063642465c8c1117a515c11e823f242a180c64448c1994209b41db83c9053222f46b8826b007a198446588c11b11232e01e823f044e232c2498e112416369a465c661160d22f66b881b30362211c136803b076e0f2414c88bd18b208c465492150c06092c65d48bd8cc209bc45e88c189262c1a45ecc7d0462369c90a86030496384245dc4fb06cd09b61db83c90532516c13683b707920a640d883bf036622f413588bb059207b446a8022917709ac0d881b3117632fc4608e55054636d4110c1ed044123064608493036206cc46680230b5e232c22b8cc2919b11044668cc38cc2385a65fc8bb036206cc65f8cc30cc20a8c65481ed119a008a135c26b28b232fa135c26b04de365245ec3b707920a646eb8dcb195909b61db83c9053209b46eb8cad117a372e6c18271036206cc460849328ba372a45ec3b707920a64a2d426d876e0f2414c88bd09560efc13682c704da06c40d9945f04de22ec16e88cd1196008aa2dc1b10366516aa2fcca9044e08cc65393391975517622080230b5e115aa2dc20b03d616b401148c387e61082460c1b1036623044618022a8af515c113823d18e1515e6c0823118d93916722823f04663602722cd91044e36c245ec3b707920a6413681b1036636d4722802303d622f2722c3b707920a641368db528ae22f61138d9484db06c40d981ed004616b413688bd0416365245ec5ad0c1208fc30d8e4484db22f413688d4917b16b422088bd04de230c249820b1b1122f61058ca6917706c40d988bd1176008aa2cc26d194d515e2d6820a83a304cc0e8473789ce1cdc94b536b8c1e01d49b55455864a0822a29c09d037551461f7834908421ea43e1544f8ad64ea20acc15302b2008aa26c57b0dfa06a42b587b2a89710342c4815b03b951262bc857b17fd511e206814703b151162c4814903b5510e2c4814903b95106206815703b150fe0ea827b8eee165213bc27b073e09daa13c52d284d50f68ce919f0802503c0ea863f015e12b296ac58525aa12b293cc69d025a49e2a1dd0f721f611f476154398d6a103ca1bc58b0e2d50d608a8332a8530f5416b9428a867161423484aca863104c167c6b30b0e1c5a165c2cf077a0b2aa17c585028614bc283542d822e4ad2a03c3e7280d50ae3598858a853094c13c54118d8a5042a13c11709b5509620f91950e15508ea068676a843183410f541f897203caa0ec7990f214fb61cb93eca8370f7c1c88430a83301b410e541785b2094c316809d04f150561298213055d504e321940ea823053c1b3540f8802160c386540d8c5a303aa05c48d0121502620282ed0859501e08a81c0a80b178410553e9880a4fa22dcc5b30b714de61299378a76f0b649db540387be10c292ed25d0e1d47d605791f4a8031ec43c88274a7ff0e4c21853fd8b16489a9fdc39d06914fe6038821ca7ef178410453f58d6a1c5a9f9c3e327554fc639391e0a7df126c29d8590a7db0f8c21853eb8c7e116c25653e985da47129f3c25305b209e205ec48d01794f961fa870aa7c70df491f531588064c529f0c7f709e54f7e1f480ab0382042408993910a9601fc01192552786035c04852e7825a4b9a9ebc0a927ad4f7612d82eb018e196420982cca7b70df4173841ea7b3190c38653d78146008a05ec0bd01214f5617e8330a7a7177c90153d18d3a04b41b447ad8f5a0d329e7d25d0e154f363d4877aa797182410f53c9a33a1c3225ac4b501e54f1e1cb842ca78702ac0e093c305314f169e08292a7870a4c08993c18bc208329cfc3e105d24e7a9dfc4b30a090d2e109834aa77b02ac0e053bb872e10d29dcc11d06614ede32191c8a76b031c24e53b388124ec63938432a75f01cc8f551c9a3921c323cfc2f504261e7c9d6c79d055d4eae201838d08614ea607d81b8a74f0f0c14a53a5877a0a529d1c123084d4e86176939f880a10ca9cec40505994e6e350870aa7330bd43d8539787b215b404e81bd820a06f29cac603043d4e4e24d87e90ee51fde3fb8866a72302ac0e3538f8bbe4e36149825f0c694e2e023885aa333) (ReplayFast.packedGroup 6 0x32cc22fc0451c2d0aee6a68847190a06c40d786d926ba062c64b8c6d0bf20aec19c845f18fa19ac0158037001a0584272861d8dca4c5c649445f836206b4023838902490aee2ab855d035e47ac0b180730a05069e6a68847190a0edc2a783c50aba31840d381cd196631b43728335192613742628315172507360248e16834f35346308847190a31f401581a70dca32cc70b800d0d9631e463881b1077e0f140d78365192e05a419f85f909ca1f3a0d3c02b1a9a211c6428c61006a10e463881e50baa324c2e7850b0f9a1f4c42281a70db2325c2fc8679109a206c18a861d256e31b20d3cd4d076e0f14659833100a30a249c2402b9a9a211c642846f23b63202003cd6b108e35340d881af19b2001c0f985e11c2e0a240229455001a009410483090056375c4608c89190a318464985c708f64cdc26187d30ebe47e442292c5109a319433c8c9706ba057c0b4816b23f900ae6b580070bc20a24104830919b251544238e170092011426f8025001a01040f982d31a9a155c1df855d0e9e036c94f884f0e36141c01581cd00a2338c66f8ccd19d2336c6da81a7253907366988d2919da34b469e8d390b8e4ddc26186792579014602780511c6a38346838e3d1b6a05b43548cc280a301442758e4f1c3e345c2e39377034f47349624051834e06b40d7805103ce07a44638895115e24dc1ee81cd0dfa5002028c2bb1a2e014466342bb809e137c0d782bb1a16344c67f8c9d1b6a17b494e84c1262e10e404287d7155a04dc39e42bb80a232ec6628cb11b6a4a7433c945a80a305d402780852642384470d8db525821d2c03e402b8aae15742838025118232146308c5918ca317464b8439258a130c074808500ae13ac3ad89290e55001e9b1884719b23534579874f1a3e33bc71a800700ea38a427484771b2200ac0ba805108bd001e4238cd91a9a2bcc3a78d1f19de36440158e3502ea01442ab855d253e393c28380070e8e01f423b881f1c51001e275817500a248ec3a98763254a38a46d38801053e0aec19c8cd3000e04f23a7c1b10aae15740d7807123de1d3a677c2451a8533666a68cd919de484ca024cef98f24ab46444cd99a9a35d44238e17008a010400680250092213c06d8c691a9a35d466c8cef009e33ec71a8df11976384423e817f010a01f43ec87471c521d4c9688da699f7013c6da824d19f6379c6f6817b0d5219f26bacda3191231c411b8c7899df37dc1268e4899b3338c1268cd8996736046368c71045231e2579cdb125f63222423d45926c603846c285e11c2e0a2402288470dde1b8c659484784120c240d981b1108e2bcc6ac8d6719de08e4126847f1a92354c94f94551af235d433c92f728b71cec4264d859b0a4d8aa2cd363001a385c6c24cd399c609146694d1f9a62091468f53639a9a31a295bc2890c6d368e95b93629b0b51643778d8d1b03361412082351b0136166d1822b1b0951666a182451acd50166f882451b09484e12692129b6350146d8822b1b21501611c82451b014d8e6f882391b454bee638822d18d94ade12682351b614ab6121824d18d9484e64482411b2139560a7819e9c8b1784148820a9a9b39146a68d491b1b180c8294d4d9b1a354c11782291a9923e60d881b311f223ec0114e459b1a354c6b38243049235366a191ff1a9936366c680df1ca93636031806700d2484c6c68e4523fe350a909c5570ac2006425651ff8076385a8edc5d526b13956071826a9c8b35241168d669c4b16c431b4e1785125012704c5e526c5380e377833089a3178c2684de388e611826edc58303a9375e6b382391a91370e6f182311b8536e66ed82311b71372e8d084209b77374c23c8dce9b6b11fc2408e0c9b4f01d49094d9d8f8210726cac7950f8936366a68d67046635226b0cd611b3e092c6d84d61846208e46e94d0396a22f9416d8d9f04262eea4b9c2471b45006600c801b0bfa358241bc837020d115e359850284df177c01e845684d709ac6a6826f03d607b4722426f92e609bc01d8d031b1a3532137cd031a9a06cc0d880230b5a25cc119823f0492020c1378d431a92354c10683872531363611f8d4299930e3c0a78d8c95e706c40d98af3108e33226c6c6bb06cd35862ea83c50aba188c2df86e50db21a1268cc2471be125ce4b98d039ace09ae1358cf38baa4c2430d4cc9804e00b46584cc3a5ee4a746834cb78c6e16c430d4cb3876e0f149c2945b008a0cc2653c38906613286650847708e63832650ce0908fa3892579c02b004e329a4b9cd4d049631a2268c4d108a5232e04292b688c7015423148bd836206b402281268f07188c924474f86b205a495d85028cd706c40d6854f0aba049c97d81248b9b015402980511b9e367c95d8d22883709341228dc726b6360a137c1b103664ab2136c6030c3509ae6a68d6b04da0edc1e48299117a2bcc335841b0aba153c01e803909b609ac13785cd09262c143a78d071196129c681474f898635822e6c03d1ab1106e33583b707920a6413688bd15e609ac13785cd0926230463e8047083608fc644441b8a9e157490c841b09b9173657988bd04da0edc1e4829904d619ac2538c81190a09bc01288cb118231f40238c610b9a1e0c3a7809f0956317204fc085013d232e2378af88cd70edc1e4829904da22f4579866b18d117362e6826f03fa08ec11f831518f2))) (q (q (ReplayFast.packedGroup 6 0x4b462609142a58b15fc64951bb8a2a46ea0adc6bb02b60d9a95fc13106994af609681dc99db15cc67652b78b0648c28f8c81b23e14ab603892d4a54f50848ef821d00e2142294fcead045a3c2a924c2fd1c3646e43809248a53b0fbc1bc8420855b0ab41d68348a5070e0c80c5269a4d20ddc4d0527585fe03ac196526986f22f4a8edd1db17a54946362871aa4930bf48dc840b0e06086290fc52f0292067a90ec585103d484e34c811d066547f630286c6a3eb0ddc20e4629891619343144d959b2a50a2405c4150b1e202a8edc21316c9473640085089c9f1dfc0e94e49909a4e1c0e94e4583e2353271ed40f23ea376a71ac14901a138a6315933c9c3f15948d94e1b87ca080434b832e86870d0c1574e11828a4baa706c71d0d6a50da6fec2010d2e0cca066c13f0969032606680c89bef46840e94df186ee377a6f6c52d096649d26f3c1b105fe46d26f1c6970ded377e1098fe68f2b50a43b9c7950ee5375e33c8d849ba715cc8de4dcf80e248526e3c58f2359370e087811f004536fe3b784229b770fc41f98a689b7305640ee4db587ca0f0c18e82929017202c03692f89b63084c1bb90ac9b4715948de4963938a04ec4b14d9f87860ed41974d918216008a5e4c9a1179204cc5414d8986021a126c2d45b18c9360e19783311b0301141054d7586021a4c90f48538d66214a6b0c48b0c51353617f802299b71a5c37946c38d86336a69ec2c91a7a0b326a4c3f307de2a0a6a1c041267134c61f88d309a7b01b494c4d3984a20a6a698c3ef166534a665d83349a470f3c8e1825f0b7d347e6e592309a33468420e4d1787ca0c649a74d13803a0592685c0670439341e38e91e09a070eb41574cff83fe0a5a67dc319079d33de2c784150e35200e3468845100533b609181c899d30c8c14b4ce38caa16fa66fc3190535336e35f85be918315cc4604cd98d6a2162669c40d079d3336020932898bb0f9c62e4cc7827616040e94cc5823a137a661c379203132ce1c18424843316fc659821906c932ee1e1829a996f0c7414d4cb38d5e1ae42df4cb185fa4c62656c3e7084d329e1ff93b699431d8c9ef4c9d8dfa487220dc4810835009e23e8026992f016c95f452988f614a244ac6991129324e1ff93d88c3b15e430e436d8bd60db2647c0551bc532262079410990b12e4a174c818966509a0e8c58103a131f61ed93a898f300d499b42fb83d20bea12cc1e704b131d61ee8936909b160c426484787f6211a2b0c58b0ac131c6300936e98db11f494e4c65806a4bda630c3e9272131762b993a298b3176c10647cb80be1f2a598c3e3038903462c680d095e70124995481f80ea207a556c04924d12676200919f233a26724cfc407288526762c1884d03a61a74096850692e715a42cb49378ae2514a494c57109ae514a47cc57108421dbca2948c7a4024b8c14948c1884e071c04591e2915f04840e4489585fa048c653484d88021c2a423c57f273507862c1919f233a074c1a0870a81a3104406881e0906f1c8c2bd85948ec702aca034761826216623adc6b506cd1c260ad92828687467438687090a7e0d0c3d8475586ee10923a9c3e703891d3e042802f106d1d2e2c0813303a51d1e1778432893b15f437e871f0b2e4874406863f233e127405781d48e5f1634395c0c523491ac62ca866ba39e1c2a30ec511237517e62c784150e2d17360a3840d06c516861f293a7065d158632986b10e25153e35986f488c31acc389445f8c9a16fa1a8c6b1254d0d3e1a883a5069d106e2e3930525390db62e192e484d71904351402b80364942013c17b0ec100662e3844c800f35ac003801926c6358401582bb04d601d400c936300560aec1358d6100da009a015c02b1ba609146c1402b84963622013d3630ac2155c256862300320f142ae8d610c1200ac908836d049608f47148ce31a62364421d80550bc20aec1358cbb0036003401380852492083419183251a161a1407492cd053e02d43aa87570e5e1f742d08de3240238421b6c019005636ec6918dcf1ba6173412285ef1b0611842f082bb0fc609ac656874d001a009c03e841b02da33da015c02b049a092c6e3402b9a32374a00cc0190bfe414a00cc45f00560aec135800d0baa08346a68c6906da377c12382311bfa36fc00c8603071217e222fcd4d00560aec634826b00e2117c00c826b00e615842ab806b09590efe1c4839502c50db682983c5077e180c1b685570bfa1c6c01585d5057609ac006820d1a9a31a4301845f064a4d742fe8db907920efc16486010a9e157437786eb072613749e98dc319421c1c68145f987920efc03682cd043d117e22f89731b3d117e11882351b8d0aee0208e44805735346c6802a834f47dc6d3402ba8ae367c6c1822b18e9001e6b58007005636340d38d43045635220d3c5d5051232da015cd8d0055033e2608b92805735344238c85077e153c1e2855d18e2069c632802b18c205c40678c7919660d8c0d08229067a385c0e688c109b6130c4ce40cf98ca3184642817118e2155c1df83c50aba1b64283836d192e0d1c275819d133d00ae6a681a718ca31c44238c850792155c1df83c50aba117c65986d90a0e0db464b85f9068e13ac5e5802b11f20064647871b179e190c59880cf05a100ae6a686d9192e211c6428025008e31f4015861c834f353463881a70576) (ReplayFast.packedGroup 6 0xa9c11581808f470bd41ed80fb256e1e8c18b42a7880204c415340ef81de4c0a395c58d080e1caa153d499256d073e8cf87a50f62073c1538348a9c70ffc37e876d0e5a542c3d84bc985ea541a5ced26d27120702599c963173a3eb47d186671f492ca65948a69166654ac5ad496392c62f22a2bc3f92a1132062b98c80a75315cc0e34ab380e247b24b1cab312c52e764e48b9d17a22ae462382f506ea0d32949d3a916c51a0e056835d82260702077c5f907c6515c20a858f03ba0d74a08883f246a06b437f80ef079e023c94981c1059e4812183c40929c503be0778683060d54ae17a834d87f20d320dec3db0ade06f2a94c21d1a1601c40cd49df835206ac4ef47c98f92211a95ec58d2579549e34c93b8aa4b04ec92f4db98b1236e2457c57307d202b44575523880e4c7aa49c3fb292554861f093aa9bbf0dcc6ef551f88160ad2a8ec1f51639546e0fa8fe283030fec2c181310302074aa8cc1f51f9d10be201842eaa2f190ca8ac2530f3d544e15590bcaa230114149499d8b0a2672a87c4eb03a554360ef8abaa9df53bc5cf54638192518c01146818c161a02a85c8610f361c3c34e94d2aa131dec3d492beaa0f094c1ec8734a6070f8c98152bf85ea0dd495f430d8ff21cd41868274aa0b1aec29586f4aa0718e4823950198622c7c3168c50a9ff0dc468c54fda34252eaa7dc5e10c6934e60f98d388d87103c2c586c30c9a1c6aa72c6b329c953e635a871a9c1b103c70654f78e4e4eaaa7ac72d18f94e661fb93988d87162c2df86c30ca61c6a945c6c52515528e20094a2a9e70c141b2525d87f649741a9545185ea0dc4a2854f1a33e467471e54938afe524a421c843104d53be1b88bd2a9db0dfca338c7c885f0e3421754d3875a0bcca6953c7880e4f1aa75c5a70cb553a609a925ea9cf0c0c1b354e58a564a22a71c3e108651e3e34e878ea9c30fbc1fa8bd4a9bf14c40d05251881e4942a6ec6010b7d536e1d98366a9b312c42654773a7ce1dcc49b5473a8e62ccc1fd8b66a9af468466354d5881e1ad4a41c7270e2d50de20786b50e4e50da160d4830ee1023e160808ea9a70d94a68c211055d497e1fd86a124be211a39ec0f702021cf2a67c2930bc2531aa66c217058d532e12d91c129930a540208c58a98f00ec10642b5a33e467472483c31c790ac615a83a70561531635d814f0ffa369ca1454c38bb60a5aa60c14f297f161494546958d2a1beaa5ec3db0ade04140dc54bb87de108271ec4011c79331e1fc8cc6a4ef12cc93b54b98bfe1b1a9e6c72d03714cc60249330869b04ec2c0834d279a074a3d1c7a30ef552dea5b8b6f07022682a5bc37b06e62642a5ad4b516de0df45d654b586e60ddc5be54b3880a0ba421754b18d2a16faa57c373219d51e60209344a8bb5174808468f808200fc196468ba8f21efa2cec68f0b3a1a2aa56c3d504e9338e3278ce2a957189425654a9801a049aa53c5830802074a0f0c40103c1376e2008ddaa94b0f9c9ba5465a92e00ec1965375822a4dd4a0346598cb25192a51c42123424ada934d269175a0dec4d65465a8ca0b42a50c5db0bae0cca559c13502622acaa4fc63f015e0b2aa4ec11f040a0ccaa05c2612815526e3a1866ea9334f341a45497865a51fc10554958bc218daa49c6a10e1d524617e86970d260862131c70304c5194632886570b7d523e085833082af055c0a88022a91b0344a2d948b80e20b1a1a2c3fb0b0621341a281d2a8b7516c16646279d263a1c1168e84811f023c3134d959b2a521aa44c4b90ac5521e1ea8422a90b1deca41c005030552061bc900e82b710340ad41238d3215cc0915375a8fe4dd41964e498b0610048cf919d1c914fd620793f4a8ff0cb42f28330a8fb18e4800547b8d3a1432669c2fd19a5048e09191a283031dec002818089371ef424d5479a33a213213cc77304f10d0e1ff8799068509ce1298272a8ef1c9c97151a38a56468aa3ac4090e4e506aa39c3f707fe2f528d6c58d235951c63b98272a8df14bc37c546d848642d274dceb11d36090c75c44db8ab6153426d44f9892613e2a35d3871d163f9c11c9010a8d306940cd852f02d1519e3b78420a8bf15bca2f4d75877a07bc6ba845ea8cb20042565463828a41b2a30c56f07ae517e07e81b8a8bb08b47f3545b8cae4a641635459a74a10baa2bc40708615156304865aa8a729243218a00a85f091c1258231218936261178eb28d5b032483644b7896e1ab43498d889c9f10042c18e4f281d50a62978508a5cb1004972542785fa0d8aa08c1dd00d64692a02c3e5023e02b40e05003a33a211a799cfe51e660aac80153dfa7a631ec1248c8aa7b3151c2a584aca7a731dc6e4824d1ba94a7e94f8ec0a76f17542eb8d28a753084c5e853a79c0e394c1268c9aa7472184423445f8b16158422f8718a737160420088470276393a9c8d391048208d47e653919d0e08a47425387a70e08dc11a8e92a70f3fb41268e86a6c70c741e7532b8a5e4a9a2e6c1472656173299ed0cf1d820904831533784863f32995c3670c1a485403681d8a6530f940ff811f06594c861bd8fe69f9345647e481731e0d4c6617e86b506c94c5e29781a2869f1ea41a752fb80e2213a972c25b058e2174057863f25ca376a97cc2010b414bde9e594210e294bae03392988eff1dfc64952e58efe503a971c6b50bf1)) (q (ReplayFast.packedGroup 6 0x51661f09458ab2f0f7caa78430ab2b47542c94db9880e36e2ac9c403071a10b2ac8c13107f209ea66fc3e50786337aac7d24503a5563663e92450e9553a617a94e8ab170b94a4353b985fa0e1c9dc558985ca107aac3c5390a6956161b8841e8f771bf412987bb1925560e1ed81b8ab0301b4905557f87fe1ac28a3d14708fe11e48845577840e082400685a725314c661c49318a89f0f5cabb40cd821a033244ac3e71129502e1ed944e8197032ca05543d8792001c31583b705311276200849c83af160c0eb53c38b0650f298dc3e927854b5e02d92d680d701ac98d48178872205aa33d46717ba147c4d354678a4614744d452f987ae519a2ebc5d725f14f262bd93c90b2955f61fa83f107de2ce2abdcbe30a4626c2abcc3dd037555de1ee8af4aaeb55d460c8511182955d628b851d187555ce08c81ff0659542e0ff950aaae314bc2365213872a484aa33d46703754cee085933a9b13362485f82311da936261238d88aadf15ec2be8579156d55b61f9874aa47b0fcc91e556b8b0a12b2ab4c5850a092f462a88bd0aacf41fc2cb55658c1e16faab1cb590a222d7aab0cbf50a222ff2aafc511155d55768f78502aab73b542388ed6a28f44342399114a27744ec2399146a51b0db49468c8ea85f50bc22a4ef3a2ce3bcaaacc57b24593bf61eb922c9de73ba47798efcaaaf3b2c76284711d8d55562d3846caaa70f740dc5551a87e219a335c66b0b2d4f269e4880caa9f0eec1d8832eaa8304540d253dfa23a08e485953d387ea3272870d0e127a5494e1ef925299db0f9c6764cd3835e334a47cc3dd11f145f61f2828706560702870d3df048e092c6f94eb9a1c25502757ceb91d5d45be1eb81baa2cf459c8b7847322f93bce2388ef2a2cf11e423f9166aa9b43ec764824120d5552e7fc8e89046a3f92aa4c51f1815551e7448fff04723f9271ec3e71b86391471e533b89724ceaaa2d20108a648842f18332aa87175c2ed832ea1c308c412590e0aa833adc1198efcaa7f159c5fa53cf87aa297a1a9c3fb279e0d4aa9ec3f116d526ae4d589a90a322fba4d5c51f0a2226aaa9dd53b1386146461d553b8a3e14444e3550993a6147c622542f80925422494c3dd05c224a2358c57b0d613ae6a178eb9046609247584eb9a85e3ae41178edaaa730f9c7228331065e07ac6e15537825a09eaa9ac3fd04f554ce2f0937aa6770bfc99d54b1864652c2a98c56b0ad228e2a2ed45d1fa154be1f283309a470f94691552d8ad6159c51f551d9762331c5fe4d91807e3642a8bc72d18e954562ef8452a9e700e46c880828d7f103c35f94f2aa170464025530187ae0f544fa507f8eee074a13dc57d04f6074a67dc32119f5416e37f82fd26013a9e0ce832303453a6e753907f20b608b41228e9aa0ff3a9c12682371d35416e74f823920a93a9e753905b0452090474d505ba18a08ac76d4ea7a0fe416c11a8ea6a127424ca85822d048a3adaa85cea504724162849d0931dfa08ac870550987ca010c0238d289d5f542485690b5049a3abaa84d5091d9608dc7615509847208d487e54e385fe042c07954bf80d601b4a1354b78ad22aa2a58d201064a137aa4dc56917d551ce7f5900f046e40ca8e1c3e7035a35368e18d4d079d514e15282a11fe150fe3f58596a83b2c04291897ca82b15f41f993f78b2e1ddc0ea529387ee0d2a913c5690ace30a271ec1c9004615240794d138afa0fcca1f4bd18ab212b2599d0fb1d8605ec7be44ef8af213ba00ac0151a252ca68ce919f04b60bac2058e3c957315cc6304aa7a97a49146634a83818a5112534c017001a04aa0e7c3fd0356073a348c6912961292663a876f290d1e4e9f387931925286e206872e8ee7031441f4747813a18b43b94181973e06042048747030247842c5872b0812286c97b8a490e2e0b3c534839715060dcc5e94a83a3c24bdc8ed8fe694d31a74a5b816312c62ca416e8a691f3610a47cc4a698d3a10c436c896302c63e5c5998fa327ee08b47ca4a5b9fa24e148084a49830247845b1858b244e1cac55c83fd08121c5c34e863f14362f44949837305ea0d2c3d5879d0f3e2c743a3c3e10e8d1e7e16a879e943750e40c0c181173d27c6a4d8864830331540c083e3143629244f8818107c61cac9d094731506296c1718a6895072d940d58bd31a062c7a534ca5b14d22a0c55381f507b21e8c129862d2839340e1fd82e307b21bf4a8b4c3f85de4772524d3f3030127c637e818107c61cac55c93a1035610045b193f317a20bd44f88a1b81560bbc0e091dd077a0a4c500c299008a4f024f8d51d163a0f6416a82532a0250024efd2b70efa1e7432182dd0426340c153418183022e7a3d1c2e30c8650523cfc253055d060662a8a4b0f3e4eec3d1872b296e2f4c4e5818115751e7e62a872b0f460b4c17782ed28e6277c37e879f143627c4500945307b254523cfc2ed16ca1cac3d182d305de0bb452489df28e62c7c32183db0dfa094c3cf8bd2949351cc4ef8c5314922ae458e8b6317a21bf41ed858304a60dcc17a81812a0e1ec44e487790f4e1db466381d3069652f4623812d0d3a52fc61f47a38f462e7aa0ed41d04e94c0e298811b034924de1c584348f471e8c1c684348f473154525872b05a60bbc1768c511576160c20189df071a0f6c5b28b1f04a6190ca7189371861060617a80fb0f46) (ReplayFast.packedGroup 6 0x484c35d86b516222c6459285130e424492292d10721ee43ec87f865f08de440425390f884b307e44e082e7010e17642ea85db0db21b5c14b825901be50ea12cc5d503f21b2c2ed86d90b4202244e082e7010e17642e086d70da20df41bb838316e61aec35a8b990fa21c8483b91332222449412084c108de18cc28b8ed30a4a1e120fcc6d10dae1b2c36c85db0baa17642d489c1010e02240fc85a301c6096439088450d120df41bb87d10d6a2dcc6cf83e50697038414d4259869618841208258908b1c8439288450d6a4784a1089c9094e197c9c891db2191211628087d1183201ec0d189d28fa30df41bb8ba525a22f6a2d1c6d10dae1b2c36c85db0bb216a44e08087011207e42e080e30b461f4417588449833129c75a48459b4e20b69c88fd11fce08ac74547d18e421a241c182eb272247bca1081a30d6a274a344c6890fa244e42398ed88fa342247594689a28a44dc23e8ed68c6700dc0fe4525a3f22114292859d09ca46c48c345a3a752114423e8ead1dca3c4401b837d0b3a492c0fe4451ab323c1a0fcc69d05e22c2458f91e103be15a45928a5b14bd02264e082e7010e16a42ec85d50bb61b6436b86d104ce07e431981f705e21144316827118621c94044824101c60384734445181c6272415e845122a2168c75a445184823a520fbc087138217642ea85db0b821b6436586d703ee447c88790ff2b4611bc1148ecd222e42dc96591b083ef07dc0fa862d04e21a24a1d82411d8a3b3c228873b0b391a2634480df1e3d1a2622887d3108a167406f8f228c670b9c7eb863320ee41bc833865f08de41c425390688c670bc43448633211a11f40718ea88d13423c23e80e31d5918ce32f80e30c6641e423e8e9e8c674e4415e8fdc83f3270404385d90bb61b2c36b81f91fa63f5c173847d09823aac07190728c43423c85584c1213909669d48f1109823c1a0fcc6d70d961b642ea85d91382021c17381f9048209647fe80e31d21096612c8ffb098240122b7cec509823b3a12cc0e101c639941388e9483f307e42b7825901c609c476a85a388fa44f22b7d103098243da12cc0e101c63c9423e8ed483f3454487d827101c23ca2043c5a917c61b4436b86cb0db2176c2ec89c10ade0df404381f904b21c841a5d09122b107e636886d70d961b642ed85d9138215bc043837d03f2421c390825883f31b4436b86cb0db2176c2ec89c10ade021c1be82e704b21c840fc425997721ad461241f983f207d42ec85d50b821b6436586d122ca450c8af9107089e1f443e9882d108a1a242d18633092602260708f2c810f1b4436b86cb0db2176c2ea85d9138215bc1be82e707a6170434e83ef05ea307c392841f22b2450c8af90871c02381488387bf212200dc0fa87a50f62113c1a586210f9a096404480871e8e034c796456f8ade1c9460f456f8b822e2460c82e706ee15bc5dc4c19a2b245948a19087212200dc2ce873b089d15be34e86bb0d6a0bf460c856f184a386c2bf838307ea46fca12456f86660bf44db8c19184a03d470d9435242615fc9808a31182a4f942b793cd10c136fe6df859aa5a30bf470d5091a5a24592845d55127c93c563918ba29e030ec41d98501103e0d8a777d5a121113b5676a84c11dc1270677786d10dae1b642d48c05138230842ed8f01188614746284f01a4262e841be8c510a2e312c80c86b31df31c8c62b4eef8dae1b642ea85d90b5230144e08c210bb63bbc1be837717422f5c90982fd1886386c59082e11df23f5c81a8ffd04e2037478a4ef99866112c774824121153bbe60289c1184244e47778ed908e656848a24eefa2a244e47778c32938330844e783831382403a777c49301be3ca24e0c52318a116a62ec85d50bb616a436c86cb0bfe1b5c368861313813a8e0d1850123de3a841148ea29d6b3b9476e865f1dbd3ace76a846f1dad3a8e75a846f1d653a1660f871f1849296e2be871f0b2e473c42649c1a8b227046108b012b36565c5c481f514b626dca0695a494b70e0452d4e6783ea0e0483249c19cce2704acd959728b210d41768ea31d4a422c7428473094e4242751cea31dde196c35a942113923be456c862d171d3be60fa8ae906e6403a777ceef0c864ff459281f517493bbe8a982411e013a8e56681f516553a1684a909d0cbe425a4e0d59b28b23bbc77c89c1086a0bb4acf8ea300f63a12751c9cb0a2e1c7c4e386b313a527060fa9597132a3a8c4e04ef9a83a2c7a777d4592b2e56940d1850121123a847518ad91dde11bc77c83111dad3bbe77783111da93a8e31681f5171d3a86750846f1d45399ea2c8b2118a256a4621959b1cce145c2918c4b139e1aec9098bd717420dcc0fa8a5a9ccf30cca2c8b212b4e273c03d8eff1dd23b6475284930476399c0708ec8ab533144a2c8b210a3a566cad389cf00f63b641c095971741569eacb81a3174214040fa90911d4a11cc84555a18a02068a9d4d5a11de1422623e8477226e090484449bb87c64ea24acc9bb12f602744ac55a5834647bc4e4c9c91d523b741148eba93932724120823520b92726840822b218d270674a817f202526d64e089c90a3a26d2ad1c247048241ba335c57b0cd5567eacf847d2b43423c1209142ab3f3bc47568ee508de08a477d8da71d8151661779458ab3b019c90a559b81c610d2accd09d04824562a54c0172951)))) (q (q (q (ReplayFast.packedGroup 6 0x47642858c791cba4da468840db8796112406d85db26e20f0490b8603059211646a895810462352a22cc5db009a116415d8d430c2a4dc406c8d7319a235444658ca48c2b11646a18c770bb601341e583c126e24bc46488c73059239a222cc4dd08b2323226ec46b26f911262aa845b0bb64dc4224446b87960ee4235445998fe172c22c8c9518fe176c38187010a9a156c0f584dd193217fc36b85bf09b2321c260892e89bb325463f85db08b601342aa854d0ab61a7426e86e909b2321c281860b8982181e2738c1089bb1bfc64d8c2526e21c1c648445998fe01349b486e318c6321c37286cb18f6326427391d080b31c0c31a404d8c0e182c99891cb00b2013426e84591abe31ac23b8d648c1701640268d5f18d611cc6ae44dd877215341e3855b0d32380c26e46079ad2013402c8d5f08f231aa2d2cd43085911ae06f80e305310dae11b8de880b301341e583b901be038c6af805908e23574579826f05310166026805900c6006c2aa87030abe1c040f58d690bb60dac2df44498abe12b21b5c5fd0959016601d804d00b211042d685b5041a0dac422861b1c6e38ac2378e1286d7020c1dc83c708921b8c6b4836b08e2357a1b5c4411ab901661e5855f00b2037c06c809080b300ec041816b009a0f2c1dc83c1078e156c0f5802301ce181c07180df01b2182c18494f301e606340a0946528b60a64a94826f00b237446f7822f1b5d01661b58dad196a33747058d0503ca016421c84c30e9d0dae2378dab1b9a08bc6f4404d8b4a11ac071804d0b4a11ac713803b00d2020c22183cb0abe0f041e3855b03d6037c25380d9059a02446d380230c1653cc99d80f306d6063490089c08c170f2c1dc8207041a178414c4607a5024b1c07945a5809a30642d292011c25169602684810c2e092c30a824d047248047078dcd1bd236ac6a186db0dce369c400881f1c2a388470e829f057a0ce427286791c321a9c30f8821109513ee70a846d9a863732235c04d240231fa026c4430e061c040f5804d0b7e11ac0f587010e06110c02685bf0c0e17a42aa854d0abe0f343408e9d1c4e11ec23f85c7087211b46438c73193232442548c5f055613ec0f28e011a86323430f86491066207433c8c95046e1b9c63d44fb846631da236c1eb08863a741e583c70ab600ec105846d25024b1c079802327ae02f2236c0e31ba208cc6d74449a58e0664198404d9c4e11ec23f80418bca17842e3843907820f1c2548041009a01cc03a806918ce31cc6438c8d192a317c2f884a71922187c155844919321b6c1b1860a8893079433c83470b4a08163c582148083169c25485e50bc2171c21c8449077215342ad846d094e3a8c01d8045008208146438c8d192a317c6488c6309c2072462d89b309f617ac30f84c7092602146338c99146a2e2c48f80570cf21cf42d24ea38b4e12a42f0846d18d63a8622183cb0abe0ee40f580df0106038c048829900464cec1034e27983235a2672c1e50612020c0b584390796157c1e3855b01b2037c6728cbd0122016401194f301ce03cc686874f2502130c71b4c1983d6176c713460b8e021bfc3058c189177200445d881e8c6719e43194e9d8e061c04221956488bb139c22e4e95808a4d92734c2a3169d39962388c649c4f1c0c380844329b93816249844c9a871c0c6a14e018e0619746468d438512525260cc4fb0d8d27061e583c105920f1c1b28e211b5637a46e68e19067e19941518b34919b1adc2814845908a11c423a8e0e908b389c23d8e0a8b8b171c2e28e1c8fa31c8c9f2478587c60702344c4c10b9e1a32232c4e70bee1a9a02fc05f09da1192319c3131b09188621582f08beb0c8c936439f8c4e091411c8fcc839f0fcc1e982f5083a073c3df40fd81fa0b04a2f42b387e20b7c211839f056517063218c9c8b530fcc2be922c83fb1024a414033806617440fe4525864a51e2271c0650072138a280c5010a4a3bea2d1c0870adf17fc30d4513a67a08d42894525a2da11f48c0451384523ab2280c5011e0e11cc8ba450188de11dc7784451850e350a12cc5fb249907e636886d9203107de2498031119a2022044c5f51035021e04389c10b5217642ea85db0db21b5c368808903ee07e43448501183201ec0d189b083f307dc0448087138216a42ec85db0db21b5c36881f904b21ad45d8837b1362068c8f7939084b31144604871f180507e60fc957b180507e67778ea283ef038c0448087138216a42ec85d50bb61b6436586d70da207dc29282e305ba2bd45a285a1052e096ca6583b101be47dc34441f78112021c4e085a90bb217542ed86d90d961b5c0fb82e305ba091c11d8af5168a168414b94cb17020dcc5d886bb1e02037c7508ea483ef022404385a90baa176c36c86cb0dae07e40fb8af50b422e041b98bb10d762ff428b8c0283ef176c2ec80870dae1b2c36c85d50b5202240fc851303ee09645c081f506e6419c5d8846f0d7646c483441f78bb2176c3658e9d0ade07da289c24108fa419a12cc6d90d96176caa78d9f0666022404389c10b5217642ea803904b2020c9098bf517d618b4225910e84b3018c034806500ce0b1ca138b451762084c858846f215d07e6835954d223e44841888b810b42037c57a82711e41022604389c10bb217542ed86d90dae1b44173808903f20964292837d06ee0e0c56c8ae912fa) (ReplayFast.packedGroup 6 0x37fa001c04d01b6006401d836b268a0c246b4867d0f9a48ec3e9875f02fa4b0c00192ce8b8b05f4273875d0e6d0dae06d8d69003201341e583c10bde17141b58e1d0c0a12f469d86070e9e36f407182331bb9181e1b58dfb0492038c6ee4605809a1f6c3f091d9105231e468a86051bf608dc1248dbd1bba350c9038e5906da3972302c45906461784235938886d717142f780190a1e156c2a684d908b601342aa860b06d6181c09684e9097a14143f088290c32181436a80e30cd208cc3368dc48cd337342608c3a8c0b006402685ef097a1f84414855b08b61554287812d0a0a1c041e086ff078e0d8c36386050cd208dc1198df91b920db439ecd431be919a66d28dab09821692303c60b0c0e352c11b8d548c0f181c690823301c63492303c03b25d10dae30580190a1e156c2a684d90cd2181c26084c51a5634041b5818d1d29181e305855508b60064287855b0a06153426c804d0c0e370411980e31bc119a600c850f0ab617bc2a684d9009a12f43ef88070cd2130439e46699c4236ac33c834708c9182e00c85c50bde143c2ad854d09b20134334860b097a1f7c403873d098213147108d010cf2119419c834125d637a42d384588e7b13a42aa845b0a1e156c281804d1821182e2aa845b0032143c2ad854d09b217143348503009a0f2c1e0873d0e9e34fc3058d2a8003139c00087368e9f019c1ac80d901c6516c685473d8032143c2ad854d09b2171433480db0ded19a62f78019009a4b7c30691ef0cd212f469382491a4a481c14e8d372552333a334c55b08b6155400c850f23de141496f85ef009a1f8441486190e0e19a423684c10e7911b66f48e15049211b2334c5ef0cba19a43a784c11c32481c6e6474f8b4a3552383d1ef25be349c12487071a4a19749038d368e7b13a461d47079a4a350c69a45a582ee4c9200cc5a500321b3e6aa824d049231ac331c0e31aa1006600c8d7b0db6006406d8e371c8217bc3314681a5423192331c6cf1c7e383c71b85c7009a1b5472186631a1231948ec88270c32199c3368e391a863742331ce37009a11642f08e390cce308230ac04d0c31113630a8c9480b7171c33c88430c3100ae0fb8cbc8033006401586ed1ac900ae02d801900560ee41e086ff089a35cc394842d0c22198c6d2823918f5198e11b8d4a889b35cc34e83c1078e11349a483671aaa01349a482370cc60d0468e46638d3a15542ad845b0a1a2ed427682491a42481c692405b803200ac34e80db08b601342aa83c1078e156c71b8e4b0dda37cc02d93491a6614341b392d280b737cc645805b046a36ca1b5c36b1b5511366f78249046e37443088dae80b7184487040198b4a0064015870300b638ec70c844d29f6395a226c5c70bee01343338619104a48ec3e58d372692323c648405b8bee0134255805b0fc220a402c844d0cda18642e18680889b12ac02d80590fc220a42fb804d089a198c30c82390cce13ec0718dd880b701343e592cf00aa016c6708c5f2692333a340cce71c2a016c2e3928e8cc70134381844d0cc6335c02d92cf0fc220a430c866729f63762331c04d1a86184466a8db700b6199c94746118e061bfc15e945489f732346a18c76889b171c2e184fa803300ac2fb80db009a394c7308e230b8e016472d80191bca19a430c8825247612ac967805b19d5006602c8e5b0e061bfc00c85a70cb60af43088dc4803301342268ccd1996124c00c87cd24761f2c6a0861125f63712308c23901c6326a226c0250062082c1438cca80b31c0ca7d402b8b4a016401586650cba198c6f28d431cb500ae06d802b0b4e169402c85f70d3a013437f844d0b8a1bcc30c882723b211643088e631c46399468d4459808a4d6a226c0db0056169c2d2805908b217dc026870326d21b9c3408e231a36171c01a8619104e476422686351cb6124c66580df274d1a0637f86118e0e315a22cc04d0dfe390c3838663184501662d2869d0c7e036c22d802b0c22169c2fb804d0aaa156c22c8e0f0a06171c34080591c72197430c8827104a476491d87cb1a5e01c41ac92051a1231943708e3e8d03169422c8def0d02350c1248dd08d03116434e80db0dee116402685a51c720db4412923b2552338441391d91c1e171c9b48d09006a113424980d5197111662d2804d0dfe1ca437684590d023082353cdf5049a3232340c65d1add169606d8d6888b30ee41e085a48057036c02687030e021bfc0f584590d0216fc01586a70dbe394c383891c8d4f01343a786e701b6013435390e11066350c1268df48d4f245433286630dbe038c6f2402b83d61c0438185bf0026083401580db009a0ee41e38d690e9e1cf441083310d4e20ce6468d4321c12086026874f06120c8c48a804d10651cf6026874f06121cf41918821106735bc3328d4319f237346eb8ddc90431bfc4a482390e0e1bb41c492991b891d3e32e89148e7b036c03c90e10d97350c6b746a7832a020a340c0db0bc21a046b7865d1ad11a060268c208c2b08e46de44598bee1a7406d845b087601342aa855b1c6e383c28185c708b217842f28e391c7e197430f86790c32209c412881d247607943e58daf0dee484469744598b8e013438187010dfe07ac2df84590c6a38e222cc65d0c3e21ac4a489310d3e47c2224cc6d0f9a48ec64742c9809a386471d8e571cbe00b42e592a50fb6)) (q (ReplayFast.packedGroup 6 0x1dec3d487410d96239c28c813309e6187429b88ed2b1a4afc44788f7035a374a473c8fb257e239a40dc81b0b261844489c51912252446918874b11f5206e2b2881b035a46f2435c56b07ae16a22ced5952979117630a886b0886110428785310ee6117446b8831116e24d448789471236167439283f32036409413d84ed0da6408a22ec53108b9131e22084c72049117637f8441125e246c49385750896162c22e48d78812235a36bc6e90dae17e246bc72727d9224e2ab91b890d714bc22b47e98fd2204a3bbc5190eee55b2425c2e1290d211629c84209087545c4074839882a0b3a419d19f198d20c62b4892690530ff446b48258b264754a0547778eee164a410c3fd2b1903f609a80fc903715ac2b488928fa31a642988cc48cef185c33b41878a4201ec0c3475d8eba44ec76d47cd8042004c1f480ab157204a40e047cb84263fba3b7c38526251c0e1ef87028eb70bf4207875a8ebb556c23c847f226d1d668068e8b08f240423a7c4731d251cf6745900b08e64032383c76f03711c0e17e838506610d8e17e838508060d8a373c40727fd1b2e1c99402898f110c81884c708e2410a353d1d50a6919f61ff93c88cf73a641158ff68cdb103c98c46698af61f42331d1cf0b211856303891a8893112488946118a2e148c43e460b880e4db205ac8390eb202d2303c607098e182c23d846f088640a2305c4430882407c23a901a8c0f110c81385b50b5a186c220903308e240722fbd2870995017e2fb805e8c0b1c9448745f5920204c409a88b08bdb459c23b848108fa45a22f2c5870ac5170e23784751dd516962c581fc89f713ec4a3459d925e112c4934525928e24fc27dc71f12a1115e2c3845689f311ec77a44e1a03a409c2398e9089bb15f41fc956689b710448d244c78b6a16b430d44bd900e1192236c1e703d21cd2235c2ed2331115e221844708ad11766ac91bc88670f7c219444d87ea1082112c67b044a0d8436386c923c1112689184ed1f75106e2f6847b260d0db61ab921a86d7019c0c942c9a28e555a0fbc3e3118100662e58018834f069c7cf84eb205d069e27484e71f55036e06d8f5d09823d8206dc4c50986408202dc53109bd01668ea8590809b188ca758634806f00dc2274041a39612fc39b4003a402000a015c3892411009e33c929724b21a32001c003009a01643158041004e036c7158e131916172c33180df0056016a06dcc1909ba320a013c04100b2000c02687030e0215342ad81eb01b6382c71584390b96176c0d3935d004e34142708e3118ca131c3e681f7125e16fa0fbc5e90bfa17fc3018e2f1c6636b430f867903ca206a0d3c003242e37ac30182351b59036e60c8d69008301040018d5f00b7129c6b940418c26016c33181f721c2016402d80db03ee19742f58663008209346aa404180b2170c026930b18fe01642e1804d23b2495c00c8c5b050e333493685e500820c240d38c9483ef036c33185eb00b2197430f85c3009a07dc413882523b220c46a8802706da0dac63f8c950032319462d82c918c50db69588da686d7009c8ec80590b86013411c8dab1b7a00646328cab19ea0b2614385f4804f1c042f29369004d07de02c85c30c29069e260859c80b7016431580db00b600ec03480d908d63a84aaa820a80b7016c1258c7e80b7036c2f580590cba170c02681f7034e092c62d8525192a4c142f5804d18ca318c22c80410982016c64c823323ae31ca0d3c2d30c26438206dc0031abd016600180db00b238b206dc1eb0886306406d8e131c8e17846a18e9d1baa36cc1188c8b007601a4672820c81b71b2c1e583c1034e35441198d4a804f1b9c224401980623812001c0190a1e036c026870100060b247098c8b00aa0dac2f2936909b6343434d802702f6130c19281a10e6e37cc728823523de36ca1b5c0db0592384c00c850f009a15342ad84d908363932164c5ef0006006402682c918fe08e41258dab1b9a18446a18e191c2a0db4412923b254a12f471091ef1a550b261b585ef01b6006428780030e02117416485e526d2112619284db0d350b2606d80190006143c2f7836b08ba171c02687010a9a156c26c82c90c5617846a184590892325427d8c63098208cc632891118e647643c1882725c23242224c24b08363772164c0190a1e156c2a684d900060134164841b192a092c6ee42c9803217bc00182c91cb2112464642c98032143c2ad854d09b2036c00185ef06d61174164844d009a106a164c0190a1e156c2a684d9009a18441648c950837130460a42c98bde0134164928d1cb90b262f7850f0836199c32e86111cc21b54164445da1c231ec6a182390d4e369422e8dfb083619743088df888bb143c02685e526d2333426d8cfd08ba32ba1b5c5ef01b600642878003009a0dbc12682370492438463f8c7309f60dac2f29369199a136c6318c5b08bb130c2498c0a86d731fc1b7850f192a13042d28c6723de1bda001c0db009a00ec1b585e526d210dc1058d6908ba171c0018cfd046e092467a8cf91a86481c1438d0f1a22327c1b6803109f1117602680db00320dac21b8d690bde37a42368237049236ac6e692071c320db4412923b097a34ac8f7845d1c41000e02680db00320dac21b8d690bde171c33e87cd23b248ec41384bd0c32000c30287070d92369470382330cce1cf46e4460588ba) (ReplayFast.packedGroup 6 0x38c6354831906235a2320c641103921cea8387c090e308fc42bc0031a8d20c63758d7e8d1f0dfc22041b38026102c12d82fd2372379c0d9943d0d1e008ca5f94cc90530f0c1da832c9047021464b427783ea09da3e6c013014e215a3c1cf9b1d1605b47ad463b935618ea3bfc0130bc21e0a32dc01124f518ee5f88bf90a2a26b2303d5470c0e3a4c1188fec8c0f092c1198e868c0b0df417084248beb0e1c9a145c186de547a2ddc2e70ea916d633284828b5b0f4c9ed444d84b6113226ac0c3288d131e97f880e859b096c17582cc893b0f4c1bf8420889b10448f444459a2649ac15293c88887198c64941278b12136a009c93f024e246c00984d50e52131a107c3d70899004e10782ef127e196c39589470b6a18144148443002618542224447815e17d2222c607088d110e10782ef07c216ec2d68443015618d499685c088871dfc2da863b127e1cac30288290b2e20348ce8947041e196c22188b919264ed444e44438b6a18ec49f872b0c0a20a42cb880d233a467c4a3865b0886111424e87cd07fa324c0e981d5110a04cc057956b127112762da863b127e1cac30288290b2e203c396880d233e251c10782ef093a2214918940b1206466447747cda33e110c22288e310e210049e1874b0b0a23723bfc5b50c7624fc39586051052165c406919d128e083c44d888919261274445463b841e24fc2b2856b18c222622e0c20f05de16ec2d680ab0d961f343c2863519d116d626a893e888f22dc4a888e10efe376a00dc71f00350886201844680430e143ff401f8af6324a00dc3ff0b81004e107865b0b6a004c20282e904b6223c69e40138042006c009801f044118de7a19513225d185620282e910b918467fa904b05563cda303c0af0cb623842fad4531e6514ce05582928a4b04c426e44fb81ea06e2107c93f041e15ac26a88d509f61cb440785970af6049c4a844fb98ea249a107c20f1131111e1c29356841f21cc22385bb0b5a18dc10785250042006c009801f01c60bb4070820b04421e144e483930251111e10783e30a4a196c22180210036004c22284472b261cac0af84fb095a03543c28615025214cc1c992d90a1913ee2c285330c29083e49f820f09ab049c27d420f8ae6474c07080d518ba4b240d6863b237a0f8c00985ad041e03d449f88310aee1494010801b0e5616144118597101a20448cf80051236181c30884d51106564c2fa48a188021d2a436d29f04560914877467b8cf63f8a2fac8a10bea21b47d483111f29215642a88a5047608fc11390c4914b2294114946c8f770ffc3dd48bda9e247ca292c8bd0a4a10ac00d80210026007c176822101c616b410585b511b7186c74d4525927e049c45e80e300360084009801f05da08842928397002616b410585138a26406238ac4090e2922f648d85ad0b6a186c2dd86370cb6251c30b903f207a19847ff48b387c64c52458c62d194d22ae0018d8f1b1613046cd463b8c2a16ec2d6863b00061bfc29288731b32396c37486ed1c8e090c6fa482587962092454d05520ca08c474f48a5a15a08b487e48a1914248c4472488f87161da243fc72327a521f61098f9690f73464ab6476f87be1dba353c6a7281521d677888751df5136e06184da8cb7181432d487987e6562a43ac4711e1521ce4a388d50c5a249a436c5f5030520960018294840b08143f141b781ea024c0db465b8b6a16ec32d863f0c2a077c49f850f09f6209429a474787ba1d1a414c57b0afa22e2412c80d233a22dca07895090370f8ca0486eb27411b2e1f1842c8c0b049c49f44f3825a137222ec1791ea50ede061883e824f1dcc22e8021003613cc09383b702be20a4412857d0c0a21fc48388fd11d21b2c1bc83d3233e1efc44794ba8c0b209440d88790e4a181240dc58b104a15f437f86cb233e203440d4825916621b445288a1115222c41ba83d30e4a15e4a5d87c70fd625cc455460590ea21cc43e837107a653f466343b7876e50e222bc56b10491106ab691a111850ede45b845d076e11044418133126911062be84f319b2162c22e802100360edc0b0871d0d6a103c37f8441233e203422b86070c0a244c43d46059a5a368c2ca44578e3a143c376859506ce15941e291bc888315f42cc81d307fa236a1dbc6b508ae1c7427984470886161c286812d0a1e14d4406919f116e1664487412788ba1bfc2da85ad0042006c009860507620edc1f384410d6a0e243ad87ff02c2115c919852b0dbe049c99983328883117427988830042006c0af88290882243c2fa888f1f59181622e8605117a110444148bd8dfe16d42d680210036004c20786b507121d6c3ff82fd02c2115c29586df06620cbc45e9332888311742218021003611040af88290bea1854374891b1f3e3e742388fa28c0b11742798021003618141c4815f1052239c487801b08ba00840af88290bea223c00d845d0042057c7d648e790fe21e4436887510fa1c9417394d70ea920a6221844711cd181622e84f30c0a103c4418829121d239e2c386b30a1920a600d845d0042057c447882919862292447c725128d20a6480813106f23f1a302c2cf0036117401081610eb613cc44185f5105218144a348298042006c0b08fac8d9748c448883f311e513ce45b872723c250dc22e888309e60fe441444f38afa162c0fe869d0e4e102416786ff1222))) (q (q (ReplayFast.packedGroup 6 0x46ba2f5ccfb208235e46888e971a2a40bc2f58fe10dce08e47fa45eb99f6410468882451d2d01d62f885eb1fea412c03a884e9a2b344474b8cfb2082345412690169a2b33ec82085ef1ec640e46888e97090234248038d79048a3f840248e09209e131499382391f563fd40388caa9a233424687c0e3200d33f61248cfc9a1b08fc7f04d09a4023f8467d823f208133ee67d900725ea480474b823d1fc13416123901699f7341467d47d98fb2412a682c6ef202e038c74b936f0c06340611a8ff499f733ec0718e9699f740e467d8f6302f63cdc2ec935f26e231c478b904b205e11dc9a64cfda696405a67dccfb1fc201249794cfb99f63fd4063958099e333c480b4cfb844e401c06b822b1d2d33e6377901699eb11f4678c6ef207133ae033803b19551a56043869499d31bd42d186fa8ba7076c0ec85470ba5339e008800d02c93396074834102de04f2671c03b25b533861ac835501e533760d888572879247620583b306060c1442b891c99af0f5c9154ccb8b0e332a66ac6bb298133461eb87bf0f82467c396859902e206e2667cf8502da3b6244ec389113932f616b8cbc8e031d8c98d43c78e020f1a141c00305051a3e1e9868e8dcf000c9b5460d87be1b9a112c60d0449170e23b85c2999b0dd4a744ccb829e4a2a00fc71f003d2fc61c78bf08d8316243604cc587c252ca00ec0110039008620180208eb70e243ad4033862a00ca661c003266933062ed94c6904b0ee4412430d87b20c324efc3f713bd0e961d294d286871bf41a1489d8816227265ec3f11b2932e6a8a942e8f470fdc3d14cb587a65142657c0031a2d22261c488889957000c9a945d78baa175a653c00319f532961ca95268d0b0c143424ca1aa3e1efa64fc4090e4e0b3a64dcda706d1169634e85a49933484c57987d0908b21142ca4c2387621cba0f8c2d318463d2c15090f283df07bc0f886ff08120f3a299c3e90a65325e17a95248547111c7998f3505463cc264ac57125f132461f994ff198d323e321904c991b0b7c8d5941299170f5c0828dbe990f0f5c6df4c8387ea1c8caac4c7f871e531263dc3d70ae206e263cc6431c9d31de0f681eb18ed27c64f8940e98ef0e7c375882c98e703d49e64c6f823a0cb2635cfc1068e44d2633c72d2815318e16b841c98bf376ca4f940e98b715ec386490f8a3e23ea483cc5b121e241c7db490f868e243c8564c5ba20a243c7df4c238c7e18dc15282a31e811dd63ba93969247160c3dd48d19246234260cc393085930562ca91d52af1248e4a1862d1245302e1098fb497f3020c744467f8dde0e7a270c67f09c1189e2db85af0c350e7e1cf86271fda08ac7ec45159eee3de42608f74869b1a841a640fd8a2a03f2488c581026624425f8c14f0ff91cd639a8d9c976b0f6ca764b8b8b0e539256ac3712a5528d61e982e706fa10724e4c5c9004d27062e18ee69367372c0e949ab8fa24804909495185fa0e1c198494987e20b5c52449478266146413d493f818a41b249cc729201112162258484926b0b5c91f49318a321652497d1a528222212474c57911f51b0625c81530a0d007600e801711d11af636086bd0b7d249e2b58836923f1c8c24e46b18e461ac23bfc25b0efd247612d82cd05d61dfe16391c10efe0a4a324c395033d02d605a86488e0f0f5c383820e892b112c24a491b825a24568cf85989227161c389491187e652140e946b187ea1ac2329c6530c9a16fa141c283051e0f3a487c341067a42ea483cfbf067e3eca481c58b245d240635d814f2851113e018844e8027022c01f801291fb46942e9c3b1038d08662d8838905fa16cc2d38218806f174c261803691f7159c2ca43c7878e0ee4001832d0d3523de2be907f0b2523ce392827a91df182415e836d043d004e00991a683ef004c0fb48ed802636e2474c0132a71239e0098d2291cb004c72248e3802638f2470c013260523760098d4c91ab004c8e148c18026364245cc01329e522de0098dc28d23004c34841578026055a455c01328c522960098e108d87004c36146ad80261ab244ec0132921194600986509137004c671445f8026117a44cc0131ae9032600980c89113004c9244885802623021a8c01306a10866009821882b3004c0ac411b8026046a441c01323c51a9600986a490af004c9eb483180263282035c01300d51b3e00992548b7f004c2df40238026008a044c43b011111862c384608cff19fc747846f1d1919fe23e84772035033e06788310d9d157e1b894ba819f20c46bf8d690dba033c42b88851aa9033e6b480cf25ea35a46bf8889019e1b4441886e90dba157c33f855b0a9a136400183c707720cbc5c9467f915619fc44184c11bf608a46de48839bde08a46d7467f9bd208a46d5455f80060f1c1dc832f0796157c2aa83c10a9a156c30180dd25d6363430d829b06ce176427184d9110619fc4478e151982226471c84c11cb1226656a8a09013a2e2a447cb8f15b218b45d040cf9ad235fc4188003077215341e3855b111e31ec63786e9190e1b741978c9506222264301861b0bb213640678c7e9133000c6378c7b045231ca447c8310006351c1208d54911335fc418888891170de4a51488987820ee421686ff0e5122161888d769107000c4418d871b360c4c6784883a4860c4418a8cfc90e3180c9754831906221c46a88857048a) (ReplayFast.packedGroup 6 0x24ba0d9c053036510de02987cc83ef014c0fb442980a623b21b5c05311c50d5602988e086a3014c460433d80a622e2192c053116d0c86029869082af014c0ab431d80a622aa18cc05311490ae602986c2853b014c356426580a62272125c0530ca108ce029889a845b014c22f40c980a60322111c05311110826029888483df014c1a8415980a6056208dc053023507b6029888283d7014c42b41e380a620c2035c05300d5069e02985be8047014c01141998826103c10f40ed8a8e0772029c1eb03da014c313923881b748c48d0919281770f4c648405d86fa24a2029c0db0176038c02e82ef01da23446b581ef00a624ea076c5b70b5e07b40f5842911b5036e2de85af0c69017602e893a819702743ca8c748177038c63b81ed03d6189c04fcfe3208608b47fb407d83be1cac178407590da4a7c83182392141017648587251285014e4a6871f1285013e8ce919f0b06013c0e94051825a51ea027d3d1109900ce348803280932bcc02284de808f12cc295858508ce233201ac6070dd6402474c82311fed00ce2b98883234500c6400955c805b4f2ca1087128053015c0428732803300a4811802d2082003c23f8e971a1e00b482080292046003c23f8e9708e240bc034847b008e40e2007c029204600b482085c71af235ec0188e970496093411c8245200e405c7fa8fe10066003c82280350c32209c8ec801901c23c5a01acd7b1af200b4820824b200e093480b82391fea09147f0800f208a199c32e90512096066415e93cb001a18841aa835726a24d3a007c5e10512385c104800f001a0c8418c822323f616c4132836d043900ce0168049208100c6016904100623f8411f8d0e806300c40198ff500ce00b482080290076038c803824919fa405c81c843725d20dac0d384df01b61424608403180663fd4033802d208200c48038035008f08fc67e803b1fc100d60189007207200d40198ff5103e139490e806703da00a4811802d2082171c6bc8d7b1002369c19c840b0106053ca6085f5018e3eac2838f3700ae12e440b80231ec61a940654035805a410401d8d0c806300cc7fa881f09ca183c90e806703da00a4811802d2082171c06e829d1002369c79b8339019600c481c80351ec6011c01d8fe10486405c95d8fab00ae205a023c06703da4b6c011814f0606507a01ac03909c6008c0768506806303746d380cb05720a7c400860f053a3cdc40f806703da00b482092dd09fa3d8c7d580e900ae00c480b88bb0606008c01d82431fc100c606e8f17010a00a48118031087235e46758fe103c61cca019c02d208208cc687402d80663fd40168e97006a011c7f04035a42e17f48258033005a3a5c027902f006a036406f8f370c22208c78b404f8bb64d6201ac029204600d481c846f205e180405d802d1d2e00cc7fa8047844e343a01ac02d1d2e00d47f0803b008e40bc03486012ae2020a023c0331fea1bbc80b802d1d2e00d47f093491f560cf402e937d04ce176c01490230bf64dc406c904b0c2208543c4882b045e401c22886e923fe3c5c82890450926172c32f8630806b1bbc80b803304523fd2016c029204600d480b8cf500663fd401a9017005a4d741158fe0805b00cc7fa80470052408c02790450b963d8c9bb8053005a05ec354404f808e00d480b80331fea014c0149023005a08ac1188fe1200e4d740288f63064a05ec82786a918c9011e67880359a0200ce04f80331d2e00a481180471ec600d43018459255e3cdc02780750e9247642f3831d202d01d6014902300fa11f403a4459813e00cc74b80292046011c7b18035200e17ac79b804f08b21f5c3a6807d048e11f4678445988b2401a2f5c09f00663a5c0149023008e3d8c01a84a9205e11cc02a807d0e92476422cc0331d2e179c682409f80663a5c0238f6302f205b480b929b1f5500ce0238f630c0635e46618fe101be3c5c22c8f370052408c01a9053208a124c13880e3200e027c0198751205e20bc2538809209500ce13880292046124c01a8d71013e11bc3a890390f0e1b8c019904e88b3019c063920a808f116474b8603008e01d681c80bb048233e2023c4591d2e011c272881f0c06069c94d80751b9d116602384e525ba46c481c84e3034d011e02384590052408c94d8fab0bce1f4c8fc86ef0dca40e4827847d02ea130429345e78052408c37786e5207231b4827445986d63a5a023c0471d2e405c301831d848202ee90b8fe080eb405c6bc8d7b0482091c7f09007008a4ce462c82b9063a46d2023c4e300ce482c30192eb08164d0c1b3803903da019c30192eb0606008c1e1920b081635e46618fe125ba40e401490231af6020c05d891d008e40bc8d894c10d4a02f2023c45b08de14245c281f515f900a6014804700ea4bcc82041998496213c8034075805201d480b81991fc209141168e9706d63fd20ccc5e708b101d60148047049a090c11b8e971fc23fd467185e723960474106402999f6410468490070bd600a480b824d048608dc74b8fe11fea00f49208ce30bce472c105820d050a0bac9dc8d0a809317bc03a902e805317ac684900719f641047b18d791af617c47fa81991d2e34440148fe10092179c9a886e71956082c817806d00e209f423c8f371f5623bc0b687d89a2317c47fa85eb03323a5c67d82452081066601e819925b517c667d90412402)) (q (ReplayFast.packedGroup 6 0x472c78e828521c612fc01793d50b92187c3468bb9108221241bd80890e7e0024083403ba0b2090497a8eb6804f1ba437585ff0bfa17a411480270bd6426c2ee833f01ae3cec1558204804f08d437486eb0dba00dc2ff803b1e0a39dc319833f1dd2009c5dc403b8dba1bac30185fd19824df413e828501ae4f541988bb90776084c1bb82d105de2cea01bc5ff0c06439c8aa918d045208d419f909900763c0a007c025068e0aec21d86dd0dd617fc30185fd0bd2003c01e80412196458c8b0806109ce4a5c3ed87df23b2201c02a9083006e12f497a913e80ab018494b87dd106a1d5c30984511e560154770817b0e6e12fc26191cb227d01560f9806103ca0b4c03c91ff049e035c8ae878d1e8a187c8cf82ab25ae021405b94a70c950106007802505761b742ff86030bfa010487a9191045208d48548f0f08a23cbc06b8f4d0556208a020c6eb0dba0d1c012800f007a0aec30185fd0bd201047f94027a662009c579404189ce05f40308229067e096439b87cf0fbe1f8c25f88070f16167c10a8643214e472c8bd403d8bfe180c7c58f791f2608a411a833f1eda39e401dcbb919824df4013c28527a9003e012834705761bac2ff86030bd2003c01392f500763dcc7c68e7300c208ac7b49331039a472c1848f87097e272201dc03b1ef608d473d403b807639bc02a824102fe01047b3403b80c2139c33c833f0b65009e0078025068e0aec21d86dd0dd61ba42ff86030bfa17a426f80271eae0794030803b1f1a3e247c184e70cf24a5c2e7826a807717fc114803b09823dac7c78cc126fa0cfc14293d5177100ee11480610bfe00f45c18cc107021cdc7b74027804e3dcc28a8f7b1eea39bc2e7817f0001009e030803b0982009c0318f8d1ce64a5c9488c6c80c7018411a83810e6e39ea01dce75046a3e0a013c061007608d473d80271ce900ee7c68f83004f173c013400f8576003c01d403d8666180c2fe937d04fa0a1406b93d506622ee41dd821305a22d2201dc2bb0076018426286eb0bfe00f497a80630e6e05ec74540638bfe006201ec061007a4a5c3ed91d918ca402a01ec681228100ee262802505761bac2ff86030076433433c803d217e173c6c285bd00020c2482a817b19823ac201ec6030bfe433427385e9098a4c9c7da803d0fbe47e496085271d6205ac3dc403d8bfa180c86485e908c64aa475880d71e7900ee15d800f8b8a17fc0074025868e0aec36e86eb0dd217fc30185fd0c02009401e803b217242cc85685c51ee100ee17382e305ba00ec86190cb1ee643242628661218e018c26f826f24023ac411e905480c72f745a4861515f500ee16e82e7007a08ec123806300763af42e28e6e80c7439c7bb90590c664804869403b89ce018c01d8f670b8a417a01dccc126fa00ec1f2808306620eec42e91c5167500f687490bb219a3dec87a82dd048e08ec2628ebf007a4182012c34705761b7437586e90bfe180c2fe85e9004a11947bf9105224644c42628229046a4c9c83a8ed11f7e33049be803b00ca0f94041833112a20eec5dc842d10ba084c1bb8b3a88cb0b74118822f044e3b8c7c6915722c64214262803d81b2480416584df1691009615d8061068e1b7437586e90bfe180c2fe86010b4e17a42e884650462089c0128f851db241f48aa8cc10cf20c246c292012271009616e92970fb6476401288a91dc239cc63292011b1100962738063004a458406c80df1e8a232c7954025a52e1f6c8ec8025010605ac39b84bf098a13049018f82804b0094285803c80c7018c03282cb0a122d2a01ec03b007a41e2232c0611efa43ec88184c5252e119439b87db120e05ac59991d900ca3194041803d21ed17461a382bb0dba1bac37485fd0bd208a411a822f067e2ee42e8846520d633049be82fd2a5d119603084e7252e1f7c3f188070f1611942cf82150cf2190c89645d19d9e3b2473885c5898a0c4c2e245b38faa4a5a25ec1e504563b7c77086790ba2190435143478dd617fc30185a7097a36042d985e709c60da45dc85ef001e0d1c7cd45ef84523ec22f5c5eb1db208ac83e45eb845208d475245b38b4e12f46c086eb0b66179e37585e684d71f6c3ef881d100e09aa2f3c603105916ce2ff860309c60da45dc800f1fce0d047cb44bd85761b7437586e90bfe180c2fe85b3097917768a98229212d12f600c8ff1206e412480a8061252e19e419f84bd0fbd16ce2fe85ff0c0616cc2ee8615184a190c5a7444f87d2071a15dc6030c023fa415d86010dd608d480642bb8c023a3c30085fd0c0617fc37486eb0dba0aec07185e6857717ac86090dd21ae436c86f823b0cf2198482b90d9198209bc15d830921a2113c78d45eb845e089c8a59145229a453c83d86610cf233048a4830904de0aec89b8f27089f173c26086890e76113a2f3c6dd0dd617fc301860121f242c488c8229067e41a45dc8cc126fa0da417e83e509c60cc22d9c5fd0b662f8c2f387210e0a2d3c3948c8e8bcf031c2d98be307ea1c8417386030bfa184c16582eb237e108c3e2874328462c022d9cbe3184a17fc42c85ff0c06169c2d98b4f0ac20ae43758df11771177639387148b8f1a84358420580c2081492745bf8c4652aa2dec3151bad014e2ee8625034d00ce02980328b6f014c66e401380a6004a2d7c0530ca5117e02986bc8433014c10c445980a6) (q (ReplayFast.packedGroup 6 0x1c5a1a3c515068e22d40fb943911fd0d1e49e857904790a7649e803f297a04143b887f105390c3e231893c850b12cc4ce41c987ae04ec2c089b2807f00fc49e415b8156072201fc89702b6079401f422b88d255a20f2c92d0a3a24620e2c5171231056e01f815b1102148c48c415ba85a246428b8933190204a66f685e3255502de030803324f255a2046cc23038901be08a933b280e10dc0a6807f033901562c484b30ae606b40ed91a511fa05641e0808c80870fa49de403f807e24cc44b806f045624f42bd86fd008622d4492822b08020154440893d0af61bf42b4827103ca1c740988346808710e42c48043050a03d449681292442355a037c055045624f42bd86fd121a220439189250ad202dc037806d116a23ac1b7837902b623fa14ec439087e159c2654055927a08ac02a808b8e3e251202ac08b045624f444b803f126601540898109061e22d40a4829c861f015408b80f50af61bf40d58129125901562bd86fd087e10f4486899f259222d42b28054811708ac49e87230af61bf444b803f1266022c187892d0ace02dc03688b506de487a187c52d1bda320462e91e71ebe40ec55688eb1fae1b84187900e81171c8c2bd80f5022e24b421c843f0ace17dc47d40438b1210e421d860b080e1e1404581dd0852010c80e84fd203508ae44b803f129e08ac11e4271887e10f40d5857d262108f64998c9f121908ae49989450d6624f4392822b0afa018442c892d11be159c16f80b7074649aa0a9c4b902a6043c92340cdab0e127201fc897007e08f408b81c5285a0ecc1d880a70142033449e88b50af207dc47f838f049e037c0cd424f8282052c21b40cd819a032418c81d8847b00fc11e824f244e24f2127c439087e10ec12780f50226042445a893d125a032410284cb107e23fc3f6894f0fe61a84277426f8192174a127c8b504de029c050824e84df308c0e0424f863224fa11ec03f087210fc21d843d0356160449e826f047a24b4492824f0f0a024c13884f10fea1f9c24b42718f0a04b409d88ff11660e2c06e819a849f03d409486fd11ae253a11ec03f127a09bc2c081ab0872093c46983e90156070449680f5022608f4094426f8ace15a4490424f927a1604127880d121a118c2ca424f8b0206ac21f843d0f6a093c21c8d5b1946472c6a2951504e235b2127c439014e08f622a8d5a840b511c07680b9004507de21f843b04dd04a621c843f087a159c127403f807e2202090c3e329ed00ee076840d0ae607648d281510aa610dc01d82ba81db02fca2040b7887e10f402ac1ab262100fe02a8133007e221c09a888d081a4af2036c43f087a1654036880d07460e843da403f927a015405b8133026a00fc094812d01da22b409088f481db04cc09681f7116a4a5407641f78af208f422c806e825304b445388f10243103498f40ed8e46253a037c3d306fe01b621f843d108a0ea41d59310807f0f8c099812d007e109c2b98545115900fe096813300da0f8c090803f115a071c20380ec80db04b4099813500da4acc45a406d825a01b40fb9523115901b6096801700de01b4102812906c623d2102c4390876406c269902680ab24f405b84650a16225c38e8055116a149c4a7892d068e317410288ea8a4f1c74260450b88ca02dc49e889700aa1c7421d843f0af213c43fd87af121a1c8c49688b5129e31742c793f50bf223ac3c788fe88cb24f421d843f0af213c43a088110b2a11662b48924847b31744754055887610fc2bc84f10ff61dac3c081ab047a074c1d580550aca225c0e983fd07da243496480f503060dbc36582ed11bd0aee0f692b4840b15fc1fd86a1026a08141ba82f50f590a161f1840708b102de49e84650ace15fc05b8439087e10ec293880d101e20643f982bb0fde1d1427784f107520e84265869d0d4204b407a80ff02de142c20c82850a8a227c11088a28a8b101c07692c88a4f159c41b88b50a2b1cac486450b921a13d63918420898318340774465816e119225ec38926ad119621f843b127a253c45a857908ca23ec40687f309e21236096929488cb24f42b38439087e10ec38e85f90d3a13bc3fa87ef099603fc475860d121a118e3928944816f10fc21e81ab0b0204cc05b87fb0e821e040e983ab0f6e159c49e4347912e4fcc47f42d1825a536a15dc43f087a1bf42bf87b4850b2244395888680ab10fc21d805484df04ec663922509e109ae275884c84b30dbc97340d781ae068a127d347099508f62c080b7244a55b2115c7731169056e17e815a842b0bf41c38c8880ab01543fa84f0840b10fc21d86a109e907960d5843f087a15143c081d2839b1b1428440b7887e10ec09984f081130d6c15e871a80d30fd437e825307aa1cd2031c06322ee11cc8c1406388fe11e48b6404785be1c944354033808e15cc0d6803280c3011c2c28573035a14ac2598503006711a40679263091612340194055887a10fc3d940418cea20eca07403daa9e509a01dc43725fa024201bc0690325009e1ea9588804b15ec2be8ab0801f3b4c11a90bc801317fc30185fd0bd21ba437586dd057610ec1a38025001e00dc00490c322ae3e148a981e50cf21a0489c802725ea17aa013d331039a472c1849151097e172430f880280131ba437586dd006e17fc30185fd004e43948748f770cf218cc18990d3007611449988af3039a) (ReplayFast.packedGroup 6 0x1f4c3ee83f1018a1c24394865302a649cc02a8f39244e033443f82a51905194ea9893010ca6315c3db8b208fc71dcc3efc7330fbd03366228ba50a3e03323e9c7e30ee61f4c3ee83f1018a1c243298c5717ae15ec1bc859710321d1448f820f1742054c526465385be006c5ed91930f8e1fac32985348fc71dcc3e987df93a6006c4e747dd968a1dcca4d87db98121f6600d8c048faf0b5c4bd477584a61dd23eacc7518fa2b423e9d5311572489a3e7c3d525391f3624e8b2a8f730b6c659467387e219ca3dbc2d7190519ce16b94868b130f5ca5d45738c5a19ca0acc3d5126901562b9858900aa029c47e41538b12054c3db80a7014203240ac81da8f6f16240a987b304de056406485fa8eeb0f740d482f50ee91ece1f3811f038119ce16c86728bf746941de85fb11f91ebe25b8697034d1b26a2781ba8a0f1b543768508848f1b543768506801f003c88390cf04623b92007c00f048e1b223d6cc7f26551e566d392cd06b21422286c7150b0a369c92886091b9e14323c7c56900351dc69878771242919f6321867c8f1b480446382948c6f3a6480c82351fed07c60f886368f1706340c5804b015914362c387110a191e269188bba8f0f3fac7fe822f201d1e066538292839b369c953814f0399179637f85e48bab1754a61477f878603cc36747798b0e49423b8c60925a91dae14c85e10c691d96a6482988eaf43ec88e823721651d467428c208e9f51743a78237266d1d3e7ec82291fd91a6e34d8c4282cf059c7368e8b02fa3a423a6c5a726111d261c686d52422473239fcec902ee39fa39dc51f18251ce628e8a9e8e6f496c9b84735a71a0a5a399c56913791c568ef941927960874a1092ac8e074494783823121d51b9e4c2851d13011a6e38f8c448b7f178414c85bf0c6916e692d85b90d364dc437946c9845e3b02361c5490c624ebc28145e185321784149415d842e05743fe40a58046029404846bd8ad22d4a35bcac100362af2356cda70dd2180c6e792b88d57477c37486d10c062acc284459d8ad614742ce463d807218f2330c66118891aa629188f68d471a8c352c7251df11a8e604871f18091a5629582848bc749f491b445388a6178c65c46918966140c03992888d1b0fd41f78a888a7314e44b9468993ba14744ed46878ad6159c5124683974a3114a5e8a508d0315ec845467997ba2884a5e8b768cc31474612465d9532147c4b046538a463092328c6510ca611c43a74653a05211fc7474651a036407c23c8e8c8c9706c4a44464987a60d1a320c57d27ed18ce1fa880d103207843a284f48c6315249a04627878632da312c3f5123d188636f86ed0661187e36486d50661186670d88e68c2b000c9b146118a3a2d3a307c4670d6e1422305c37906fe2dd22ffc51d0a69018e03188748bf7152c04845d397a255a22afc3d30abd00ce25980332ad102b60a685d2814b029405640b78a5612cc05b45f78afa165c142880c8beb147460745f197ea14745f145ef877a504436745eb8ace15a455145e986e60bd42f3c2130691177610994ae8ba7050c01145d19582173e38f8abc8b9314bc32445c593a61c7c4e745bda39e007a24cc5690a3a112c2c987e9093102b605680228b67077c59f45538eca002a2a2c3892685149e0388164869f0d3c431451587b606ea231c3f508c5134e1f4868289831304269450b94320dcc50544fd9fce4e5480844f1822602b43c244ef8c5a32f201fc3f507e62ada014c03f0051002e01f800a89a700fc40244c1807e1ce224bc25d02ad121e1f983f114cd11961bc8bca88c70fc45b041659bce46e40b244598ad6291221fc3791a3d10f6393939e860b102439393fe85074704149877f060a0a0a21dc71f189510e639384c08853506410e80712565109e1f193b087831c9c9dd43ab84260ddc16d90ac845b162c11643a9a8ae48c2116c7170d5608b21d1c3951bf90d761fa82df232e324a1a3c2df07e248b21a2c4010dfa06ac8cf919d068a1ec2024c20726e60122156c38d2a3d0a765ce8fce84e320344b9423d908625ca0fbc2e903cb0e4c92941c58ef2218442694a70d3a04b4110408b8f4a1e641f782db04260ab2036c43706b900fe1a3894f0ee622d4045803f127a15ac2be83a9038a09c42ca83ab101a203c13d919f0e5a04b4036890d03ca22040998c7d246224cc47588ff0d8a08820f2c03f127a15ac04581c504e207942988d6280db00fc49e856b0116071413883a30afa16541d588130fca10e421d806d245624640fb80790492121a0fbc03f127a15ac04581c504e207941d1857d0b2a203c39681b901ea0eac13d812d00da05bc440836f29bd079601f893d0ad6022c0e28271074615f41d581e5245607dc17088d283ef00fc49e856b0116071413883a30afa1654407872d037203d4496829d11d61fbc21f843909921a1c0f2806d28be22041f2895106ee23fa0f2c03f127a15ac04581c504e215f42ca880f0e5a0e8c49687ef087e10e42648687053a23ac0dc80f50752243438188ff03ee08f20e2c1c503ca24f20e2c1c512660ea449e857d01162e2c11e812d0b32467c4068973124907160e2893c8753253c1a3c93d0af6022c01f856b087e10f4a26830f901e165a045c93d0116253c187823d0e3a0c3c49e890d068e143c28c8511110224b41cb84090743162c481822d0d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a3dec0930f01015602a879727cd017e1fb82130f3d01562b487eb0f7a4fba027c055193e017c027885196d61c7c5b4405f80aa327c027805f0ad21f862dc8c368ea331d4592405f80be01543fe805f00aa327c3f08055193e013c02f871d0ea218e462b8b250e8e18b452883e327562f6c38a87ca84f331d404e82788ea30ff464f85c50e3a0f84177842f17b604c435487508b9f0b54a8c45b98e3e30ca0c3c381030d017e027871f00aa273c38f871d00be1cac2e7405f984215ec2918593101a467c1ff870511ee4adc6ed812d17ae02bc35d838d00be08841b4852b1b4e16e496a482387c602ac2998a010f0920261ff86fd1791013e027880916a520761f082ef2b25202602a8c9f1012013c61b480990121ccc0278c33003e219c3f587f10a692026027801b18651ff664f8c3685a30e3421786bb05a11e265ce92388e7749940e046e78af62b022fbc56910d9017e35d838d19364ae2027c04f00aa017c3958a6c809f015402f8c9f009e1b9c2fb898b0a462d422fbc50f0ad217da027c05500be327c5b5856900be21b42b4857d0b2e20342008055071a013a02fc055193e15a402f873b0f121cac3b8478980361cac411473b8a1e15a42be83fd0b2e20348cf81d3025a1ceca84858525121aec4e9857d0a461e2239dc57d0b2e2034287801b050a1cea3b8c9690a462a8202fc05f0ee201523f0c72b15811dc664f872b0b3d017e02f8055193e14d4406919f0ad21dc400d8bd7256e273a3b8c56910ad1a9e40e896880bf015464f944b0b3e017c02a86bb071a100c2b49535025a0d9c1d9843080bf0154a258c9f00be167e2b486b680bf015435d838d08060ce429a8c9f0ad213941fe95350c8204b411087fd06ce0ecc43782ef0c721aac6d38019257214ac36f86a7173a20242cf88510fc2017c806902b205a3f54188888e8d4f369c05785690d4e30943b8800d00ce1154328486f80aa100c35d838d0ad254d409683670766564a353c01b1742273c3538a4c90db2624ac88b3690af274c424d59117b5210e50f959112b9013e0278da700a121063048dce907701dc0f5483592ce20c653d86a713c520be316897c905718b452f48278c5a2ba2373c6e70a46147c5a4473b936a148c39d4823953a148c4b2481d93ca1a9c53e4817943e31d4575480980a22032403ca6118ea2792028d19d233e16149e194a7109a1564028480594ba31d44f048039672564453747fb87aa2c223f9c5232a91131e0b784c68fe3148c60747498e4a30ca356c6ed0e911aae35686aa814b1b3c05246818e461a02019c52b0065022e1bb808a89eb0fd427a435d8e420d723f4c721191907261fc81c880db00440364089882602223cac56b19a118563ca92a686530ca430a462787ca189a3f1c51111d11f7635192228d1b0fcc346430587be0c123e9c2e924a5086620582188f031da412d840505d250f41f08780839f0dc40e7477787e626ca000c46f00011af61bd89de8c930fcc47941b387ca06ca2c4c5810eed14361f883f314d5140e1bc8bc089670f5c51c44858ad60f5c422424786f2162204aca952b222ec202ac09500aa091c190c72516d1015604a8055048e0c84351436b81fe061a190c3f10e4a1c744e78abd246630cc5eb8569026223dc2918c20848f0254351949b00aa02544d88a950e3a0b3c1f684610d6648cc2c38bb1026223dc287851f0ac219345fa84b317161a44190850323d61bc463884de812b015427282470a1a192435e8095131229b42be83f30b2e20643a2849d16d62cac5a981230d7a1a0434e887f0c7e0fcc2be8597101a467c0e99415025a48c440c874510261f940578b3716b20bf41c4851f26ae0ef41b58acd07aa230c0b992d5090a2d3a1b5c69d0c7e02bc055932925aa02f4234836a812b1af404a8a6d0afa0fcc2cb880d101e20648cf872d0e8a074c3e68a04812b262c04a895e8eab0b9c65945538ad615a44fe409587e615f44c1886f12aa15a43408597282a20344078819233e1cb43a281d30b3645bc10780e900ae339401780950aa519265a2850d848e01542868569296e54c491380b7186d1436324850d0fa615ec3aa448588b612123edc3e50e5a083ca30859b06de0de407a8a8727aa1a6455747d38c9214341238055158215f43aa47cd87ae166c0b788c28c93091c02a86490ad615a4a9f8a8d17da02dc5114649848e1f6a286c7df048f091c286857d07e6192435e8597101a20648cf874503a604b44c48761093a2cdc3ad8b2a8c9314341238649137a1acc3e6953100c2489a3e6c3f30afa165c4068819233e1d140e98761093a04b45e0875b171d1926123850d0c9215f42b487558ca6165a324c3f30afa15a42cb880d233e074c0968755134a1d6c4e7864913291d562be85690b2e20643a289cf05be1d52286c05514da091c02a89670a1a194e40c87450f71143629a8523153d091e1238b44895f04b43ad4247a93601543298a9507fa15f42cb880d233e074c5f5812d1716519c2be8597101e1fbc4d88be317161d6c919858717022fd407f844b099612bc123850d0ff9194e329949b0afa165c406919f13621ede9188bb08ebf1d7c0054653952a015602a86a30e3a20e202ac7dd018a1c2402a86bd0ee655f459b8b6b13120de42bd859710321d1410787cd02a62812066cc371292294202ac7e30ee6) (ReplayFast.packedGroup 6 0xdb482986f28ee32f04554888b186d1c261ea83d315a51ab61f783f315011a06a4d9591174d086e028804f0436140e38e943105a21c8c61b421b80a228e40278051043650ac61b421b85a2086c02780c30e12014428187f1124d086e168804f00a2086c340942b14751a06263942b1555131e1eb856b0afa0fcc3ca8595108a131c13d421b8436014451c429d850a1efa10dc2d10ad6044402780510436140c14e883684371c143948d7d1afe0fd42b58bb50d76086c31c9047111e0e24941421b87ea15ac5da870505d646e410d8a750f2a20da281c8190e8a140c10744bd86f22db2168c05102222faa14ec7951551086e10d83f5176a203c40c84bd0e8a1f6c53a421b8816096c5118a8d29e24b943b6821718fa16dc1118b78822301444de804f03be01443fe804f00a21a04554840505da1b2c1c9882323ba1b5437683e32b2616e42bd82d1101a243c14e840505da1b2c1c9882323ba1bac1f18c270f12044410d86ac8d030144554804f00a20bb42dc86812a6215ec2cb880d233e48c45e04681aa6215ec1c6951f101a1fc42ca429d96122e3c0fa82e3053916fe04b80288b6b0b8ca8c445b8e3a20e43ee40b78c5a0b9405b43a78c5a301207fc2e51491014602781df00a102de1ea8a49074e09e2028c05101fe259a04dc2e303ea41ba028c04f00a2341c07f8051193e026c2b4857d0b2e20643a289b1139e21e44be409b80a24f74027405180a203fc2e2405181fe274c07f85bf101a4674426869d233e376ca53812d10321d1440987430fca1004340857d009e0a7c3b887cd111a2244028862d2b1621dc4cc8137016e26a44d3809b093101468ce940f12de25b402880b703c2116c4ba8971084a112c28e85b491231514448862d2b160b8c33b89a6912325bc2d6896a911b20643a2880f0e5a2034200888d12de254c1eb886b041e18cc169836f2a3e25b2446cc752b16255a3e6c8190e8a10044bd884b135d1dc62df880d233e376c057804f233a503c31f82eb05962ca4446468181fe274c2df880d0d02013a07bc10101ee00a2340d19d109a1a7420282ed29e2096c2be851f23ba1b2c376838d05a1147e28f897c8b7f15f44b9451f8ad2165c407951712b50b468ce919f294e317c09691cc81ff013c07f871d286203fc16887dc81ff1f3402780ff0b7e2244a1585690a3e1a7429a86810ee122462df80ff113918d61f480ab05d647044488634913b20643a2889b8eaa2af2448c3e904b602ac2f0453384b614ca3dbca8706f24f3ca5d451f80c225cc012851f0a6916fe44e80ff8afa25cc07f857d0f9a15a4027880d1032467c3a2923117ae1edc43c941515d20fa405582eb2382096c2f080af0c6a188c1658585100216fa3dbc0ff05a215f4406919f0f6d03fe2be897301fe0fcc2be87cd009e203440c919f0e8a16640ea849d025a02bc14186bb0a8a212c3aa8ad68507102c0d683e904b602ac17582830599222613b809b813600a207fc2d1009e03fca158c08830f0fa412d80ab05d622bc29993c1238103fe2be87cd05a2013c4b986bb101a20448cf8005294e04b405b854517c62e045fa80ff030d1f363e682d1009e1c74a1886a28f9b0b4402788910f9a2224a158973113615ec4f2489b8ad225cc29d857b14c22afc403809d0c5a4e4a444c80f0e5a21d64f18c7514bd1f362be88a312e60fcc2be880d101e20648cf872d0e8a48c42cc849d025a1f3443a889b111221e44f4489b8d76226c9a148a38afa25cc44fca2b101e1cb463a8af491370dbc1c488c307aa279a448c04f1122226ca158ac10af625ca44dc04f2856224444f889b10321d14346849d1582278c40c8745101e1f6c107837914e1226e44f8891009e0bac16888190e8a203c3948ac1113635fc312889713a9227e448889d85a22a5244bc38903652246168804f285615f444b89728f2b0f5c448879511861db40bb8914912f225c35d84bc91371cb42b48c7d22de024ca1e822314f5225e2be880d101e20648cf872d0e8a48c45d885990f9a2872448c59b07ae1e540be88c2897b102c406880f1032467c594872d0e8a30241f98599093a04b43e684bd142121d61f9849d0cbb279c43c8a0c85a3013c20282ed05a20f8c8ee86cb0e3a564c1c986ed0daa1bac4118b9d0c7221d40308abd1122148c32e4891905642548c4823f223d21d62be806110ea25cc406919f2462209c81a85230a3e2eca43ac57d1112243c621482385da096c411411187c626ec08884368f0302ac3c042d1809e327c43a85d1193e0b44443ca510e3e2932168c2ed0afa101438e8433193e0b4462b8ba52816115c3b6851f233e31149188bdb071a54146629373164a0b8c73342d18afa1c74219871f1742502c3b6919f2462529c1688bd6910b2034407919f0e5a48c463e8b72910731f463a8ad890eb327c02782ed10ea2b04176887513c615ec443897303ee203c6338a7a90eb327c43a8a510afa15a411e8973164a203c0fb872d18fa2e9243ac405110a220c1e18874911b200402848758afa25cc406919f10ea48c450e48858afa1014446919f29e248c41e1825b10ea2212446c57d04e12226406919f24622f5a40bc80d101e467c3969231102d221e11e8a5e910b08f457448838afa2206a78827090eb0e34724486f98fa31d456d486d901a203c8cf872d246231f45ba47d3870a)) (q (ReplayFast.packedGroup 6 0x15a462785790a3216544068819233e1d14ab682231582030c29380388447286c530867314dd00fe2b4803f0af214642ca880d1032467c3a2956d079e06b422782230899113e05583e9280a113c0e080ed0a9a043c3678cd2889b1ee453743cf807e15a42bc85190b2a20348cf956d079e0a0c0618ac0879f00fc2b485790a321654406919f2ada20643a283cf2a7a12721e7ca1b14f900fe055844d007e0f3c5cd8ced187a243c40c87450eaa313201fc463007e030c141444d943655ba1e7c3d306fe15a4422852318350b1e1328a5104ca034402782c7189e15a42bc85190b2a203c39682650ea10b1e2b483cf189e15e428c8595101a20648cf87a50e8a55b4226846513ca281c50f825b0822030c175837907de04d416394bb04224fea232c3d708ca0fbc5ed44658b2a20643a28464889b15e428c844c88cb10841bc8bda879f0f3c62785690af214642ca880d233e55b42268ac1035e088c5b5444d8ca616521e7cc4f0ad215e428c8595101e1cb440c87450eaa2e8ca058a4e84cb03442b482650a3220dc40c874507ea0f3c226884b0ad2146435886a115d1113606882650ad2146441b88190e8a0fd442583cf04ca15a41318a1b14bd09961e780d1009e099428183f5097a149422683d52b16119427a444d8af62b8c4b9880d03be467c9188a5884cb0994068804f089a15a429987c70fd620dc44a953a8a670fd44258b18889b15ec29c844c8a4b2b1cac58b5c897b15a4339801b162d125e3dc875514d511363aa8383041e290a1e7c26501a2013c24b83f50ad20f3c28c82630d6220dc9e486a1103218fc3a2852717ae006c543844d166d0f3e2bd83cf015633b429c83f50ad22f34625953b2b22464c00d93c9156a0b4c5af863f08990f3e2bd8bcd06f214e41e7449784ca0bf406883e50ad2013c292851904c61ac441b869d10321d1425e80ab0712386c99484970a4e1cd224bc3e50006226c6698497196112f62b48519106e20643a284bd0a4f0b4c65945258a061d5462545038af614e225ec5690a3220dc40c874507ea4f2431f82630f720e0c1078a05089a278a1e7c20f148909960688569009e099428c883710321d1431286b10d42098c53d8a1b16e50e6e1e982e103ea52b41d6831684cb15ec2b4859710321d143128b9884370dec2f341558d424f82097c65b00e2499ca4b40d181a204bc604872b0ad2013c0aa821b158215a428c884884372adc2928bce82ab0f8c1568c4f0ad2086c560412f81a215a4027857b04ca04bc1cd83cf097a14642c8880d233a007c4238154897b16cc2bd8569003e190c43288670e861fac2b9859115de2ae431d43cf97ae2fec42386a1199a04d44318b7f0e8231748dd8bf2873715ec2b4831f0a32098c2c88a7f2006203218fca8f0a4a2eaa097c265009e286c2b4839b063e04ba13bc2e304ed04be2bd8569151e24142008a5b12e6006c320869d101a203c59f919f0ff22ca4a538aef025a04bc31682e30a8a22245bd439b9526098c5fd426581a21cac2bd856904ca25cc406919f233a0e6c1318847150d0e6e0278ab50af60572168c781104509961f1804f04ca0ab42b4801b05a2098c53642d18ad2006c5af4265809e15a4625826315790866407872d18fa21b453e41d990ae2b02068c1d901a21cac6044165a9160592068c0d103b21cac28c85790ad21654406919d108e286c5d7801f02ab077c59640d183b2013c0aa81d9035e15a4027857b04322fec513823d0b2e006c577880f167e0bac39684110186136c068825b18fa1554163852716f5086639581d9809e076410c8c092ade099456085690a321654407872d128e049c421881710da0e6c40187bd037509962b4956f0a321654407872d04ca201c17791990d4d09962b485190b2a203c396812714a215a411e8c7d174a2dac3e98b24843355bc2b48bff148e2adc4b9823d101a203c58d919f0e5a0bbc9188c7d179e46645cd41d9809e55bc2b4821904c62a542b482630a321654406880f233a1cb442381d905a22a1411e8c7d0036295453881f714c507662b485190b2a203c396826304ca006c0ec42ad85da564a132c9e1100a31f4177919914f10866ab78569043209945fd8a8f047a25cc00d8aef101a2cfc8cf8b2924622eaa10cd56f055a08644b943cd8ad214945e642adaade2ad41e682ed12e60ab440643cd8ad20f341778c4b12e6006c40789ff2a2e2b1a1e6c5692332312c4b9801b101e27fca7a8b2683b314642b48591101a46744238263150e29b41769199106100e620691a503b2151c01c43298186523201cc0ed0076054421b881501ca00e40e1431f84c62a52168c263108e275a132ca2d144e2764131c401128d09863958bfc8437049c5b54219956a20348cf815da4622f320aac72b17fd049e1fe8946809f014402789bc8223088c1e68896809f01440278503009e50ac028821b05a2013c0938111043230dc0aa87090d76049c0ae8061244e0e0c2bd87f3108908663fd8770830f0dfc25e415d87ea0fcc55541558d76102c0d683e70712086417e84b70a8a057413181a702aa0994a3f949d00460cbc13083288223013c10d81270222214c32786348223013c10d82d102220144394818717822aa4619857d05ce036a0c3c25b01560fa417582990c6a188c2d88533000606b420586bb23720f3c42e8187063e) (ReplayFast.packedGroup 6 0x526c3478b8e845b2fa42638aa482ab54c4027803902aa30bc04f88190e8a30cc3aa8bea8433013c01c8155185e027c406919f155255b45f54155a86e034601c8c37007216e42bd804f01a2086429b8c2f0a320554913803b2a61086606880390b72013c617809f101a4674619801f03be2d4a068c0390b72013c06894b7185e228428c919f101a14d2068c0390b7203420aacbc1108e04d40aa40d1809e30bc1318aa8807300e406886a50ee6086210dc72518950866027803901a21c9462585690b122af20fec3d507e2318a0b2c1df16d5034601c80d1007e05763b987dc81a31cac01fc0d1007e00e438e8569009e05745fe8a950a3204cc47b83fd23c22d120aec0390e3a013c0ae8ab503fa086431c882b27e6058c0b28a868433102461f41fd82ba2af20b2c1351f49057601c8569009e05740b28519026623dc1fe83f90e3a50e48f08b3682cb0f8c204871d23ba30fc17693ab0c722c645af92f7179a18b43e5415d87c6102401c871d009e312c28c813327e6058c2c581fd02ca10c2097c3e32741034601f8569009e03445fe85190af22a54097889f0b2504be0278039007e03445fe85190dfe1c742b4857d026623dc51583fd07f2115c5a28bb11702224c9fa40d1825e013c01c80d10a3215e42b4815d2b2a21d20aec15d01a1082631f805e83db483c33688410eb5057609985190af2102438e85690b2623dc40783fd0e5a057463a8883159a0bb4219415da3c22812097c04f0072034428c85790e3a15a4a908305025e565453d940b13c504be28c85790ad204cc47b859307fa0fe450e888503ee2cda068c409156a03440978569148a2c6404e9578825f1c743b6919f287204ba068cab50e3a15a41779521086604bc92280d0825f15f40ae40fb81f60b0201fc04f007217440d78519026600fc3ee871d0ad223dc1f683fd08022dac17691dc807f00e42e8804f035e04cc28c956f007e04bc2b4859311ee100440b412f8ba21f7438e812f03a30f7c9d5412f826614642b4859311ee203c200812e807f00e42e8804f035e04cc28c956f0ad21f741f085d10e3a0bbc47b83ed085e10cc47b8401007d06be21d8c4e830b0bd4061415788121ad49d5838d29b502e616a8272807703b401d80b904120aec0f683b3014e10dc0ab84b483070dec60541658db63e82097c72d10de294201fc59311ee08641fc8a1e8073013c01c803f0ee61f1c3f58569013e059201fc0390ee6013c01c803f025e15a40c2809f101a467cab687b719b2060a0c2cc4b163221e455a418394be19cc536412f80721dcc01f80390ad2013c09785790a3216544068819233e1d14ab6849710b2478466c86d50da65204543412fa7ba04bc3e387eb02c904be243849d025e05964b9857d156904be55a880d233e1d842cc812d17321d6c5e6409f8af224c204ac3d5010f0b942d4406b87d202ac035403f80721dcc04a8087007e00e4027809f07ce2ff428c816505fa0e243ad812f0cd9049e6708436813f15a45fe85790a32227c2ca40958506021e01c87730ad2027c28c803f024e021c01c844d19b2025204fc03f024e0ba4043c03927e200e42c583e308121c9ca1c822d03fa021c5ce802d013d049e01c8773007e013c093856917fa15e428c8595101e1cb43ea8a2a824f00fc2b4804f0072060c28c85790b2a203c3968261024e220c9f88a04830715a455a857d12e6203c3968883148901ae94a883f19ce01ac0e041658ad20252061c3f7043500fe01f81d105060f9401c8569009e0b1c5fe85790a3216544088005176204d494a801519ce030c175880b06f606140c1807901ea05940d7827d105106be2c78415035e1bfca0888dc82cb10540d78caf02ca17e40fc807482cb1bb43759092818710540d786ff0462096c06181648463202c2b48bfd0af214642ca8811000a12345d8837b030a01e418f8eaf0dae43ec11890c2863f01e418f85f90db61c0a18fc0790dda1bac75c93de858f00e402793dd089a15a418f4283860a00e20e8c03f0072013c0e88283058e0f349ee844c858f0a0c5d583cd151e0fe416343cd81560fa494a8ab919ce1cea163cbab0ad22a3c09886a917bd0a0e2b482c717f907460e8843d007107661f093b283a300e40e8840905de109a0e8c03f009e07440ec872b04c3146441a41d98ad2146409385f683a30f343958ab4807f00e401f82610dfe0bac44b403f807215a4130803f03b20ba42bc85190b2a20348cf8283015e030c0e88a9485d3013c5fe41d987d20ba40ec42c78a3215e42ca880f0e5a0b1a130c039009e0f3c130877300710986226826517f900fe2b4803f0af214642ca880f0e5a0f3c163403f8072013c130803e889b15a454a812716890f3ea1b8038858f2e04a058a2a807f00fc4b985770afa5354547403f8ad2203c396803f04cb0f8417781d98e4e10ba068ca4518fa2e6201fca2718fa2dea01cc2c704ca03442b4804f007200fc62785790a3216544068819233e1d14ab681d903be29843e78a8883b315e428c859510321d14abe822306f20762111caeb0ce62ce20ecc5790a3221141ea8b24807f15a401f83e90156313c2bc85190b2a204400281d9280a070407a810f04de04b41c18182807f088c305803e84470fb4abe868d04b60bac194403f8ad2313c2bc8519108a0f4c5d24039809e034413282c7007e))) (q (q (ReplayFast.packedGroup 6 0x1c1439487dd2a050ede04589cb18a2160c38287dd079e0edc3b183f516ca2e7ca0991950b59104e0608022879f1c1439487dd0c7254041e7441185a6547a1dbca4b07ae0d745b243ad85fa31ba1a4c07f03450d0e2c183ff02761a84a49925d10ca0eb49d6403190022f4429785850062174a18bc72f127e0ef409f8145063207ac05e42b18f4a1e648ce86431926084c1a1857705620eb40578349025a076a157c3f50f91093e0d5824e8553053c98b425f927e031409f814504a307ac072424f87ae1c841fa86fd041e1f04236824e848f0f5c123424f8b060f5c2b883f5041e4be43bb87070f7e026407481cfa33e00a40ea408b8116300a0e4c25f0c51032e298942d022e093c0cf408b9396032c1548c5518a24f743158b6505be022c38e865f0cce50e421791db03862f4c5b283f10392292c1eb827309fa1efc1ca919f173e331c0e78c4883930fc41f487630156109c5cf81c10f4e1eac1e982f501ea1e843ce83171a720aba045cb6505be0fc41288bd30116070c0e4425196ca0b7c1f8862b04a2292c1eb84230f8a1d0c2c580ff0c7e104c33a425185be0fc463083e90ec602ac2a38b9f03820f4c2d6837d01ea1efc3e087990f42103c35a838f01fe18fc1d2831703e60a6c12894d125dd0aa61548c54875f13542088328855331449ee82a9085d022e1738b6515760fc441f92951b8e02bc09681c317a6022c3df83b685530b9c1f9841d0e3a2d94a1c81c317a6476c1548a4b07ae09cc3df858b233e00b46638fe718920e540e78b9e85532d94a1c91db17a6070c1f981ab05ce318455c83e90ec6134c05584270a8e2e7c0e087ab0f5200b41e982f502121d0c620831f0046030460f84550c2e112c3388da91e7e0aa41d7441d87e60b9c5b2841d03862f4c0e4d1db076e1efc3d284271496072462481cf0f5a2e7c1ca8fe6884f31843b18b9f05ea4a4c1a4869d025a04ec624852f0c6110761c786b5083a0df42138b9e883b31fc62485810d6a0e3c5b283f305ce0edc3e28743083a292c1eb8777003204b427683691b4e403220ecc610a8e03fc31f866f0827185c60f43b7a47e16b41eb8b9f0ec6292a07fc40f29f1032e62a8c51019603fc8f0439b81c241ba07fc0cb076e2aec58f89cb0196107407f41c386ee2f4a07fd5010e3a0fcc17281c310b21b5436980fe84ef01fc01140ffaa0218e45e98b9f01fe0ddcaa080e321fd070e17283d5061252d401387c10ff21e8413b839b03ea024c04e80f504ea292c0e182510a8e152c20980c70cb1107666c80ca882b0bf4a5240cb96ca032c16f84150c7254042b082f123b6087c85b441596ca032c4e595010e3a10545cf841d17a510be3b98aba883b0e54a80863906ee404a07fc1cb01fd10561e982df1a622c7c5e9825306e210743e087f903ea52b2065d5010196540431c89cb071e0bc417390ff06fa1052213c58b07511076013841f05be2b2220aca4b173e501c127875a879f0bc4173912a879b00b46d843a9881e1ffc9ab88410e350d36085811900450b1e173837d0849073e1eb8371083a1efc3e0919f0e5a52f462081cf171503fe60195011496032c62a80ff23c1032e1638b1d01962d8a163cb1f0e8e2d9207fc71d0e520b1c66c8d49163e03fc62842c7858e2c7a18fc25d01790bee29692ec839f04b40e9853d039d07a60f381e90f610ba62c08df708450b1e1638b41016e2d8a163c74712923002005c2fb00150b0616087d7135d0b0616f82d912dd0aee04e87928567058c7e04283a3c250ac42c86d5066e1ad431c896324d23f1213ec9a50d42271a139c3f105b647d2131cc750eda0fd42e088f884c30bd41a641c787ce32b40878437038d091ea5e837d09ad08c604e947118e907f61f8837105ea21cc0fe406985ae0dc417a8068845b0b5c05d421986e207220c3c2e50175060e8e5829a82c3119c0d3415b9ffa3ffc23d8ffa82ab3bcc2f689c0824304844e9415192ce274c4e38121a7362692047c09f003a034401c80fb011e2f040908305171d048607d8439155215f42d283a8813f007401c809f01f71d245f5409f803a1c7404f860d013e034494a812d003a1c74a988039009e4b8c617851901f62db450a806b870201aa04fc0d10812007438e8039009e30bc04f839308660bb40f692f702c605545e0818316a5027e0278039185e1464a98809f026a03ee51c8b8f01db0dd4035409f80722f04047c0d11c1a0072035c0fb18f90076076801d01a200e40278151013e0f9c090801587ce1bfc20a858f00d64a54a08883f002a339c47288d5064a023c91a861f19ed048661785790a3204843568bc106f22aa4ac8843f122215943fd80f502b5027e0b0953102a200e404f88190e8a061c51c824717d5061e01c801d178105860a880d10072013c51b877304590546076830501a103b6076877301a103b600e804f02c6034401c8c2f0a322e3c0aa80ed02421ab40c3815082ab04d40998a8082a314642bc868f07a652dc42241218d022a32076c7271f5900ee94a80ed107e054421b87b301910076090801d02aa034401c804f0d6a33dc31f8c2f0076489c04f880d10321e643a28beb0b1e136c41f80af18660acc5a9412181a251dc00ec12105fa05541f380d1009e1ad43ad866d071201c40b09267003a51fc34982b8824305540688039009e04846178219296e) (ReplayFast.packedGroup 6 0x1c7c066c2d9019904fe288851717b9031600a80d10e5626c204fc72b15ed005600a8b2b0ee6027c00a8283038e283c036c0c50b1a1cbc49f83b1027e051421b806d0bf60c72141c7251e29071e2b583f115060a0c5d181c717350a0e8d68a8307ae15ec1ae8b9705062dc2021c04318c2134c084854b08390af65c780391329027e3b98015013d03362bd86430c5a472204fc0d11329005606682bd002a1dcc5af8b6b135602fc2a982872ac6171c59b4015857a0b0418b8015013e255218bc0d113110b060da809f13110af6079804e857332641f28280850f103417e83870b9903363b980cc80771c944e740158076005213fc2d705be2c820e3c57907ae0b7c9164153803e2f5c4238a42819b106435180cd038e054a13ec3e50e5e0c5c1dd9572838f0f943978317077604640ff83950659054e0e3827d011e054a13ec3d7009e023c4e38a1b050626920a9c95b02a631744e189c7143624fc4d2827d025a0a1a066c0cd0e4609fc1ca91ad127e2f6c9fc8df085570ddc7f340f38a5e03ca13fc723038f023c4e940cd838e033405fd1b3280e029c05080be819b03340e340f381e60464079814901020672066ca83235a0334592930116320a0c57440cdaa624c0416b8c830199071e20c827f02a6317415c863f018a286c49f87291e720aac7fb91df00e24f640e342b9811e489c1f882b912ee25fc4ba851127910ae604783f10ce61efc8ce8c5b13a509fe13f808f12b509fe2b5930107e2106404782c108461f04396916f12b209fc4e942b7811e26f2145c6a1050f211c3fb861c85070b6c1bb82ae85030e542988699194a4ee437d86f5060252e213fc57b06ba0f544be42678ad6335a123c1bf0c7241ba122c3f310f508e62c1813b0d420d4a11bc2f507ee541c98e40b38b061bf41fe825307b231d43b6919f233a1ec4a538ddb05e60be417b812d06ce1a7438786470c8a0a9405941bf87c62e720ccc3f3048d049e20786b5071e035e0a094e681170bd41098cc702765262044d1e105e1001e044800705de2c7a003cb9f0112001c1758b1e800f022c2608127000e0b4c60180d7143653841e984390f7e31546288b6505622f4a06bcc5518a2300c55d87e916c90226093800704ce18e4a80819905da08dc5cf82ed04ce540431c81f51b2642940df842b07020dcc4e580890dba1ba4851830b17a608e4a23814701ad08e61ec8c5518a22aec4918b648113038c0444237a6464e0c0c09385085603720dfd0a5085642020ccc2672a0218e4045872902d613048af8399033242940fa8b9e83334e249c293231f22463c786816d04723f2c1ac90f0824f001c38e81810fb90496008800d02d1034e1098cb4800f1dcc003872701a5037626380dd046e093475d40dda1da08d478440898112037412082431e11037676e824522b5034e0c080068113420484f824d1d51001e045800701ba130404480d305d618e4a8090132a0218e40b583990dd61b9436c86ef27ea483c91992710aa217f43278685034e307c2ec807b09b20a3477f40d3800e0224228808b098205ac06e86ff05e202ac14580a904fe034c9058603002e01c410f81250f061bac1b6855727e9034e0b582831059022604584c102d6001c06e86ff03320bac31c950124da35ac1cf901307320bac06986ff056e0af410b808926fe15441f581bf024d0666045816b01ba0bc4145827f050e0e7c0cc926f06da0e620cccd6719de31a2003c08b000e130426d819905d65404809419989b60a0400382f10572482c3018dcf001a087c0cc8c590d6a0d9c1d98cba85730bc426d8281000e13d420786b50d7e4bbc1b283b30536176c15c44f589b6022c26082810c26476c27e44db81160a040b5828387321baca1c42818506022c14084c105d6001c8098f1309b6369c071926f0eb24cc480584931819136e071946a898f456c76e8239218d0a0e140808b02d60e64263835905d6369c07194390e3a1bb4283828300f63a4474984751d1d135e7af8f4f02ea39b2263c0e3011605ac1cc86b5081e0e7c998858b0e36129c3288c1e851b148428d8c388507305c54d8be10d1e2e1a140c08b05e254040b5828280cf07042ba40078dfe18ac0338639051a0a04144808b02d60e64003836d28721bac071839e80cf1d3482986390e9a019a260c38107062df2033c2eb0512130490a806724dd1306144874e897b0c7c01144b5815233fa24ec7151fc9125e24b82e705b62d8a24bcb4105ba3002246c00d0249121e063824b0595060ea8a818286a315c45da4319829605040f541dd80e2068a0edc2ef262903cea22933b019102fe18c85490a8e07740ed83bb017e03241a880f288cb51940cd41fb8606043425a40b384a60f6413c82311bb618bc0fd80b30162130222bc68b041d113e936932301c911363d191a928250aa61c782a8887f0f74a0b443d85b24de221dcb6704262f5221cc41f247e0fd45b3442f85e2353a213c0e9020600a212fc3170102097a1e7cca108410ede20685cc8117022c61843af85d6096c380408b98060edca86808a83870bac12d83ae811731441db808b0e0a1f744e583cf084e0b9c55d8a4b07ae286c54181c317a60abc624442798c20fa426980ab0a9607040848abb083b02ac064826f028a02921e7c3cf01150ede04583b718a21c1439487dd083a0bac1739008883b)) (q (ReplayFast.packedGroup 6 0x554c07c8309011e4fa4abc809707ba20643a2880d233e0a7c1ca81d5046649ac43c82d304d2315ca8f834517ad08ce604890909f107562be8595101e1cb4aa980f518ea20643a2880d233e0c24047810303aa166443c812d18961d6c6638bd683ab0c2404793e917d5040e1ca84b70a5e1acc42986550c9e08cc3d794a10ded00a601481df06d900a6281857d2a5a0a7c290802917ea24ac62183f310f20b943df87c1190e467c396859903aa55e407485be805315f414f851d18422f8c1f9887905ca1efc3e08c87233e1cb408180f90b320754abc89170051148618493e9011d146e7248b248a0f14445884503947e147451844f9a94e00a46ed416982761dda062c16909f201c406244f9a4de51ac03881692532004499f44d987f22ec2138cbc5108e31120fbcbed108e2e9a0a8cfc1224a13ac89a408f84ce09c4047815103ee00ea0a8c2710612099c175811104e20c2413393dd011e1364027815089bb04ec26e427189b209c422ec08f007613e42bc8733139e259c4be89b107aa0b941f9922c84e30c24133808f04e24fc42e2427189b213e428185790612099c202808f137a11741384503811e259a22ec393233e331c4d282fd286e117227ec52b241113ee8d0887889f3023c02789c689eb29146638a1c82ab3bcc0aa85ed0b8613e2271d5431b05136e1ee856b0371136618481df04cd12262d585a70d8d099e1908267011e0c143ef427987ba09e222ece4913a5116622e8e8287d731149cd8bc4860f00544b34267807e0c8400a808f007626c418389cf07e215e416f82670a2e26da133c26712b50c1e4d8803b18ba259c4e784e52a76270c2b386490cfa04b409d83068723185c244430793a61d6c4d2403b807626c2179cabd0e4a2a5213ecbf3258a2fda01fc321002a09f402884d9007e312c1ef82ef238a0eec652876308b20bbc1c884350e3a4714204957509b500fe20c803f18960bbc1f5871d060e0bca26dc67d189d1366190801504fa014426c84db0c72312c58c87470c5a0b648008a4501c2501a26dc419007f00fc4e344d980a230ba179c71f189d07ce1ee856b0afa06ac321801f0f76393c43082f3025a1cb427d8464838b1474580405184fa13d402883910642071438e84d909b6506c20488870f5a12f4590852f072210d4169941b07760f7c12983dd046207ccacb832d0e9e20b434b84e30c1e186a25ec71f0a0d071619084fd04fa13d402883910a060714028852f07fa15f499d8973101a467c0e9812d0b92068c08c807f01be12f20e2c0510722136c28d8a4d1642094c63a83dd18ae1db43968345038a2f5a28dc78f14a2141e3a38b248a07327c13e44fd84fa13d41908015193e167a27ac27d009e0c84619839109b6327ca98801b186d13be05e80ac89b74cec08a94070142029c21b80ad00fe066a26cc2ef0869131e040827689832af433e8ac089331d4caba4439929229121f5c01d13710db639c8aae868315ac4f1427d86820db413e8c4a86db1c945fe827d8e3a12dc02783950d46118413e83ea86830d0462583410642005455a836d17fa011c522436d97fa10ac3b1940701260db2215c01d138d0d0619080150682301455e849905b654c42be842b287e1f1a215c3f108460f5c52643418642005421c804f098212644d58341009e14bc1ca954508550d06a98804f0a5e0e5435982151356551426383d7236e12cc51f8a1d0896147426e9139068245ca263d53105be16a2215d52d05be21ac00d8a41146610ac51d44c189320b7c1f889e307ae108c3e387eb009e26ac228449980de013a228ca9f0bfe2aba21cc321002a2a54a4d84390036302221cd49b009e14bc1ca933b07fa15f43598597101a204c8cf874303a604b4307850908d210e40f5831f069a008c04081a088731acc29783950c7210e431f864d0f5e1bdc30982dd0ce910e635985850a5e0e5425b871b07760ec41de8d610f5e069caa186f68857112c28e901c884f190c4f8436d963213bc617432183c22caa18ec39f0dd619ea0f0c36d002a0c74190842b07be0e5421c856b16d615ec536881d05de47144288b3707764e6c6528b5f16b214bc213880d03c21844807443988561d8c502442b94da10ac56688510afa08f45a9442b940a15f408a8b310f0a2d4c5ac8acd16d2024c3168499169d0c86182831d863a2d14190842a883b15ac1f9857d101a203c8cf872d083910ae5b4836d002a29b43b18a0505ce21aa213c6110b2910762cc81d50b36109c8b743eb8a5e153a18ec321002a29b418e8b5280df14bc037431d8afa14e418e43598afa467c0f0859903aa4be4383813706b10db6595836d06a60c1442843a98ad647ca1b6c35306430c845a24359805e00a21a9c01d13110c765a28b6910f22b3218bc3d505ca159c93540558af21c7c3318846802b005402a872b16890b064c9803917190ae621580e3034901563958055002a2e02143cba10e3e2e92141c85526463aba02ac77300a909f634b85ae81e70b7430b8674818b4ce4416409f87121ad41d44055802a031439580bf072a03cc1418a2d17fe301c13e809f19322fb41ee809d0c5a2fdc28886a300a90a0e39480f328920e5414382b904fa1a8ca9f83ff05060b0443387eb0b2214445f98be7019a2bb2160c01f108e2eba141c3ff17f62fa40668aee838f0ffc51489eb1446) (q (ReplayFast.packedGroup 6 0x29d405b89d4861b0fc453642af8c5a1fbc3f38495089615042a1830d099109fe0058ad882a701540a9822304fe14d20a9c00b14f2054c52980b714e909fe40788190e5a1d14a5e860514ad088e02a89e2838f01540058a7a82cb19f427c415987e615f41e9837d1089054e0058a0d1412279c18b89d4828f0df446140c985ea0dc492f406f943a177450240698a2e28c202ac77300d214c4064805515d2015403780690a6203240ef8bc1166e0ffc0668bd6819313540a3406f80aa01a42988165053e051c5ed405580aa071c0a98159044601bc1b880c91631088e034808d150627ba0a9c055038e15ec03783fb00d214c411181a903be09fc40488610e161a7493b815284ff2a0c5af422380aa01a40468a831489071e02a81c715062c6a0e3c06900aa071c13f8164838f02345418a4680ab01a40468055053e0054111884710d21d140e3855f0e562bd20e3c069011a01541fb829f002a0bd4111884710c21bf4a8381a907b20d2439581c684472c94034808d00aa088c13fc29f002a0f6417a83f704fe1cac2b581a917da301c04e862d087e10f43cb8543093509fe0d4829f08320b5c21781fc84470234528405583be154c0b2884710d21d14037855f03be1cac02a4205ab1631d45c64147871e051a0accb19133e2bd2036c3d3055d01565a38b431676145c02a406980da01a20a9c205185d05261f883f5140d01a63b98068828f10340a340699436088c0ef81530e562a0c03440c98af6510c1f683bb029251142b58707090a03d4287941f01920672034c1a9002a056461e8bc3161a2d540348bee82b306a40ac827f17ed05660ac834f15c22cbc4a48bbc869f211c8ca855e8447077c00a81531482286c50b8223150628f2111c84710d21d142af834e82b32c4c5e38c2b07de0dc447c41538ace077c00a8153297a0f6c3b6872d233a1f0440781590fc600542b3822308c60d661be84208447510c1f68149288a512c00a855f0842088c1b7857b27ca20dc34e850f0d82068c064c0810191054e39581df0ace2a0c50d8153144e27fc4f78439146d09fe0ef8a1b167a2ea413f93a2869f1cac512434985ae0abe1b882ae82b31cac0ac420596be2c641ff80cd189505660058159040a1bf41a481df0e5e2a0c50d83ed17d22bbc59f877517550d2600a8e3516f508160ac8a8317fd05662bc8511181201bc50d893f025a0a2c5d38add00b301649cb415380de15e4288815902a620342c8415389ca4674423815313f105662bc89f7143e28b4503837102b21f1c3f592291465051e0a381a30b9a0204181820485ff2fdca6c8bfe84ff2bb44048ba884ef16449148511145d07ce603867717c902c606380e4814f0d3c42340a1803a259a037c1df002900a609d828a801701bc005830900520054a5b406f861200a401f81e1002a002c03780a1014e023c64c955e814f15e42ca88190e8a19cc54a40a180160c24014803f002a078404783051932557c260406f80160c24014801514bd002e184808f0016387c184808f001600a401f84e509320c24047800b022a0f9c01481e107fa0e5413d812d280e119405080a7018a0bfc13b400b8612023c0058c992a59002e0058309005200fc04784e5193255d2005c0b1001601bc184802903c20ff401f857909ca09ec2ca812d10321d6c3a2867309b102c6184808f28ea002e03783090052078401f81f304fe0ce40058309005200fc28b81e107fa15e405886730f7e467c8ce81d309d619a461240b1861200a401f808f09ca3264ab0400b8af2165440c87450ce628ac2bc859510321d14339880f0e5a094ca2786c9012e30241fe827b027232a405886fd001655fa0f9c06f061200a401f827f069214441ef8309011e0bf46528a3f0612023c1ef82fd194a0c2404783950052078462181f318890d261ef830903c20ff4047839504f604b4110836327021b4c1a4930e84ff0c24014803f04fe14440478c9907d509fe1848029007e15e42ca880f0e5a07841fe827b027601bc50e8c75186e19f45df406f861200a40f083fd011e00fc2bc84e500de141c3ad812d04f6074c8cf87bf03da0d64980827e83db1c9c0f64507861200a4047803f0a0e146a1accc9906b1146e037851b061200a40f083fd15ea4c042228b248a370bf4184808f072a00a401f83df194a146c3f18b108a37100c17e851b101901be184802903c200fc047806f0a0f3264283427f84fe108a037c3fd00dd002e34f800a8a4f207c25644d989b214965fe813b176113662be880d233e166426c81d280530c240478c99005114865438ac1108e2ad220ac8190e8a2af420a958a8a071f8c557441587de2a1a062c1a50336143ca9b406f84f604ec57440298612023c0ef8029072a04541f3940700de105405080a726ea0bfc472807f018a066a236ccc717610db61c3841486b32bb42888aee84d315f42cb4233901e11b420e41e78ad60fcc1ac81e7068900a60ef802914be00a4184808f13ea2c449f48af5119e0a7c20e85ff160100a60ef802913c600a40ef8309011e2af49f48a95016e2aa20eac3d501f1002e2be8595101e20340d5827b195211b43d88057001503e6170926a805300a4a96857d0b2a20643a28309011e03e452693e910f228aa07cc0292a5a15f42ca88190e8a0c2404793e901f22fd443c8c4281f315f42ca880f0e5a) (ReplayFast.packedGroup 6 0x2ad202cc9e30ad20164557409d95822af44588a6c813329ec50780878afa15a404e8c14805f00bc1028c2f244e30a401388d7004e021c45982ed186e30cc33e8b52810f2f040148c36805f009c0058397040a021c0378403005e15f4a9681570b2a203c39694bd0d0602646214157872e54b45288a4d147e054e20084030afa110c13b8a05101a0bb4a04919f233a0ecc1da81d718b602bc31f939c80df009c1cb812908121c9c9dd82ed25ee15f4a96806f0b2a2034407919f0e5a52f461d8cc7178904a62be952d02521654406880f233a1cb4a5e8271187504a65228a1d14a200a451f4087840a009c1cb800b010e102439393bb08620ecc094814b8d6a483c0ab83650296213a094d52d022f2dcc26e8b98810f08140058033941e2e8404c8ba4805f1ad4393920f2776055c9c0814b0766213c1b24027804e2bd40178033004e18e404380f9074e14bc2f89034810f009c01983a70c7200bc0058bfd010e045c95a926d1fb604a40fa8b7e810f009c60285790c72009c01983a7208e15a40058973101e2fd4ab087ef0962021c5f14129970207d4171839a810f2e0422584cb09920c5418980870dda1bac30b9188810f4204556913c80672fac013c027010e00cc2b4800b24e615f42cb88190e8a051a013c00b004e2b62043c027161100ce02a8a5f004f04a4013856907aa0b842d44027805e021c02a800b14f6009c30287c70fd600cc22841378bfe2a7a013c00b00aa021c0178a7b0286053421b942d155e2a7c0438055029e04dc914853d0a7e15ec0a98a8715820fbc17a942b157a29b4439802682a70dc4543413787aa015440c8745026e2a1a094c087005e03e402a8aa9244e30a42fa81d481f3045c64081292569021e0a981870ad2021c07c40e996d22f5c1168ba0810f061c2b483d502a6021c2be802f01d2002c0658bd7027a2e820c3cc2f02a600bc074800b01962e3c61981871781054e02a8ab500aa00bc0748579019652dc20a859681d3054c1ea81cf0ad2021c62580e90ad20f540438c4281d315a407441cf82a630bc9138c2901d30f54074415380aa2ad402a85eb001615e42cb8819069229ea09bc2e1020f0fbcac240f987aa021c62540f78a062ad2065c38f019503a628880f8812f0c84a5e8b3c80af05040fd4047a82a16a4152887e805f011c017809700ad02662be856b0b2a19f402e409795ea15f411e8bea80d3145c5f1405d901a467ca53880f0e5a15ac1ee84db2af2025c074919f03561bf420081e909f1015e0178a2a808f015454a802f808e2c84111802f008e29345b482d710d5011e017822300ae03dc02e80690132041c2b5857d008e165c563880d12362e2a083c517008e2b0a04cc3d70ad615f4287809912e6011c4068acf233e296c142859909d62b1a04ccac506ba2c2a034c0f700ae088c01783ff00bb15f4005810710f21efc8cf8599025a0f542be850f00d201745c58a4480bb01741ae8a5080bb281c14289fe805f088c1f9857d00ae143c07b800b053e00bc12783d700ba2b5c4648b0702a62c5c10c8b2319962b9c1b8855f0eee32543df81370132073a10cc00b15ae0df414e923c82a7145c57f405d80ba08640a9825707ae0fcc2be83710eee23e40968b8b1859054e10c829f02a62f5c66a83f3185a098c626415387e60dc40a988f9186908662b583f680bb002c12a821900ba095e66c8bd680bb002c12a857d07e601741be83d704ad017602e8c3484c72924169826284ab0fcc5c683eb1491093e526802f8446015c07b84bf02d609542b583ff005e093c66c942b10b22c6434e8ad515d1093e1ff856b0a1e093c58c8269101a0a14592424f8a2e093a12bc77709d6115a127c29f0afa2be45818973049e4e6c435880d06de104456f402f8afa002c5698973282a20344078819233e1cb43a2802f0b3109562be800b04aa041e4f689e7020e25ca12ac57d10f21f1c3f589731471088e02a8abd0446056405b820580aa2aa20acc05514bd0256539851714ed015e07b953104aa0fcc2be8595101e2064396874500ae025491e837d0016081456b409582b2025202bc2550afa165440c8745101e1cb41f9827b1a2612fc0b5958b00ad095602a8a5f0016015418b95870c09041e1f9808590321d142d6405782b200be02b800b0cba22fc2cd916f005e03a408380850ebd03de07b805517ea095428e8a8b0afa1a1c00586790e5a0c3a12ac687152a2fd42be8595101e1cb40058a2b297a2e020f3d19f233a09aca5341bb8ad615f4a5e872d101e07142ca4169871e0df41e7415387ae157c0f387be827b0dc40b440b5a33a015c0d586fd0e1a1c2c2f980b50f6204f41a282f90ecd02d612a8257016904f60d586fd068a1ec417b813c81ef054c2be952d03760fec20680f7161e52f4396880f24522bfa07bc3d70afa108458288c512e620344079415008e467c39680f70b3110861f9810505ce321a206c1532a5a06ec1fd83f307fe103402e8c26881b0fcc0dd952d07f604141708c8687ff0b9443543fb87ae002c1f585a887ef15f41fb8596837754b404a83d3037627cc1a7c2e70b5106eea968095069e54b413440958016283404a89e681ef06e407b81ba87ef0fcc00588190e8a521c1f5c2e105ce2b5a1a7c81906931d14302415382a60d2402a8a5f155202dc55e434980aa1a2218bca7914a6))))) (q (q (q (ReplayFast.packedGroup 6 0xb341d8840b05264bc4a378520826f002c08893dd04be1b9c005825f003615ac4d5859710321d1409b8abc829300fc5368abd155e29ec1f882df19150446005825f152a006c005825f029229b455e8aaf07e2044416f8579190e00fc0828a7a8293006c005825f14da2aa455e81110f1e15e4560803f156a29ec66a8b8b150e04b40694137858e29ea088c3d70ad6017455e410787ae20643a28358810b15ec2b588bc80db0e1c0d9405187a60b6c9f140299356114a00dc00b00360bbc1f08051149a006c00583e105de00a4028c1e301560704278804381ca0424018403385de47741de87008063025420940299472002c00d82ef078200a43c78a5080532814005801b07c2021a00dc00b0036078c02180ab18c20ebc8f385470a9615940148a95180a15f45f58b4507fa190405780e505a601b45f140298036002c05583e903820424630856509a6479c3b181e3005200c40198ba08063002c018803387a6025401180c101ca0b4c2d44031a4422e3c5c98b890a3a112c30b901d203e1ba481240298036002c0218abd0016479c1d78763008629ec1e98a6d07e20b7c21187c7155e1fac09b401b9456293400d80292a620f4c1a74029806200a43b989e28053002c0a489e31436097c54182d3005100c600581c313c5006e5268085006615a4507803106420144088801a806315f44b9880d0ad2002c9ee800b05d646748cf9415015e294443f8b2918be18fc01884f48067283c042810706420144019953102230fcc2be8597101a467c0e984af09e900ce00583e50e520a04a968a510066075200dc01b14a1041e00582eb022254c400593dd0afa165c40c8745020e12cc0208a14820f16ec50f40858016009c4f1406d97ea48a428e844b0c2e204c3f2874309064fac33a40298016009c1e983090086070c014856900da291c50c89ff0a16041c15887be80db15e40368517010a1642014c00b0086009c51b80291476211c50a406d942628cc4fd82df00d9029e35080a683ab1c7c33e41cf8ada12520c1d30d0305071e1ee8230838b00ec4e5410787a6041a0ddc523051906e63b1836c830f0f8ca04405189ca01420acc3e103b5054e39989ca81a30c24133408f8612023a01fc309007d02d618481e0813b05ac068401d82d6007204ac0a3063d01be1f8844480bb1c941a340558a8e1b0a020c7230c6500a600581c313fa0b7c1e988690e8a041c50d8a14804f070c00a400b8052009c04e800b16122c840058055004e00a45988a5f164a100402e878f193a190431f80af00822b3202ec56b0ad227b2020c40505da4794043400b804e00a404e800b00520254020805d1712009c298804918420e5c29885b5184a1004071815280bb010404a83dd0ad6009c2be81ab00522cc40b5800b072e14c4024805d03ea35147e88fd71fc60dcc28b806f02b210040a981870dba3f7c189830b1eaa06e40c4876d1f2a467c3d88ddb04a602d20c3cfd90492038c7e7415997b202e4626406f83ea3f8c1ee856b0b6a165c15c8c73101d01765d0856b0afa165c02e8ba48083009c0148b31146200a4005804100b72ab49c4937300b501060138029166202540058a0f0a6229341cb81ab05c6185c528806f008202e43218a45140a145c1768158812b061c013802900aa002c1cb8531193e1c9c81d80992a3602520c3c18700aa2af20c3c02700522cc402a800b072e14c404c834114f616d417681658d6e29b20acc1f505c641aa04ec409072e1c9c29883a0805300a404e8b10819b15f42b58595101a467c0b2409d80522c84014809d0afa0334013839707c650240ac81c50ace16442de8acc82b300a4066802711ae2c92066c029013a09fc0dd89f480b30164a04409d8052056204cd38926460692014c0290132009c1f183972812235c02a818718860154013809911ae00a41f183972812061c04e8661080230a40668b58830f147461081870cc210045a780cd181d061e54b8aa10f1e29920a9c56b0afa03140d180f5025a563c26d4099830e054c04c8027193e54b451f8c430afa31142cb805d8036017202cc3b500b1061e014818702a501be50e81f505c601bc1b982ed20c9061e28e857d146208f4607415380aa2abc02a87390051035e6cb9400813355d40144033947e14445224029804e00a464f80290a5e009c1cb80330132002c0df8c7f0f5a035c31c81f5212a41f41b98bd7104e2f0206bc639111e454484a822921c502765548ac10af60272019c027005200cc05cc52f072e0aa40a786bb17e224042018e550102035c90e920c80df28746818a04806700cc014852f004e0e5c005806f05da1eb40fa9473270a3f5a037c033005214bc0138397001607d43c395771fad00ce0058033038d0166063939c8053009c02c88d7005100be0fa82e3048d00a60c3802700b202640a9857d035601bc1ec802f0ad2315c6258c4316d21bf401484b117ae22cc16981f5017248a461040b984a6203440787b50ff209d424880b8830f00bc316802700b201bc31c800b037e07d47ed415380b200bc013805511ae55bc04c809c80df016401388d7001601540178a7b00b2009c04c806f064102661f18087872e5022037c00b07fa2e840668ba480b3002c013802f00aa026402c8087286e01ba043c087147e021c5268129072e021c2b4815314a1016602c81578af2) (ReplayFast.packedGroup 6 0x259c4be882f275607d40b189a502763eba012c0fb007200ea00ec01b0e3a0074351885107c64fb49c08033072e4eec3f083bb07da101c31c94a505a617440df81ab004a1c7c5d28bdb164a0f640fa82f504a618b406b40258356315c5eb8ba116421bf4350813b06e608da00ec8d70036139407d8569003a501c62e80bf03721d8c08a80b5072a551417983fd004a1c945eb8499005f04ec47b40258c7203ec38e8bf515ea2f8c1d3844b01aa038406f85611e92443c0cd82a11566435200ec0fb003600748f3808d0a62032c31c82f305e2012400f872501d22c8200fcb8115ea0e9c0fa809b20de0b545a1401d81f615a400d84e50ee60bcc00e87250a1a55d447b8e0d02762f5a00ec77305e603ec2b4801b09ca2e045fa813f096238342c58be30896007457a80ab07d2070407a84cb0fda1e945a2852517620ff42f4401d81f62fd409f81ab0ad2139438e8b45180a14945d8825307fa0b64157879b0fea187434e82090e25006e38e91e10e3a04bc351400b8016007402789c7003a002c4de801b004a007c005801d0e4e15f44b99439101a20cc4d2401b8016006c005808f003a054c012801f0afa01041768405005e263c4cb84dd12e62634406838d056900be00e800b13a6009402082ed0016023c02383e3030e564c168802e808f0094176801f003a002c4de857d0a3e10142be825b1101010600e800b13a6002c00e89890016007402089bc805f0dbc00f801d001600bc4df8c97133500be01281bf06de007c00e800b008e27444bf882f005d011e31c801d008e325c417809b12d9011e00e82c1192e268a012c00b003a26c4005808f003a265400f857d07a6002c00d813d003a26940238cd90049011e00e800b008e023c4ca40478016007400f89890afa0f4c00e815300ba273a012c00b003a274c005801d1362002c047801d132a002c00e8025003e072c00d812108ba0f4c00f8b290f7e051a012c00b003a00944e940418f1e273a012c00b003a26c4005804f003a271c005801d011e2654005801d02a6007c01283d300de079c3df8050804b002c1a9401f801600744b3872b004a077c3b9800b003a0c1c00e804f127e286c096801e804b002c050401f934a274c4d880c9138d006e027842a80170104012801f00160bbc04a83e1072e10b41f683c1010e056400d856b036a011c03c807f0102342c0118085184a15f42cb88130fca02146228c570cc230dc2258390810b19043358c9d0d3a18fc64284472aea04a41904047804a15f400d856b003e002c1778597101e1cb41f08397085a0fb432080af018a06dc0724041804a15f400f800b05de0f841cb842d012a0fb400d856b0a62009c0969566804f067c0d1807f0235009600f800b05de0f841e08087278e006c2b58164803f006c00f8025004e002c175804127ba1ca4604800b04b615f42b58597010a20341d8840b17ea2fac5f1919f0306547428e844b0a5e45d2020c00b004e4f742988025003e15f400d856b0b2e30244068b29233e0a14a8e4027804a007c2be801b0ad606d4013804109ca00fc2cb880f0e5a19e45fa859d1701010600d801f0afa009401383a9233e15ac2cb880f0e5a025c1fe81d30a4a01040138025003e15f400d8bf517c630242ce858b013e2e02020c027004a006c00f857d0ad6165c407872d0fb2025a013c025003e006c2b585310082009c0238cd518122ec42798b8a808f006c00f80250a620104013857d0ad6165c406919f17fa11b400f857d003615ac2cb88130e8600945a28be31812162c07f863f01e5009e2be856b0b2e20348cf8285004e529a020c0251809009e2be856b0b2e203c396880d233a504c52d832111b22cfc27595830a2a04e408080cc804b007c013802500160bac9ee825b053e15f400d856b0082011c2cb894b0839010662283d70afa30a44b980850082102c5e240478afa15ac37e859707e60f5c0d48232804b009400f4027803e002c04a801b0afa15ac4358597004e006c2be856b0b2e20643a2923d06de203c396859b01ea20348cf8599025a0fcc29889ab034201fc0408023008e015c5c58107022d009e16d8026808f15f42b5859707e60f5c4d581070642011c5d24027901e1cb42cd8321020a2d62012c5310afa006c2b58597101a203c40c919f0e5a1d142cc859b04b248f200fc01f152a007c005802505d60b4c00d80270126029c2728148814f006c1eb8a6d07e2108c3e387eb01ed024e00d8093135631fc5c5812d14f629b40698a8681270c342b581571df9009e00d802505a6007c1eb856b19062b0200fc00b012a009417582d3003615ac01387730e5e286c49f8a8307da04b40a280e30126512400f835506de2d140538c0917fa324c43387eb00d21642053cc0717f62ebc10980a6803f51242b58111026e007c5ff8bdf17de1474221401fa89215ac09f8591101a203c409919d0e5a1fbc3a181f704fa007c08281bd03e6124c17f4137980e2fec5d7828b17e5044659f8b2d168e0a2c59e409387b615ac77e8c830af22d840698bce804b0094005825f1529009609b801b001604449ee825f0ad606cc29d857b004a2aac55085ff101e1cb43f3916f297a073c0498e2914f906ce005811104be006c06393dd04b615ac2cb880d101e20648ce872d0e8a45bc049872915820fd464e866b041e18fc34e836f0596)) (q (ReplayFast.packedGroup 6 0x14241ad806703d602c493040678a120d6c2c285050a9231842ae855b0ab24efc0ce80c114d250cc1f2831b05864f2a025c1eb00460a5ca8a804a8007016c2c280030256005c0848291051e039425187310c96065c29680668257016c2c2810d0a5e06747539569277e0114095854918c1043623484a904a1042602d80950212008c0228148821316dc41285850972052c0868197021215d4ab4849f0ac5052e02d81498a5e067202dc09500fe131c0c9933b000e0522013c095010202b40f180270aea025426384b9010202b40a481952ad2127c32583b90796016c412414981be12e4040807f283e1dfc1d9805b0531009e2968026828f185c01f41458fba1ca403a413f87ca0e8c2d7813d86020e5465f413980fe485209bcc7b01fd04460be81108017002c6dd41358016125a097c00b0875001e00580068253002c4b14125801652d2090c00b2a01045e0059268822b002c6a441138016476a088c00b0a51041e0058978820b002c56441018016261a07fc00b186103ee0058b6e81f3002c5db40f780162eb2079c00b17a503be0058bd481db002c62040e980162c5206bc00b188d034e0058c4881a3002c54840cd801626b2065c00b17c103260058990818b002c5c840bf80162e5205dc00b16f902d600589c48167002c4d040af80162732053c00b139502960058ae48143002c578409d80162d6a04cc00b1681025e0058c528127002c5b3408f80163072046c00b1819022e0058b4c810f0ec4996408580162d9203cc53114d101be005900f1d163e6c0d18175139501ae0058e8b2022354c6aa875908fe1204805900f28d6207c27b84cf2a8a001a01cc01f001601a401c806b173e31245258abb00de2f4c17380ba80df002c1f98581173e001c1c786b506fa0b9c0cc8a35220a31043df8531233e543c87d406b8ee600e60058069000e1f745cf8c49149631541e983f50afe01ac55d835d007205a45b2406b8016312462a857f07a6097c0ef8c312a022c7c15d8b648073002c5cf803904c22f4a034c00b18a101760058a4a80b7037ca67405180162aea027c00b18a9012627f8154808f002c58f4041a78a4cba01fc00b183d00ee00590fd1efa43dc29490fa8073002ca77403382260424052402f80162e7a012c00b03ea2b9200fc00b180500760058180802b0dcc64b400b802a002a00dc125040d005600d871d005e10d400d801f003a0054012402f8036007c00e8393050d0096176803f050d007e184801f00361c7402793bb072e14bc17782ed01321eb4071882c803f007400a81ae803b006c64f8015003a30bc01c89c6803b006c2048c9f002a1c7446b93bb28360b4c17782ed148a2d7c6178b1904a609e4447825303ea071a00dc0150e3a1f7400d9431003a00fc5d087251701007638e87dd002a006c00e872508b60bcc2be84610d66161c0128c21003e01042ce802f1885007e00e8725002a006c01287dd0e3a116c179943116d2308429781ab2466011c07c801f1886014428e8d6303f9007638e87dd002a006c22d830905e615f423086b30b0e009400e804117c616745fa802f894e0bea00ec015003600943ee871d059e0ec4a18801d003f14bc16783bd0d66318405584d309de18c200ec0fb0c720bc45ce801e8037086c5fe4015803a005438e802f05da101421982870e3a0054017803305da4eec00e801b0b8a221c2e88519026615ac0354033880a0bb49d08435076a0e34194402f8d4600766838015802a00bc068828700360054443856b005e1714428805d10421cac2e840159c1a00bc068801d16e60074272802f002a058c068805d132a04d419084090e3a4bdc43e401d805e006c0198b37140a26242b5801c806701a402e8409005e006c38e92f70066269450e803b150d00ce2728163042600cc7cb813512cd00be02e801b005e012402d815900de214202dc049005e017402d83210e3a4eec177801b00df221c25e87e080b70174024802f0e3e1cac4288ac100662f6a024c71d00ba012449b938107660e2c204814a80931c7402e840928364eec17780490642005453d8b7315b2331c3be93fd0f3a0822024c05d0e3a4eec1778409072e4bdca0d802f003601a40248a05166e29b45668aa706e607d402d8b5880931c749dd82ef003601240378ae90e8e2f02037c3971bbd01264f18033143900be38e805d0036012401781592702100c1c581d107660edc42888870ba22e840d4806f12822c8405987e080df012462b405b80b63f42017c04900ba01bc19080150e3a4eec177801b110e17445d08c990d362f5c28883fd0ad600ba037c06f10a201e42e8406f872e10a44288ddf17ad01a6395805c80930174204871d27760e5c21883b30296017438e93bb05de0e5c39584092836006c0378085166a0c840348acb06e614c4024883c810b1c74204941b157a2e8403cc03317ad01be5018a0d17ae00cc4f0401d8a320072034ca6b166a0c845538b5680bb1f74706801b008205741798047198e467c3df805d00d20574179804702760fe400d80410ad623da02ec72507ae0172019c373006501761398b6880a32bd43928b20808f2f5c3928bb0808328ac3928a4c807715ac410403387fa022a00ec13501d9006e00e801b013a171200dc01d004a0f8c00d80d10e3a10240778c3f037e18e401282bd056e139438e8039139e) (ReplayFast.packedGroup 6 0x1dc3b9809f073e058c2d1805480ef1ca43ee851280df3174115804d013e1ca43ee8fc9037600fa026c11700dd01260558003012a001c19280c118c2152c2a38549021e50141f2800905d60bbc024826f0456013403b8da7095a0e249e5407780ee129c04783bd01620a6a047c71b0daa1c62026c7290fba3eb41c481288093000c04a8007064a0304630854b0a8e043c055940507ca0024175807100e612b402487730bde013414d4049873e168c1c48055077d000e00383e5277a02440b3800707ca002400194b101c20e2434c833509be0eec66f872f24fa216a001c09102ce001c0018289239608040ff8e0900120bac177804907124fe404787dd0ac207240f7861b0de1012617786eb0e521dcc0e483bf007e12dc0b0815480070f9400482eb05de0384229857500061c743758729019e1b843b98335077e00fc1e2804880070e249fc808f0fba15841cf80030c35025e18e882c81271ca43ee81131fed024626b809102da05ec7d040919d2205c473e408f9eca3a6481d8ff702f6040410980b2811b0c8c33d408b822a02641fe80d0810f09740518091091e1daa040c2e705c60282036c1eb0ba9016e02d80a105be0412033c01f05be0212031c3df1831016e16c82e50131015e36e954e80a718e43948121208d012e97581dd25310116176808480870e4c00e403d905a482c937403b8b4e3892014c7831cfa05e47a74027804e11640bf817d1cd5009e7408fc302f63d4200cc12128f9004e09a91068013004c00c8009008600e41f28009004e006400980010052096c9ee878d0e521f74007803f103e012c03140298012009c0098001026a00a401f804501ca0c6401d81a300ae014c01e86e31d5d015e6d382c90097175c136403b87ca48041d684528053004c09a8009004e00ec6d3821f0052180c164803e8077004c09a83e50012009c000803b008a0394757805319e6175c30d935f0b420a5430086dd11321f7402540538012000401380131d5e4804100861b0c02012c38e85610fb9012e757800f0dd21382022c3e5012a030425480d5069a016c0cd81a50046239493a833124021b8c164403b8196022c1d580f880130bac009800100121c743ee8e0d0b1600b400f80f302260aaa004c007004e00640008029001200fc328806b103e4e1a004c027000e00ec01483e50002025467986e90dba068c0d2834d00e60384313832f242e1384004808e8077009c000804101c200ea020d0432032093474c403b800e00a41758027000233cc80c8e991e324094823823509263fdc04683e51b4e4bc4280829b0dc6367a013c095098e039c04081e300fe00640098001004e049c181814100ae1ca43ee845501c600e4067833902d60f9419e833100da067c09a86e30d9a3f04888912906d244d49428da72235009e071808103c601fc00c8013000202540138cf3007600e409a833d11ca0f9470d83310c361b742b087dd201100ee438825b018e516c16583b10cae485c14a402783c60254263807f0032004c000802704b64f74063945b0e520ec401d8041031e1bec37c885f044a47f41654041a9c600e201dc25b0aa2156425d803b01be178201dc0c7090e092c29340278102078c03f80190026000404a8039026a342c1f2833d11ca0cc4013819f0d9a241c079402783c6004c00c803900521f442ba800100fe025419e83e5010223941988e1b078e04f468584c70362063c06c80df004e1ca430f858b027e1c6c07880870e9a014a013c5750df2009c3ee91fd03e20212013c58b03de122c0784019800202542c28019098e4cec00380268033000498b8a83000202540a6814f015a050c0408019000e0464a344019812a00040a680ad010202a40a1814f150603940639469008a0a5c3a691ed20a6181a009c0130b0a0bbc1f08001085a0ef40ac872b012a14bc00c819f034601fc19e8026803305340568143010202a4a88946880271cac028815901e60f841778001085a10241dd84352812056404a804b0032004c04986a10139004e04a800102b20bbc1f09409086a10b41dd8409077a1e3402580190e3a004c6d38d0b043e180c01f821305921d7416e833b00cd004e1f082ef000210b42048435281200ec75787370dd233cc0d281a3265e004c151403b85de0f84000842d077a0eec21a8095098e00ec36e8cf3291e1d9201dc095098e0204000815905de0f84a048435085a0eec20483bd0f1a012c00c803b01be010201dc2130e3a05ac0858621012e00ec86290bf21863dcc16e841a812f084c19d806705ba1d5c7b890b5022242ba033c0d70472025a025d42109121b44757885500fe0204106834d0c3d00ce1ca8038800300040198395072e00e4021c4d303c602ac1f480430381000e1f293b68003161404a816b000605340a7818d03160644056814303d600cc072810d018e12ac025920104061c5430386eb0c36168c1cb84610e9a04d43ee912b2222446c89a8f81224a172c2618000809706340a1814d03d6062c0a7878b052e012c3a685df05f647b439a856f07c21acc0a2405b87ca12d40ff938f2a15000e0018033872a001a001c05b0b0a0254297819d000611a424f84a9021a16dc08d834d006612e42ba85e50c96033c38e801d0fb9000e02d852f0006161428284b900ce02c414b80d5107502c63a69053073d019e2c285050972))) (q (q (ReplayFast.packedGroup 6 0xf408b861721f9006604c871d01ea327c03a80a30132026c03a80230dd200fc3598019024601549108c610dd218e409080428047027404d809900d2327c011805b0c72048402090fe8047327c07a80990e3a026c03a86b309fa028c08f810f07ce488404e803f096e00c405580871b6a008c70d84690b5e4b5493f81350591028e0348051003e0fcc02e813707ae1cb43e080670845027664f80888083010408b409b801204742978099007e12dc2c386b30242488431c80430dee1a5c2d7871b077a35840d384670c1e06240aa404380d2327c02d85870d661b74021871b07760ec42714043894e02240214099896e1acc23082cf07760ec404c85ae8027000408b808900250266aa18cda8113000c1784001800201a2041c44909d2139c7df40539f7211242759118805303ac0af86bb24cd009e0138053005100460088017010501f61eb8440804f009c667817102ea39ca02cc73f02fe05cc7dd405382de05dc0b98e768087443c88b846f223d00f6394813527ba020200dc3890e521d6c272806b0cb600f403892670266006c021800310b20bc2021cf591ff205e45fc401b8002006c31f8e4f00861c44394404380d600047d68337009d006e035800100360efc0b1833706be1abc17e86b90e5235f46bf861900a5006e7d68fa70da61b4436a8fa11f463e6c0bf86651cfa038c7cc40018e3a010c3ee943900fa022400d804301320e64000802f270a016203ec04300fa026200dc0990036010c03ec39500f90226021871d0fba000c044401b8036027404c804307321c74003809b0fba034ca1887ad022602860a390b48037027404c80430732006c004812080370274079806b0136014409d809900860e642728007001200bc31c805900363ef204dc71d00861f748f0804300cd026604c80090e3a010c3ee801f008e0b9404d809d0b1603cc042801f05e20f3204ec71d008650e43ee409b8e3a010c8f087dc8133010c03ec0050389017e182800680871c74021871d086a1c74003839307be0114218871d003a10241c9840307760b7414f806b01e6044c02780510c860d0c069871500fa000c023805f0f361fe404c80a7294a017421f80fe813303cc027806b0d7a014203ec71d277642b41bd80a680e701f403980cc812b02cc1b880c8812712246f14091889600fa047c5830356190ca0987bb05b221943ce83a4811b31ac85e407d87060e0405d4025804a03ea030c07500a100661f381ad05fa103c82d86c50ef24bbc1b386090032373a024c46b005e0bb415683e1008e01242da806880930ab41f0846b005e0124176938527124c8c303836106b6066c05383810f05016602380690c72048404d4049871a0bb402c82ed28120f8431c812108d6102c1d98365058a113c024402d805a01848378249213d0186121823b224d01267ed90010476404a016d0ff22b608fc8404019857e4bba002c01f000a034c03482e7070601d4028824507aa011c1f980190e96467c3df875527ba1f7200cc069010a006403580508033007c1f8800501a601a41738383048a1d2c099839d0ef6467c3d487bf01861d5402480f2800b006400f838300ea0144034808d010a1fa402782e7005a001407f402d8006161438e8049005a044c7f2400580ea014400c8003003e0e0c034808d010a1fa402783f305ce10943e18005011e48cc3628041005e0d4402e806100f9023e173811309390066046801f00d20b9c1788018811b007c03a805100d20b9c1c1942b009e1f742c1842501b61efc0798b2900a501f6076836b007d01ee7e0912502e23e0203bc37906fe03ea03ac06b00d101ce1be80c880d7077c035872b003e01cc03387210e0a24e2039c00300f901be00191c680d71dcc027404d8266393a020c7290b16027a01ec66d0e51000e177803d0092001c1c480e3000619b43948636800700f4003838901c60bf41f2800300820cbc371926e80830bac0718040809338343ee40419b4e48049788651007d00f60208009014e0bbc08b800700060bac07180e1007e012410e807b007a3a2c377920103fe0134328403d8cfe00f2026c4a500060024020800705de045c07180e1007e012425382eb043a02544728023036201340358e1b26b1013600382eb05de1b6c37786ed0e26105c657814480930034026804900e611a40948f9b1cfa3e74377847f1f4501361f284d110b64d849008d2880931944377873c80830bac50d893f27f21dcc17780928007038c00480a70092000c003800905d60bbc0208323064e013439487dd00de01d496686f080df1f743948389272a0232026c00700060bbc17580090092010419183e50b1601342d186eb0ac21c5c82983bd0695013617782eb00060124004800700820c8c026839f043a4b34427835725450136003800305de0bac004804900820c8c0268da7073d01360018049001252a4177858b0dfe001c175804106460f9401f81552716038414d83bd0792023c25084cc808301043b9858b013e045c745900f02ea3e6c2f1816323d61a44234803f0b461d62020c7290fba33a434c832b2952010490580768093000c00382ef009245f4191804d0e5233a2026c007000601241918201051231842a3800905d60bbc3b9809f039201bc0b1804c80df117c02a404998c2151c2a4800700060254192800905d60bbc024806f00e2) (ReplayFast.packedGroup 6 0x2c9ca959d1b4e373c3ad87290055002e00c800f0062019c01e86dd0e52004c053800b10e20162005c01105fa002c1f384e2807b00c4033808880634f7404340118032003c30180010dd64844008803107121b643778801010e14249ee806700ed00c60089355001d0046007860324221bac00c800100060e641ad86ef00620044ace8da7026a185476980531f82449401bc175016900c600c86ef001e0e641ad860324221bac000800300ce4e147e78fc1224a054403e8175004a01ec76980372571004600c8399001e085c37786eb0032003c30180010c361764018801100b900ae00786030002000c09a861b0bb200aa010c2411f9d006600c80c70032560400740198032020c00786030006008409c80e526be207c0048043024218e4374803e804300640248cd9010d00660078603003200841cb86e90095008600c800327750066043800f272a004c040400f8032003c01e8cc1000600841c980df19e64cba01ec019007a0104375801c8083008400c800300de33cc02d403d8032000c031839300ae10d200cc01900410096034800301d216d405f400b80161ca2010c00f26fa0004001809b00d602740fc809f1f9e023437586e90dba1c9c87d9103007a00840208025120e06247be8315098a022c06240418806466c98a403d801e4df4020804906d204b401e4041801e01a400180411f6e241c02f80b2808301d403291eb0666022c020408d801e4df4001809f1f9e000404e81f900d6026c88393bb0dca1bbc1c6839300820094045863d0119027e03482e3008d027604e823b001e4df41178fcc813b003c9be80031f9e0dbc04d8001045242f436e90b9062200bc1ef954f085901ae04d800f26fa000c1f181210c72564c04e836f086a1b2c36e86d12a9e41140358fcf216e0cfc012409d8c720484007937d0002027404f86eb21e2089c852409fa102089c863409d8002000c89586eb21fd022600080888137003c9be800300ce3f3c00081210c7244ac85b86eb045243fa04bc00b010d016603a81630252000400180770dd61ba402c8fb68103021c000806900ea014400f80f301a6160409d93dd0102011a01ec00100d201d401e8050812b0004034807500a2029c026803d809e31e4042403580d2011c16c8084801f000404b8003006a003caa5806905ba000c01e809524a6021204ad3850ed2021201ec03d00d1024e1dd8d828123000c01785cf008d0226001900880ef01d400181290565010e000863902423c340219185243201dc298918a810f007c001806900021ca400c804705ca4022041c2a9010631fc2058cc881070f0c18184c701be02f2040c3f309f6074a03ec0c903ea041a03cc0790dda1b540294079a1f201e47db40538106014a03cc4e909da43ec369910480ab3b1476380551d9501b687c8ec3010e43f2035c22f04764172033c08100d1016e1d893a480873c348c2805b22f100fe01f8ef71dfe010c776403f807e45c403b916a807f00fc02d917e80c34c8c9be809326f50176812903b007e3a6200dc00326cd002e00f8e0d19b201a400d801300d600e43ad812d001601741eb805101a6019c174401b99b2004c0538061000601a4000806b00a2034c033801b20110186039805d00d20004009806b003e029c028807d01a5011614f804503c9017e035804d80a204c40794041814e00bc07680f300ba0dd41ed80fd28be034c3b68013233e013c95b80608057444488d805b1da500a604a806d00aa02248894023804603dc1ba80ba804310d402b91c4800f342c10e80712a5201e40d14003800e000401580030832026c07f804100d206e402f40038006011c00181210c7201a4035800700560bf400082d301fe014400f82ed07be01141c283fd009a01740dc81d1286e013c3219413084e2194309879d0f3e08441b1802101ba187c0328028809b10fc0f6804c80bf02dc02e402b80be007c02f80ff01e601041bb80030c72048401584bf000e0e54aa280912279026e001804680bf0004001804500d201ac028805f008e0266079844d009d01363c8919d2826013a015c00700060134009809907be0e4c0768699193214ac04d82fd0d76138c015409b808a01a403582ed254e027405780ef025e4c8204cc04d000e000c04c80ed00ea004c027805100020b4c34a87bf014e32cc00f404d800e000c04d8007060a0114003806900d6000400180ed1932013204ec0f300a21af4053404d81a6013c02880a70c86013204dc0ed1932010204ccc9901d90256886911500864472036d10b00da4422045d2f509bd00fe23e803e811311ec01f408788f200fa03bc477007d01b623a803e80b711cc01f405588e200fa021c46f007d00c6001806c802f005c246402380ee0252009d42b193e004c00cc0090081004e04280010026006493980310046011c0178253193e01d463f808b0026049420f87bf0a5e07340038051022603cc0d58da1273100c617082db0209004e00983950047327c0204019993e007a009cc9f285604d435980131226161c38d83b100320eec19886dd0d320cb4310942b193e00fc8e5808902b5004ea158031193e008c9198012804701a4a158031003212dc2c38c9f013e02242d794a1004600fa020c005014d00c664f801f00d2327c00c8103042a14bc004805b254e02240428db101e50066a1580188047)) (q (ReplayFast.packedGroup 4 0x4eec0248403071e002c000806900ea01440238035010a023c3698f0100522ab40484007801e029c00080750006001c0068017078200249f48019003a01440278015005d007600580690006029407d82832aee16d200cc00b00060094abb8282802f0204003400d800e0e5c0404007800e0e5c01940078012002c0018007026a00e464c8113002e200410f8d0b043a169c006820b24060154010806c802f002c03480030141001e005800327760f04003828310aa3abc1ef91c500fe01841dd92c70c41001e10f8d0b27f2001c2d381a307be471436f80928023002c0018011043e08742d3803b001a082c0164011801601a40018010801f003c053401190aa3abca99814721da449c117915a801f004c0438397010e002402380f300ea0144005800100d2000c04c82e3028e021487e93e906e600ba005c019001e180c001800b004e100c024838d242a373c365802b002e00743018dcf2b3a0044053402b8ede1b4411040278016003c0019395080a206c031800f0c064a640388871003200040348017014e004402f8fac80231ba43758026801700640058073002200ac00090188057000400c800b00e607e401588590e5100ae00c800b00e6004400786030002000cace8da71b9e04d47618fb7220e1ba43558079006e43ea005c00f0c06) (q (ReplayFast.packedGroup 3 0x3c0248405001a002c00480070002000c017804f01e64b9417a837504220a9a007c085000a00340058009000e0004034807500a200bc027941310c61ea440e80f3009a0612006c01300120034132800b000e000403a8051003e00bc34780d2801b002400181d900124f74009800702d6002c011807502c604a4001813507323eda005c00b000b0014003400b80064664182800b000e05ac04a400b808a00c4004c1210c72002c03481472079001e0538009000e002c0348003024218e40338147224d001e00380a7072e0f8ca0480090242000c98a8010800f001c0538097000602e41e0804f00064c541e8801b0012) (ReplayFast.packedGroup 0 0x3a8051000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30952 : (runProg 6 (evenMask 217) (s30952,get4 s30952 0) p30952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h80 h84 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,(R (R Z7429 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z927,(R Z5110 u112 112),Z927,Z927⟩,⟨(R u29 Z1569 29),(R (R Z5743 u112 112) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),Z6529,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4115 u62 62) u126 126),Z7517,(R u72 Z178 72)⟩,⟨Z1125,(R Z5249 u102 102),Z1125,Z1125⟩,⟨Z1838,Z5994,Z1838,Z1838⟩,⟨(R u113 Z2933 113),Z6768,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,(R (R Z4508 u62 62) u126 126),Z7639,Z476⟩,⟨(R u93 Z1287 93),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6865,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4969 u100 100),Z7781,(R Z586 u16 16)⟩,⟨(R u20 Z1427 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,Z7237,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R (R Z7450 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z5138 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1629 u16 16),(R (R (R (R Z5784 u62 62) u100 100) u120 120) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2688 49),Z6564,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4204,Z7556,(R u72 Z275 72)⟩,⟨Z1154,(R Z5276 u100 100),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z6042 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3018,Z6796,Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4595 u102 102),Z7670,Z503⟩,⟨Z1344,(R (R (R Z5504 u62 62) u120 120) u126 126),Z1344,Z1344⟩,⟨Z2257,Z6244,Z2257,Z2257⟩,⟨Z3273,Z6975,Z3273,Z3273⟩⟩,⟨⟨Z615,(R Z4997 u112 112),Z615,Z615⟩,⟨(R u29 Z1471 29),(R (R (R Z5648 u62 62) u120 120) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2498 49),Z6403,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3564,(R (R Z7300 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R (R Z7477 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z1003 20),Z5177,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2789,Z6648,Z2789,Z2789⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4334 u102 102),Z7579,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1190,(R (R Z5312 u62 62) u126 126),Z1190,Z1190⟩,⟨Z2150,Z6084,Z2150,Z2150⟩,⟨Z3042,Z6817,Z3042,Z3042⟩⟩,⟨⟨Z541,(R (R (R Z4713 u62 62) u120 120) u126 126),Z7695,Z541⟩,⟨Z1370,(R Z5537 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2306 45),Z6292,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7106,Z3333,Z3333⟩⟩,⟨⟨(R Z718 u80 80),(R Z5038 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3615,Z7342,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7499,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5221,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5962,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2844,Z6700,Z2844,Z2844⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z4416 u62 62) u126 126),Z7612,(R u104 (R u72 Z395 72) 104)⟩,⟨(R u20 Z1212 20),Z5447,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2187,Z6144,Z2187,Z2187⟩,⟨(R u124 Z3091 124),Z6836,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z560,(R Z4927 u100 100),Z7727,Z560⟩,⟨Z1406,Z5576,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3420,(R (R Z7199 u16 16) u80 80),Z3420,Z3420⟩⟩,⟨⟨Z776,(R Z5069 u120 120),Z776,Z776⟩,⟨(R u93 Z1528 93),(R (R Z5712 u100 100) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z6488,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3649,(R (R Z7409 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R (R Z7433 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z931 u84 84),Z5120,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4124,Z7522,(R u1 Z206 1)⟩,⟨Z1134,Z5257,Z1134,Z1134⟩,⟨(R Z1844 u40 40),Z6006,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6781 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z486,(R (R Z4545 u62 62) u126 126),Z7643,Z486⟩,⟨Z1307,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1307,Z1307⟩,⟨Z2239,Z6208,Z2239,Z2239⟩,⟨Z3233,Z6869,Z3233,Z3233⟩⟩,⟨⟨Z593,(R (R Z4977 u62 62) u126 126),Z7818,Z593⟩,⟨(R u124 Z1443 124),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2421 109),Z6362,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7455 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z991 20),(R Z5144 u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1643,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1643,Z1643⟩,⟨Z2731,Z6578,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z285 72),Z4212,Z7564,(R u72 Z285 72)⟩,⟨Z1164,(R (R (R Z5283 u62 62) u102 102) u126 126),Z1164,Z1164⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6050,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z3024 u60 60),Z6801,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z509,Z4649,Z7677,Z509⟩,⟨Z1350,(R Z5516 u112 112),Z1350,Z1350⟩,⟨(R Z2268 u60 60),Z6254,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),Z6985,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5005,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5656,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),Z6411,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R (R Z7304 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3849,(R (R Z7483 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z1007 20),(R (R Z5183 u112 112) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1712,(R (R (R Z5855 u62 62) u112 112) u126 126),Z1712,Z1712⟩,⟨(R Z2810 u39 39),Z6658,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4353 u120 120),Z7584,(R u103 Z341 103)⟩,⟨Z1196,(R Z5426 u112 112),Z1196,Z1196⟩,⟨Z2157,Z6098,Z2157,Z2157⟩,⟨(R u124 Z3079 124),Z6822,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z545,(R Z4720 u120 120),Z7700,Z545⟩,⟨Z1381,(R Z5544 u100 100),Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨Z722,(R (R Z5047 u112 112) u120 120),Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z5693 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2527 49),Z6452,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,Z7382,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7503,(R u65 Z118 65)⟩,⟨Z1098,(R Z5230 u112 112),Z1098,Z1098⟩,⟨(R u103 Z1809 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2853,Z6730,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),(R Z4456 u120 120),Z7616,(R u1 Z408 1)⟩,⟨Z1229,(R (R Z5452 u62 62) u126 126),Z1229,Z1229⟩,⟨Z2198,Z6158,Z2198,Z2198⟩,⟨(R u124 Z3095 124),Z6841,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z564,Z4936,Z7735,Z564⟩,⟨Z1410,(R (R (R Z5582 u62 62) u120 120) u126 126),Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7204,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5090,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5719 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6496,Z2575,Z2575⟩,⟨Z3675,(R (R Z7414 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R Z7438 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z936,Z5126,Z936,Z936⟩,⟨(R u93 Z1593 93),(R Z5768 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2626,Z6546,Z2626,Z2626⟩⟩,⟨⟨Z244,Z4147,Z7532,Z244⟩,⟨Z1140,(R Z5263 u112 112),Z1140,Z1140⟩,⟨Z1934,Z6016,Z1934,Z1934⟩,⟨(R u124 Z2975 124),(R (R Z6786 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z492,(R Z4564 u100 100),Z7651,Z492⟩,⟨Z1322,(R (R Z5492 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨Z3242,Z6882,Z3242,Z3242⟩⟩,⟨⟨Z601,(R Z4986 u112 112),Z7849,Z601⟩,⟨Z1451,(R Z5633 u112 112),Z1451,Z1451⟩,⟨(R Z2456 u40 40),Z6378,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3527,Z7286,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R (R Z7460 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z995 20),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5809 u62 62) u102 102) u112 112) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2757,Z6592,Z2757,Z2757⟩⟩,⟨⟨Z314,Z4232,Z7569,Z314⟩,⟨Z1171,Z5297,Z1171,Z1171⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),Z6807,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z518,(R Z4680 u120 120),Z7685,Z518⟩,⟨Z1356,Z5526,Z1356,Z1356⟩,⟨(R u124 Z2284 124),Z6270,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3320,(R (R Z7069 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5010 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,Z7318,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3856,(R (R Z7488 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z5192 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1737,(R (R (R (R Z5864 u62 62) u112 112) u120 120) u126 126),Z1737,Z1737⟩,⟨(R u103 Z2829 103),Z6668,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4362 u62 62) u126 126),Z7588,(R u103 Z346 103)⟩,⟨Z1200,Z5432,Z1200,Z1200⟩,⟨Z2176,(R (R Z6112 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u124 Z3083 124),Z6827,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z550,(R (R Z4732 u62 62) u126 126),Z7713,Z550⟩,⟨Z1385,(R Z5550 u100 100),Z1385,Z1385⟩,⟨(R u109 Z2318 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,Z7177,Z3378,Z3378⟩⟩,⟨⟨(R Z746 u16 16),(R Z5053 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R (R Z5698 u112 112) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2531 49),Z6468,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R (R Z7400 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,Z7508,(R u65 Z128 65)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R Z2863 u40 40),Z6752,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4471,Z7626,(R u65 Z447 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5459 u112 112),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2211,Z6180,Z2211,Z2211⟩,⟨(R u124 Z3099 124),Z6847,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z569,(R Z4956 u100 100),Z7749,Z569⟩,⟨Z1414,(R Z5594 u120 120),Z1414,Z1414⟩,⟨(R u45 Z2338 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,Z7215,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5097 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5733 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),Z6510,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3710,(R (R Z7419 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R Z7443 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z980,Z5132,Z980,Z980⟩,⟨Z1606,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1606,Z1606⟩,⟨(R Z2649 u60 60),Z6556,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z265,(R (R Z4184 u62 62) u126 126),Z7549,Z265⟩,⟨Z1145,(R Z5270 u100 100),Z1145,Z1145⟩,⟨(R Z1947 u40 40),Z6024,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2988 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z499,(R (R (R Z4583 u62 62) u100 100) u126 126),Z7658,Z499⟩,⟨Z1335,(R (R Z5497 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2249,Z6230,Z2249,Z2249⟩,⟨Z3261,(R (R Z6945 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z611,Z4991,Z611,Z611⟩,⟨(R Z1460 u84 84),(R (R Z5641 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6384,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3536,(R (R Z7295 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R (R Z7472 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z999 20),(R (R (R Z5163 u62 62) u102 102) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5838 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6636,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z328 72),Z4252,Z7575,(R u72 Z328 72)⟩,⟨Z1179,(R (R Z5303 u112 112) u120 120),Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z6076,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),Z6812,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z525,Z4692,Z7690,Z525⟩,⟨Z1360,Z5531,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6282,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R (R Z7081 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u16 16),(R Z5023 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,Z7334,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z7494,(R u1 Z100 1)⟩,⟨Z1065,Z5216,Z1065,Z1065⟩,⟨(R Z1762 u100 100),Z5954,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u103 Z2833 103),Z6680,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4377,Z7600,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1205,(R (R Z5441 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨(R u124 Z3087 124),Z6832,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z556,(R Z4917 u120 120),Z7717,Z556⟩,⟨Z1394,(R (R Z5570 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3390,(R (R Z7190 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z771 u80 80),Z5062,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5704 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z6476,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3642,(R (R Z7405 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4080,Z7512,Z141⟩,⟨Z1119,(R Z5243 u120 120),Z1119,Z1119⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u49 Z2895 49),Z6761,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,Z4490,Z7634,Z466⟩,⟨(R u29 Z1261 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2220,Z6188,Z2220,Z2220⟩,⟨(R u124 Z3103 124),Z6853,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z579,(R Z4961 u112 112),Z7762,Z579⟩,⟨Z1419,(R Z5599 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,Z7224,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z897 20),Z5103,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1565 29),(R Z5738 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3722,(R (R Z7423 u16 16) u80 80),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R (R Z7430 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z928,(R Z5111 u120 120),Z928,Z928⟩,⟨(R u93 Z1580 93),(R (R (R Z5745 u62 62) u112 112) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),Z6530,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4116 u62 62) u126 126),Z7519,(R (R Z191 u84 84) u100 100)⟩,⟨Z1128,(R Z5253 u112 112),Z1128,Z1128⟩,⟨(R Z1839 u40 40),Z5996,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2934 113),Z6772,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z477,Z4512,Z7640,Z477⟩,⟨(R u93 Z1292 93),(R Z5472 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,Z6198,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6866,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4970 u102 102),Z7786,(R Z588 u16 16)⟩,⟨(R u20 Z1430 20),(R Z5610 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2398 45),Z6354,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3491,Z7238,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R (R Z7451 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z5139 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1630 u16 16),(R (R Z5785 u100 100) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2708 113),Z6568,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4207,Z7558,(R u72 Z276 72)⟩,⟨Z1155,(R Z5278 u102 102),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6043 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3020 u60 60),Z6797,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z504,(R (R (R Z4614 u62 62) u102 102) u126 126),Z7671,Z504⟩,⟨Z1347,(R Z5505 u120 120),Z1347,Z1347⟩,⟨Z2260,Z6246,Z2260,Z2260⟩,⟨Z3274,Z6979,Z3274,Z3274⟩⟩,⟨⟨(R Z616 u80 80),(R Z4998 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5649 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2499 49),Z6406,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3566,(R (R Z7301 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R (R Z7478 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z1004 20),(R Z5179 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5848 u62 62) u120 120) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2796,Z6652,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z334 72),(R Z4336 u102 102),Z7581,(R u72 Z334 72)⟩,⟨Z1192,(R Z5421 u100 100),Z1192,Z1192⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨Z3043,Z6818,Z3043,Z3043⟩⟩,⟨⟨Z542,(R (R (R Z4714 u62 62) u120 120) u126 126),Z7696,Z542⟩,⟨Z1375,(R Z5538 u120 120),Z1375,Z1375⟩,⟨(R u45 Z2309 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3335,Z7117,Z3335,Z3335⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5040 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5687,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z6446,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,Z7346,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7500,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5223,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5964,Z1789,Z1789⟩,⟨Z2845,Z6708,Z2845,Z2845⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4420,Z7613,(R u104 (R u72 Z398 72) 104)⟩,⟨(R u20 Z1214 20),Z5448,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2188,Z6146,Z2188,Z2188⟩,⟨(R u124 Z3092 124),Z6837,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z561,(R Z4932 u112 112),Z7730,Z561⟩,⟨Z1407,(R (R Z5577 u112 112) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R (R Z7200 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5071 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),Z6490,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3651,(R (R Z7410 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7434 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),Z5121,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5754 u100 100) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z6536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4136,Z7524,(R u65 Z221 65)⟩,⟨Z1135,(R Z5258 u100 100),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6008,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6782 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z488,(R (R Z4546 u62 62) u126 126),Z7645,Z488⟩,⟨Z1311,(R Z5480 u102 102),Z1311,Z1311⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨Z3234,Z6873,Z3234,Z3234⟩⟩,⟨⟨Z594,Z4978,Z7826,Z594⟩,⟨Z1445,(R Z5618 u102 102),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6364,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3506,Z7245,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R (R Z7456 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z992 20),(R (R Z5146 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1650,(R Z5801 u102 102),Z1650,Z1650⟩,⟨Z2734,Z6580,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z287 72),(R Z4220 u102 102),Z7565,(R u72 Z287 72)⟩,⟨Z1167,(R Z5284 u102 102),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6052,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u124 Z3026 124),Z6803,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z510,(R (R Z4665 u62 62) u126 126),Z7681,Z510⟩,⟨Z1353,(R (R Z5519 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u124 Z2271 124),Z6256,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5006,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5657,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3577,(R (R Z7305 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z87,Z3853,(R (R Z7484 u16 16) u80 80),Z87⟩,⟨(R u20 Z1008 20),(R (R (R Z5185 u62 62) u112 112) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1723,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1723,Z1723⟩,⟨(R Z2813 u39 39),Z6660,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4354 u120 120),Z7585,(R u103 Z342 103)⟩,⟨Z1197,(R Z5427 u120 120),Z1197,Z1197⟩,⟨Z2158,Z6100,Z2158,Z2158⟩,⟨(R u124 Z3080 124),Z6823,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z546,(R (R Z4729 u62 62) u126 126),Z7701,Z546⟩,⟨Z1382,(R Z5545 u100 100),Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7169,Z3355,Z3355⟩⟩,⟨⟨Z724,(R (R (R Z5049 u62 62) u112 112) u126 126),Z724,Z724⟩,⟨(R u93 Z1497 93),(R Z5694 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),Z6454,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,Z7391,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3958 u120 120),Z7505,(R u65 Z125 65)⟩,⟨Z1107,(R Z5231 u120 120),Z1107,Z1107⟩,⟨(R u103 Z1810 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2855,Z6748,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4463 u62 62) u126 126),Z7617,(R u65 Z434 65)⟩,⟨(R u72 Z1230 72),Z5453,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2199,Z6168,Z2199,Z2199⟩,⟨(R u124 Z3096 124),Z6842,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z565,Z4953,Z7736,Z565⟩,⟨Z1411,(R (R Z5586 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3439,Z7205,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),(R (R (R Z5723 u62 62) u102 102) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2576 49),Z6500,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,(R (R Z7416 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),(R Z5128 u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1594 93),(R (R Z5770 u100 100) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6548,Z2628,Z2628⟩⟩,⟨⟨Z247,(R Z4156 u102 102),Z7546,Z247⟩,⟨Z1142,(R Z5264 u120 120),Z1142,Z1142⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,(R Z4568 u100 100),Z7653,Z496⟩,⟨Z1323,Z5493,Z1323,Z1323⟩,⟨Z2244,Z6222,Z2244,Z2244⟩,⟨Z3258,(R (R Z6935 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z605,(R Z4987 u120 120),Z605,Z605⟩,⟨(R u124 Z1452 124),(R (R Z5636 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6381,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3528,Z7290,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R (R Z7468 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z996 20),(R Z5156 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z5812 u62 62) u102 102) u120 120) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2759 u62 62),Z6596,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z317,(R Z4240 u120 120),Z7571,Z317⟩,⟨Z1172,(R Z5298 u112 112),Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z6066,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),Z6808,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z519,(R (R Z4687 u62 62) u126 126),Z7686,Z519⟩,⟨Z1357,(R Z5527 u112 112),Z1357,Z1357⟩,⟨(R (R Z2290 u100 100) u112 112),Z6272,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3321,(R (R Z7070 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5014 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5665 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,Z7489,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5209,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5865 u112 112) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u103 Z2830 103),Z6672,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4363 u62 62) u126 126),Z7590,(R u72 Z382 72)⟩,⟨Z1201,(R Z5434 u102 102),Z1201,Z1201⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R u124 Z3084 124),Z6828,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z551,Z4906,Z7714,Z551⟩,⟨Z1386,(R (R (R Z5557 u62 62) u102 102) u126 126),Z1386,Z1386⟩,⟨(R u109 Z2319 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5056 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,(R (R Z7401 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,Z7509,(R u65 Z129 65)⟩,⟨Z1116,(R Z5237 u100 100),Z1116,Z1116⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R Z2864 u40 40),Z6753,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z455,Z4472,Z7629,Z455⟩,⟨Z1254,(R Z5460 u120 120),Z1254,Z1254⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨(R u124 Z3100 124),Z6849,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z573,(R Z4957 u102 102),Z7752,Z573⟩,⟨(R u20 Z1415 20),(R (R Z5596 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2362 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,Z7216,Z3455,Z3455⟩⟩,⟨⟨Z883,(R Z5098 u120 120),Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z5734 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),Z6512,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3716,(R (R Z7420 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7444 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z981,(R Z5133 u112 112),Z981,Z981⟩,⟨Z1624,(R Z5778 u100 100),Z1624,Z1624⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6558,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z266,Z4188,Z7550,Z266⟩,⟨Z1146,(R (R Z5272 u100 100) u112 112),Z1146,Z1146⟩,⟨(R Z1948 u40 40),Z6028,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2997 u126 126),Z6793,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z500,(R (R (R Z4584 u62 62) u100 100) u126 126),Z7659,Z500⟩,⟨Z1336,Z5498,Z1336,Z1336⟩,⟨Z2251,Z6232,Z2251,Z2251⟩,⟨Z3263,Z6962,Z3263,Z3263⟩⟩,⟨⟨(R Z612 u80 80),(R Z4993 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5642,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6392,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3538,(R (R Z7296 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R (R Z7473 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1000 20),(R Z5164 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5841 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6640,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u72 Z329 72),Z4314,Z7576,(R u72 Z329 72)⟩,⟨Z1180,(R (R (R Z5305 u62 62) u112 112) u126 126),Z1180,Z1180⟩,⟨(R u109 Z2128 109),Z6078,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),Z6813,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,(R (R (R Z4702 u62 62) u112 112) u126 126),Z7691,Z531⟩,⟨Z1364,(R Z5532 u100 100),Z1364,Z1364⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5025 u102 102) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5671 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7336,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z7495,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z5217 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R Z2835 u120 120),Z6688,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4380,Z7601,(R u104 (R u72 Z389 72) 104)⟩,⟨(R u20 Z1206 20),Z5442,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨(R u124 Z3088 124),Z6833,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z557,(R (R Z4919 u62 62) u126 126),Z7718,Z557⟩,⟨Z1395,(R Z5572 u112 112),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,(R (R Z7191 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z772 u80 80),(R Z5063 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),Z6478,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,(R (R Z7406 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4084 u100 100),Z7513,(R u20 Z161 20)⟩,⟨Z1121,(R (R Z5245 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1832,Z5988,Z1832,Z1832⟩,⟨(R u113 Z2921 113),Z6762,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4492,Z7636,Z471⟩,⟨Z1278,(R Z5466 u100 100),Z1278,Z1278⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u124 Z3104 124),Z6855,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z580,(R Z4962 u120 120),Z7763,Z580⟩,⟨(R u20 Z1421 20),Z5602,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2385 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3463,Z7225,Z3463,Z3463⟩⟩,⟨⟨Z900,(R Z5105 u100 100),Z900,Z900⟩,⟨(R u29 Z1566 29),(R Z5739 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z6524,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3724,(R (R Z7424 u16 16) u80 80),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R (R Z7431 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z929,(R (R Z5113 u62 62) u126 126),Z929,Z929⟩,⟨(R u93 Z1581 93),(R (R (R Z5748 u62 62) u120 120) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),Z6531,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4120,Z7520,(R u1 Z195 1)⟩,⟨Z1132,(R Z5254 u120 120),Z1132,Z1132⟩,⟨(R Z1840 u40 40),Z6002,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2942,(R (R Z6779 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z478,Z4529,Z7641,Z478⟩,⟨(R u93 Z1293 93),(R Z5474 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,Z6200,Z2237,Z2237⟩,⟨Z3211,Z6867,Z3211,Z3211⟩⟩,⟨⟨(R Z590 u16 16),Z4972,Z7790,(R Z590 u16 16)⟩,⟨Z1440,(R Z5611 u100 100),Z1440,Z1440⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6358,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3493,Z7241,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R (R Z7452 u16 16) u80 80),Z35⟩,⟨Z988,Z5141,Z988,Z988⟩,⟨(R Z1631 u16 16),(R (R (R Z5788 u62 62) u100 100) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4208,Z7560,Z281⟩,⟨Z1158,(R Z5279 u102 102),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6044 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z3022 u60 60),Z6799,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z506,(R (R (R Z4615 u62 62) u102 102) u126 126),Z7672,Z506⟩,⟨Z1348,(R (R Z5508 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2265 u60 60),Z6248,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3284,Z6982,Z3284,Z3284⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5000 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6408,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (R Z7302 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R (R Z7481 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z1005 20),(R (R Z5181 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5852 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2802,Z6654,Z2802,Z2802⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4341,Z7582,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1193,(R Z5422 u102 102),Z1193,Z1193⟩,⟨Z2152,Z6090,Z2152,Z2152⟩,⟨Z3044,Z6819,Z3044,Z3044⟩⟩,⟨⟨Z543,(R (R (R Z4715 u62 62) u120 120) u126 126),Z7698,Z543⟩,⟨Z1376,(R (R Z5540 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u45 Z2312 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,Z7125,Z3339,Z3339⟩⟩,⟨⟨(R Z720 u80 80),(R Z5042 u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7348,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7501,(R u65 Z116 65)⟩,⟨Z1091,(R Z5225 u100 100),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5966,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2847,(R (R Z6716 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4424,Z7614,(R (R u72 Z400 72) u80 80)⟩,⟨Z1216,(R Z5449 u112 112),Z1216,Z1216⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z6838,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z562,(R Z4933 u120 120),Z7731,Z562⟩,⟨Z1408,(R (R (R Z5579 u62 62) u112 112) u126 126),Z1408,Z1408⟩,⟨Z2329,(R (R Z6324 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3427,(R (R Z7201 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5716 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6492,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R (R Z7411 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z7435 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z5123 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1591 93),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z6542,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4143,Z7526,(R u65 Z227 65)⟩,⟨Z1136,(R Z5259 u102 102),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6012,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2970 u60 60),(R (R Z6783 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,(R (R Z4547 u62 62) u126 126),Z7646,Z489⟩,⟨Z1316,Z5488,Z1316,Z1316⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨Z3235,Z6877,Z3235,Z3235⟩⟩,⟨⟨Z599,Z4979,Z7830,Z599⟩,⟨(R u124 Z1446 124),(R (R Z5621 u102 102) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6374,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3508,Z7246,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7458 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z993 20),Z5147,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1653 u80 80),(R (R Z5803 u102 102) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨Z290,Z4227,Z7567,Z290⟩,⟨Z1169,Z5292,Z1169,Z1169⟩,⟨(R u103 Z2029 103),Z6054,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3028 124),Z6805,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,(R (R Z4667 u62 62) u126 126),Z7682,Z512⟩,⟨Z1354,Z5521,Z1354,Z1354⟩,⟨Z2272,Z6266,Z2272,Z2272⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5007 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5658 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R (R Z7306 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7485 u16 16) u80 80),Z88⟩,⟨(R u20 Z1009 20),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1735,(R Z5859 u120 120),Z1735,Z1735⟩,⟨(R u103 Z2827 103),Z6664,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4356 u120 120),Z7586,(R u103 Z344 103)⟩,⟨Z1198,(R (R Z5429 u62 62) u126 126),Z1198,Z1198⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R u124 Z3081 124),Z6824,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z547,(R (R Z4730 u62 62) u126 126),Z7702,Z547⟩,⟨Z1383,(R (R Z5546 u100 100) u112 112),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩,⟨⟨Z741,(R Z5050 u112 112),Z741,Z741⟩,⟨(R u93 Z1498 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),Z6456,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R (R Z7398 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,Z7506,(R u65 Z126 65)⟩,⟨Z1108,(R (R Z5233 u62 62) u126 126),Z1108,Z1108⟩,⟨(R Z1815 u100 100),Z5974,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2858,(R (R Z6749 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4464 u62 62) u126 126),Z7618,(R u65 Z441 65)⟩,⟨(R u72 Z1235 72),Z5457,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨(R u124 Z3097 124),Z6843,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z567,Z4954,Z7740,Z567⟩,⟨Z1412,(R Z5589 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R (R Z6331 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,Z7212,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5724 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2577 49),Z6506,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3707,(R (R Z7417 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7440 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z962,(R Z5129 u102 102),Z962,Z962⟩,⟨(R u93 Z1595 93),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u20 Z2638 20),Z6552,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z256,Z4165,Z7547,Z256⟩,⟨Z1143,(R (R Z5266 u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1945 u40 40),Z6020,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2986 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,(R (R Z4576 u100 100) u120 120),Z7654,Z497⟩,⟨Z1327,(R Z5494 u112 112),Z1327,Z1327⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,⟨Z3259,(R (R Z6939 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z606,(R (R Z4989 u62 62) u126 126),Z606,Z606⟩,⟨(R u124 Z1455 124),(R Z5638 u112 112),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2458 u16 16),Z6382,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3531,(R (R Z7293 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R (R Z7469 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R Z5158 u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1657 u80 80),(R (R Z5813 u102 102) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6630,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4247 u62 62) u126 126),Z7572,(R (R Z323 u8 8) u39 39)⟩,⟨Z1173,(R (R Z5301 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u109 Z2116 109),Z6068,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),Z6809,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z522,(R (R Z4688 u62 62) u126 126),Z7687,Z522⟩,⟨Z1358,(R Z5528 u120 120),Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6276,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R (R Z7078 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z671,(R (R Z5017 u100 100) u120 120),Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5666 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3593,Z7321,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,Z7490,(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),Z5210,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5868 u62 62) u112 112) u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2831,Z6674,Z2831,Z2831⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z4364 u62 62) u126 126),Z7592,(R u104 (R u72 Z383 72) 104)⟩,⟨(R u20 Z1202 20),Z5436,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2178,Z6120,Z2178,Z2178⟩,⟨(R u124 Z3085 124),Z6829,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z554,Z4907,Z7715,Z554⟩,⟨Z1388,Z5566,Z1388,Z1388⟩,⟨(R u109 Z2320 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R (R Z7188 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),Z5060,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5701 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),Z6472,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,(R (R Z7402 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,Z7510,(R u65 Z130 65)⟩,⟨Z1117,(R Z5238 u102 102),Z1117,Z1117⟩,⟨Z1826,Z5982,Z1826,Z1826⟩,⟨(R Z2865 u40 40),Z6754,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z459,Z4487,Z7630,Z459⟩,⟨(R u29 Z1255 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2215,Z6184,Z2215,Z2215⟩,⟨(R u124 Z3101 124),Z6850,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z574,Z4959,Z7753,Z574⟩,⟨Z1416,Z5597,Z1416,Z1416⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R Z6338 u16 16) u80 80),(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨Z3456,Z7217,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5100 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1557 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3718,(R (R Z7421 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R (R Z7446 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),(R (R Z5136 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1627 u16 16),(R (R (R Z5779 u100 100) u112 112) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2681,Z6560,Z2681,Z2681⟩⟩,⟨⟨Z267,Z4200,Z7551,Z267⟩,⟨Z1147,(R (R Z5273 u100 100) u120 120),Z1147,Z1147⟩,⟨(R Z1950 u40 40),Z6034,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2999,Z6794,Z2999,Z2999⟩⟩,⟨⟨Z501,(R Z4588 u100 100),Z7667,Z501⟩,⟨Z1341,(R (R Z5499 u112 112) u120 120),Z1341,Z1341⟩,⟨Z2253,(R (R Z6236 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3264,Z6964,Z3264,Z3264⟩⟩,⟨⟨(R Z613 u80 80),Z4995,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5643 u112 112) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3540,(R (R Z7297 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R (R Z7474 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1001 20),Z5172,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5842,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6642,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4316,Z7577,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1181,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1181,Z1181⟩,⟨Z2133,Z6080,Z2133,Z2133⟩,⟨Z3037,Z6815,Z3037,Z3037⟩⟩,⟨⟨Z536,(R (R (R Z4703 u62 62) u112 112) u126 126),Z7692,Z536⟩,⟨Z1368,Z5535,Z1368,Z1368⟩,⟨(R u45 Z2304 45),Z6286,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩,⟨⟨Z696,(R (R (R Z5027 u62 62) u102 102) u126 126),Z696,Z696⟩,⟨(R u93 Z1490 93),(R Z5673 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7338,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,Z7496,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5218 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5958,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2841,Z6692,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z391 72),Z4400,Z7602,(R u72 Z391 72)⟩,⟨(R u20 Z1208 20),Z5443,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨(R u124 Z3089 124),Z6834,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z558,Z4920,Z7724,Z558⟩,⟨Z1396,(R Z5573 u120 120),Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,(R (R Z7192 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z773 u80 80),Z5066,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5710 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z6484,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3645,(R (R Z7407 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4100,Z7515,(R Z163 u8 8)⟩,⟨Z1122,Z5246,Z1122,Z1122⟩,⟨Z1833,Z5990,Z1833,Z1833⟩,⟨(R u113 Z2927 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,(R Z4500 u120 120),Z7637,Z472⟩,⟨(R u93 Z1281 93),(R Z5467 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,Z6192,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6863,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z581,(R (R Z4964 u62 62) u126 126),Z7776,Z581⟩,⟨(R u20 Z1424 20),(R Z5603 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2386 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,Z7227,Z3464,Z3464⟩⟩,⟨⟨Z908,(R Z5106 u102 102),Z908,Z908⟩,⟨(R u29 Z1567 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z6526,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3726,(R (R Z7427 u16 16) u80 80),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R (R Z7432 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z5114,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5749 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),Z6532,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4123,Z7521,(R u1 Z200 1)⟩,⟨Z1133,(R (R Z5256 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1842,Z6004,Z1842,Z1842⟩,⟨Z2946,(R (R Z6780 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,(R Z4540 u120 120),Z7642,Z483⟩,⟨Z1304,(R (R Z5477 u102 102) u120 120),Z1304,Z1304⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨Z3216,Z6868,Z3216,Z3216⟩⟩,⟨⟨(R Z591 u16 16),(R Z4974 u112 112),Z7795,(R Z591 u16 16)⟩,⟨Z1442,(R (R Z5612 u100 100) u112 112),Z1442,Z1442⟩,⟨(R u109 Z2420 109),Z6360,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,Z7243,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R (R Z7454 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),Z5142,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1632 u16 16),(R (R Z5798 u102 102) u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2720 113),Z6576,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4211,Z7561,(R u72 Z284 72)⟩,⟨Z1160,(R (R Z5280 u102 102) u112 112),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6046,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z3023 u60 60),Z6800,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z507,(R (R (R Z4616 u62 62) u102 102) u126 126),Z7673,Z507⟩,⟨Z1349,Z5515,Z1349,Z1349⟩,⟨(R Z2266 u60 60),Z6252,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3297 124),Z6983,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z618,(R Z5002 u100 100),Z618,Z618⟩,⟨(R u29 Z1474 29),(R Z5654 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),Z6410,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R (R Z7303 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R (R Z7482 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z1006 20),Z5182,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5853 u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2805,Z6656,Z2805,Z2805⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4345,Z7583,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨Z2156,Z6094,Z2156,Z2156⟩,⟨Z3051,Z6820,Z3051,Z3051⟩⟩,⟨⟨Z544,(R (R (R Z4716 u62 62) u120 120) u126 126),Z7699,Z544⟩,⟨Z1380,Z5541,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z7127,Z3351,Z3351⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5045 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z5692,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),Z6450,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7352,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7502,(R u65 Z117 65)⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5968,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2851,Z6724,Z2851,Z2851⟩⟩,⟨⟨Z406,Z4448,Z7615,Z406⟩,⟨(R u20 Z1219 20),(R Z5450 u120 120),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2197,Z6152,Z2197,Z2197⟩,⟨(R u124 Z3094 124),Z6839,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z563,(R (R Z4935 u62 62) u126 126),Z7734,Z563⟩,⟨Z1409,(R Z5580 u112 112),Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3430,Z7202,Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5089,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5718 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z6494,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R (R Z7412 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7437 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5125 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),Z6544,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4144,Z7530,(R u65 Z232 65)⟩,⟨Z1139,Z5262,Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6014,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6784 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z491,(R (R Z4548 u62 62) u126 126),Z7647,Z491⟩,⟨Z1321,(R Z5490 u120 120),Z1321,Z1321⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,⟨Z3237,Z6881,Z3237,Z3237⟩⟩,⟨⟨Z600,(R Z4982 u102 102),Z7836,Z600⟩,⟨(R u124 Z1449 124),(R (R (R Z5623 u62 62) u102 102) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2424 109),Z6376,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3517,Z7255,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7459 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z994 20),(R Z5151 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1654,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1654,Z1654⟩,⟨Z2753,Z6588,Z2753,Z2753⟩⟩,⟨⟨Z300,Z4229,Z7568,Z300⟩,⟨Z1170,(R (R Z5296 u62 62) u126 126),Z1170,Z1170⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u124 Z3029 124),Z6806,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z513,(R (R Z4668 u62 62) u126 126),Z7684,Z513⟩,⟨Z1355,Z5525,Z1355,Z1355⟩,⟨(R u124 Z2278 124),Z6268,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3319,Z7034,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5008 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5659 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3579,Z7315,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,(R (R Z7486 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z1015 20),(R Z5189 u120 120),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1736,(R (R Z5862 u62 62) u126 126),Z1736,Z1736⟩,⟨Z2828,Z6666,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4361 u62 62) u126 126),Z7587,(R u103 Z345 103)⟩,⟨Z1199,Z5430,Z1199,Z1199⟩,⟨Z2173,Z6108,Z2173,Z2173⟩,⟨(R u124 Z3082 124),Z6826,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z548,(R (R Z4731 u62 62) u126 126),Z7703,Z548⟩,⟨Z1384,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1384,Z1384⟩,⟨(R u109 Z2317 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R (R Z7173 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5052 u62 62) u120 120) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5697,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R (R Z7399 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,Z7507,(R u65 Z127 65)⟩,⟨Z1111,Z5234,Z1111,Z1111⟩,⟨Z1820,Z5976,Z1820,Z1820⟩,⟨Z2862,Z6751,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z446 65),Z4468,Z7622,(R u65 Z446 65)⟩,⟨(R u72 Z1241 72),Z5458,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2210,(R (R Z6174 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3098 124),Z6845,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z568,Z4955,Z7748,Z568⟩,⟨Z1413,(R Z5593 u112 112),Z1413,Z1413⟩,⟨(R u45 Z2336 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z7213,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5096,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5732,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z6508,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3708,(R (R Z7418 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7442 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z979,Z5131,Z979,Z979⟩,⟨Z1604,(R (R Z5774 u100 100) u112 112),Z1604,Z1604⟩,⟨(R u20 Z2647 20),Z6554,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z264,(R (R Z4183 u62 62) u126 126),Z7548,Z264⟩,⟨Z1144,(R (R Z5268 u100 100) u102 102),Z1144,Z1144⟩,⟨(R Z1946 u40 40),Z6022,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2987 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z498,(R (R (R Z4581 u62 62) u100 100) u126 126),Z7655,Z498⟩,⟨Z1328,(R Z5495 u120 120),Z1328,Z1328⟩,⟨Z2247,Z6226,Z2247,Z2247⟩,⟨Z3260,(R (R Z6944 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z607,Z4990,Z607,Z607⟩,⟨(R u124 Z1458 124),(R Z5639 u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6383,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3533,(R (R Z7294 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R (R Z7470 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R Z5159 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1658 u80 80),(R (R (R Z5816 u62 62) u102 102) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6632,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4248 u62 62) u126 126),Z7573,(R Z326 u39 39)⟩,⟨Z1175,Z5302,Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z6074,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),Z6811,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z524,Z4689,Z7688,Z524⟩,⟨Z1359,(R (R Z5530 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6280,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3324,(R (R Z7080 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5019 u62 62) u100 100) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5667 u100 100) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,Z7332,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,Z7492,(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),Z5215,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5871 u62 62) u120 120) u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u103 Z2832 103),Z6676,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z385 72),Z4376,Z7598,(R u72 Z385 72)⟩,⟨Z1203,(R Z5439 u120 120),Z1203,Z1203⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨(R u124 Z3086 124),Z6830,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z555,Z4910,Z7716,Z555⟩,⟨Z1391,(R Z5568 u120 120),Z1391,Z1391⟩,⟨(R u109 Z2321 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R (R Z7189 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z750,Z5061,Z750,Z750⟩,⟨(R u29 Z1503 29),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2550 113),Z6474,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,(R (R Z7404 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z4077,Z7511,Z139⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨Z1827,Z5984,Z1827,Z1827⟩,⟨(R Z2866 u40 40),Z6757,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z465,Z4488,Z7633,Z465⟩,⟨(R u29 Z1260 29),Z5463,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2217,Z6186,Z2217,Z2217⟩,⟨(R u124 Z3102 124),Z6851,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z575,Z4960,Z7758,Z575⟩,⟨(R u20 Z1418 20),(R Z5598 u100 100),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2382,(R (R Z6340 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3460,Z7220,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z895 20),Z5101,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1564 29),Z5737,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z6518,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3719,(R (R Z7422 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3771,(R (R Z7447 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z984 u84 84),Z5137,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1628,(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4203,Z7552,(R Z270 u8 8)⟩,⟨Z1148,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6036,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3011,Z6795,Z3011,Z3011⟩⟩,⟨⟨Z502,(R Z4593 u102 102),Z7668,Z502⟩,⟨Z1342,(R (R (R Z5501 u62 62) u112 112) u126 126),Z1342,Z1342⟩,⟨Z2255,Z6238,Z2255,Z2255⟩,⟨Z3272,Z6972,Z3272,Z3272⟩⟩,⟨⟨(R Z614 u80 80),Z4996,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3559,(R (R Z7298 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1002 20),(R (R Z5176 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5843 u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,Z6644,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z331 72),Z4317,Z7578,(R u72 Z331 72)⟩,⟨Z1187,(R Z5309 u120 120),Z1187,Z1187⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨Z3038,Z6816,Z3038,Z3038⟩⟩,⟨⟨Z539,(R (R (R Z4704 u62 62) u112 112) u126 126),Z7694,Z539⟩,⟨Z1369,Z5536,Z1369,Z1369⟩,⟨(R u45 Z2305 45),Z6288,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩,⟨⟨Z714,(R Z5028 u102 102),Z714,Z714⟩,⟨(R u93 Z1491 93),(R (R Z5676 u102 102) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7341,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7498,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5960,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2842,Z6696,Z2842,Z2842⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z4415 u62 62) u126 126),Z7603,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1210,(R Z5444 u100 100),Z1210,Z1210⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨(R u124 Z3090 124),Z6835,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z559,Z4923,Z7726,Z559⟩,⟨Z1405,(R (R Z5575 u62 62) u126 126),Z1405,Z1405⟩,⟨(R u109 Z2325 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R (R Z7195 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z774 u80 80),(R Z5068 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5711 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),Z6486,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3647,(R (R Z7408 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4108 u120 120),Z7516,(R u72 Z172 72)⟩,⟨Z1124,Z5247,Z1124,Z1124⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R u113 Z2928 113),Z6767,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R (R Z4507 u62 62) u126 126),Z7638,Z475⟩,⟨(R u93 Z1286 93),(R (R Z5469 u100 100) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6864,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z585,Z4965,Z7777,Z585⟩,⟨Z1425,(R Z5604 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2394 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3465,Z7236,Z3465,Z3465⟩⟩,⟨⟨Z926,Z5109,Z926,Z926⟩,⟨(R u29 Z1568 29),Z5742,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3729,(R (R Z7428 u16 16) u80 80),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30952 ok30952)
