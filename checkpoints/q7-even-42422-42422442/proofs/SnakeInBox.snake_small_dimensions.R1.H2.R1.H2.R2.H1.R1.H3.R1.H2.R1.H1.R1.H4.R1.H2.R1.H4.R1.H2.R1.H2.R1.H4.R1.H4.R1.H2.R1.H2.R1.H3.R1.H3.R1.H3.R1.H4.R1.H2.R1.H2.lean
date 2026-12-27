import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s16823 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138550143057966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134702322573477) (lf 14832804045) (lf 13087637548)) (node (node (lf 918828891447050372) (lf 9372081006510169096264) (lf 918828891447050372) (lf 918828891447050372)) (lf 8389107757) (lf 15906676909) (lf 1008900880973791248)) (node (node (lf 1286299) (lf 13288824902) (lf 1286299) (lf 1286299)) (lf 12027736542807803314182) (lf 1139548161054572732) (lf 98966515908636)) (node (node (lf 59926403915789) (lf 6494001589552452780046) (lf 59926403915789) (lf 59926403915789)) (lf 14430134419) (lf 3375425) (lf 9372080983420424912926))) (node (node (node (lf 2483101701) (lf 112162266251316) (lf 2483101701) (lf 2483101701)) (lf 11437260579116744491030) (lf 1843297) (lf 1144014371850010678)) (node (node (lf 26939175854089) (lf 139653010145376) (lf 26939175854089) (lf 26939175854089)) (lf 4362592287) (lf 16040960209) (lf 1008906378532012048)) (node (node (lf 1302685) (lf 6124958618387998687240) (lf 1302685) (lf 1302685)) (lf 5436416069) (lf 794689) (lf 7896125283639350624284)) (node (node (lf 26941189316623) (lf 135252279476246) (lf 26941189316623) (lf 26941189316623)) (lf 5839052823) (lf 3252619) (lf 8264961094718503436332))) (node (node (node (lf 9597689991) (lf 8265096208204882935862) (lf 9597689991) (lf 9597689991)) (lf 12953526455) (lf 1990819) (lf 15033720928)) (node (node (lf 46731190509587) (lf 738675560435449868) (lf 46731190509587) (lf 46731190509587)) (lf 17114325167) (lf 139104664576213) (lf 1144026463994478608)) (node (node (lf 125906229502117) (lf 7674737322161552801800) (lf 125906229502117) (lf 125906229502117)) (lf 59928551710789) (lf 3195157) (lf 94568603549726)) (node (node (lf 8781505959783715618958) (lf 129753513033766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 696393) (lf 1335312) (lf 123156845821996))) (node (node (node (lf 9597722763) (lf 7896161332227578953792) (lf 9597722763) (lf 9597722763)) (lf 1564827) (lf 16577781927) (lf 810734797835190288)) (node (node (lf 14429642899) (lf 101166076878884) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 135805189939383) (lf 6420241642551826022428)) (node (node (lf 2617548809) (lf 828753600296828940) (lf 2617548809) (lf 2617548809)) (lf 8707854109071898132620) (lf 3440941) (lf 9298023791147809767454)) (node (node (lf 12953460909) (lf 135253219278918) (lf 12953460909) (lf 12953460909)) (lf 1826971) (lf 783715955963707422) (lf 105564793733166)))) (node (node (node (node (lf 1335429) (lf 9371900848231422787630) (lf 1335429) (lf 1335429)) (lf 134702322458773) (lf 16980353181) (lf 864786796906020910)) (node (node (lf 17043571204107) (lf 139651667968076) (lf 17043571204107) (lf 17043571204107)) (lf 12953559197) (lf 139104127590573) (lf 900815587817930768)) (node (node (lf 1286173) (lf 15838961772) (lf 1286173) (lf 1286173)) (lf 127008023044231) (lf 14093884496544365527102) (lf 100066027552796)) (node (node (lf 90673421238059478307602444) (lf 7231916388498450808846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 117112149942421) (lf 3506497) (lf 95669054717996))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 135802102669479) (lf 1892581) (lf 1008911880586788928)) (node (node (lf 44531361882121) (lf 9371954912317672259668) (lf 44531361882121) (lf 44531361882121)) (lf 8523341879) (lf 15973843152) (lf 12885426192)) (node (node (lf 1581213) (lf 1098956383530893320) (lf 1581213) (lf 1581213)) (lf 110514274869385) (lf 3514795) (lf 123155772080156)) (node (node (lf 91277957943850287122169870) (lf 828759099465662500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 135804653068487) (lf 3416479) (lf 7896071249239915102252))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (lf 499755) (lf 6778560549) (lf 1144037461594194016)) (node (node (lf 12147925139) (lf 10403020812) (lf 12147925139) (lf 12147925139)) (lf 12953575609) (lf 139104664330421) (lf 16912449552)) (node (node (lf 1026915284114751620) (lf 16375676936) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 100344237589254090412032012) (lf 3473693) (lf 8264925058224903012382)) (node (node (lf 35737416622125) (lf 1062950678941237296) (lf 35737416622125) (lf 35737416622125)) (lf 1007709) (lf 734173611149213724) (lf 8265096202707324796972))) (node (node (node (lf 13624270987) (lf 9371954901322555981888) (lf 13624270987) (lf 13624270987)) (lf 2056371) (lf 15906726091) (lf 10603446288)) (node (node (lf 14429905047) (lf 792724802137096230) (lf 14429905047) (lf 14429905047)) (lf 117111747322053) (lf 1112522164304265398) (lf 7527046286976412385308)) (node (node (lf 3154485291) (lf 96766418878476) (lf 3154485291) (lf 3154485291)) (lf 44535388905489) (lf 3457327) (lf 112160789856286)) (node (node (lf 12282405043) (lf 2015416) (lf 12282405043) (lf 12282405043)) (lf 1663131) (lf 13087522846) (lf 9298023799943902789678)))) (node (node (node (node (lf 1335431) (lf 9372080992216517935150) (lf 1335431) (lf 1335431)) (lf 9002839869819446395028) (lf 6510338079) (lf 1008901984982138926)) (node (node (lf 86871016292486) (lf 9298167931624653324364) (lf 86871016292486) (lf 86871016292486)) (lf 16980091061) (lf 1957999) (lf 1135002771930857488)) (node (node (lf 10537312397) (lf 2056436) (lf 10537312397) (lf 10537312397)) (lf 8486466154191170060422) (lf 1148555359906676926) (lf 7822284264148849655836)) (node (node (lf 130303739076749) (lf 1098975075631497230) (lf 130303739076749) (lf 130303739076749)) (lf 134704470204565) (lf 3162439) (lf 7084360466799689891884))) (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 7010591510958326464662) (lf 1876131) (lf 918844288233209928)) (node (node (lf 10035389073414974177288) (lf 698134917183275016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12953575607) (lf 15839396016) (lf 1144019866924613648)) (node (node (lf 352291) (lf 7674638242969750470664) (lf 352291) (lf 352291)) (lf 936859236700815496) (lf 3195149) (lf 8265096193911231774748)) (node (node (lf 131403519221927) (lf 135252279590948) (lf 131403519221927) (lf 131403519221927)) (lf 1108003719927611542) (lf 89620666875920) (lf 7527172396562072010796))) (node (node (node (lf 7305658333200028598407) (lf 8265060184905422045248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 94905178124558540946620442) (lf 16443547845) (lf 864776894657298448)) (node (node (lf 14295474325) (lf 101165472792590) (lf 14295474325) (lf 14295474325)) (lf 12953526449) (lf 1103514964915290292) (lf 1135030259721961488)) (node (node (lf 3691372583) (lf 828740406157099020) (lf 3691372583) (lf 3691372583)) (lf 130305886871693) (lf 3408159) (lf 9297969747952281223198)) (node (node (lf 35737416622097) (lf 108863462883376) (lf 35737416622097) (lf 35737416622097)) (lf 1827037) (lf 810737553593761820) (lf 9371954890327439704108))) (node (node (node (lf 24740957921293) (lf 9371864833728054919240) (lf 24740957921293) (lf 24740957921293)) (lf 1548349) (lf 1941613) (lf 783720896249823248)) (node (node (lf 1237129) (lf 1062940781927301158) (lf 1237129) (lf 1237129)) (lf 125907571875973) (lf 2072827) (lf 8264916049926136627228)) (node (node (lf 15772000427) (lf 135252279394316) (lf 15772000427) (lf 15772000427)) (lf 14027432137) (lf 3506485) (lf 123155906297886)) (node (node (lf 16308953267) (lf 129755526299716) (lf 16308953267) (lf 16308953267)) (lf 6510321693) (lf 783720904101576748) (lf 8265042160611307880494)))) (node (node (node (node (lf 1597579) (lf 105565196386356) (lf 1597579) (lf 1597579)) (lf 30239992635415) (lf 17114603743) (lf 1008905283517022260)) (node (node (lf 783713206178758790) (lf 123159664394326) (lf 783713206178758790) (lf 783713206178758790)) (lf 9298023808193998979228) (lf 17114718439) (lf 1144013269854748688)) (node (node (lf 10551816850382935736334) (lf 6493884492663606050824) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 40136939708425) (lf 1040449) (lf 109961632350236)) (node (node (lf 8707709976289488486540) (lf 16375726094) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098995421161226388) (lf 3539291) (lf 9297969755648862617644))) (node (node (node (lf 13221798021) (lf 8265060179407863906358) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651826838) (lf 1892515) (lf 13691805772)) (node (node (lf 1543675923) (lf 10402988040) (lf 1543675923) (lf 1543675923)) (lf 12819292335) (lf 16577880275) (lf 13690830864)) (node (node (lf 1466531) (lf 135252279361544) (lf 1466531) (lf 1466531)) (lf 15772262603) (lf 3375377) (lf 9372080982320913285148)) (node (node (lf 7010555477762724118670) (lf 828759099599880230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510272585) (lf 95668450738192) (lf 7896125292435443646508))) (node (node (node (lf 13490004103) (lf 117660629778496) (lf 13490004103) (lf 13490004103)) (lf 1548443) (lf 16577847527) (lf 1134992876326060048)) (node (node (lf 7822230220957683957892) (lf 10403037198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1614019) (lf 135805995245751) (lf 7084261378811794538524)) (node (node (lf 1035923583015338118) (lf 6493992581253686394892) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 130305886822541) (lf 3522847) (lf 8264961087021922041886)) (node (node (lf 4362477585) (lf 134153573433412) (lf 4362477585) (lf 4362477585)) (lf 1810587) (lf 1008895937198424092) (lf 7084369475098456277038))) (node (node (node (lf 81000834017446539126980612) (lf 8265096218100487585864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4094074925) (lf 15906726061) (lf 900814488306286608)) (node (node (lf 1515657) (lf 1507483) (lf 1515657) (lf 1515657)) (lf 8412634141899923931268) (lf 2072701) (lf 95667980976156)) (node (node (lf 1417261) (lf 6493920524759159963662) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 3391803) (lf 8265105202209998159902)) (node (node (lf 1387141674136125476) (lf 2015476) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 8389369885) (lf 864785697394393132) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 1106053) (lf 139649654702126) (lf 1106053) (lf 1106053)) (lf 101716973625493) (lf 16980353237) (lf 1008900885470511148)) (node (node (lf 918828892453707914) (lf 117661435084876) (lf 918828892453707914) (lf 918828892453707914)) (lf 8389107741) (lf 16980484301) (lf 1135001672419213328)) (node (node (lf 1302683) (lf 16845946950) (lf 1302683) (lf 1302683)) (lf 127008023060679) (lf 1139548160517701820) (lf 8264952078723155656732)) (node (node (lf 90671650296583557193433100) (lf 828753600431046670) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 46734814781461) (lf 3408193) (lf 7084333445201925619756))) (node (node (node (lf 4630618117) (lf 8265060178308352278580) (lf 4630618117) (lf 4630618117)) (lf 135802102669491) (lf 15101305041) (lf 918839888039215168)) (node (node (lf 44531361898505) (lf 139654889193596) (lf 44531361898505) (lf 44531361898505)) (lf 8523358271) (lf 16040960177) (lf 1135007169977434128)) (node (node (lf 12953313437) (lf 6493893499862860808200) (lf 12953313437) (lf 12953313437)) (lf 4899512329) (lf 3195139) (lf 8265060165114212745244)) (node (node (lf 61026184060943) (lf 129752439291926) (lf 61026184060943) (lf 61026184060943)) (lf 135804116164807) (lf 3449251) (lf 7527136367765052981292))) (node (node (node (lf 11208302727) (lf 9298167919530025418806) (lf 11208302727) (lf 11208302727)) (lf 12953526453) (lf 8929278100447367282850) (lf 15033983072)) (node (node (lf 46732801187861) (lf 747682759690207244) (lf 46732801187861) (lf 46732801187861)) (lf 17114325151) (lf 139104664576181) (lf 14227767312)) (node (node (lf 125905692565637) (lf 108860778528776) (lf 125905692565637) (lf 125905692565637)) (lf 44535388872717) (lf 3375389) (lf 8264916051025648255006)) (node (node (lf 8781505959233624260750) (lf 16375922726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 794697) (lf 1597456) (lf 138550008840236))) (node (node (node (lf 11476770955) (lf 8265096213702441074752) (lf 11476770955) (lf 11476770955)) (lf 2056383) (lf 15503777959) (lf 819741997224149008)) (node (node (lf 12282224791) (lf 11007123492) (lf 12282224791) (lf 12282224791)) (lf 97926090784102505085681668) (lf 1144050111280365782) (lf 6715389547731715719196)) (node (node (lf 3288653833) (lf 7674593209172499939340) (lf 3288653833) (lf 3288653833)) (lf 8707854107422429315212) (lf 3457325) (lf 9371810767442782191646)) (node (node (lf 105564995961004) (lf 13960151120) (lf 105564995961004) (lf 105564995961004)) (lf 1728715) (lf 810737553727979550) (lf 7822284274044454305838)))) (node (node (node (node (lf 1597573) (lf 9371909855430677545006) (lf 1597573) (lf 1597573)) (lf 6936804533563976614036) (lf 1826911) (lf 918841538044854318)) (node (node (lf 25840603766799) (lf 8265096220299510841420) (lf 25840603766799) (lf 25840603766799)) (lf 16980123837) (lf 130307497500845) (lf 11677319184)) (node (node (lf 10478020865789331144716) (lf 16846258284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1035945575462789314) (lf 1148555360443678942) (lf 8264961085922410414108)) (node (node (lf 95119232770189) (lf 7674638246268285353998) (lf 95119232770189) (lf 95119232770189)) (lf 134705007206597) (lf 3547567) (lf 7895990184446622285868))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 135801968418983) (lf 1925349) (lf 1135012670153392192)) (node (node (lf 44533509398541) (lf 9372081013107238862932) (lf 44533509398541) (lf 44533509398541)) (lf 4228243487) (lf 15973843120) (lf 954868679756480528)) (node (node (lf 1843357) (lf 90169080578056) (lf 1843357) (lf 1843357)) (lf 114912455614601) (lf 3178761) (lf 138548935098396)) (node (node (lf 91277957943850287122137102) (lf 7305703376888051138596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1108007568553951430) (lf 3539325) (lf 8265006130714777223212))) (node (node (node (lf 11208417415) (lf 8265042170506912530496) (lf 11208417415) (lf 11208417415)) (lf 516147) (lf 16443613413) (lf 1144052854756982908)) (node (node (lf 14295408787) (lf 1062934733606715404) (lf 14295408787) (lf 14295408787)) (lf 12953575601) (lf 1135041812513980628) (lf 17046683664)) (node (node (lf 1026919682161262724) (lf 16509894664) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 114912724082885) (lf 3490077) (lf 9297942726354516951070)) (node (node (lf 26941189365777) (lf 134152768061488) (lf 26941189365777) (lf 26941189365777)) (lf 778315) (lf 774708756574732316) (lf 9371900847131911159852))) (node (node (node (lf 7453250302387237781643) (lf 9372081002112122585152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400987) (lf 15906726059) (lf 954849988058529808)) (node (node (lf 118209782210711) (lf 101166211096614) (lf 118209782210711) (lf 118209782210711)) (lf 112713432342661) (lf 1144050110474928310) (lf 94568469331996)) (node (node (lf 90068884478223274941366282) (lf 1098975075497279500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53331750395921) (lf 3506479) (lf 8265060166213724373022)) (node (node (lf 12148170899) (lf 108864805060676) (lf 12148170899) (lf 12148170899)) (lf 9224371956932425629850) (lf 1008895937332641822) (lf 9371810776238875213870)))) (node (node (node (node (lf 1597575) (lf 8264961099116549947444) (lf 1597575) (lf 1597575)) (lf 9002857884217955877012) (lf 6376054815) (lf 1135002774548742190)) (node (node (lf 95667109314694) (lf 9371954907919625748556) (lf 95667109314694) (lf 95667109314694)) (lf 12684992669) (lf 1648378493627318318) (lf 1144009971319816208)) (node (node (lf 12684861581) (lf 2015387) (lf 12684861581) (lf 12684861581)) (lf 1035945575395639430) (lf 1040509) (lf 8265006121918684200988)) (node (node (lf 6936768500368374268044) (lf 1107982274886238222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1098999269653364932) (lf 3227975) (lf 7527082324569524437036))) (node (node (node (lf 13221601413) (lf 8265006136212335362102) (lf 13221601413) (lf 13221601413)) (lf 9076653869361651925158) (lf 1925351) (lf 13423108168)) (node (node (lf 10035389090457605750796) (lf 698136016694919176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953575599) (lf 16577896691) (lf 918844280247222288)) (node (node (lf 1351843) (lf 96766150443016) (lf 1351843) (lf 1351843)) (lf 110514207752328) (lf 3244301) (lf 9371909845535072895004)) (node (node (lf 96218744414351) (lf 114360215797796) (lf 96218744414351) (lf 96218744414351)) (lf 1108007568553853078) (lf 89620801110032) (lf 8265042159511796252716))) (node (node (node (lf 1122313) (lf 9298077853035035983936) (lf 1122313) (lf 1122313)) (lf 1564861) (lf 16443547813) (lf 900805692213133328)) (node (node (lf 12147925125) (lf 138001058480142) (lf 12147925125) (lf 12147925125)) (lf 869299194305118384) (lf 1135041811574325428) (lf 1144037459110920208)) (node (node (lf 6912663591) (lf 7674485122781442850828) (lf 6912663591) (lf 6912663591)) (lf 130306155323589) (lf 3440927) (lf 7084369466302363254814)) (node (node (lf 4362477613) (lf 1098987172541284400) (lf 4362477613) (lf 4362477613)) (lf 1810643) (lf 864780749122306076) (lf 9372080991117006307372))) (node (node (node (lf 42333143965709) (lf 123158724870216) (lf 42333143965709) (lf 42333143965709)) (lf 4362575925) (lf 68726792233005) (lf 810742494416699408)) (node (node (lf 1515671) (lf 11812429872) (lf 1515671) (lf 1515671)) (lf 125908377247941) (lf 2089211) (lf 9297933718055750565916)) (node (node (lf 11745452171) (lf 114358605185036) (lf 11745452171) (lf 11745452171)) (lf 15101206733) (lf 3359031) (lf 138549069316126)) (node (node (lf 8929043885775664726162) (lf 114362497499206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6241820749) (lf 878297596391964716) (lf 9298059828740921819182)))) (node (node (node (node (lf 1335443) (lf 8265006135112823734324) (lf 1335443) (lf 1335443)) (lf 11437260579116744491030) (lf 17114587351) (lf 1144013272338382900)) (node (node (lf 9346855575561) (lf 138552827412566) (lf 9346855575561) (lf 9346855575561)) (lf 1564735) (lf 16040911023) (lf 918834384642424848)) (node (node (lf 10551960982613777399830) (lf 7674476113383164837896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5436416071) (lf 8523620417) (lf 8265042150715703230492)) (node (node (lf 8707709974640019669132) (lf 6494001592850987663380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002017000365523092) (lf 3514795) (lf 9371756731943835041836))) (node (node (node (lf 1006706695) (lf 117659958689846) (lf 1006706695) (lf 1006706695)) (lf 9076653868811560468630) (lf 1990891) (lf 1008918477656555596)) (node (node (lf 14161191059) (lf 16845438984) (lf 14161191059) (lf 14161191059)) (lf 12819292319) (lf 16577880243) (lf 954875276826345488)) (node (node (lf 1351717) (lf 7305793433487435923464) (lf 1351717) (lf 1351717)) (lf 13758980235) (lf 3408145) (lf 6420241643651337650206)) (node (node (lf 8781505959783715651750) (lf 96768163708966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 794711) (lf 98966985670672) (lf 8265060173910305767468))) (node (node (node (lf 13490004101) (lf 123158187999296) (lf 13490004101) (lf 13490004101)) (lf 2056381) (lf 16040911047) (lf 1144000075715018768)) (node (node (lf 1237015) (lf 16845488142) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 140204310323415) (lf 7526983236581629083676)) (node (node (lf 1035927981061849222) (lf 828752500785184780) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707854109071898132676) (lf 3326251) (lf 105563719991326)) (node (node (lf 106114751783085) (lf 135253085061188) (lf 106114751783085) (lf 106114751783085)) (lf 1827027) (lf 1134996726765027356) (lf 100067235512366))) (node (node (node (lf 112710479093899) (lf 9298113886230101524552) (lf 112710479093899) (lf 112710479093899)) (lf 4094074909) (lf 130307900154029) (lf 918828887084204048)) (node (node (lf 101165137297544) (lf 2056376) (lf 101165137297544) (lf 101165137297544)) (lf 8412670170696942895236) (lf 14020088513050138345532) (lf 8264925057125391384604)) (node (node (lf 26941055082509) (lf 6125057700878335901710) (lf 26941055082509) (lf 26941055082509)) (lf 16309199059) (lf 3440955) (lf 9371909846634584522782)) (node (lf 1387141674136125460) (lf 15101305045) (lf 918828892922937388) (lf 116559910174766))))) (node (node (node (node (node (lf 1138821) (lf 7896161322331974303790) (lf 1138821) (lf 1138821)) (lf 134702591025317) (lf 14832803997) (lf 1135001675037114412)) (node (node (lf 918828892453707908) (lf 123158993305676) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953559221) (lf 16980484269) (lf 1144008871808172048)) (node (node (lf 1269907) (lf 13959913552) (lf 1269907) (lf 1269907)) (lf 118210990497927) (lf 9335178535360133824700) (lf 9297969746852769595420)) (node (node (lf 90673421184014633310388236) (lf 91268994875406) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 5704818709) (lf 3440961) (lf 7379481350381815316524))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 135802505339063) (lf 123709958095056) (lf 12886237248)) (node (node (lf 44533509398543) (lf 8265105231896812109908) (lf 44533509398543) (lf 44533509398543)) (lf 4228309039) (lf 16040730801) (lf 1144014369366392848)) (node (node (lf 1581215) (lf 7674485120582419595272) (lf 1581215) (lf 1581215)) (lf 5436416009) (lf 3219847) (lf 9371864809538799108124)) (node (node (lf 61026049777679) (lf 6494001601647080685604) (lf 61026049777679) (lf 61026049777679)) (lf 118211661586583) (lf 3187075) (lf 105564659515436))) (node (node (node (lf 13355786375) (lf 9371954895824997842998) (lf 13355786375) (lf 13355786375)) (lf 105565532897460) (lf 1876069) (lf 16912769148)) (node (node (lf 10182981059645083369476) (lf 101165472776204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1581121) (lf 139104664461525) (lf 14362001424)) (node (node (lf 810742502000967812) (lf 114358336749576) (lf 810742502000967812) (lf 810742502000967812)) (lf 59928820162573) (lf 3391773) (lf 9371720695450234617886)) (node (node (lf 1450033) (lf 882806693846089776) (lf 1450033) (lf 1450033)) (lf 1549291054145634376) (lf 123156241842192) (lf 139649520484396))) (node (node (node (lf 13624254603) (lf 9298113881832055013440) (lf 13624254603) (lf 13624254603)) (lf 1466539) (lf 7449960491) (lf 864777994168942608)) (node (node (lf 14429708439) (lf 16845668388) (lf 14429708439) (lf 14429708439)) (lf 97926681079912863791333380) (lf 1144050111280365750) (lf 7084324429206577840156)) (node (node (lf 3288637449) (lf 828759097855049740) (lf 3288637449) (lf 3288637449)) (lf 8707854109071898083468) (lf 3506477) (lf 7527172388865490616350)) (node (node (lf 1466419) (lf 15839199340) (lf 1466419) (lf 1466419)) (lf 2056403) (lf 819744752982736926) (lf 7896071250339426730030)))) (node (node (node (node (lf 1138823) (lf 9298167915131978907694) (lf 1138823) (lf 1138823)) (lf 9002857885867424759972) (lf 6510338135) (lf 11678277678)) (node (node (lf 9961448974183116652550) (lf 9371900864724097204300) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12685058221) (lf 139104127393965) (lf 954858784151683088)) (node (node (lf 10478164998020038606868) (lf 15973179502) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 963880284776317062) (lf 1148555360443678910) (lf 7527136358968959959068)) (node (node (lf 130304007577765) (lf 96766553096206) (lf 130304007577765) (lf 130304007577765)) (lf 121510330671253) (lf 3195205) (lf 8264925065921484406828))) (node (node (node (lf 13221568645) (lf 9298167918430513791028) (lf 13221568645) (lf 13221568645)) (lf 135802505322663) (lf 1990885) (lf 1144019869408149568)) (node (node (lf 44533509398537) (lf 9298167937122211463254) (lf 44533509398537) (lf 44533509398537)) (lf 8523341871) (lf 130857723101360) (lf 1008911876090232848)) (node (node (lf 1843393) (lf 6494001586253917896712) (lf 1843393) (lf 1843393)) (lf 114912455598217) (lf 3211529) (lf 139648446742556)) (node (node (lf 97318524510375) (lf 96768029491236) (lf 97318524510375) (lf 97318524510375)) (lf 999917328870719638) (lf 3359103) (lf 9298023798844391161900))) (node (node (node (lf 13355901063) (lf 112163071557696) (lf 13355901063) (lf 13355901063)) (lf 516139) (lf 15906676933) (lf 711654505045000208)) (node (node (lf 10537312389) (lf 1071933685383413772) (lf 10537312389) (lf 10537312389)) (lf 12953559225) (lf 1135041812513980596) (lf 1008922871206674448)) (node (node (lf 8412526040113556504708) (lf 6124958620587021942796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130305886871749) (lf 3522845) (lf 98966650126366)) (node (node (lf 4362477615) (lf 135252279689264) (lf 4362477615) (lf 4362477615)) (lf 1007711) (lf 878296495806578716) (lf 9371909854331165917228))) (node (node (node (lf 1155085) (lf 8265060189303468556360) (lf 1155085) (lf 1155085)) (lf 2056363) (lf 16040943819) (lf 1008893184392282128)) (node (node (lf 1237141) (lf 11141341222) (lf 1237141) (lf 1237141)) (lf 125908377215173) (lf 1024123) (lf 7822194192156302082076)) (node (node (lf 11745468587) (lf 12349177868) (lf 11745468587) (lf 11745468587)) (lf 53331750363153) (lf 3391797) (lf 116558836432926)) (node (node (lf 16308936883) (lf 114362363281476) (lf 16308936883) (lf 16308936883)) (lf 1810525) (lf 1134996726899245086) (lf 7527172397661583638574)))) (node (node (node (node (lf 1204363) (lf 9297978767246163886132) (lf 1204363) (lf 1204363)) (lf 9002857885867424645268) (lf 8523603999) (lf 1135014320159031342)) (node (node (lf 95668115988618) (lf 9372081008709192351820) (lf 95668115988618) (lf 95668115988618)) (lf 16980091053) (lf 17114718443) (lf 12080021520)) (node (node (lf 8117414155484147122316) (lf 2056438) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1646665) (lf 8523849825) (lf 9298023790048298139676)) (node (node (lf 8707709976289488486564) (lf 12349194254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 990909030104334484) (lf 3457357) (lf 98967589650476))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 9076653869361651925142) (lf 1990887) (lf 13423370312)) (node (node (lf 10035389090457605750792) (lf 101165472743432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12953575583) (lf 16443662547) (lf 1008916274136809488)) (node (node (lf 1368227) (lf 1098975075228844040) (lf 1368227) (lf 1368227)) (lf 114362699792520) (lf 3211535) (lf 9298167905236374257692)) (node (node (lf 105015105872015) (lf 129753378816036) (lf 105015105872015) (lf 105015105872015)) (lf 6510272597) (lf 94568939094032) (lf 112161729380396))) (node (node (node (lf 4899086345) (lf 9371864829330008408128) (lf 4899086345) (lf 4899086345)) (lf 1548467) (lf 15369543845) (lf 10469212176)) (node (node (lf 14295408773) (lf 882790748645785614) (lf 14295408773) (lf 14295408773)) (lf 565315) (lf 140204310421719) (lf 1144052852273938448)) (node (node (lf 819750800901554310) (lf 6493920523659648335884) (lf 819750800901554310) (lf 819750800901554310)) (lf 114912724033677) (lf 3473695) (lf 100066161770526)) (node (node (lf 3288702993) (lf 1098992670099505200) (lf 3288702993) (lf 3288702993)) (lf 1810635) (lf 918823944650850332) (lf 98967723868206))) (node (node (node (lf 42334217707533) (lf 138551887888456) (lf 42334217707533) (lf 42334217707533)) (lf 4362575917) (lf 16980484331) (lf 819749693805658128)) (node (node (lf 1220745) (lf 16845766704) (lf 1220745) (lf 1220745)) (lf 8412670172896167502018) (lf 2056435) (lf 9371720694350722990108)) (node (node (lf 15772016811) (lf 16375709708) (lf 15772016811) (lf 15772016811)) (lf 15101206729) (lf 3424567) (lf 139648580960286)) (node (node (lf 1482805) (lf 129755660517446) (lf 1482805) (lf 1482805)) (lf 6241820701) (lf 810742501865848876) (lf 112161863598126)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527172400960118521908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1396149973036711974) (lf 14967038111) (lf 13087719478)) (node (node (lf 26939175854093) (lf 139652339056726) (lf 26939175854093) (lf 26939175854093)) (lf 4362592311) (lf 17114718383) (lf 12214255632)) (node (node (lf 10551960982613777399822) (lf 76974940848136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535120453641) (lf 1024097) (lf 112160655638556)) (node (node (lf 8707709976289488437388) (lf 12349243412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269653250196) (lf 3342703) (lf 7527091331768779194412))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 106115288719541) (lf 1925283) (lf 1008918479804039244)) (node (node (lf 7748434236364146507923) (lf 698136016963354636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325175) (lf 16309182643) (lf 1008918473160097808)) (node (node (lf 3557138469) (lf 7674728314962298044424) (lf 3557138469) (lf 3557138469)) (lf 1053954476615417994) (lf 3457297) (lf 7084324430306089467934)) (node (node (lf 8781442908838841073806) (lf 12349390886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 712777) (lf 105564055535632) (lf 9371864818334892130348))) (node (node (node (lf 109960357789828) (lf 138551351017536) (lf 109960357789828) (lf 109960357789828)) (lf 1564851) (lf 16040911015) (lf 774706000279355408)) (node (node (lf 47832447049751) (lf 10403086356) (lf 47832447049751) (lf 47832447049751)) (lf 1663171) (lf 140204310323383) (lf 86871887822876)) (node (node (lf 8486322024707295297670) (lf 90169349013516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8117504253868195217548) (lf 3375405) (lf 7822284265248361283614)) (node (node (lf 11879702701) (lf 13289062470) (lf 11879702701) (lf 11879702701)) (lf 1827019) (lf 1144003926019784732) (lf 8264961095818015064110))) (node (node (node (lf 774704907278172292) (lf 9298167929425630068808) (lf 774704907278172292) (lf 774704907278172292)) (lf 8389107765) (lf 16980484325) (lf 11543085072)) (node (node (lf 237595) (lf 138004682702958) (lf 237595) (lf 237595)) (lf 8412670172895966150788) (lf 1139548161054703836) (lf 7084360458003596869660)) (node (node (lf 59926672416805) (lf 6493992582353198022670) (lf 59926672416805) (lf 59926672416805)) (lf 14295916691) (lf 3506491) (lf 9298167906335885885470)) (node (lf 101716973740197) (lf 15101305037) (lf 918841537910636588) (lf 117659421818926))))) (node (node (node (node (node (lf 1204357) (lf 8265096203806836424750) (lf 1204357) (lf 1204357)) (lf 134702859460773) (lf 16980353229) (lf 1144008874291871788)) (node (node (lf 1171471) (lf 138552156323916) (lf 1171471) (lf 1171471)) (lf 12953559213) (lf 15906480301) (lf 864786790262095888)) (node (node (lf 1269899) (lf 138005085552720) (lf 1269899) (lf 1269899)) (lf 127007083520135) (lf 2089087) (lf 9371756723147742019612)) (node (node (lf 90673421238059478307651596) (lf 828759097989267470) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 134704470319301) (lf 3473729) (lf 7527055302971760164908))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 101717107859607) (lf 843811) (lf 13087801408)) (node (node (lf 26939175837705) (lf 9298167936022699835476) (lf 26939175837705) (lf 26939175837705)) (lf 4228309023) (lf 15906513073) (lf 918839882200645648)) (node (node (lf 1843359) (lf 78074452492296) (lf 1843359) (lf 1843359)) (lf 114912455614661) (lf 3482023) (lf 117658213859356)) (node (node (lf 91276186993368266130636814) (lf 91270471270436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 135804116164759) (lf 3219847) (lf 7822284272944942678060))) (node (node (node (lf 11208351879) (lf 9372080996614564446262) (lf 11208351879) (lf 11208351879)) (lf 499763) (lf 7315693637) (lf 17047249022)) (node (node (lf 10537312403) (lf 936833944040112140) (lf 10537312403) (lf 10537312403)) (lf 1441187619047702576) (lf 139104664461493) (lf 15033171984)) (node (node (lf 1026919682631049378) (lf 129751499767816) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 59928551661581) (lf 3440925) (lf 7084333437505344225310)) (node (node (lf 3288719405) (lf 12349472816) (lf 3288719405) (lf 3288719405)) (lf 778333) (lf 139648916504592) (lf 7896161321232462676012))) (node (node (node (lf 11476787339) (lf 9298167925027583557696) (lf 11476787339) (lf 11476787339)) (lf 1466523) (lf 16040960235) (lf 918821190502694928)) (node (node (lf 14429642887) (lf 1062939682415673380) (lf 14429642887) (lf 14429642887)) (lf 97926681115941660810297348) (lf 1144050111280234678) (lf 7379472334386467536924)) (node (node (lf 1400875) (lf 7674638245168773726220) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 3359023) (lf 8265042151815214858270)) (node (node (lf 3691421747) (lf 1999032) (lf 3691421747) (lf 3691421747)) (lf 1728667) (lf 10940039198) (lf 8265006131814288850990)))) (node (node (node (node (lf 1204359) (lf 9371954891426951331886) (lf 1204359) (lf 1204359)) (lf 9002857885867424759956) (lf 8523620447) (lf 13087653934)) (node (node (lf 783713206178758790) (lf 9371909871923351961676) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685058205) (lf 9298226494919463764140) (lf 1008901980485435408)) (node (node (lf 10478164998020038606860) (lf 1999003) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1035937878814244998) (lf 1148555360443547838) (lf 105563585773596)) (node (node (lf 130304007577741) (lf 8707655914397899292686) (lf 130304007577741) (lf 130304007577741)) (lf 134705007206549) (lf 3227973) (lf 9371729710346070769708))) (node (node (node (lf 10000375941) (lf 9371954894725486215220) (lf 10000375941) (lf 10000375941)) (lf 135801968320663) (lf 1876163) (lf 918844280247222307)) (node (node (lf 10035244958226898321416) (lf 9372081019704308629600) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 8523341855) (lf 15973613744) (lf 1135012667535654928)) (node (node (lf 123158188507292) (lf 91268592222216) (lf 123158188507292) (lf 123158188507292)) (lf 114362699792580) (lf 3227913) (lf 7896161312436369653788)) (node (node (lf 105015240155303) (lf 12349374500) (lf 105015240155303) (lf 105015240155303)) (lf 1108007568553951382) (lf 3383707) (lf 9371810775139363586092))) (node (node (node (lf 13356032135) (lf 7822338327135587500096) (lf 13356032135) (lf 13356032135)) (lf 417835) (lf 15906676901) (lf 783712100156669968)) (node (node (lf 12147990677) (lf 698139315632504846) (lf 12147990677) (lf 12147990677)) (lf 12953559217) (lf 1135041812513849524) (lf 1144030862041055248)) (node (node (lf 1368103) (lf 6493893502061884063756) (lf 1368103) (lf 1368103)) (lf 112713566560397) (lf 3359007) (lf 8264952079822667284510)) (node (node (lf 3288719377) (lf 107763951239216) (lf 3288719377) (lf 3288719377)) (lf 104576584825608356753915930) (lf 783715955829489692) (lf 9298167914032467279916))) (node (node (node (lf 24740957888523) (lf 9298077857433082495048) (lf 24740957888523) (lf 24740957888523)) (lf 9224227824150015983770) (lf 9224444023324234301610) (lf 1134993975837704208)) (node (node (lf 10134659209) (lf 16845684774) (lf 10134659209) (lf 10134659209)) (lf 117111478853765) (lf 1040507) (lf 7895981168451274506268)) (node (node (lf 11611234443) (lf 1062950676525318156) (lf 11611234443) (lf 11611234443)) (lf 123709085556937) (lf 3424565) (lf 117658348077086)) (node (node (lf 12282388627) (lf 8707800059272789360708) (lf 12282388627) (lf 12282388627)) (lf 6510321741) (lf 1144003926154002462) (lf 7822320302841473335342)))) (node (node (node (node (lf 1335435) (lf 7527136372163099492404) (lf 1335435) (lf 1335435)) (lf 1499191) (lf 15101321431) (lf 1144009973803499566)) (node (node (lf 95668115988614) (lf 123159530176596) (lf 95668115988614) (lf 95668115988614)) (lf 16980091037) (lf 16040943791) (lf 1008905279020367888)) (node (node (lf 1302559) (lf 5239505895649074839560) (lf 1302559) (lf 1302559)) (lf 4899528773) (lf 1040481) (lf 7527172387765978988572)) (node (node (lf 8707655931444491223180) (lf 135252279410702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1098999269653364884) (lf 3211609) (lf 8264952087519248678956))) (node (node (node (lf 13221666949) (lf 112162400469046) (lf 13221666949) (lf 13221666949)) (lf 9076626847213796245654) (lf 1892547) (lf 1144024267454660680)) (node (node (lf 10035389090457605734408) (lf 936833943771676680) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 17114341567) (lf 16443662515) (lf 1135017065582231568)) (node (node (lf 1400995) (lf 12349145096) (lf 1400995) (lf 1400995)) (lf 114362699776136) (lf 3244303) (lf 9371954881531346681884)) (node (node (lf 131403384938639) (lf 16375906340) (lf 131403384938639) (lf 131403384938639)) (lf 712789) (lf 107213926793232) (lf 7822338316140471222316))) (node (node (node (lf 9740205138888510980100) (lf 116561118134336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1548459) (lf 7449927751) (lf 1008892084880637968)) (node (node (lf 14295670933) (lf 936833944174329870) (lf 14295670933) (lf 14295670933)) (lf 581699) (lf 140204310421687) (lf 6346391615862070296604)) (node (node (lf 1035927981531652258) (lf 6125057699778824273932) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 130306960629957) (lf 3490079) (lf 7896026205547059920926)) (node (node (lf 35737416605713) (lf 13154844740) (lf 35737416605713) (lf 35737416605713)) (lf 2056413) (lf 10940022812) (lf 8264952088618760306734))) (node (node (node (lf 42334217805837) (lf 139651399532616) (lf 42334217805837) (lf 42334217805837)) (lf 4362575901) (lf 15906726093) (lf 864785690750451728)) (node (node (lf 1515669) (lf 138002669437008) (lf 1515669) (lf 1515669)) (lf 7822338331541218279556) (lf 2056427) (lf 7084333436405832597532)) (node (node (lf 8633859947400709554314) (lf 16509927436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 123159329734856) (lf 3359035) (lf 7896161313535881281566)) (node (node (lf 29140480991253) (lf 16510713964) (lf 29140480991253) (lf 29140480991253)) (lf 6241755165) (lf 819749701120606252) (lf 8265060175009817395246)))) (node (node (node (node (lf 872488965) (lf 8265042163909842763828) (lf 872488965) (lf 872488965)) (lf 1396149973036711958) (lf 17114587295) (lf 1008906383028650038)) (node (node (lf 44531361898509) (lf 138553498501216) (lf 44531361898509) (lf 44531361898509)) (lf 4362592303) (lf 1144045712696983726) (lf 954863182198259728)) (node (node (lf 8191210140077751713934) (lf 6051171642093026263048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4899528713) (lf 1024065) (lf 7822338307344378200092)) (node (node (lf 1433647) (lf 6493992586751244533782) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3482023) (lf 100067101294636))) (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 12416639157) (lf 1990851) (lf 1144026466477916236)) (node (node (lf 1220629) (lf 639588121155059724) (lf 1220629) (lf 1220629)) (lf 12819226783) (lf 9224480056519836713138) (lf 1135019264605519888)) (node (node (lf 99517413499013) (lf 107761266884616) (lf 99517413499013) (lf 99517413499013)) (lf 1679437) (lf 3490065) (lf 7527046288075924013086)) (node (node (lf 8781505959783715651726) (lf 135252279607334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 794709) (lf 112161125400592) (lf 117659287601196))) (node (node (node (lf 1006739467) (lf 139650862661696) (lf 1006739467) (lf 1006739467)) (lf 1564843) (lf 16577781959) (lf 783713199668314128)) (node (node (lf 12282159251) (lf 10403102742) (lf 12282159251) (lf 12282159251)) (lf 1728707) (lf 140204310192311) (lf 8264852999531353325596)) (node (node (lf 3288653861) (lf 6494001588452941152268) (lf 3288653861) (lf 3288653861)) (lf 8707800064226900869260) (lf 3391789) (lf 8265006123018195828766)) (node (node (lf 12953460911) (lf 134153707651142) (lf 12953460911) (lf 12953460911)) (lf 2056415) (lf 774708756708950046) (lf 9297978763947629002798))) (node (node (node (lf 918820095354028164) (lf 9371954905720602493000) (lf 918820095354028164) (lf 918820095354028164)) (lf 4094009373) (lf 15906676941) (lf 954857684640038928)) (node (node (lf 253979) (lf 13154607172) (lf 253979) (lf 253979)) (lf 1630279) (lf 1139548161054703804) (lf 7527082315773431414812)) (node (node (lf 59926672416781) (lf 828752500919402510) (lf 59926672416781) (lf 59926672416781)) (lf 16309215443) (lf 3350935) (lf 9371954882630858309662)) (node (lf 134702591025331) (lf 16980386013) (lf 11544059948) (lf 123156980039726))))))
set_option maxRecDepth 524288 in
private def p16823 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5124b7c07708e625ba529c0750116072c08e8a53157714f42aa4ab98586107c2874ab780922a0a103c00500ce081c0a541b7808e06da17dc45505f52ad6001814a9567000c0a44ab1806a114c104814a955f00cc17b4aad88aa00e417e4aab80ca0b72554c43b08561342553c20502950bee01c82fa8b5300dc2d4457d806615f2552c203029514ae06b820e88af118c0ac403b8076115c29580569547114c0a54aa187a20eba54fc45502952a7622a81488b2b0b440f14365805605121afc35f07aa0d920dbc1b70b292a3615882d2807f00fc22b81a315191ff623081588a67022c3fe439183e229520bac17508850b961c882fc8047111c02f802302fe01e429982e495370af41374a9987fe13f254bc45b062529ce1fd839494af0b4c12a82308477094c11d4a4d87b610924fec1ef017916be1ca83e306b916a61c880968b4f107c08f45a3883210922cfc44d05f116661ed83968b2b11740ac458b857a29322bfc27f13f915f616c8a9684730b6411c44fb89e2295a086c0fd0219046607f8118823b03fc08e42e389da13ea087c0fd021d042e07e810a85ab0b54171411b81fe046a284c4ef0a1115662c585588a9b162c2a6416b8afe05aa2bdc59f0b2914f62cf853c8adf168c2b7455b8b52156a2b9c5af0ae514c62d38530879f16641e742518afa09422bcc57b04a1156e2bc825082d7156c0b54457807e115a10ac2db0429298e0998a7294ab13d453145118832144251fc10314a90b7616e8a3e8a0713c4281452385b2148a519c2d9146528f60258a3c8367011c0d940bd820a02f225fc4f5097d05de09b81768a1713cc285450f89e6143a0acc13502b1055e09a8156867b0b7419e4115820204520a6c1330299052e099814a828f04cc0a34149826605220aac13502a90bde16c82f685fb0b6417e446f89ee11ba280c4f10a0113fe27884fe89fb13c427e431185b60c420f9c13903e505160998144823f040c08f450589e2141217cc2d905f10bd616c82f481ab012c06a4a4f857a293a042c4f301090576027815c835f0b640d74a9786aa0be20cec3790755065e0cb825703392a560228a3095270114541c45b1461281e2268a828b370ae4503454b8a9609442cd857c81ab04d411780d4952304d4114846102ad29fe09a8a7e9437045c097438d8a8a0b1a05dc0bb07d50e261c6838885cf0b541734227826a089c50d4a8180920c4a53fc46114fd0ea61d48a8094f329e409745778b5e15dc12840c581720e1401280c4951f12cc271439d826a286a1ccc39907a60e7217dc2d905f52a3604685370b252a2e1f183dd07552a26013805c95070b640198a82950f12ec1374a85886e10e400e4a8386b20be2540c3a307d5115e22b8300845b12dc137422b845608b4137415b826a056a296c52d00ad29fe114815a8b2314fc2a8458d8b22163253ec03701f50ece21d849e87630ec41ed83b2944f013c51345a186f20eba11cc4b308a2110a04bc2d9012d08de11b825d047114de2d08536861f12cc274430b85b60c2a10ac049061d084610a82550421286e0278a1a94f7039420e83ae94f30344202839694ef0f5c1e882bd0a1d134e09980310289133e269842d099d144612d82530a21158e2cf856294eb05a40d44a7388aa05321c4c38907d50186030807c94e312cc2664225896611442664223844a088c1374a6f857208c2536c441003929ae030808e89d7018404044e789ce10d42754a478566291a534c09302de01840cd4a6785b20fec1fe82fc8aeb168c2ba4a6580c201fa531c37b097d2986030809094bf04dc0b7801c94bb0044221430185ae0c0252dc13508ba110a2d2c25907d516462d3852c8a5716442d2852a9473003c51c4a5982da06e2172c2d505c912d627a84b507d5295e264850094ab039420e811e810b107c16185108107020c002808494a70dac0594a5188020ba41ae4a4f89e6106c26f850e949b143411481c094970dc42584a49898a13042214a4782da076c0df4a4589e60adc2884503880e140a521c4f10a02140c259844b088529060ef84aa8a4b04cc0158453040a052a291c03705ed000600085250a4528fe236833c947b04d4113815a94770af4286438b852e04ba1c3c38707160faa0d9c0670366023a51cc015012128de16c81330072007251ac37907d5081e100820704dd28ce226835705f915062d38540835f115401c82f880d7041c03541ad835e06b4137430d85b60c32518c2db061d289e16d8a26945f077c51647d38a3a1f4a516c2b305a528ae20d8a2989e61442513c463061d0356230815a8197032c06a801c944b05b40df458f88020e52189c2db0625057609a846302b914ce2c785a10a65288e25984ca94430ffc1488a1f89e2140a50ec5a70b19286e231815a8abf16a42af4a19850e282a50bc56f0b46151a286c4f30a19285608181070121284e0b681ba942310a42724a0f88b21392506c137027209ba505c16d0331282612b81ba940b0a7450245278a4e14f405945458b0614fe2d485448a5314a429f456d8b5215b216fc2dd05be0faa140c28107f227f2503c1e902da0a341374a0583ce087a04bc45105f5025604a800d012d15a62cf85688acf16bc2b34a0386f20e5a500c5810a9f16bc2a745578b36155a2d6c5af0b5927fe294854a93fb03f4038810f13f702cc2a285a90a75) (q (ReplayFast.packedGroup 6 0x238c16b803d0142113c0c780231192004c001801f00be296c0a58149040608140bc88dd097e02e4548819f011a14d429b85310002164c2978079084e0c0402b833f11fe0c540d7418f806206420c6c26b04c22a445698a7e807700e42e64021921223e4010844f031a051c48740218b9e22e42e785fd0c2a000c02388d90042026c0c788c88043173c2fe8615009e240418f804711b2238c010803b0946243230ac8f90b9e17f453f89128c17182c45a418f8202041c0c745fd8bfa22e2305c8eb02c223822fec8ed02c2238a0c7c18f00f9064622781910291173e07c88f88b9b0634576459f88a62a9a2c6c5cf00e217c2296c26b04b20404083807f010600c40ca430186320c02013c02700fd05f620a811c82f705f4253817a88af068c35685190da5068e28b85210d6105f608181a304d609840be8023008e06ec04a443f87c2098451441a382f6129c011800304d605f413081bf02020f641f38103025e0dd41b980f901ee167c45c839511e6236448688ff11ba068c1c283230fdd0d7602784568687160c16343318ac6161a193c3270662026c04f88b6866322c405188c6864f22cc45e80a911ad0b5608081a1820604ba0bec4a102f704041f083d90206109409740c191da058c479406f84860b4a020c8f3008201bc04e80a1116101be02088f3004601bc45888bd008e058c461406f91e6029c45c804191e6008c02080f9118a0274468403f88620072011c03f004601ba01fc03f11e6030450a890d11e609ac13081bf11b2068c464803f11e609ac12c815902fa00ac0c988e302f61e22060c5fd11f21494487406f920a01bc1f483d9007e04d4060835d11e6232405588ff06861ae2060c105020e0b64016801c81331acc32980770cf101be03785fd11e501be01f88f304d604141308107026600ac00e8a150372183c47681a111b100fe479803f01320fa4082810107b2041c46488b9120a240400f843f063a0b5c01e83270b1a05ec4718133146e0d7419888ff0e2e18bc318806f003a00d446e852d143a000406082d48b1b232445c8905120210fc193803d063a007c1f4810502020f64083816511c604cc51b835d066223fc38b87b10c62007401a813f11ba207406180570b1a0b52193c105020e0d0c47f8a3706c1089e449851910a100fe01f8099917223cc1f083e702c6182c47688f908c6089c193403f804609ac13089010b9a22e4011890d11e623240838103063e00fc04c88d880471284011460b82c623b453f88f88bff01dc33845b78876123a21fc0ad014e231a01fc05f013a00fa1a2c2d905b60cca193c3af062505fe0828107087e29b20bec105020e2a12011c02311e500a633c86e700e61ec2011c90902fa0964135819907d20f641f388c9004600b4015802906c60e5447f817f068e1edc33d8327013a2854467432782021ba412c826701861e4c07c820a80f3017c04e8078804722e446485b702fa09641358199068a0c9c0118a1511b1008e01188ff00720d860b288e28047029c18c8022864f240405383e907b2116c5188315064e0d8c1b08a1502fe17fc46a4361814e008c47f434586c20d144824361814e05fc12c826b03320fa41ec83610cf5008e1a380228bff0d1c33d45b784d609842db85cd942a06fa2dbc5cd11c616dc0b288b88b6f23241ec83e902fa00b41b1825904d606642e685b7005a17fc1a388fe8bff1e1c0e7867a8b9b0f641f48107020a28dc1b1825904d60664464817f11fe0d1c3da45b78b6e2c6446545b782f605fc473417d91e6173412c826b033216dc08281070bfe05f40bf88c1026600740bf8107020a05f44608a3707b20fa41b188c304d6098450a81b9117a18540d084730c151856461826b04b209841ec81b9117a068450f86148bff09641358199020a041c30085ff003917f6471815f11d9173612c826b033216dc082810711e2173400e81330bf9173612c826b033216dc47885cd0bfb057c47345cd885e05222dbc3e9020a0f640838135003a0b6421783630b6e232c2e6814911cd1736080817b163916de1ec83e905b20d8c58d817d0bfa2324080817d0b9a01cc0be85b6963710bc0808b1b02fe2c762fe85cd00e616da58dc14911812c660be88c089f7100c14884fa828f08140a3447f80ee043a23bc47708fe110a58bc44d08960e4a2c2c5750b092c5627b8b1388da0faa588c137026a06e2175c37105d60cda587c37907292c3623e847508852c2e26184c708852c2621a842909a109261f88b0683130f8c1ee83ae830b06241248184960f09fc038810e960b11a419e4b03852e1402570c40915c1070613a81c9160506f60e0825f03792c0e0b481869603127457e4af189be2bc257fc0d107292bf61608a2895f7145c28e888095f311840ab40c7818e0e0405e4af78516287a57ac3d3075d2bce023815495e303a411a4aef88362912576c44f02912bae227814695d3155c2b54ae7849e07e2572c1e703f12b8e229844f0a092b8614b8a1e88f3120423c844295b30a5456c4adf87ba0d8256ec3ff0a012b6e2ba855295b30ffc5664ad788a20be256ac45d02ad2b4e02381be937705844dd4ad18326113c0a54acf86f20eb210ec15104392b362428a1e9597117c1854ac986f20e4a563c1e70aed2b1622f8a949587114c0a34ac1867a0faa55fc397072600dc2cf4abd806a) (ReplayFast.packedGroup 6 0xac415a829b04be04a410c88b507e502264c98897056a0ac414d825f03fe0a3404487dd0eb2211446085510a7e04a43858283084e0d844784089912e0ad44c98089132a0a6c12f81ff051a04a40988219901e1d2447681538a86153c5004131839e23aa044c993112e0ad414d825f03fe0a340a88153101e1d24094841501fe13b40bc86fb11da0a0c2a189ff0a9e16b40be811b01120864284825108ca124c098859c91db1bec141842711da0d860368360932b225c15a809493270b2c44b43e187ce0f841d6493183d208c244bc8971247232c0ff48978486225a475c8b5130116ae0a8808b11d50b8e2d582e2807b00f40c948978662216c44b828d05a502a6491894f0152262a496c8b5132d027e4918919013e24c2489c92d1302026c4af4107820e023a475c0951301225e0f084ea8b2b118447544eb8662216a1e7c491145107fe198886704860cc4433828d03fe0ac41a0c1e105a507fe1a0877d0662219c14683cf05a60acc40681ff01160fce0e78912879f0cc40f0886687072b5457c850c86830cc4092886686630b14023415d95f205740aa804b07610a3e460877c80f302fc03c41ff94ba210a0e0c4ef108220e43ac83f307060d0420a83ce831f0a44536407980da042a023c51900f207a4023823f019e0a3c105851f113e102408a818f15c101e628f8079113e13ec450849d15fa106c44b83b7113101e602380cf051e147c44f8409022a04844fd85a514da2b8423888d500da231c0e087ff09d607fc19880f90b2a08140458993152201e2198c18f041507063a487430b260cc40e041ff83fe025445a899493f7227c378c48515c11b9e2a7808b079b04641e6811c891b0b7c52141ad817e035c086810b07ea01c43e441a1871a0c02033c07313f5011e28f80670dce07a411f804703422a1445787370fa20a44536807103ae020c0978103091a06b44b2459b80aa02ba0dbc25f0335019e27984f1115d011e37381e903b2011c0db84f1052229b40338737101e1f444498277053e1732033c12f057a040c071808504de0b5c24a8066836f147c37388af025e07a4071848d010a06dc16b40478dce07a4146804709e2121427f84c3098e1bc2023c28d0a3e1b9c0f48047115d06860d0859a8de304bc08180e3091a0aec137823508c205c400f81588dcf20f4378851f053a1b9c44f829114da2a1439b87d1112609dc0eb85cc950b14d409746e7853a0a3446787370dce09dc29f8583118b076416346f183b2231c28f88c50de2227c14884fb14da2a12378c2c70b2609dc3784a858b0614fc39482770e620c0429b87ba94db120c28148c5918e147c14688c50e6e1b9c13b838c918b147c09784f3051a040c16180851572283424a8499113e121427f84c3098e2312531c27706011b9e4578737090a140c13b86e694bb05444064a5b944e0ec2529c3d307c60d8a51bc0f105ae04ba467c1dd02da0b0424e88cf05c928561e88ade941313dc0b8826e823303fc2a78567023215da500c8b502f9230620a88c093731f4433d8736930b1b7c04586fa8a4f149c2aa49278f262262490c7430cf61b7a480c78d0cf61bea479c9010f4115ce2b9856702a223ca48fc2ab023908860d3824f0441244e4c38af313711e4e04582ab0f25011e09782bd09e6040c24680e304de0b5c0b780470125243e0e0890d8ac61522482c3711559240633d870a91e7087412781a691e31c2c180883891db1bec18087f6918b13a44628a3e89d729ac00184ea91d7011c0ac48e78996083a467ca1308c2233a471c2e906bd238614f82a10e91237e0a889b882eb099412b826b02e923760f684be8233069c10c81188fdf13743f748d9903a000c01683130669233e0dd88cf037d05d6506817504dd235e150829d0eb123560e881d70f19231e14f88c6919f011c0ad48cb8a3e216a463c29d0fb9231600f84430032024a461c2c114492306045811c8e631cc4180888a916f10b421484e883fb0a340fe48b5916a1ffa0a0c141032d22d604587709167280416348b180660bf225cc4b90885207619b832f008a0c4a021c04302a90d6e174835a80cf019c0bb41fd832a07f413747ef89ae110a3c9c41302391e1e2c082c68dd30374209811a8dcf0c04449467b87f22c1a1ccc2e90731194e0d485670b01125e0b68194840f125c24d8442820f041c10346318556294a1a5c407069514be159852e8c5f0af4578416b86f22bfa098c13102d511fe13f847e884f0a0c213414788a6051a060c4510181185601c8a9c8b4b102458143538072298a1a5c4f106a60d2c2d28a1e8bfb2b9c0c1447f87ee11fa2e6c3f7071a11fa2d3c3fd06e610922c9c27503ae0b1a29bc3f5160d0c061fb83008a6b12740424531823a2aec05a452f83be2824169448d81c60aec118442787f2043a1b0c48703310d5e2028afe869b1234281433f81a20452180c073021d0b96160849d0a190b5e16185a684070a740c8c1c9058d06361a6835707d5030601b82e48173249c4c6816313090236490815f123d01e60e7805f92fa26040b0892280af000c518404f81e20eba01ec48700fd00860238a60803f004c52e40019212008400f80c1007a063c011804f003e00f40c7802311f203040238001031a244a01ec36111e5007e2e788b88003119c13383e70182117447c8a3d11e6059448088d911be))) (q (q (ReplayFast.packedGroup 6 0xeca281c0f50229079600b801103c913b62c8879289d7005c008808e80d301a419e44c9844a0e5a25ec2a5158d08d613d82350551122625e838103e51196242823309fd00560f98007802a001c03f434d852a0d32205c545055108d60618234823f024c08f43f9890613f21fac29d054621121f3c519105d0b5e07182d6879f12cc272439b88e22bda1b1c5190e6d0aee001809281d70aec07541f783ee060a1a0c51f10350cc614e85928607087c0cb42e386e2238a157c2af140907ee06181fa855f161416342a984f60fd4061810c851f0a9c37442838852133210fc039153d046e06e8413043e2b6c08d4235942e07ea025c3f90506012c213423383320654037c0311545011e00b800900fd00be018802f041500ae275802b0566011c14881df00dd086e200836307c60e6a0d5c3030669011e275804703be00aa023c1ab008e232c43341ab848606aa107c2e90b1d080656d821a804306fc01081ba83cb024458841ab835613aa0d6c37908020ba41c941ab8056056e1428a2c829f06fc0dc845d02b502a62008a348147053c0d5409f941a06b204dc09f0152026c0518966835b10240808ae10682119c04241ab915e1464433414f8a26053a015c02b048613aa0d4c4b31422132a0c3c63b0c7a00720a9c20b08a6083a015c02b008e00ac42d414f8a3e21a2044c8d501121f9a015c12900561ca2044c1d103961eaa015c089052200ac27d84ff14da11c43ff814f04fe01c40e58169040224340c340898e520cc4044413b82d2060a083c41d023d022642d82850056022415b8043038a049404a88b50ffe053c0b4813b03d220f41c1850881130a1408381250056022415481a904fe072c0b4813b03ca07a40a9816904fe03f427785770ab6150c2a8867b051d04ee038827f01120834107813b016a06b20d4c0890f9e144c3e84153915e26e43bf82330a85041e044812502a500ae01584ea81d71074075811e815f117c272402b824a00ac26482850112053c3ff8107015d0466155854f0ace04740d4840b079d041e53688b5012a020c3b88729055603fc0b481cb04fe01c410088bf0a8604642bb854f107a07943178926815f053c3ff84c709920a1404482a902d2072c2788a6d010606ac11a87370dbe261439188c100ea155429e8569015e069c0b0895112b62acc083423594da0aa40b481cb04fe01c410085430a92159c29e8563030622d40d38161015d06ae04181cb046a1c8c03a81aa846b020c0e58071035508ce2a786e711822112100c27f0a6e1cc20d5c2cb12c9053e04487c081a7118427240b5921a060a025c54d05c5010e15b82d2805704940158285008607a4158820b016a012c07681e91262165411a40b580560a1402181e90416035c158808909e603b4498823509ba135c0ac84cb001a10ac0bb88f904dd012e04480d300860ac410082a9046622d4015828503d2082c06b846501ea03b44988235029e0d742598987016a0cd42d4804b035605f426540b586ce02d4199837101810aa615582ad0efd080604481528087010c15b8383116a0aba021c095008506ae24884a303560d7c154856b0402155c46042a98e861b7c4b7876a816b02cc05a80550f6601c438d42018e6e224c4b787d082fb112c254404b90fa166c3e780710e69010e04488b502fa140c284815702aa012c021842901f610d406b84ca81a70494044802b050a080415481e90416034c03e800d01da24c43fe82348553080445a82a907060abe04a859d0ffd0aa645a808902fa140c15780050006023c15442af811205f4281806100fa0034154c1550a1108ce29c854f04660a3c45742338a7614fc29c854f124223044dc417d8fba203c154817c840302240158465050a097410580d300c222d4165898682fb20344078749120216440be402b824a0224229820902920014001802b0062122400582010c2a04cc2ac82af0466056422e84dd0a1908ce11984d70fde132c24a8a4507b60f441ca42af8ab2114c0448149000a000c0478209005600c424482010c2a04ec232828502a613b41578159086a10cc26581770b5a09bc1f383d9072916b61f283d707290abe0448931046603a425984e3086605dc47c88d304dd054e4078749055e054a2acc453011205240028003011e00c40aa88b50ab21676284883c8ab31bec3c6807112a114260a889828a07210c47988450eb2150c156854f118113b64c2808b0efa24843a182830a9201c40b485630305122615882b502aa023c165846509121bec3c6807112c91226232891302a21222249c071129d12263ac808b130d054e406880f0e92054c4804465839e07543c6441594d6000c53243f3935a26ec499436182c2258a1a0c4f11572021420f84590919022604484ea843307640e787e68113090c1468089042f0acc0ed82d281130494146808903830adc1a0413f851a131c24484fe81130784044813f051a0b4c15882170eb104fe10c80ff01120a3424284fb14da0b4c57084ff04be0a6c158819503321f74422813f04122ab404588c1039e29944bc8559131e07044c44251890a12aa10cc089042f04a410b828d090a140c16984ff04be130c0ca8199027e29942558a0f1259022644b808906620acc42d41ff85060c02098c1631379022644b8089056e248a044c33110b6225c16488970112053c4c981ff051a) (ReplayFast.packedGroup 6 0x24f65368080925f2b6448885d58b9601d42ea436f86de1092492c3750849011e004801700fa0d34023491187fe169c1b9848315bd23de0968624892f077424b45f188322c0226dc5190c0d08c6129823083cb07540ec81cf0bf217c415981e4815711d40558a2907a20f7450f825708dd02ae129825f143e0f5423740a78c6a28ea04ec4db0a15026e04d809d01562494053895290ab01d403986f48fdf00ac35a43d78e7a0f5a03fc00d000601fa323c4db09aa110a321c4110149142e20d850a8c7310641ff850f0c7228a202cc05b00b2007231cc459143e119c2f9459588ce116c221435980660d6417e84510a09019623480650679002e005859482eb002c0ba463580161fba23cc00b08f1081e00582068197002c065462780162c3223bc00b08ed18760058b0a8c1f002c52f4601801629222f9c00b1485110e0058442803b002c00e45e9946210cc19e45c3805a0bda1efc3df09e60f9405789108a5714e42c1450d82be23ba1a7c115072a0e5c0198451069e0be221bc4f1073609ba0c2c13d030910be28b852110a9002e295800a85b7106428542d9857a28a20a4c2b70291002e32185170016191a11ec9af138e057c4de41f3856e143201dc26d007506fe0b2815f125d069e142823c82ef075409e895882b30c3c287403b807606520a4c28b05a50476293811c8123076c47b401982ee07ca005c5210015004e16081be80170b642e189410c4e17a416d842f0016004c0f0814903be07840e2860f0c02022c15581690c6224f429886390aaa01542b48635034e0dc40b089b2802700640098091086e259c0ac860f039e022c4c085f302a2010c120861c92cf0adc24e82e5037e06f453f896384ae010a2f9c287059a261c0ea81cf0be525060928626823f107c1618535023d0b6e20885e885b3170c1b382db05b20db41978634927b0474045860e9277120c5704937852a121427f4931852a2b32496c29f058d249e09e81d313510c6618c89369247160c2c9491f880624762428af6837f12740df4497890a125a48ac297022908f611e8a8c8dd31074374490788060e52482c1db143114ae482852b0c69168e1ff85a2920b0b6c16c8375065d240e20b83ac91ef0acc52c48bb87fe20f620b84248a5714ac18a801300160172295c52b05b20b6c39ec31f064627aa2d6c41b07d514ae16d82d90a4b250c18b893e87af0f5c49d831b12790f5e190831712810bfe11f883c84d310642d34205872a2b5c1cb403b807609a42d6821f11ee081448342698b5a09a448f821e84d316b422a83d707ca09a4490839705fd09a62d6826905ff241417d42698b5a087c12d82690a5500ee01d89150b5a115430a83d707ca242c47d852512420e5c2438aac807724542d682ff1176240c39e803b12150bfe2d682ff122a0d9c30a890b090e0cd40d7491586ce16b4238891d122a11642544911875a139a131ca2704c516b648884530b59248601a8aa48b5b13d42788ab10b5a132a39ec13308aa1cf4477816311e9247e10288fa84c71294131473d89ee13d416d873c815f13d427980ae84c713dc136826309e6116c55b81b9093d247627b84f502660b6422a8442922f0bec1b78aac828f0dcc0418147123a244e07c896c92031144473414786e6020c252896902ca25744b6814712e901be102806e84cf099c13082308817102c16348f3882e2b3a478c8cb151123b6200839291d70a2c27f48e787f6280a471c28b14d9235613d810c8e3f055c0aa8429156909460f082508bfb09e42fe45cd84fe1732207c721076a1c7a106c20d0b52082a1a2c27f021d00fe1a2803f066d10362078411081a1dea056c45105f90296045891e813b026c050809d014a246a055c0ad0156245a465c00d000601f239ec46308850d661ac873c81ab03541d5431993ae0c644ee431188520c42460c1cb0f5d22fe0e881d70f1d22d60e981d90d092186099886091631024282489787e215fa098c131138d218609b8194908b27fc23f483d81d224c2108c1af05ea148c22882108d271a1434981c90d611dde1dd83bf0eed1ff613f81d30b9904c609889368b6f10b42db47e588fa120c17e46d780e61b5a2dcc7e50b7207242da47e583ae07442f8478384ba29523a4c37f09aa0eba01fc03f05f91d1e22682f48e7b1134458473b84ba094c10946db80ea01c436d473189e607a454d471b935e26f40b089368d0f1144265463d8c7a1a1a0f5c3bb077e2182064c1eb019202f2374c0e507591b9e03986e48c77072c3f2462f8c7618ba343c73d0e8e072c332462f8c5e1e0c0ea86868c77076431d4671886a10a4265463d8c7a1cec0e8865c8c7b07240eb865e843b0a9410e415382a6239a31dc1cd03a619c2317c1cf038e19da2cec00f000603622cdc2a305421dfa269c61515d6134c1af439b87b20e6c000459588062924280458582021024246422b88a613320b5c40502d506ce0d9822a803f13ac00f8442813f0b0c08084f3052e027a157c29d055d15de551814b089e13fa15dc005057515ae07c83f289730014001809085bf0b7c25c83ea803f007c00c808e83e707cc137456784820b4a2adc4bb03e50a9e0f3811b854e046a2acc0fd01fe1b7a1a9c2ad1181086e5618aeb09a60d4c55e821a8aaf2b0c57584fe8a9b079c11a453b84e609d43cb453982d209e42ad4509886a)) (q (ReplayFast.packedGroup 6 0x7e4da89c102c2251a00bc1370a1a18aa008c077121e11fa004c009008e16ca004c00903be1892004c0470b6600240f08624801310f421c8431088217040f182d105960b3c00481010246283400f811f11a50026004801700fa036c0f182cf05961704023843d087210c42208011141a040c00f813905120afa008c1e3002e011c16880db03ca10f421c81350022024c24f88fd11de069446d42bf8a3a0b32144c12d03c5079630986170a2a184206dc1e3059e170421e843908620024220801701b60794249807d003e0afc2c68288857f078c16781e5088210c421e84390926007c004801701b601f416885c1057e177c04588d0857f175c0388289823e22f209cc6130c0a176c2f68071011622f209bc50d0a2618b2089c3fb1249036e080828903c9011e27881350266011c08980db141a173c30540db8036044c09b85bd01b60ffc023813502660a6c56c894114da16d42df87fd0e36140c2d8413789e20c4a06dc113026e04e421b811309e20b5450680db0a09044e023801b001204cc00b82cf052a0a4414b85bd03c616d403e85bb0b6204f44ad80770b7e24442e2812f0a6a136a06dc2bf01b6078a023c0470256011c16881210a09011e00d82d10b7a011c0f185210a3217142f885c6808f011c08945058a0a04bc07b8409052e045414b8009002e1bc449e4505825e0a5c09a80090266005c3788a6d0e36020407a815e81ab0e7406a44ef880e1412233c4af08ce12c222ac455124101e61ee83db14a201e410744eb884a03dc2cc449783ba282a246c29711610c9e152832686b710041ad43ef87f620f210bc287042d0d461fd8ac882eb097c0ba406586a2019201dc25b00750db61958a9286c313c424642038b12080a1a9c4f10b0908861528220864f07342b9417584da05d215ac41b0c8e143a157c1f1097d07be0e5852681bf07bc06f8a6e83730a540dc41e5826e04e427982b704dd06ee160826e83731214430419b826a04dc0dd4187852a125a08fc60d0116179a089c13702660a54242819a81c701cc293401b8036036e14a8137026612140cd8ae1008d00fe0e885268037002400b801b00fa02040898a6c803700fc00d8640811f03dc1ca401b811e079400d84070862110406d836706da18cc5368483052213f41af82e909a1036e15a81b90036061c49d85cb04ee004400b851b0c0e124c14885f5023e036c07182af0bed06e60dc801b1276175a0dcc2b503ae061c047824900e2152429e81b903c602dc02989188373075c03882490a9214f405b8053112e021c09a8137057e070c0dc84a506c10ad60478624830f00fc047812f052e29b400d408f91c6006e27882b506a6006c14585e3059628341ec8af7094e077c27583268037006c1a982b5007e078c0c3812f0a6a175404783ef0ba2188a1f7c1e3057e071409a813707de0dac1b084a50386021c2bf84ef0ba50d8609a813312360d844d9418786a604d409985e480370d4c15a81c5007e04d40048011003604cc00b802b0c06061c30c80750bba17642f2c15f01ee1c6a2ecc6290bb211fc2a4856304f204f40c1824d0b99177609b8139051610de16584368bab17e428d86068ba3146c31f45b9882218c21ebc27b06010d4e07a815f011e244a189c2cb0736283215ac02303ca0ad407a80f912ca057c04742b58046079415a840906250ad601181e5056a245418942b581ee260a0f2c1d903aa17e201fc12b007e23da047c5b90ba900fe56c803f04a6023c0e28352811f2b6416281e503c617c428c8ad9008e1774303812712a6244404741e5826a04cc2b5403f95b200fc09381e5008e2b6401f8a6d056a03e4189c5d70b72246215acad9008e25942dc892e807f0ffc50f84a7058a2b642808a6d008e10e42188011088200fc268883d0b4610942f283db0b720c4c4b68431001203e407b833512cd00fe1ff8a1f094e29b421c80090022006c00b84fb0fca174407c85a3007e28c41eb82b48ba304d409c81330ba1019e0338a628ad715ac11e45e58ba614642ee45e3820613c44b745278c86022c29341bb858206ea2f0caf50849174610580f50e3517260cd84a7032516e603880730bf516ce28f86448a97127c254450d8a32147c32544938206124a277c51b0bb9136e28d85c687f3101c1fc41bb893a06ea249c4f3058628321a9c135026e16e40eb81bb093a136a15ac5190c6d057e2048914811f173431f4023811e090c2208023056e0ac421c84e5139a008c22082b7056210e42728135026626fc0af89b0811f008c15a808f056617842ef85e302d209e415885e50536079c15b85ef09de16cc09681290bd6172407e854b0491023e01182b305620adc047861b0c0e188430b81350266071c0a8813d1349023e01182b30022005c15a808f01fe0ac414d8649025a04a4249861f0a1a0d4c28b85c48a1b079c27785510a721432249c009002e01f42fa85bb0ba2072c04584928c93008c15985170c2304b4308461f8a2e187a286c5170c050d6e1b8835a859b144c3244023804623d409a81330a1a2392011c2cd0045260e09a81330479246609a813312be24640b08958804704dc09c802304dd0b3609a8133059a08f2011c0090022005c080807d004525be15a828b1419259e17c8394807b0a1c00481370266005c0f0803d10c1254e15082a30bdd2506004801715b2) (ReplayFast.packedGroup 6 0x130c0a183ab042e0acc0ed816d050e291c048849b147a12ec1ce83b107be2a1c069419382e2012425c8a61091105c610b80f3050e076c25d815b056605b41d883df147205c20c5c2170566076c0b68287148e024422e8a3d08f6056c25d814f073a0ec400781718ab60f841374143825202f625c858502b6122200ac49506d9001e00380150b96110a050c28701f2010a00ac5cb000e04fc143834d0142010c00a40a1869a121c258824301ee02841bc8401072a0d5418140a18a3a0f0c1df887a80a32b542554007827e001c5778125025209442b985170a3a204439c85891129005628b851d07862202003c007027e049404a4007827e0a1c2e584bb000e03e416980f1056e0b3c1ae83b0800f04fc14385cb09762b54098813f0b960a1c25d8001000e0b3c164850904860a1c25d812901e60ec422d849f026e05c450480150331001e09f82430842172c14384bb15aa000420d82b70a1e126424a80f701e613540dc813709620ddc00383ad00a20ccc1c0828905e2183a003c421027e0a1c2e584bb08360adc28784d5093204dc2588377092a06e409484f315aa00041d18305017a001c2ad826f031602e42b581bf014224aa05ec193032e050c05e403b80760a1c0fe82d286db0adc004435d86da116c22742cf941e11641d94041943e13fc2018b088003000402084710a5905761ae815d01d20b3a2d6c4f30b5909961bc8906817b099405e860e8bbb0dfc0c645db885a28422ecc4e1046d175e22f83ce855f0dfc15745d586d620822e9ca27158a08da157c4d9055d174604588008b9f1dd4045880288f713d423d803a8b97078409f44c3824a04fa244c1db02da0a1c5688904889f12bc233849e83270664227819285130f94244826e84731484144413f847214842de8937027e130c2df85c08b8f147442945c58a3a1d822dfc0ab037200f424c850a847316f414a8485126e08e429085bf0b83145c42f45bf8b7a24dc498840315520f4c2428ae1052a10840978ab906a606e42298a6900921ba22dec5210a3a21722ddc5bb0eb50eae20d8b00809b0de41d5804d0b410df61b5871c82730df409c45bb81161f822dac2fb032d16ce072841d14f60c441d641bb89e605b40dd446d835e1c6a034c46d00d116c61df869e8b5f0efc367459f87a62a821accb0f044a0d62245c6650a3e19ba23dc48b08f600f225fc37f097d038607380e0892f121424b4599867a10ec21984e48b2b0dac42640e181c200722c6c5170a3a1b522b9c5170a3a1e02160c4db01960a2c24289370582125c517806f030d159e0f084bb8562159a160c6c509b60d342b982c106b612ec28b888f0ef6202c2c4c1cf01c50b0626d82c1019515ce09280ca8977145c399435b8252032a1a1c16305c90b8e250898a8197032c171826910b2146444e42e389b6032c56c86c50ae60d6c1a184db01960b8c42c84bb11062b643df85cd0e4d11ce22f833486871b1426d80cb15b20b8c26280830be211cc1ad8505012a253c2d18ad907fe051c2538511143d08d629b82350a7e092c1a1435b824e032a171c12b019722642908858802f0b8c1ad80171196032a29cc3bf0f8d07de2af8273053e05a40fb8538836714d40d9457383b21622239c4730ae516260ea87a88ae71e2c0e887a8821f09ec08740e386d6038a26dc89b09b604b42b9458580fe29822b9c51f10b114362438a1488ef11dc3df415b83b6090c0ad422182a20882282c5330edd140e05284df8b22092226dc51d11311316262807500e61bba262c7b900e21c8225dc2a305421dea249c1d1053e05a43298592891b079c10e447986d6220a23bc13d104911ce0eb863a8887121c525444188122472187c47300210b0615b891d03c224dc1e881490a1e28a422c8241061d00860b682c1093a07741728a13004212ec2308137092d06ce24e843f0582077450988c305ca13cc14381b3119d10f620d825304b228a458a80088873106c1bc840309e213f450f84c504a609640048b13145110de22882f48863100c04984fc86fb11a450f40ab892a02aa1b7c17102de2b02177c2ef00390d8622584d080b30dc402c4359880a280a1abcae10b4a11d4049809d893202721a9c2c3147d0cee14b840906b2057c01b80c105fa1134246430d882e1682185c30b061a10a400182f886270be41a8431188be085216fc42b0679098617b82f500060c420d2c26104b2069216ac3ff08490b3e26f83b0859b0ff41b740cb8676032a051c0a30a42028c28e851710d50afe01586ac8103062c04042b580561b42144c51d0d5d08e60b6807b83ba08ca02cc2e9080203441ab85af06fa01ec02c8336845b121c48242078fde207a0f2c17300d5002600482b4814f00240534059801201620e9c0090b2906e60048646834b002431c419b80120b7a005c00900150596004835282c7002431a413980120d8209bc00908f104d600482068197002406541338012189a091c00908ed047e004861c81b7002411c409380121802046c0090be500f60048442803b002400e4023845a140200dc0390b3d005e1ad83e3041d00260048135026608f407c8009026a04cc1f98017001206e400d8009004616f40e985b4802f00f400b4047811a058c0b2897a807b002401e8022802f011c2d980090b7a073c304819b002d011e0998135001215aa01ec1290079)))) (q (q (q (ReplayFast.packedGroup 6 0x15a411c841c82b3040c0c980cb033e14842dd80950b7a05340048159099216e427f415983ea119431e8164820707d429081590eb5026e1fc835f01b60dc452985b280d3116420f8103015613cc20181f7033611ec25080690135059620d80ab0b4a2b8458481650a16128c171447d8a9e1604070c2731189031e139892c803b0384063801c88cb1d4c36c854d0eb9107637282a90f4d0f5628b813d0e890f0e28e8750840305a405a417d855608020acc831054e2062053c2bd015628a40be80a707a211f427e4041856e0a2c48e8485126e0f44020815887330ed442b437b852a12140208162816b09fc05a4091917e0242072c3dd01c90d661fd84ea83470e7c0d142478822091a174c433078508d610587d681a707d4069420f880a0d620dec277046904e614a846481cb0f5409c402389ea008a05fc2e911aa043c05f806d037a0e6422580e4837b0e64107837b099906b609e81d50bf9063622584cc829f03dc0af41058026095c0de40bb81b2041405d409b946e026a083c14f10990396529858e8153120c0fb409386f2107407283ad0b42117c08184f101520ce404981ad11da16cc0c6810704a613ba292c1710d8111be15486990a6e1e6a0bac17508dd137e26f87928a130eec29c429185221422256c49d0959143e1428509848628ba1dfc3bf0dd914161dd80ca83fb07f436d873e8a07075405944ff877e213a264c3bf0f4d09d60398274881b1cf429240d38326068c069820b090e136c09488e30d8a020c26284c9081a13fc05285510a7e140c12485170f99140e37785b90e4113fe28b877a89931b144718243050a0adc02180bd08f2025428281c50706149c4a681510ead068e0d184870416132427f8001091216e402444ff899213ec04e8517000213fc1df87ca89ff16e436544c98a2e1dd404e82888347068c069820b099213fc00081290a030b0428b84110d82140c3de44ff82520004471841104060d54281858c8993000404e8129009210be1378411014a154429f824909110f860e5857e845b145c116435d8a3a145c45541db8a2e076a11cc1cb14e9068e06984870ed2238c14440d38196148426484ff04160f8400081a3013a034c2dc823883470d742dc81a287c30f8404e842e8993148424384c90a2e02743b144ff831e16f226ec08b0d91132629085c4898f0efc38844c383aa225a105c7d50a3a200427d83bb077e201404e80818a2e2022031c78b08f214cc44b402f847e07a41488101019e057c398820b005e018c0404463847e03a4270823708c60ec224cc3bb03250a0e21a8282892f145c3cd44958a2e1c1a243c4870a42049440c423d8a3a1c12098c23d06ca04c2243c1250a42121c24a81eb09f616f224ac125013a16f2244c51d0f85121e29081250b8112061dd83bf0e5d11fe24e852e84ab2bac255420183ce054414780dd040105860b089b68477095411d447b894602120b0c9c302c22522229c45306420c9449f4461806e0be2218c8d90159023e07b84c9011d0d8e1b187128793100c49841bd85ca12740b18461037908c612a823082fb05f4053435f942a0d7c06d850e83ef02ac55c808508b210c20a1c0ab0786050a085c53f068a042c1e481f688172ba453a42478826226210ec2470235005614b840915c600520b1c0ab05ca2c041e8808c82b715e42ba821c801302ac1b685bf001206e42608782828702ac218809308fa058c099409d813a056a05ec0ab028629dc26e80bc879b09dc20541fb84f607ea1c8c54f07990db61bc836c82c7058c1c843d98b2202921cbc3fb072d0c9e1938581053e073416342b3830a157c49142338266287a01dc16d05660784143891d090a24dc1ec803b046502d603b80b508fd117614f81e70a560642229c9ed06462512227c3b7109d110e290881687c314842e341438156050c1e1c429078502f626b8163026602f21e1c499014d0bc60ef849d05e109d634d80710f39064613a829f0321053e0a7870e83830a1c0e043b3854e1a721d1c51d0fbd0e0628e8800838f147441f413b838e04ea1a1c28b16020f440dd42f18026162c4b1420385e2145410141bb81560d0c23e8a1e804300840dd411f926e2474055811f07a21264522436d88062c5c21c435d8a2e14843d743558a2e1f4a1a7c64d00ee1972181c52110bd0bc628b8738859f145c3fc42c98a3a145c40842c18a2e1c92144c51d0ee509be28e872a84a31474379422d8a3a211a10bc51d0f31080e28e873883fb01d436b4141890205020edc51d114506fe0df807300ea1b820dfc5ff0c9d05c642a865b00ee1a12050c1e10141017e1f18170808f011c02f4199852a125a0c9c0010581062e13a820282e30f541a74165852e05920adc0ab0522050c08f83d309fe11f409981b911b9053e23f87a4829b165435441438522047c280413f88221d6a069c51d0f5902f614884c709fd024646087ea806b07243484015829a00d4018815e800304fc143800103b604940ad8129097600540c9818a802b0acc0ed816d017a053c001807f0911000609f8001123e0242000c001002a145c2d74015827e0784000841b148a293c00a80a102ba024449b84530ad616c40df83bf0d1a05444d340918002012628e86c8800f1b0c34e86550a9a1a52000c13f000e0004116818b024a29840248170800304fc00381db0002) (ReplayFast.packedGroup 6 0x209a071c0010d5a00ac40d402f800200bc15a4069824201a206ec4b5026502d6000877080d302d428f80688137000404d40cf8002216a05ac12b0002033c05a8069101a238449d8ae10de21fdc238878d00ea034e0eb82b2819f000405a812b0d1d02d609580b4817b074414f88b30f2502d6034809f00021dc414f847d0f25027e00086c6813704f43d0408180022282034c001025604a442d403f8cde00fc3a540498ba201a2020c801007f022c3b94001808200fc040809f0002027427d87768003000401f80810e9900fe01f8041813602d201fc499013600fc1d58504807f027c04d80010416012405e818f09f602740698041019e057c036803f06d61484227403f83de00fc05fc3b70f4d010602084df0a1102f6000820b0092190c2a8853f013e026c05e85b9049202fc49d85210df902fe04d8001088502f604d80010a421e4204fc5bd013702f404d809f09f60004287848703461dda04fc125013600043a6409b8136143c1dd80d281371264094809f017e026c05e88e30002020c24a824900e2150c2a786430416077c0ea8968817f000424b40bd8002027c243857301ba02fc00080bd050a090c517820b0346027c1aa81e1034e139c0e789cc81bb02fc00080bd050a090c517820b01a6027c26f8102817f027c2c640bd813e000441580010a2a20a204fc1290102027c47180490002037404e84fb017a047c12182910292034c10581c5017e1ddc26f804081bb037400083bb03261e5206ec08100021d3404f88e3009200042ea80dd01c6082c1d5882481c7072c04585b9112e1bfa06ec09f11c6012400085d501ba082c0ef8105010e130c38040dd89be16e437f40bf8e82190c04585550aa615a42ba879f01ba088204fc0490102000404f82430a1e0704105842f0511027e0248081056e000411e83c3017e038c09f80a10366078410580950706027a071c001042d02fe0008081078601c412485430a92153c29e864304160eac26d828f017e147440a40bf80020bc404381650baa140a024c049017e0eec36240bf8002027434a409b80021a52040c001090d001e37387a28003000400380b480030004040803b11c604a4041828b03ea155c0ef809b017e001c28b87c4817f001c0bb819b00ea0b02040c00703b5000600380010102001c18140b58606020628d85c0800302fc00080b5123e064c00383b5010102d609480070002038c05a82cf037e020c05f828b03ea155c09e895c81c7145c3c74001817e02d404d80e3123e11040c98001024a043c0ac83d7090105662a1854f0c861dda087c007076a145c44640e3825202d404180bf051607d42ab809b000e0564087812501c607f41ea81cf12b1038e0e780e2821f026c05a80bf051607d42ab8159038a038c092810e81c7001c32180e30aa60b042ba85b9091a1b8a087c2d1021d05660038241097604940e2810f01c60b042dc85170de9038e00380e2821f020c00381fd07aa256a071c0e30a0102fe00382c9024a026c00385730c86154429f80bf06aa0924081c129040502fe003828703c2064c25d817d045902d609488e30136001c10182c9016a04942b940b587e2001c32185510a7e2c1c154835506ba064c1f8800703ea190c2a8853f017e0ee457d409b800e145c365406989ba1a42031c405067d001e003812500d101061da840f0b721bb2003c0690252001c36e80630136001c3aa83bb0a9a1dbc004876c800f01a4094809b00c6001c1dd80b500821c9c1d586f880830eec05a81f500d2010403488e30206151c2b7827b021e0eac00487db0a9a1fea087c1f5107611dc57240b580d204a40fa8069016a01060008040816b104405285550ad2154429f82ab011601a447180b502060df40878aef0012124411c83be821f13140f786ee82070fc408783d704920aa426280090f6d02d605a82a70e1102d620880a50aa214fc1f8810f054e09d2003c063013619a40348129000e0ecc362400783ea00240034063816a026c52781430eee01a414584bb038a238c120812903820d0c52781030df20eec03141038776131423c8526816b01a452786c501360a2c1a1814311c6090409484bb0382071405a83b70d1902d632a8103016a05361db867e816b05a409e80b482070edc35d409b809201a40fa809b0206293c17484db027e0534172849d03be0bc425c8a810482018423f822f04aa0564244819b80e205da0b2c2e509ae1274174812314810566128813d03aa267c1d089aa829b01a404d8103027e0a2452784db04de122426f8380827f0a1c2b341038512040c1d584db054e071a081c0690512104404d813f0206136c577849107020294155808b0aaa15a411c8488820709bc08184df091104fe03482b707060254144819303c2028404f8103854e0e8a04fc08b0171026e09480698a421aa42de8521020614d404f80851572116403480cb149e1354099843901361f8c37b854d0fb1026e2de8521020601a406580851572116426a81330872027c1a981930a6a0aec030808701560b0c04d814d0992131c0e5889680d3027c0428ab908420e7c1cc8143080602a445b8931010601a2081c103149e14842de814303d5040e29086a9027e148408180cb07561f8209fc19f0a4216ec09f85bd0206032c0c98159127629b42418253087228ac2328491014a0aac2a885550a7e)) (q (ReplayFast.packedGroup 6 0x91427389f7069a005c10d89b1049e05f40c0897111e2015449c40a991c6033a044c19b038209ec110400191c602240ac80010152021455c8a6d07f20a4c5848491096609c419f82c709d2160c1a9853f010e0a44249820f045e1bac2a681c6800305640448121017a000413d80cf058e160c28c811101fa043a127c1db0a32043a10ec1bf016901a6034821c849b04940a4419383b2064a0d1c399034607aa0dfc08b02bd02f605e8220821706fc237828481fb03f41398071021507e62898080834f05641eb822083070774512411f84ea144c527811e80eb008c03a8221036a1ff415082a3053e090c10b8535046901d60d3813d04f201d42b0855f0ade160c0fc824b0b2501d60d3813d03ae09e403a8183049a03842c1856d0bf9069e01181c1034e21142b241a782f2008c0c981a700ea070413c8183049e09e40fc88450ae10ab60ac802283470ab4172807703450ab603a8071037506e60bc81b90a4902660bc82ad013201c438b431387460c4a003c399000e01c438643a386a200dc47342ad873202620a7c5130e2904861d1814f055a04821d1c2a3053e04421ccc07300ea1baa148c23502d60aa4148436d8a9a0a42149c22103820ad42a6829286770db4161410d84ee298c08682ed845a030c153421984320bb40e6833a870305cc46f82be86fb00b453e436f8a460bdc01680fa86db298c15f421384260c9418d89428427251418f89f2836f094c0db419d955a084c226819c84d709ac1b7436b853a23121b1c933063e27421afc3a70b320faa1aec7470b690d6e093865c86af077c0af43558556022c2058792837305c40388724834b25fc168897c802b0054097419d806e0bf2005c37907fe13c420b81a508720db41f58469087a06e400582db08b60672000c00106c5081e0008206844f00041134343800215621a0c00107e908660008218867f0004463433b80021a3a18cc00110190c0e000889085e3000439a42ed80021ab2174c00111090b9600086bc85c700041e242cf80022292164c0010fb90b0e000870a8583000440942bf800220e215ac00110650ace0008878854f0004445429780022102149c00110c50a460008806851300044534285800222a213ac0010ef109be00088ac84ab00043b3425180021b7a124c0010eb1090e000874e847b0004433423980022142117c0010f2d08b600088228443000440d421d800220b210bc001105d083e00087a0841700043e7420380021d0a0f7c0010f8107ae00087ba83b700043d541c780021f220e0c0010e2506fe00087368377000439141b580021c0a0d1c0010cad0616000872882e700043fb416b80021bea0afc0010ffd053e00087e6829300043be4131800221f2090c00110d1047e000877e822b000444941118002203a087c0010fa10406000887281a3000443640cd80021ad2060c0010fe101ae00087b280c7133c25f405f89ea13dc01e40238256005601180a3002a00841ad8a4f0489008e000801502420374010835b029e2b8403684710046115c067819b0b36076416385830abe146441781850fa1005600a806301460374010835b0756017c0a44063802a028c06e802106b60eac031814880bf106c2798101099e1014068837902d60e1c228843d00bd018e20d84f30202133c20280d106f205ac10782ed00b20e1c21e850b1556045200ac01501ea057c010835b0046007606785190101005600e806b01da1694010835b15c2057c503816b1612008c0358015094e018a00ac0dd002a00841ad811f03460c62035cae108ea24ec2d2844b052e1024010835b020203ec06885a916121344046837f031216b41bb806388a605f200ecae108ea24ec14b802106b6007425381ab066e002c19d401d80420d6c00e80ed02be008c06e89c70326146445a402388360d5c031401d95c211d449d85a50896037414b840900420d6c08080fb019a044406880c11612134419b8333011a12dc2538305031200740878173004601ac0da8130821f043c4e341a780021eac09e881a821f043c044c0010111068e0738a308337000429d419380021eac0ea86ac82fb000442581638002146443f41498c5e078c4e5411f8002212c3d98927103d043e00086ad0d02072434741058002212c35a81d10fe1037609480dc81c7076406740dd82561bc4069c0cf0a3e01ea010c12901a60084095810f00d1034e0008021025605641db811e804304ac0818129019e147c010407b8002227a010c02100cb14640674063881204042d28ae11612019406e40218242000408280211142000403d817d000200bc0a488d700c61d0c0eb893b0ed62b8403a84710565018e000829702c6169457084350852134423882a700c61e8403680d280f70004071889e80430004017829302da008445785a5090a01ea0bec843054e1df20a4c00110660a9c3af4021852600bc0808020820b000433686d10da6038c15386a081c70a5c20481bb005f04ac017402b800200ac04f406980020ad2017c00100d200bc11a802b0d1d00be0908069005e04a407180bd02b2115a05ec00107cd00be03483b7005e04a408281290002038c05e814902b3000401541498da2047e27d86cc817b000434b88130e9e087405e402f825200bc0348105820a043e28f8001057d04160008340805f01a40818001005e24ec15a41038002) (ReplayFast.packedGroup 6 0x25aa00cc0a306ea00ec04f81b906e204ec09481a3010625ac1ba802b014604ec0dc8ac3003226b2051c375037a0dd41b882e906ea0dc40dc80cf06ce0614013c02b013e01d401380730602152429f853d0b0602cc163808701c20a8414d80a3093a14d40c1820281470a8c087816d03ba028a088c1db00ea08e2070c0cf0056027c0b9853d0166021c10e812101c2160c29f811105d10386070810282430cfc16b812082e715242c38111045a031c0b941c1833e08e20dec2ad013d06e61ba8139013d06d61c38686836705ac17441a5834a06cc0ec81cf0fc106ce0ec8139034a07542f8885f0f4a2b64289885c834f07640ea87a4834b04b409cc0e3007607540f740a38272028a0d0c0bd1205067e3da8115858a146428f819f022a0c0c0008a4f0286032c1db82a6833f2b6428f8886833726841d089e0828b0dd445d413b827604f6096809e827704b4034c19f03ea026c0ef81e1033601a40cf81f5024a05141ab813d04fa07140d0813b04a2022c04a81a4828b134c1b2814515860dc415d8055043a24a209ec19f027a06860f081ee827701c409d890d0cf5067e015810280d3066c471806903c2066c471820b04f204f41ab81f5033e04ec2b289ff0aba153c0d082f1068a0f1c052824c834307d404d419f80e2026c178419b824a04b40f0819b02520e640ef821d012a020c1688950833704b41744199805a018a0cbc3d30b3e2b144814195914617c440041938a3e1caa0c3c3fb0409032606489fd0489014620b8051159d06060b3815b059d05f64ec813113bd05de18a82e282df0c541734029864600a202ac055005105ae1b4802882cf0f040144163864a00a20adc3bd0051055e18f802882ab0c740144151863600a2098c317005103760b880dc8223298c0d3410d84da09aa048c0910d250396557835c818f0734063405987d20392017c19f005d005e02c80168217075c0de41098a26217a082c5190a3e228a028c3fb082e0c341bc88e708be0e54518800300a101261b18028807f012401f4101864200a206ec1b90f79034628c8888819b0de454583ea8187114c19b80288183147c06740978bba048a049c0930daa146435740938a26147c3584085866a084c014406f881a00a2035c41706f20fbc1a58264805301ac014884880d704b40804029818601ac134806b012e00a4037851f0d6d01be06080290d120a7c03586b315b219e40e485cc805301bc41a8029010a147c43a408580d62b64039851910ee04240358419057a168c0a38a28805301bc41a81090a3201ac4388419057a28a428f886f15b2168c014814680df09dc14e806f03a20b1c2c1853f14c6021428f886e810b146413b829d00de074416385830a7e298c438806b0212030427c8ad90b46024c0148147010a1d92037c0c100d61fb4531853f0a3e160c3f9833100dd030e28c88768183146443b85f100d703340ac82c50046081c066871900d6075c0b1851f026200040a181bd056501ae0b1851f026201ac38c80c1058a030c0828295040e09cc0668159126229b41f68403071a0432061c0cd02b20dea060c29f0542030429a8254817b0f4c52640b9882e1782054c133153102860fe834f0ccd0266218881c80530264014409782561c62049c277058a034443787ed03a2022c28c887108322b643d88169011220d452782d9019612441aa408985420e443c3406f95b21e12031c2f912020bda028c09708a2036c1c3833905f1011e14584ba8077027c14381e10976049401d82b70366028410e8095070602e201dc28703c212ec018c1f900010066081813d03dd003e07484d903e21684031400180f6027c0008159001e0a5424280dd0032078448f803b11d6049409c805102ce097c16980f701f200c4023806f04f60224160822d04860544039808b12be10544c0406f858605ac2d58250808f00c41a18047058606d40b58151054a079c474815a808f00c4044804705820afc14b824900e6030c0458955082a25e2023c15113360bb40a888e9068601cc180895f0a8601bc20a84bd008e022c12140318062073c044c2c906da08d2018c1cf02d5006604f807b0002056400780dd004e00640e2821902da04e2013c027044209dc0da402784e609ec0e04019813e01ec0008159001e037400c82bf047206ec116829d079a0f241534019813e000403d8159001e037400c82c1044206d4531854506d5006604f807b0002003c06e801903ba00c4013818480630ad419d82c90a7e160c0634027860214fc2c1836b019d006604f807b0002056400780dd090a009c0cb81990032087c38f8245139227141a38380804f121414a807f0062061c0ca815502de009c1f94031852a00c42bb4019848a2592007c159001e006401181930106068c4b4401983de056400781290346020c145855702ee040a007c1c502b2026c00781e3150a0564044801900ea089a00cc1db03d61bac1a081a0801f056404d84f10516077c1ab855707360b44165809302aa055c006800f086a10cc00c40938346020c0e2809312ae054416182bf0402083a049c09302a2258204dc1290045024e04d82c0800301ec04f88e3055a027c03d800111c604ba000c8e302b2008c20380930a6a24c4000409382b2238c04980a900460d341a0819301120b1c2c1853f0a32042a049c8e302b2008c24181f70126))) (q (q (ReplayFast.packedGroup 6 0x844037402b949e00541578417000600ac096806f061202a401ac09300aa2522015c5a705ed00860748021082e04ac1f780b9034210942708ac507fa01d451880030b3a018c0614021804200740534021802a03a4096802104820ac404f813b0272295c49a89d5144e05544e940218482174c04f813b0272274c0a889d4802b00fc00e8021047e090400a4021807e00d404f802100d200ac02384ce806b00fc00e80e900a6289c1d88acf09b213841e8803504660a2c1c54053807e03a4118823709b213840298acf07a208cc01ac0e9159e0f441bc802b044a00d41ca405381d208dc27084d904ce08c42e980fb01ae0e3c04784f100b20ea201fc0e9082e014c04685a1159e13642708a271462000c03580fb01ae08c401f808f84561c6a035c379082e03a42d083fb047e023c07b806b030d023602980e9013a08fc5548b09011a0ec406d806e811b133c1ff8b091552105c513808d075e08ec1bf8361143d0236518800d07fe13c420b808d04b20ea42d3833c813b014c07480fb025616a40378a27046e1384518859d04121c6a029c4170b4e027407480f90256105c0cb8425024e2b64041896d00a6028204ec0e9082e03e42e983b109b223cc096812b032e109407a8127149e133c0f4815306e60a3402981050eb500d607a806e805f04f435385190d8202c43338013013e00bc2d186be805f04f428f86a68017019c04f802f053a105c28f85a700161b5435f85f1006a1732005c09f082e169c033802f053a049c00587fd0d81002e04f88bb00160274009866b0a9a1982017c09f0d4a147c35183ab117600bc093866280cf04f433b80b3027a019c362809f07fe19dc20b8127084a197428c80130d09019e033813d0ced019e03380b38a3e1a0a058c127013d019e033867309f60532033c09f00ce19d40f3811b06b5019e28f8519076e1a0c34281430cfd014e02980670026028e365809b8a321aa2029c0670026021c029808b8e1e146439640538026019c02987a50a321f12029c3670026019c02980d107ee0d142a4853d034e02da044c5191099021e1cc87b500e21c72033c12d0087004c04080a311c6144c03d4027823a0612009c02f0be200ac013800109f2006408880a30802027c24e811706ce026c0c2812f03be00ec52281f307b6004c12b808f0085004e2f881390002004c04380ce804f00bc2f880a30056026c0b28026805f00bc095812100ce032c209802f003200441b9836701120a84058808b0fe902c61b3802f06e6048400880670196022420c80b10df201cc53185430a9e0a3c3ed82d9028e2b6428f880081630a84209801906ce022e04581d101f9022608b87e10b762134387879307ee15441f0853f0f4a07fc56c885c80cf00440908117005e0dcc00c8367149e019c3f085bb109a1c3c03983f707c21e9456c885d03fe150c2a4854f0a7a15ec05280b1079600a41a440678112019c37c87db14c614fc28f858310020cc456c878880cf022c0e880670e1202cc1cc8ad9032502ce0e8808b016614a428f818b0e562b643754089906e1c743fa8277011607440448169033d00fe1ff823280230484354868b005e1064070849105b228a412983730d72004456c81170a3e196401f80ff0d45004609086a90d161954008867d061e1b22008c02f07fe287c23880110cf903fe13b832681c30484017841906e603fc16c86b902520382087c51f0d91038632a80e1028d03fe01783730caa048407f86b9027e020c0708147119a1a2c354869d0cfa0c3c22e80110d92043c34a413f805e04a656c86c90a3e1aa2090c12d005d038603b867c805f027c09c809f02b2026c04f8367030a286c01d81bf005e033e14081ee805f027c0df801902220d9c0008143149e082c18c826f048e072c155802f01c2061200ec121024a007205dc37d017501960348046804300ac04f8023030a04e401080cf00ca085c14282a9079a151c125856f03f5029e0158014804300840888019014e13e4090813b0056133c0ab849d095d00860948020822304a40c040a7814e000408886f10216009a088c00102da029c09f823c814f05cc000816d0252029c14483b709b5029e04f802b014e05e424184a3008e04420bcc4b115c201a40134173814601ec471893b004d05b609482c50043009c01080ca825304a45278000825300ac27c812908362c0409d84cf0242055e04f8095027208744c84129949e026c28f8292824304940158023004d0476095802b0135045608a88528083010428f85ba81a3034442640d388c20e2421480d3001a28c2087c4711441040e20b839d01aa240a075c94702ae27d2071c947005227c2069c42b05e60cf2063c5b301d501d601583fb01d2108c1fe823f06de030c01580e9032d009e04f8a85018e033c0c280750366040c0bc80270381031e04f80e3005606140678a8501a6031a081c185019e027c01580e3018f057c0f780c70205034e1a680d2821704ec02340fd80aa14c2070c0710239031e0c880fd0b0503061ec8b06814700641bb4075814601d2013c09f0272009a03ac02b013e007408180c101c201d4067818503de01ec531837b0a7e057c2c180c681c3000411c81bb060607040858143054d028e09d80a30002027c09c803b0482020c0d18964814704ec04f80190076020c0d184b102b204e427c85b7031a) (ReplayFast.packedGroup 6 0x7a006c00d004a0072006c00d009a006c08e8671007a00ec01b8a3101ce01fc021803f010e0714267808d0226004c31e814109950036026801b0ce200f401d8037004a00c400e802900b628c4252800d01ce010427981130a16013c2654041809a006c01b8025008600540d4809300aa252a00dc025006e00f400d805b0276129401d8029003a005401f803100ca0c44057845f075228c4006833d087613940468013091601044cc4065814e01da00dc037004a0074014803d00760054032801b00620224057845f075228c40068b048113009401b803d00ca006c2508043014e021e0d2809280cb11c40e28037004a0074014803d007600c425582631506003416e83a913f1013602583790726031c01b801500a60194026802509e2002401483eb01da175c0c44065818e03f4077801c809b031c06b804b06f20e4c1418037002a014c54a8a310052030c00680e7009a00ec1ef8a71009f0b7c1d4403d804a030a007c037001e1d1c253805a806f03440218037011a01da01bc025006e03cc01e80430032009c01f80190166006404a80b10082030c0198998807b010c35480190162043a01cc04300ed00de012801900a60214061803701f603a41d2804f007a00e406a871a809f0064061845113cd00f6029801900c900de00c80b700a601ac0768053075e009400c80c3004e00dc0d582fd0856021c527803d009e127c0d88019001e12c2027c019009d00f6527800f023a00f42a54087804a00640618027155a176c046815d0e3500ce228801908e6036c2598a23015602c42714007810a030c1308043023a27e405680990066116c33880a700d225dc06e8007013501f601d80a100e10176021805d00fa00fc3ad405d80fa141c01f805c80fb010c044807d023a025c0348083008605ac06880cb00d2021c28c81070f4a150c2a485470a9e158c2b7828f106225b411f80d9835a206204bc0430a0e01da03ec13d013500a645c802911fd006e00d80ea80df0374003c519000d006e00d82e101c50166001800d15c20d3403e401f80b2287a00dca27012e007c4f282fb003611540378acb13ed025e06c803b012e251a06cc90b1212018c4f8409782c627ba031c30b00a6025c0318005000628c42f4842905ea0e1c05a40d388a210dc17c800500060c2c2f4810a818b117c56580971462000c031409781a6148a03bc1050212217202ec5190ee9016e4e780291265015e17a85c305ee10a402b8084808b010c065403d8572037c17f80d8805b00f409a8174804b009407c80f500b600b40a880ff0076278a016c0f1004a00b4022405b804a00b407c89dc808b0cb4070402d805a0114194805c809f003c254402581f201dc012804f158a276a027c025020201dc07c89e311f223ec018804f075227a2012c07701e203e407a839f00b60cac0078097004a267204bc0f913ad00961c2802502ee165c50e854102de111422484471346025c4da407780ee00641974097818a07d40a5407781f2275c09889dc809f0f8c027405f80ee1464328404f80a62b14027400f8162017c07a800f012e031c07880b313ce112c51140c786f2031a04bc05f00a600b4226806580ca00d202fc0c3001e014c0138035016e01ac0888aad01f603a4081871a801f03e408b81ab00a6030c042844d060a017c00782eb024605fc04b400f81f203cc08b81ab0186113402f8085016203dc01f8043023a014c007823f073a046404185b7091e18540bd81d308d211ac0da806f0e760bf425c81c303c6119a08cc053026e0a341bf811303da0ebc1e7806f0339003e07c80f3022e06ac061844d00be02c4021811d00a609140078137007a020c14c846b02f6088c059411781f2009c061805300d61d1a089c0530e91044601b8a328217014c1c3400194420002081c103000103fe0cc800081fb23cc00040e183420002068c1450001033e0c38000818f29cc00040bd832a0002028c051000102ee1cb800081730b3400040b7817a0002031c063000102d61898000816702e400040b191760002054c2d50001029e16d8000813f2a64000409d82260002047c359000102362f88000810309a4000407b9222000203ac5a3000101c60a3800080df239c000406b8b4e0002034cad900010196533800080b314440004053882e0002025c3fb0001011e20c8000808704b4000403f824e000201dc373000100d621280008063108c000402b87fe0002013c3ef0001008e27884f301250076199806e8003027c000801d004d0006000803500f5007601181ef00e2007401880b5008600ac03485130096020423884ac8063049400e402b803a00ac09280b4805704e40df802b0046057c0f7801d00620adc00081690232150c33d8026806b019400e402b822e02540df801d00d204e41208986804700ec00ec1590046007409740218eda13b42134015805600541bc8021007e0ddc1fc80c7073e00d453c403f802a03a420b830d11e60e8c562806b0b4e289c236835080570e7c010803f005603d420b85a7033203a407c85d3002a05f201fc11d003a04bc08580358086047c0a4402b80560084211812d023a0054074803f008e014c52780591462138411d8add00690166037891702c1014e1148a5a808f105c07480fb008e240c03783e307ca02ea023ca270bb228c201fc02b082e08fc2318a310b4e)) (q (ReplayFast.packedGroup 5 0x10c08e870f0016000c023809d011a00fc0028043000e01cc1db80210fc5001e0018047013a02040058043089d0006003800100860024006884d001e000c0218005023a0064039805d10ba01a404189728023154429f804310ba010c08e8069020d003e021885e801b13e403b4009808604740454007800e151c2b785490ac60004002804300ee01a403d818f0f4a01b406c40078002010c08e80070e1e000400280030032010c33d827f0a6e0024432807900d50026000800300860064054807910ad001e021885f0086047400386eb00d2053a003c00700da109c004800b0006010c0348483002e02fa004c04310b9001e0018019008601ec28980b90a1a1eb2000c03900d2146401f811d000e12e4030807b01ba00040348003007e12e408e8061003225b407c847312ed001e001803900d2003428c801901520f7405b8043023a000424d84a90906020c06e81e512da03e407b80f30186021400380c9060e0bba000c003007201a40068519003202a41ee800b0002236440e800f151e114400484c10fca0bf4254807b00b22a5c04280f901e2066a007c0030032000440e88d900d2047404f83f90fca020c06e808f12d9003628c803f000a010c04885cf012a078c4c6400b80020112003c0030032030c0008007006625d2002c0050d92147c02186a8801304cc01640058006010c00c80750145000e000815b00890006029806b023a000401b800500120234005804305ee000c3a385c30c5e078c0248a83095500260008037000a10dc00a82f50bb627e2002c00500860044004800d00de003a006c4f100ed00260028027007e000401b81af00a613cc004801300fa10fc514800d0a16018c12e8253044a03f4079820c8023010c0028027007e00bc033801b011a0024008865f0cde1994187864c8037010c011800500ce00bc007805f02e1003e01b80050106009c1bc8001002a014c038800d001e1684079896c800b012c0138379000200dc0d7801500a6043400280bb016a03b421483ad0b420f7c51880c500fe09642e4400580a60de4025810d004e06bc2d48451019e15f400285c904b2096c21e80d3019a0d7c028400f8b52033c00283cf08660cf44648386801b010c1bc804b006e005402980bb016a2afc076842d085212ac2d084e5011a078a005c747155e06bc07281b71456129402b40018036003401b811d00d2010c02680150002002c0b386aa8003069401b800d004a0074513803d0056010c034803b009a003c02d84fd143e00042528b0904a6095c10a81c303c5002e28c800b0cb5006e0068025005600fc08e804300d200f401d804d011a004c31e807d001e) (ReplayFast.packedGroup 2 0x1f80030032000403a80070ee6001c0018001003201d408e872b0012001c00080470006006401a83ed00ea0204283800b000a010c05e8413014a03042a8853f14c604543da40098016104c00380030002006403a808d0102010c00287e900220292003c0010a3e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16823 : (runProg 6 (evenMask 217) (s16823,get4 s16823 0) p16823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h60 h64 h72 h76 h80 h103 h108 h116 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16823 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5564 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1342,(R u109 Z2360 109),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R Z296 u72 72),Z5788,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1509 29),(R u120 Z2773 120),(R Z4808 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6578 u52 52) u116 116),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1788 u39 39),(R Z3207 u128 128),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z1114,Z7095,Z1114,Z1114⟩,(R u109 Z2122 109),Z3614,Z5312⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5617 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1386 u59 59),Z2435,Z4510⟩,⟨⟨Z359,(R (R Z5831 u39 39) u103 103),Z359,Z359⟩,(R u29 Z1556 29),(R u120 Z2869 120),(R Z4844 u72 72)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z6735,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,(R u44 Z1829 44),(R u64 (R u60 Z3283 60) 64),Z5159⟩,⟨⟨Z1154,(R (R Z7351 u28 28) u59 59),Z1154,Z1154⟩,(R u44 Z2198 44),Z3854,Z5449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5688,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u76 Z1445 76),(R u113 Z2519 113),(R (R Z4630 u39 39) u103 103)⟩,⟨⟨Z466,Z6046,Z466,Z466⟩,(R u93 Z1594 93),Z2978,(R Z4875 u72 72)⟩,⟨⟨Z927,Z6848,Z927,Z927⟩,Z1930,Z3413,(R (R Z5214 u39 39) u103 103)⟩,⟨⟨Z1199,(R (R Z7618 u52 52) u116 116),Z1199,Z1199⟩,(R u60 (R u44 Z2256 44) 60),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z5483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5732,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1491 93),(R u113 Z2616 113),(R Z4771 u72 72)⟩,⟨⟨(R u76 Z542 76),(R Z6358 u28 28),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1712,Z3045,Z5088⟩,⟨⟨(R u20 Z992 20),(R Z6960 u28 28),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1974,Z3530,Z5266⟩,⟨⟨(R u120 Z1242 120),(R (R Z7703 u28 28) u59 59),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u109 Z2321 109),Z4198,(R (R Z5534 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5571,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1353,(R u109 Z2365 109),Z4378⟩,⟨⟨Z302,(R (R Z5795 u39 39) u103 103),Z302,Z302⟩,(R u93 Z1529 93),Z2778,(R Z4816 u72 72)⟩,⟨⟨Z671,(R (R Z6654 u52 52) u116 116),Z671,Z671⟩,Z1811,(R Z3237 u59 59),(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z1121,Z7108,Z1121,Z1121⟩,Z2171,Z3618,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5630 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1395,(R u113 Z2506 113),Z4534⟩,⟨⟨Z366,Z5846,Z366,Z366⟩,(R u29 Z1566 29),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R (R Z4851 u39 39) u72 72) u103 103)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z6745 u58 58),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,Z1848,Z3337,(R (R Z5167 u39 39) u103 103)⟩,⟨⟨Z1172,(R Z7501 u28 28),Z1172,Z1172⟩,Z2232,Z3875,Z5458⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5709 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1470 29),(R u49 Z2532 49),Z4706⟩,⟨⟨(R u76 Z488 76),(R (R Z6078 u52 52) u116 116),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u80 Z1638 80),Z2991,(R (R (R Z4881 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z6871 u52 52) u58 58) u116 116),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1946,Z3455,Z5230⟩,⟨⟨Z1203,(R Z7638 u28 28),Z1203,Z1203⟩,(R u45 Z2300 45),Z4122,Z5489⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5746,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1495 93),(R u113 Z2713 113),(R (R (R Z4776 u39 39) u72 72) u103 103)⟩,⟨⟨(R u76 Z548 76),Z6403,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1749,(R Z3049 u124 124),Z5093⟩,⟨⟨(R u29 Z1044 29),(R (R Z6976 u52 52) u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2043,Z3540,(R (R Z5277 u39 39) u103 103)⟩,⟨⟨(R u93 Z1281 93),(R (R (R (R Z7721 u28 28) u52 52) u59 59) u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2326 109),(R (R Z4224 u39 39) u103 103),Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5586,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1357,(R u45 Z2386 45),Z4402⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5809,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u93 Z1533 93),Z2787,(R Z4824 u72 72)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z6664 u52 52) u58 58) u116 116),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1815,(R Z3261 u128 128),Z5141⟩,⟨⟨Z1140,(R Z7115 u58 58),Z1140,Z1140⟩,Z2182,Z3642,Z5432⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5655 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1407,(R u113 Z2510 113),Z4556⟩,⟨⟨(R Z375 u16 16),Z5954,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 Z1580 93),(R (R u120 (R Z2892 u116 116) 120) u128 128),(R Z4858 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6821,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1867 u116 116),Z3373,Z5173⟩,⟨⟨Z1181,(R (R Z7520 u28 28) u59 59),Z1181,Z1181⟩,(R Z2239 u108 108),(R Z3978 u72 72),Z5464⟩⟩,⟨⟨⟨Z139,Z5720,Z139,Z139⟩,(R u29 Z1483 29),(R u113 Z2556 113),(R Z4757 u72 72)⟩,⟨⟨(R u76 Z498 76),(R Z6126 u28 28),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u80 Z1649 80),(R Z2996 u124 124),(R Z4896 u72 72)⟩,⟨⟨(R u20 Z941 20),(R Z6890 u28 28),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1960,Z3462,Z5245⟩,⟨⟨Z1209,(R (R Z7654 u52 52) u116 116),Z1209,Z1209⟩,(R u109 Z2313 109),Z4138,Z5502⟩⟩,⟨⟨⟨Z261,Z5760,Z261,Z261⟩,Z1500,Z2734,(R Z4799 u72 72)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6430,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1754,(R u109 (R u93 Z3141 93) 109),Z5097⟩,⟨⟨(R u93 Z1077 93),(R (R Z6990 u28 28) u59 59),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u120 Z2068 120),Z3569,(R (R Z5287 u39 39) u103 103)⟩,⟨⟨(R u93 Z1293 93),(R (R Z7754 u52 52) u116 116),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2333 45),Z4314,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5600 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1374,(R u109 Z2411 109),Z4450⟩,⟨⟨(R Z352 u103 103),(R (R Z5823 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1552,(R u120 Z2818 120),(R Z4837 u72 72)⟩,⟨⟨(R Z745 u16 16),Z6719,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1822,(R u64 (R u60 Z3271 60) 64),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨Z1145,(R (R (R Z7160 u52 52) u58 58) u116 116),Z1145,Z1145⟩,(R Z2186 u108 108),Z3741,Z5441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5675,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1411,(R u113 Z2514 113),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z6006 u52 52) u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1590 93),(R u113 Z2933 113),(R (R (R Z4868 u39 39) u72 72) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6837 u28 28) u59 59),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1905 109),Z3392,Z5192⟩,⟨⟨Z1195,(R Z7567 u28 28),Z1195,Z1195⟩,(R u44 Z2247 44),(R Z3994 u72 72),Z5475⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5726 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1487 93),(R u113 Z2612 113),(R Z4766 u72 72)⟩,⟨⟨Z510,(R (R Z6146 u52 52) u116 116),Z510,Z510⟩,(R u113 (R u65 Z1695 65) 113),Z3041,Z5062⟩,⟨⟨(R Z985 u84 84),Z6947,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1969,Z3467,Z5253⟩,⟨⟨(R u20 Z1218 20),(R (R Z7694 u28 28) u58 58),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2317 109),Z4170,Z5521⟩⟩,⟨⟨⟨Z270,Z5769,Z270,Z270⟩,(R u29 Z1505 29),(R u120 Z2764 120),(R Z4803 u72 72)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z6510 u28 28) u52 52) u116 116),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1761,Z3158,(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z1095,Z7041,Z1095,Z1095⟩,(R u109 Z2110 109),Z3591,Z5298⟩,⟨⟨(R (R Z1329 u28 28) u58 58),(R (R (R (R Z7840 u52 52) u58 58) u59 59) u116 116),(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,(R u45 Z2339 45),Z4326,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5565 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1347,(R u109 Z2361 109),Z4350⟩,⟨⟨(R Z297 u72 72),(R (R Z5790 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u29 Z1510 29),(R u120 Z2774 120),(R Z4811 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6580 u52 52) u116 116),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1799,(R Z3208 u128 128),Z5122⟩,⟨⟨Z1116,(R Z7096 u28 28),Z1116,Z1116⟩,Z2145,Z3615,Z5420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5620,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1390,(R u80 Z2476 80),Z4518⟩,⟨⟨Z360,(R (R Z5837 u39 39) u103 103),Z360,Z360⟩,(R u29 Z1557 29),(R u120 Z2870 120),(R Z4847 u72 72)⟩,⟨⟨(R u80 Z806 80),Z6736,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u44 Z1833 44),Z3319,Z5160⟩,⟨⟨Z1158,(R (R Z7383 u52 52) u116 116),Z1158,Z1158⟩,Z2229,Z3861,Z5455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5700,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u76 Z1451 76),(R u113 Z2521 113),(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z478,Z6050,Z478,Z478⟩,(R u93 Z1595 93),Z2979,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩,⟨⟨Z928,(R (R Z6850 u52 52) u116 116),Z928,Z928⟩,Z1937,Z3451,Z5217⟩,⟨⟨Z1200,(R (R (R Z7620 u52 52) u58 58) u116 116),Z1200,Z1200⟩,(R u60 (R u44 Z2259 44) 60),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z5486 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5733,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1492 93),(R u113 Z2617 113),(R Z4772 u72 72)⟩,⟨⟨(R u76 Z544 76),(R (R Z6378 u52 52) u116 116),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1734,(R Z3046 u124 124),Z5090⟩,⟨⟨(R u20 Z995 20),Z6963,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1975,Z3531,Z5267⟩,⟨⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z7706 u28 28) u52 52) u116 116),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2322 109),Z4202,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5576,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1354,Z2382,Z4388⟩,⟨⟨Z308,Z5797,Z308,Z308⟩,(R u93 Z1530 93),Z2779,(R (R (R Z4818 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z692 u16 16),(R (R Z6656 u52 52) u116 116),(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1812 u103 103),(R Z3258 u128 128),Z5133⟩,⟨⟨Z1127,Z7110,Z1127,Z1127⟩,Z2179,Z3620,Z5425⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5631 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1401,(R u113 Z2507 113),Z4546⟩,⟨⟨Z369,Z5852,Z369,Z369⟩,(R u29 Z1567 29),(R (R u120 (R Z2888 u116 116) 120) u128 128),(R Z4852 u72 72)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z6800 u52 52) u116 116),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,Z1851,Z3351,(R (R Z5170 u39 39) u103 103)⟩,⟨⟨Z1173,Z7503,Z1173,Z1173⟩,(R Z2236 u108 108),Z3879,Z5459⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5712,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1473 29),(R u113 Z2553 113),Z4730⟩,⟨⟨(R u76 Z489 76),Z6082,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u80 Z1640 80),(R Z2993 u124 124),(R (R (R Z4882 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z6872 u52 52) u59 59) u116 116),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1951,Z3456,Z5233⟩,⟨⟨Z1204,(R (R Z7640 u28 28) u58 58),Z1204,Z1204⟩,(R u45 Z2303 45),Z4130,Z5493⟩⟩,⟨⟨⟨Z244,Z5752,Z244,Z244⟩,(R u93 Z1496 93),(R u113 Z2714 113),(R Z4777 u72 72)⟩,⟨⟨Z557,(R Z6406 u28 28),Z557,Z557⟩,Z1751,(R Z3050 u124 124),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨Z1065,(R Z6979 u58 58),Z1065,Z1065⟩,Z2045,Z3542,Z5280⟩,⟨⟨(R u93 Z1286 93),(R (R Z7735 u52 52) u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2328 109),Z4234,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5593,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1358,(R u45 Z2395 45),Z4414⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5810,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u93 Z1534 93),(R (R Z2810 u39 39) u56 56),(R Z4825 u72 72)⟩,⟨⟨(R u80 Z711 80),(R (R (R Z6666 u52 52) u59 59) u116 116),(R u80 Z711 80),(R u80 Z711 80)⟩,(R Z1817 u103 103),(R u64 (R u60 Z3265 60) 64),Z5143⟩,⟨⟨Z1142,(R Z7116 u59 59),Z1142,Z1142⟩,(R Z2183 u108 108),Z3645,Z5434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1408,(R u113 Z2511 113),(R (R Z4558 u39 39) u103 103)⟩,⟨⟨(R Z377 u16 16),Z5958,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1581 93),(R u113 Z2921 113),(R Z4859 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6823 u52 52) u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1868 u108 108) u116 116),Z3375,Z5182⟩,⟨⟨Z1186,(R (R Z7540 u52 52) u116 116),Z1186,Z1186⟩,(R Z2240 u108 108),(R Z3982 u72 72),Z5468⟩⟩,⟨⟨⟨Z141,Z5723,Z141,Z141⟩,(R u93 Z1484 93),(R u113 Z2557 113),(R Z4758 u72 72)⟩,⟨⟨(R u76 Z499 76),(R Z6128 u28 28),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1654 u128 128),(R Z2998 u124 124),(R Z4897 u72 72)⟩,⟨⟨(R u20 Z945 20),Z6893,(R u20 Z945 20),(R u20 Z945 20)⟩,Z1962,Z3463,Z5247⟩,⟨⟨(R u20 Z1212 20),(R Z7657 u58 58),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2314 109),Z4146,Z5508⟩⟩,⟨⟨⟨Z262,(R (R Z5763 u39 39) u103 103),Z262,Z262⟩,(R u29 Z1501 29),Z2754,(R Z4800 u72 72)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z6470 u52 52) u116 116),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z1755,(R u109 (R u93 Z3147 93) 109),Z5100⟩,⟨⟨(R u93 Z1082 93),(R (R Z7010 u52 52) u116 116),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u120 Z2070 120),Z3572,(R (R Z5290 u39 39) u103 103)⟩,⟨⟨Z1304,(R (R Z7770 u52 52) u116 116),Z1304,Z1304⟩,(R u45 Z2334 45),Z4316,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5603,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1381 u28 28),(R u109 Z2420 109),Z4466⟩,⟨⟨Z354,(R (R Z5826 u39 39) u103 103),Z354,Z354⟩,Z1553,(R u120 Z2820 120),(R Z4840 u72 72)⟩,⟨⟨(R Z747 u16 16),Z6723,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u44 Z1823 44),(R u64 Z3274 64),Z5152⟩,⟨⟨Z1146,Z7215,Z1146,Z1146⟩,Z2187,Z3763,Z5442⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5681 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1412,(R u113 Z2515 113),Z4602⟩,⟨⟨(R u65 Z441 65),(R (R Z6008 u52 52) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1591 93),(R u113 Z2934 113),(R Z4869 u72 72)⟩,⟨⟨Z883,Z6839,Z883,Z883⟩,(R u109 Z1906 109),Z3393,Z5208⟩,⟨⟨Z1196,(R (R Z7572 u52 52) u116 116),Z1196,Z1196⟩,(R u60 (R u44 Z2248 44) 60),(R Z3998 u72 72),Z5476⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5727 u39 39) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u93 Z1488 93),(R u113 Z2613 113),(R Z4767 u72 72)⟩,⟨⟨Z512,(R (R Z6148 u52 52) u116 116),Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),Z3042,Z5064⟩,⟨⟨(R Z986 u84 84),(R Z6948 u28 28),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1971,Z3525,(R (R Z5260 u39 39) u103 103)⟩,⟨⟨Z1229,(R (R Z7695 u28 28) u59 59),Z1229,Z1229⟩,(R u109 Z2318 109),Z4182,(R (R Z5524 u39 39) u103 103)⟩⟩,⟨⟨⟨Z282,Z5772,Z282,Z282⟩,(R u29 Z1506 29),Z2770,(R Z4804 u72 72)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z6512 u28 28) u52 52) u116 116),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1762,(R Z3183 u58 58),Z5110⟩,⟨⟨Z1107,Z7082,Z1107,Z1107⟩,(R u109 Z2115 109),Z3593,Z5302⟩,⟨(R (R Z1330 u28 28) u58 58),(R u109 Z2356 109),Z4334,(R (R Z5559 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5566,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1348,(R u109 Z2362 109),Z4362⟩,⟨⟨(R Z299 u72 72),(R (R Z5791 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,(R u93 Z1527 93),(R u120 Z2775 120),(R Z4812 u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6606 u52 52) u116 116),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1800,Z3209,Z5125⟩,⟨⟨Z1118,(R (R Z7101 u52 52) u116 116),Z1118,Z1118⟩,(R u44 Z2151 44),Z3616,Z5421⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5626 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1393,(R (R Z2482 u108 108) u128 128),(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z363,Z5838,Z363,Z363⟩,(R u29 Z1564 29),(R u120 Z2876 120),(R Z4848 u72 72)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6740,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u44 Z1836 44),Z3320,Z5164⟩,⟨⟨Z1167,Z7489,Z1167,Z1167⟩,Z2230,Z3866,(R (R Z5456 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5701,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1461 u84 84) u124 124),Z2522,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨(R Z483 u12 12),(R Z6058 u28 28),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1606,Z2989,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z930 u84 84),(R (R Z6857 u52 52) u116 116),(R Z930 u84 84),(R Z930 u84 84)⟩,Z1940,Z3452,Z5221⟩,⟨⟨Z1201,(R Z7633 u28 28),Z1201,Z1201⟩,(R u44 (R Z2264 u12 12) 44),(R Z4030 u72 72),(R (R Z5487 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5736,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1493 93),(R u49 Z2694 49),(R Z4773 u72 72)⟩,⟨⟨(R u76 Z545 76),(R (R Z6380 u52 52) u116 116),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1735,(R Z3047 u124 124),Z5091⟩,⟨⟨(R u20 Z1001 20),(R Z6971 u28 28),(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1976,Z3533,Z5268⟩,⟨⟨Z1254,(R (R (R Z7718 u28 28) u52 52) u116 116),Z1254,Z1254⟩,(R u109 Z2323 109),Z4206,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5579,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1355,(R u45 Z2383 45),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R Z323 u39 39),Z5801,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1531 93),Z2780,(R Z4819 u72 72)⟩,⟨⟨(R Z694 u16 16),(R (R Z6658 u52 52) u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1813 u103 103),(R Z3259 u128 128),Z5139⟩,⟨⟨Z1134,(R (R Z7112 u52 52) u116 116),Z1134,Z1134⟩,Z2180,Z3633,Z5426⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5645,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1404,(R u113 Z2508 113),Z4550⟩,⟨⟨Z372,Z5855,Z372,Z372⟩,(R u29 Z1568 29),(R (R u120 Z2890 120) u128 128),(R Z4854 u72 72)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6806,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1857,Z3352,(R (R Z5171 u39 39) u103 103)⟩,⟨⟨Z1175,(R (R Z7506 u52 52) u116 116),Z1175,Z1175⟩,(R Z2237 u108 108),Z3880,Z5462⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5717 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1474 29),(R u113 Z2554 113),(R Z4751 u72 72)⟩,⟨⟨(R u76 Z496 76),Z6087,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u80 Z1644 80),(R Z2994 u124 124),(R Z4884 u72 72)⟩,⟨⟨Z934,Z6888,Z934,Z934⟩,Z1956,Z3458,(R (R Z5239 u39 39) u103 103)⟩,⟨⟨(R u20 Z1206 20),(R (R Z7641 u28 28) u59 59),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u45 Z2304 45),Z4132,Z5498⟩⟩,⟨⟨⟨Z247,Z5756,Z247,Z247⟩,(R u93 Z1497 93),(R u113 Z2719 113),(R Z4779 u72 72)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z6426 u52 52) u116 116),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1752,(R u45 (R u29 Z3115 29) 45),Z5095⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z6986 u28 28) u52 52) u116 116),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2048,Z3564,(R (R Z5285 u39 39) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7742 u52 52) u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2329,Z4246,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5596,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1359,(R u45 Z2398 45),Z4416⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5816,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1535 93),(R u120 Z2815 120),(R (R (R Z4830 u39 39) u72 72) u103 103)⟩,⟨⟨Z722,(R (R (R Z6668 u52 52) u59 59) u116 116),Z722,Z722⟩,Z1818,(R u64 Z3267 64),Z5146⟩,⟨⟨Z1143,(R (R (R Z7122 u28 28) u52 52) u116 116),Z1143,Z1143⟩,(R Z2184 u108 108),Z3675,(R (R Z5435 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5664 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1409,(R u113 Z2512 113),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R Z378 u16 16),(R Z5986 u28 28),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1582 93),(R u113 Z2927 113),(R Z4863 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6826 u58 58),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1869 u108 108) u116 116),Z3384,Z5185⟩,⟨⟨Z1191,(R (R Z7552 u52 52) u116 116),Z1191,Z1191⟩,(R u44 Z2243 44),(R Z3990 u72 72),(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5724,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u93 Z1485 93),(R u113 Z2558 113),(R (R (R Z4760 u39 39) u72 72) u103 103)⟩,⟨⟨(R u76 Z500 76),Z6130,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u49 (R u1 Z1669 1) 49),Z3037,(R Z4903 u72 72)⟩,⟨⟨(R Z983 u84 84),Z6905,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1963,Z3464,(R (R Z5250 u39 39) u103 103)⟩,⟨⟨(R u20 Z1213 20),(R Z7664 u58 58),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2315 109),Z4154,(R (R Z5513 u39 39) u103 103)⟩⟩,⟨⟨⟨Z263,(R (R Z5766 u39 39) u103 103),Z263,Z263⟩,(R u29 Z1502 29),(R u120 Z2762 120),(R Z4801 u72 72)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z6472 u52 52) u116 116),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1759,(R u109 (R u93 Z3150 93) 109),Z5101⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z7024 u52 52) u58 58) u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u120 Z2073 120),Z3575,(R (R Z5291 u39 39) u103 103)⟩,⟨⟨Z1307,(R (R Z7782 u52 52) u116 116),Z1307,Z1307⟩,(R u45 Z2336 45),Z4318,(R (R Z5551 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5608,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1382 u28 28) u59 59),(R u109 Z2421 109),(R (R Z4484 u39 39) u103 103)⟩,⟨⟨Z356,(R (R Z5827 u39 39) u103 103),Z356,Z356⟩,(R u29 Z1554 29),(R u120 Z2822 120),(R (R (R Z4841 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z6725 u52 52) u116 116),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1825,(R u64 (R u60 Z3276 60) 64),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z1147,(R (R (R Z7242 u28 28) u52 52) u116 116),Z1147,Z1147⟩,(R Z2188 u108 108),Z3825,Z5445⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5682 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1440,(R u113 Z2517 113),Z4604⟩,⟨⟨Z455,Z6030,Z455,Z455⟩,(R u93 Z1592 93),(R u113 Z2939 113),(R Z4871 u72 72)⟩,⟨⟨(R u20 Z894 20),Z6840,(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1920 u103 103),Z3395,Z5211⟩,⟨⟨Z1197,(R (R (R Z7582 u28 28) u52 52) u116 116),Z1197,Z1197⟩,(R u60 (R u44 Z2250 44) 60),(R Z4006 u72 72),Z5480⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5730 u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 Z1489 93),(R u113 Z2614 113),(R Z4769 u72 72)⟩,⟨⟨Z531,(R (R Z6210 u52 52) u116 116),Z531,Z531⟩,(R u113 (R u65 Z1704 65) 113),Z3043,(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z988,(R (R Z6953 u52 52) u116 116),Z988,Z988⟩,Z1972,Z3527,Z5261⟩,⟨⟨(R u120 Z1231 120),(R (R (R Z7699 u28 28) u52 52) u116 116),(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u109 Z2319 109),Z4186,Z5527⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5781,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u29 Z1507 29),(R u120 Z2771 120),(R (R (R Z4805 u39 39) u72 72) u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6520 u28 28),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1763,(R Z3205 u128 128),Z5116⟩,⟨⟨Z1108,Z7083,Z1108,Z1108⟩,(R u109 Z2116 109),Z3595,Z5305⟩,⟨Z1335,(R u109 Z2357 109),Z4336,(R (R Z5560 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5567,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1351,(R u109 Z2363 109),Z4366⟩,⟨⟨Z300,(R (R Z5794 u39 39) u103 103),Z300,Z300⟩,(R u93 Z1528 93),(R u120 Z2776 120),(R Z4815 u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6620 u58 58),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1801,Z3211,Z5126⟩,⟨⟨Z1119,(R Z7107 u28 28),Z1119,Z1119⟩,Z2170,Z3617,Z5422⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5627 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1394,(R u49 Z2498 49),(R (R Z4524 u39 39) u103 103)⟩,⟨⟨Z365,Z5845,Z365,Z365⟩,(R u29 Z1565 29),(R u120 Z2882 120),(R Z4850 u72 72)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z6742 u52 52) u116 116),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1845,Z3335,(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z1169,(R (R Z7495 u52 52) u116 116),Z1169,Z1169⟩,Z2231,Z3868,Z5457⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5707,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1469 29),(R u49 Z2528 49),(R (R Z4648 u39 39) u103 103)⟩,⟨⟨(R u76 Z486 76),Z6070,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1627 u16 16) u28 28),Z2990,(R (R (R Z4878 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z931 u84 84),(R (R Z6869 u52 52) u116 116),(R Z931 u84 84),(R Z931 u84 84)⟩,Z1943,Z3454,Z5224⟩,⟨⟨(R u20 Z1202 20),(R (R (R Z7637 u28 28) u52 52) u116 116),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2297 45),(R Z4046 u72 72),Z5488⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5745,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1494 93),(R u113 Z2708 113),(R Z4775 u72 72)⟩,⟨⟨(R u76 Z547 76),Z6382,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1736,(R Z3048 u124 124),Z5092⟩,⟨⟨Z1042,Z6974,Z1042,Z1042⟩,Z2030,Z3536,Z5272⟩,⟨⟨(R u29 Z1255 29),(R (R (R (R Z7720 u28 28) u52 52) u58 58) u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2324 109),(R (R Z4222 u39 39) u103 103),Z5537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5580,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1356,(R u45 Z2385 45),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R Z347 u72 72),Z5806,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1532 93),Z2785,(R Z4821 u72 72)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z6662 u52 52) u58 58) u116 116),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1814 u103 103),(R Z3260 u128 128),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z1137,Z7113,Z1137,Z1137⟩,Z2181,Z3635,Z5430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5646,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1406,(R u113 Z2509 113),Z4553⟩,⟨⟨(R Z374 u16 16),Z5868,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u29 Z1569 29),(R (R u120 (R Z2891 u116 116) 120) u128 128),(R Z4857 u72 72)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z6812 u52 52) u116 116),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,(R (R Z1865 u108 108) u116 116),Z3353,Z5172⟩,⟨⟨Z1179,(R (R (R Z7516 u28 28) u52 52) u116 116),Z1179,Z1179⟩,(R Z2238 u108 108),Z3881,Z5463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5718,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1477 29),(R u113 Z2555 113),(R Z4754 u72 72)⟩,⟨⟨(R u76 Z497 76),Z6102,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u80 Z1646 80),(R Z2995 u124 124),(R Z4888 u72 72)⟩,⟨⟨Z936,Z6889,Z936,Z936⟩,Z1957,Z3460,Z5242⟩,⟨⟨(R u20 Z1207 20),(R (R Z7646 u52 52) u116 116),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u45 Z2312 45),Z4134,Z5501⟩⟩,⟨⟨⟨Z255,Z5759,Z255,Z255⟩,(R u93 Z1499 93),Z2731,(R Z4782 u72 72)⟩,⟨⟨(R u76 Z593 76),(R (R Z6428 u52 52) u116 116),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1753,(R u45 (R u29 Z3121 29) 45),Z5096⟩,⟨⟨(R u93 Z1076 93),(R Z6987 u28 28),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2067,Z3566,(R (R Z5286 u39 39) u103 103)⟩,⟨⟨(R u93 Z1292 93),Z7743,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2331 45),Z4250,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5599,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1360,(R u109 Z2409 109),Z4418⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5818 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1536 93),(R u120 Z2817 120),(R Z4833 u72 72)⟩,⟨⟨Z724,Z6713,Z724,Z724⟩,(R u44 Z1820 44),(R u64 (R u60 Z3270 60) 64),Z5148⟩,⟨⟨Z1144,(R (R Z7126 u28 28) u59 59),Z1144,Z1144⟩,(R Z2185 u108 108),Z3726,Z5438⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5672 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1410,(R u113 Z2513 113),Z4586⟩,⟨⟨(R Z379 u16 16),Z5998,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1583 93),(R u113 Z2928 113),(R Z4866 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6833 u28 28) u52 52) u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1870 u108 108) u116 116),Z3385,Z5186⟩,⟨⟨Z1193,(R (R (R Z7554 u52 52) u58 58) u116 116),Z1193,Z1193⟩,(R u60 (R u44 Z2245 44) 60),(R Z3992 u72 72),Z5474⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5725 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u93 Z1486 93),(R u49 Z2587 49),(R Z4763 u72 72)⟩,⟨⟨(R u76 Z501 76),Z6138,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u49 (R u1 Z1675 1) 49),Z3038,Z5058⟩,⟨⟨(R Z984 u84 84),Z6946,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1967,Z3465,Z5252⟩,⟨⟨Z1215,(R (R (R Z7691 u28 28) u52 52) u116 116),Z1215,Z1215⟩,(R u109 Z2316 109),(R (R Z4158 u39 39) u103 103),Z5516⟩⟩,⟨⟨⟨Z267,(R (R Z5767 u39 39) u103 103),Z267,Z267⟩,(R u29 Z1503 29),(R u120 Z2763 120),(R Z4802 u72 72)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z6504 u28 28),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z1760,(R u109 (R u93 Z3151 93) 109),Z5104⟩,⟨⟨Z1091,(R (R (R Z7025 u52 52) u59 59) u116 116),Z1091,Z1091⟩,(R (R Z2078 u72 72) u103 103),Z3589,Z5292⟩,⟨⟨Z1315,(R (R (R Z7835 u52 52) u59 59) u116 116),Z1315,Z1315⟩,(R u45 Z2338 45),Z4322,Z5554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5612,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1383 u28 28) u59 59),(R u109 Z2424 109),Z4494⟩,⟨⟨Z357,(R (R Z5830 u39 39) u103 103),Z357,Z357⟩,(R u29 Z1555 29),(R Z2839 u103 103),(R Z4842 u72 72)⟩,⟨⟨Z776,Z6734,Z776,Z776⟩,(R u44 Z1827 44),(R u64 (R u60 Z3277 60) 64),Z5158⟩,⟨⟨Z1148,Z7308,Z1148,Z1148⟩,Z2189,Z3830,(R (R Z5446 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5685 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u76 Z1442 76),(R u113 Z2518 113),Z4618⟩,⟨⟨Z459,Z6031,Z459,Z459⟩,(R u93 Z1593 93),Z2942,(R Z4874 u72 72)⟩,⟨⟨Z926,(R (R Z6842 u52 52) u116 116),Z926,Z926⟩,Z1924,Z3397,Z5213⟩,⟨⟨Z1198,(R (R Z7586 u28 28) u59 59),Z1198,Z1198⟩,(R u60 (R u44 Z2254 44) 60),(R Z4014 u72 72),(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5731 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1490 93),(R u113 Z2615 113),(R Z4770 u72 72)⟩,⟨⟨(R u76 Z541 76),(R (R Z6270 u52 52) u116 116),(R u76 Z541 76),(R u76 Z541 76)⟩,(R u113 (R u65 Z1705 65) 113),Z3044,Z5068⟩,⟨⟨(R u20 Z990 20),Z6959,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1973,Z3528,Z5263⟩,⟨⟨(R u120 Z1236 120),(R (R Z7702 u28 28) u58 58),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u109 Z2320 109),Z4194,Z5530⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5782,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u29 Z1508 29),(R u120 Z2772 120),(R Z4806 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6546 u52 52) u116 116),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1765,(R Z3206 u128 128),Z5118⟩,⟨⟨Z1111,(R Z7084 u28 28),Z1111,Z1111⟩,(R u109 Z2121 109),Z3613,Z5306⟩,⟨Z1337,(R u109 Z2358 109),(R (R Z4338 u39 39) u103 103),(R (R Z5561 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16823 ok16823)
