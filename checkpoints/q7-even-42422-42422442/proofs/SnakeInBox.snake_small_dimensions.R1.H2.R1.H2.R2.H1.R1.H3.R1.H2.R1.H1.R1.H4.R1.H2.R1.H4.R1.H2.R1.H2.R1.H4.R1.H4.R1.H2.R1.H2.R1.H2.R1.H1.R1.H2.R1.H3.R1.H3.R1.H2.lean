import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 84122774184073) (lf 7895909108658213191704) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 112162266251316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 977398781112287384) (lf 8560172046994641551398) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 96767426265100) (lf 565315) (lf 565315)) (lf 7047258181)) (node (node (lf 112711552966797) (lf 963859941058854942) (lf 112711552966797) (lf 112711552966797)) (node (lf 8560118009301034123400) (lf 6641611579735509680158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490495625) (lf 1044943975603830854) (lf 13490495625) (lf 13490495625)) (lf 59930162339885)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 7895990184446622285868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327135043605) (lf 90170020102166) (lf 64327135043605) (lf 64327135043605)) (lf 2023663))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 237595) (lf 7379454317788934766616) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 116560447045686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1728715)) (node (node (lf 92919001325703) (lf 107212047908880) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218610196615) (lf 7822194192156302082076) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 1044920335634071572) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845)) (node (node (lf 9731956875) (lf 94568939520044) (lf 9731956875) (lf 9731956875)) (node (lf 11068532865973856059428) (lf 819742001116659742) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 42336231399437) (lf 7969732104954111623176) (lf 42336231399437) (lf 42336231399437)) (lf 16040943791)) (node (node (lf 7822122132367603810436) (lf 6641530507245635469328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579237) (lf 918828888426643500) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 135250937036836) (lf 121510330671253) (lf 121510330671253)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 990878240020267148) (lf 6715425574329711493144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 14362001472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510338135)) (node (node (lf 1006739467) (lf 878296495806578716) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241189) (lf 7822239228152575868956) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 15838961772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040911047)) (node (node (lf 9346855575561) (lf 107214463828020) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062946280693907596) (lf 963857188119035934) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 91268860657676) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275)) (node (node (lf 87421443301511) (lf 774698305040252944) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 819750796135940142) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 16510222454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277079))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 7822320290746845429784) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 14362083414) (lf 4362592303) (lf 4362592303)) (lf 1990885)) (node (node (lf 42333143932933) (lf 10940022812) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160359) (lf 116558702215196) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1044926383417786406) (lf 57729259986953) (lf 57729259986953)) (lf 1049465172316979368)) (node (node (lf 10134659219) (lf 7516717091) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 92365419708456) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758963857) (lf 107761669537806) (lf 13758963857) (lf 13758963857)) (lf 1103514964915290292)) (node (node (lf 7896026202252887867526) (lf 900799096754339856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633258023) (lf 116559910174766) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 130855172161606) (lf 1777753) (lf 1777753)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 6346391613663047041048) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1098979475960266808) (lf 761939) (lf 761939))) (node (node (lf 13745036271621) (lf 3539315) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526040113757855906) (lf 7822131141761518780444) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1044920335097200652) (lf 1614019) (lf 1614019)) (lf 7852564549)) (node (node (lf 7527046286980976582794) (lf 10940039198) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 7895990176750040891422) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 76974940848136) (lf 15638143177) (lf 15638143177)) (lf 130307900154029)) (node (node (lf 117110136283283) (lf 786499) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457376912) (lf 98967589650476) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530437) (lf 107762206408726) (lf 119311307530437) (lf 119311307530437)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 101716973658265) (lf 12214599734) (lf 101716973658265) (lf 101716973658265)) (lf 1810525)) (node (node (lf 110512261111941) (lf 10939924496) (lf 110512261111941) (lf 110512261111941)) (node (lf 127004935774343) (lf 6715398554930970476572) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840311429) (lf 11007123492) (lf 125907840311429) (lf 125907840311429)) (lf 7986815079)) (node (node (lf 96217938927759) (lf 810743601377476654) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292645) (lf 954849988058808350) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 1044931879700856840) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1958063)) (node (node (lf 7822230220957885309060) (lf 702640713149677584) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 116559775957036) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 108862791794726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 810731502253277208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 116561655005256) (lf 1466539) (lf 1466539)) (lf 1585320401457348696)) (node (node (lf 11476787339) (lf 819740898585133084) (lf 11476787339) (lf 11476787339)) (node (lf 31338833158153) (lf 954848888547180572) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 16510050422) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959)) (node (node (lf 149534722326536) (lf 100059853537315) (lf 149534722326536) (lf 149534722326536)) (node (lf 25841409253391) (lf 10604118046) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958091) (lf 108861046964236) (lf 1958091) (lf 1958091)) (lf 2007157)) (node (node (lf 118207768879239) (lf 95667175669776) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025317) (lf 954858784151830574) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 127555697705016) (lf 135804250415303) (lf 135804250415303)) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 55528894341157) (lf 918817893310365720) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 698140414741495816) (lf 4228243487) (lf 4228243487)) (lf 1990887)) (node (node (lf 112709673787531) (lf 878294296917508126) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104984289445) (lf 85769423945756) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745161) (lf 882806692436803640) (lf 57730333745161) (lf 57730333745161)) (lf 1925227)) (node (node (lf 14161207443) (lf 548928) (lf 14161207443) (lf 14161207443)) (node (lf 96218744414351) (lf 7822338313941447966760) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718232147) (lf 129751902421006) (lf 7718232147) (lf 7718232147)) (lf 13798700558169410289718)) (node (node (lf 13745439023113) (lf 116557896908816) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 11677859886) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 130856380121176) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 119309428007061) (lf 711652308303462424) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 963870381587300406) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 7969885260326791331908) (lf 778315) (lf 778315))) (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 756690503600504860) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 96767426281486) (lf 1613893) (lf 1613893)) (lf 16443580645)) (node (node (lf 17043571204103) (lf 92369916002344) (lf 17043571204103) (lf 17043571204103)) (node (lf 15772016811) (lf 7527082316872943042590) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 91268592222216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906480301)) (node (node (lf 99516071190661) (lf 5829855753602429288464) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717953587) (lf 100067101294636) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 972874286602321942) (lf 117112149942421) (lf 117112149942421)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 774702703086764056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716906541208) (lf 963882476215304256) (lf 101716906541208) (lf 101716906541208)) (lf 6241820701)) (node (node (lf 110512261243017) (lf 774708756306296856) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 95667980976156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 1441915) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719)) (node (node (lf 10671480971) (lf 900815593925050414) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125925) (lf 10603724830) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 8560172030501967134728) (lf 13758980237) (lf 13758980237)) (lf 202317723697256)) (node (node (lf 47832447000599) (lf 6641539514444890226704) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 94565516967980) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 12349472824) (lf 1761367) (lf 1761367)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 87421510402190) (lf 819738701508034584) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575925) (lf 963882476886474828) (lf 4362575925) (lf 4362575925)) (lf 193520556802136)) (node (node (lf 42332338626571) (lf 900827138327379996) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318121824421) (lf 10469507100) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 882795697320525860) (lf 15503777927) (lf 15503777927)) (lf 13282160193960349040712)) (node (node (lf 11879456911) (lf 109964249595968) (lf 11879456911) (lf 11879456911)) (node (lf 61026049777679) (lf 6715398561528040243240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958031) (lf 135249326424076) (lf 1958031) (lf 1958031)) (lf 13724904574675183108148)) (node (node (lf 118209782145171) (lf 7822230214356251344912) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296319140) (lf 11677466670) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 135252279214136) (lf 118211661586583) (lf 118211661586583)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 954846691403137048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (lf 1925315)) (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716705222793) (lf 756691603112132638) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 891820483057057819) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059)) (node (node (lf 46731190509587) (lf 954875276826345539) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 116559507521576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 82473304375316) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 98962489475124) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 135255768875116) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 972878684850667668) (lf 711652310450946072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 7896125297933001785398) (lf 35737953542185) (lf 35737953542185)) (lf 104576584825608356753915930)) (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 6641602571436743295004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 738675560972320788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933)) (node (node (lf 9961376916589078724614) (lf 783720904101576748) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 24741897609229) (lf 819741997895434270) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 108860778528776) (lf 13758980235) (lf 13758980235)) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 684626312492679184) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 11543248940) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 107763145932836) (lf 134704738771141) (lf 134704738771141)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 86321998758028) (lf 783709902341521432) (lf 86321998758028) (lf 86321998758028)) (node (lf 1007677) (lf 116554675683392) (lf 1007677) (lf 1007677)) (lf 14832803997)) (node (node (lf 7379454317793297612932) (lf 734173611149213724) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486322024707295297670) (lf 7896017197248293535772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 13154607172) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16040927463)) (node (node (lf 11745222791) (lf 95668451147822) (lf 11745222791) (lf 11745222791)) (node (lf 130304007577741) (lf 918821191845249054) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 78074720927756) (lf 15906480325) (lf 15906480325)) (lf 111830139851395719213236274)) (node (node (lf 84023517546404981246148614) (lf 6641584550441164013584) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 810743596881182766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 15570698344) (lf 65426915254295) (lf 65426915254295)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 954846689523925016) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 117661971955796) (lf 4094074909) (lf 4094074909)) (lf 942183)) (node (node (lf 24740957921293) (lf 954870333855924252) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716705222823) (lf 7896125283639350624284) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259987013) (lf 828753601303609382) (lf 57729259987013) (lf 57729259987013)) (lf 128108608430249)) (node (node (lf 11879456905) (lf 117653516058659) (lf 11879456905) (lf 11879456905)) (node (lf 97318524510375) (lf 783718701655769128) (lf 97318524510375) (lf 97318524510375)) (node (lf 130855441318030) (lf 90169483231246) (lf 130855441318030) (lf 130855441318030)) (lf 16443547861)) (node (node (lf 118209782145159) (lf 918813493921579024) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 7896125293534955274286) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 135253084520516) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 1098963530357309448) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8929278100447367282850)) (node (node (lf 112711552868493) (lf 900809546275553310) (lf 112711552868493) (lf 112711552868493)) (node (lf 6789194545579406164104) (lf 774706001621647390) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 972885282054144068) (lf 128107668906183) (lf 128107668906183)) (lf 62129722712141)) (node (node (lf 46731190509573) (lf 13690830915) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524526761) (lf 6641611587432091074604) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 107762072190996) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 48932092846101) (lf 6715317487938654404632) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968418967) (lf 900818887963639860) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 7969822192339821985828) (lf 119311441666201) (lf 119311441666201)) (lf 3457325))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 101715094462613) (lf 702645111196188696) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 954862083492184116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1044936280431722552) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (node (lf 125905692565637) (lf 6641539521041959993372) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 96766419492876) (lf 581699) (lf 581699)) (lf 7047258149)) (node (node (lf 6346382602072256233604) (lf 89620801650718) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8560118009301034107016) (lf 6715398556030482104350) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 1044953871208480856) (lf 128107668906181) (lf 128107668906181)) (lf 13429720636300764741676)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409704) (lf 783720899605282860) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974726248130400632900) (lf 91269531746326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023615))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 253979) (lf 7527028270378879615000) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 963870382258569270) (lf 101717107974313) (lf 101717107974313)) (lf 1728667)) (node (node (lf 110511187370119) (lf 918841536031588368) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005338443943) (lf 7895981168451274506268) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907571875973) (lf 10403102742) (lf 125907571875973) (lf 125907571875973)) (lf 9003074085041038983332)) (node (node (lf 87420906365063) (lf 107213927219244) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532857727317475340) (lf 100066161770526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 792724803009429512) (lf 59928551661581) (lf 59928551661581)) (lf 1958119)) (node (node (lf 7822230220957885309074) (lf 6715317483540607893520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 11812519974) (lf 134704470204565) (lf 134704470204565)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 7379508360984463310872) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 786496) (lf 1564851) (lf 1564851)) (lf 6510338079)) (node (node (lf 9597722763) (lf 783715955829489692) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174537) (lf 819740900531290140) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 15973179502) (lf 14430052551) (lf 14430052551)) (lf 16040911015)) (node (node (lf 1224988445433233416) (lf 12080930868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1062944631225090188) (lf 963857189192777758) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 11812306956) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 100615985504407) (lf 94567664025616) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 107764488110136) (lf 119311441748167) (lf 119311441748167)) (lf 3326231))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 14362214486) (lf 4362592287) (lf 4362592287)) (lf 1876163)) (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 963856088607408156) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 101166881923128) (lf 57730333745221) (lf 57730333745221)) (lf 1049465172316979368)) (node (node (lf 12013707411) (lf 10939662400) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221927) (lf 11274813480) (lf 131403519221927) (lf 131403519221927)) (node (lf 13691846800) (lf 108861181181966) (lf 13691846800) (lf 13691846800)) (lf 2023543)) (node (node (lf 7896026205551489900678) (lf 109960827043856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 963865984212058158) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 135253218738246) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 119309428007063) (lf 6420178589958019465240) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 12080382004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 7969876246530466807864) (lf 761931) (lf 761931))) (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412490009117514285188) (lf 711654509474201628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 10403037198) (lf 1630403) (lf 1630403)) (lf 7852564517)) (node (node (lf 7527046286980976582788) (lf 10603749406) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11611234443) (lf 783713203023888414) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 81372987424776) (lf 14564270217) (lf 14564270217)) (lf 15906676941)) (node (node (lf 86321931657349) (lf 1597536) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318323159184) (lf 819749694476828716) (lf 97318323159184) (lf 97318323159184)) (node (lf 134704738771155) (lf 108861718052886) (lf 134704738771155) (lf 134704738771155)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 1269899) (lf 6420241640352802766872) (lf 1269899) (lf 1269899)) (node (lf 101717040857256) (lf 12214730806) (lf 101717040857256) (lf 101717040857256)) (lf 6510321749)) (node (node (lf 92919001391241) (lf 9664225296) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059360903) (lf 783712101364776988) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 11141341222) (lf 125908377182341) (lf 125908377182341)) (lf 7047274567)) (node (node (lf 10671497359) (lf 819750800632234030) (lf 10671497359) (lf 10671497359)) (node (lf 97318390292621) (lf 963857187447767070) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 7969822176946659196936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856946281)) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 963864884700430380) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 118758396592166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 98966247473176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 13422559304) (lf 1466523) (lf 1466523)) (lf 1585320401457348696)) (node (node (lf 13624270987) (lf 878301993364799516) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999397) (lf 963856087936139292) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 16509788278) (lf 118210990497927) (lf 118210990497927)) (lf 9076870068535266164902)) (node (node (lf 9731956877) (lf 100066497658934) (lf 9731956877) (lf 9731956877)) (node (lf 61026049810471) (lf 6420241649148895789096) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663119) (lf 118756651761676) (lf 1663119) (lf 1663119)) (lf 1675403390463279156)) (node (node (lf 118209782161559) (lf 6715425569931664982032) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 963865983540789294) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 129754720993336) (lf 119311441649815) (lf 119311441649815)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 112160387203096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 10402988040) (lf 12819292335) (lf 12819292335)) (lf 1892547)) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168319113) (lf 10469769244) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 972878684984377400) (lf 13490512069) (lf 13490512069)) (lf 7449976939)) (node (node (lf 7748434236364146507923) (lf 1597504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 918826689403387944) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 130851414065166) (lf 5839151123) (lf 5839151123)) (lf 16577880279)) (node (node (lf 31337759301653) (lf 117657408552976) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 819754094670823476) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 134154915053656) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 119309428007049) (lf 7526983234382605828120) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558569) (lf 100062001102902) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007711) (lf 8560181070686570725444) (lf 1007711) (lf 1007711))) (node (node (lf 79791760533807327459983364) (lf 3277175) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 828747553117241358) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477)) (node (node (lf 25840603766799) (lf 900812289283219496) (lf 25840603766799) (lf 25840603766799)) (node (lf 15771984011) (lf 810734800788160542) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 11812274184) (lf 1663051) (lf 1663051)) (lf 1067481769849749676)) (node (node (lf 117108257235077) (lf 6346364587667236257808) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 918828887084367916) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 91270471270436) (lf 121510599237829) (lf 121510599237829)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7895981166252251250712) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 112156629106752) (lf 516157) (lf 516157)) (lf 6241755165)) (node (node (lf 6198790635083801870468) (lf 107212584779800) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447522) (lf 810733699129049116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 12348489755) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798663)) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125901) (lf 109961766567966) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7969885227341442498568) (lf 112713566560397) (lf 112713566560397)) (lf 1990771)) (node (node (lf 30238650327059) (lf 6715326490739862650896) (lf 30238650327059) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 11543511084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 13154779204) (lf 48934106587207) (lf 48934106587207)) (lf 3490065))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 104464276209814) (lf 100065759117336) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362575917) (lf 117661435084876) (lf 4362575917) (lf 4362575917)) (lf 843877)) (node (node (lf 24740957888523) (lf 918823944650850332) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716168335525) (lf 7822320292945868685340) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 891802896575283236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282160193960349040680)) (node (node (lf 97316510998665) (lf 112155286831139) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142112669538808283150) (lf 783718698434543656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681671) (lf 972874285931233292) (lf 16040681671) (lf 16040681671)) (lf 1675403389523623988)) (node (node (lf 100615985488007) (lf 98965710602256) (lf 100615985488007) (lf 100615985488007)) (node (lf 1098979476296319124) (lf 900815589428756526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164759) (lf 108864805060676) (lf 135804116164759) (lf 135804116164759)) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 882790748243132424) (lf 1564847) (lf 1564847)) (lf 1925283)) (node (node (lf 95117487743109) (lf 819744752982736926) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521225897) (lf 7822176178857304195102) (lf 128105521225897) (lf 128105521225897)) (node (lf 14564270279) (lf 891820488761327684) (lf 14564270279) (lf 14564270279)) (lf 16040943787)) (node (node (lf 29139004497941) (lf 954875284275494988) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 963862685677174824) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 90169885884436) (lf 16309215443) (lf 16309215443)) (lf 16577650871)) (node (node (lf 48932092846103) (lf 6198808653873847435288) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 12080119860) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 135255903092846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 7969822186296669536392) (lf 86871619387416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 918834385984782390) (lf 35737953542169) (lf 35737953542169)) (lf 1810643)) (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 6715389547731715719196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901)) (node (node (lf 9961448974183116652550) (lf 810742501865848876) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 59926403964965) (lf 7527091324072197799966) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 118756383326216) (lf 1925323) (lf 1925323)) (lf 1648378493627318318)) (node (node (lf 117110136348821) (lf 7822104113566684741648) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 7896107278036934131756) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 108862657576996) (lf 119311307415701) (lf 119311307415701)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 7527055291976643887128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 14227767360) (lf 516139) (lf 516139)) (lf 1810637)) (node (node (lf 7379454317793767399558) (lf 711654507528044572) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 810733701276532764) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 13288824902) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577798375)) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 112160789856286) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 81373255860236) (lf 13758931085) (lf 13758931085)) (lf 16577896691)) (node (node (lf 87421443301523) (lf 6715371526736136437776) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 15839133804) (lf 65426780905495) (lf 65426780905495)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 963853888912883736) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 116555749523540) (lf 4094009373) (lf 4094009373)) (lf 106994141370981130044981282)) (node (node (lf 42333143965709) (lf 89620667432988) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824393) (lf 918820092333621276) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 882796796832153638) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521)) (node (node (lf 792713258540826760) (lf 10939531328) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524510351) (lf 95668786282536) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679561) (lf 91268994875406) (lf 1679561) (lf 1679561)) (lf 16443547829)) (node (node (lf 6715326495144419672198) (lf 954842291477413904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 918829987938271278) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 118760544075846) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3473695))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 10201333784) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 1107970729612066824) (lf 175926223028284) (lf 175926223028284)) (lf 1876069)) (node (node (lf 95118293049477) (lf 900827138461597726) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118009301034123428) (lf 7822194193255813709854) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 972885279906660420) (lf 128106595147913) (lf 128106595147913)) (lf 59930564993069)) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526737) (lf 6715398563727063498796) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610181) (lf 108861583835156) (lf 64327403610181) (lf 64327403610181)) (lf 2007261)) (node (node (lf 48932092846089) (lf 702645109048705048) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307448473) (lf 828759099599945766) (lf 119311307448473) (lf 119311307448473)) (lf 3506477))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 119307280507029) (lf 85772107743256) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 116560312827956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311240331416) (lf 1062950678941237304) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229436549) (lf 711654507326717980) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 828747552983023628) (lf 614467) (lf 614467)) (lf 7315693637)) (node (node (lf 7526974222789667537028) (lf 86867861594142) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 783713200876404766) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1071984265065775208) (lf 119310502109321) (lf 119310502109321)) (lf 15906726093)) (node (node (lf 99516339626131) (lf 786467) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 95669054717996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762089264516544363790356) (lf 11812388886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1958079))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 1286299) (lf 756688306724732952) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 963870383332311094) (lf 101717107974297) (lf 101717107974297)) (lf 1663131)) (node (node (lf 92919001325701) (lf 89619862126608) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 774704904257503260) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 738675561106538518) (lf 125908377247941) (lf 125908377247941)) (lf 1892455)) (node (node (lf 96216999387271) (lf 11544059948) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856059404) (lf 900806791725056030) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124504285601153092) (lf 828759097586679816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16040911023)) (node (node (lf 7822230218758660702340) (lf 702640711002193936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 7896161321232462676012) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 101166210285606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 7527082313574408159256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 917568) (lf 1564843) (lf 1564843)) (lf 6376054815)) (node (node (lf 11476770955) (lf 878300893853155356) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 16375832692) (lf 15503794375) (lf 15503794375)) (lf 16577781959)) (node (node (lf 149534722342924) (lf 12080144436) (lf 149534722342924) (lf 149534722342924)) (node (lf 1062946280693858444) (lf 117658348077086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 101164465455116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643)) (node (node (lf 118208171548823) (lf 6715398548333900709904) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 900815587818078254) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 108863999754296) (lf 135804250415315) (lf 135804250415315)) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 7822338305145354944536) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 917600) (lf 4228309039) (lf 4228309039)) (lf 1876131)) (node (node (lf 86321394720907) (lf 13087506460) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716705222821) (lf 963856089681149980) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166948361) (lf 108863463579718) (lf 48933166948361) (lf 48933166948361)) (lf 128108541313192)) (node (node (lf 14161191059) (lf 13087146048) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 7896107275837910876200) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 118756785979406) (lf 1728595) (lf 1728595)) (lf 1684411689229533238)) (node (node (lf 7896026205551422750854) (lf 7822338300747308433424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 117659421818926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 127557845188696) (lf 48934106603545) (lf 48934106603545)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 6641539518842936737816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 12080513076) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 8560172056890246201400) (lf 1007709) (lf 1007709))) (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526037914533249156) (lf 711654510547943452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9530466318) (lf 1663171) (lf 1663171)) (lf 6778560549)) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 82472499068936) (lf 15638012041) (lf 15638012041)) (lf 15906676909)) (node (node (lf 99516339658901) (lf 1597552) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 118757322850326) (lf 119311307530389) (lf 119311307530389)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 101717040857240) (lf 13422362688) (lf 101717040857240) (lf 101717040857240)) (lf 6510321741)) (node (node (lf 110511187435657) (lf 13087408144) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 7527055294175667142684) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1441819) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535)) (node (node (lf 11745239183) (lf 95668450885678) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577771) (lf 86867861569566) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601103884) (lf 7305793433487435923464) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 202317723713644)) (node (node (lf 30238650343447) (lf 6198817656675055681552) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 963864885774172204) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 127554489745446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 819738699360550936) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 954875277631717452) (lf 1400987) (lf 1400987)) (lf 193520556818524)) (node (node (lf 7453250302387237781643) (lf 89620667170844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 85768349941788) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 747687708499165220) (lf 15503909063) (lf 15503909063)) (lf 1908841)) (node (node (lf 97316511015049) (lf 107214598307894) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637770711055) (lf 774711501327269928) (lf 34637770711055) (lf 34637770711055)) (node (lf 1958087) (lf 127552744914956) (lf 1958087) (lf 1958087)) (lf 1675403390463148084)) (node (node (lf 100615985488019) (lf 810727102059282448) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 95663954591790) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 130854232637496) (lf 135804250415255) (lf 135804250415255)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 7896161310237346398232) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 738675560167014408) (lf 12819292319) (lf 12819292319)) (lf 1892515)) (node (node (lf 112710479093899) (lf 878296495940796446) (lf 112710479093899) (lf 112710479093899)) (node (lf 128105521160357) (lf 10469900316) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 1044936279022436408) (lf 119310502125765) (lf 119310502125765)) (lf 7315742763)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 112161460944936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 135249460641806) (lf 14430150867) (lf 14430150867)) (lf 16577880247)) (node (node (lf 48929945346069) (lf 9664462864) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 100067638165556) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 135254426697816) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 828746454143238280) (lf 7822131139562495524888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 12214337590) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 8560262135479863541828) (lf 778267) (lf 778267))) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 756690505747988508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904130) (lf 1044920335231418382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638241445)) (node (node (lf 25840603750411) (lf 92369916264488) (lf 25840603750411) (lf 25840603750411)) (node (lf 8633859947400709554314) (lf 810734801861902366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 101164197019656) (lf 1679563) (lf 1679563)) (lf 1957999)) (node (node (lf 117110136316053) (lf 6420151563962208682000) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 963864884029161516) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 11812503588) (lf 134705007239381) (lf 134705007239381)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 774702705234247704) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499755) (lf 13690830912) (lf 499755) (lf 499755)) (lf 14832804045)) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 7379508363183486566428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 12349300792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798631)) (node (node (lf 96217938911367) (lf 954858784151855150) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 7822338308443889827870) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 8560181037701221892104) (lf 130305886871693) (lf 130305886871693)) (lf 7986913395)) (node (node (lf 47832447049751) (lf 711647910256951312) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 11543642156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 13288996934) (lf 65426915254343) (lf 65426915254343)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 104464276209806) (lf 900803493190172696) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362575901) (lf 13690994764) (lf 4362575901) (lf 4362575901)) (lf 942181)) (node (node (lf 42333143932939) (lf 918841536836894748) (lf 42333143932939) (lf 42333143932939)) (node (lf 92919941079177) (lf 109961632350236) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 972867689868099620) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744)) (node (node (lf 9731940489) (lf 112161125400640) (lf 9731940489) (lf 9731940489)) (node (lf 11142328850567594852390) (lf 7822203205952626606120) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 81373390077966) (lf 16040681615) (lf 16040681615)) (lf 16443662549)) (node (node (lf 118208171532423) (lf 819734301314039824) (lf 118208171532423) (lf 118208171532423)) (node (lf 1098977826827436180) (lf 109962840309806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 118760409858116) (lf 135804116066455) (lf 135804116066455)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 963853889584152600) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564831) (lf 972862740790706184) (lf 1564831) (lf 1564831)) (lf 1990851)) (node (node (lf 95118293082253) (lf 89620801388574) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289417) (lf 756691606333358110) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012103) (lf 891820486613844036) (lf 15638012103) (lf 15638012103)) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 112161125564492) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 117659019165736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 11812372500) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398)) (node (node (lf 31337759285257) (lf 6346382606463792283672) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 7822320306140008218676) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 135256305746036) (lf 119311441764553) (lf 119311441764553)) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 972878684850667656) (lf 6346436649659320827928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339638497305) (lf 112162400469046) (lf 31339638497305) (lf 31339638497305)) (lf 1810635)) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 774704902110019612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 96767426330644) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845)) (node (node (lf 87420906365067) (lf 94568939257900) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 7896026205547059920926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 127552476479496) (lf 1663115) (lf 1663115)) (lf 1958123)) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 118758262374436) (lf 134704738771093) (lf 134704738771093)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 120956816408724) (lf 783709904489005080) (lf 120956816408724) (lf 120956816408724)) (node (lf 1007679) (lf 117654187327552) (lf 1007679) (lf 1007679)) (lf 14832738461)) (node (node (lf 7379454317793767399556) (lf 756694358065217564) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31338833174565) (lf 98966515908636) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 14496784472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638257863)) (node (node (lf 6420178585566483398790) (lf 11677491246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 792728653582860428) (lf 954849988864278558) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906611405) (lf 82472767504396) (lf 15906611405) (lf 15906611405)) (lf 16443662547)) (node (node (lf 100615582834835) (lf 756683906530738192) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 819750793988456494) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 15973351534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162391))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 83569326686232) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 14227865684) (lf 1564735) (lf 1564735)) (lf 1892581)) (node (node (lf 42334217707533) (lf 85768349966364) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104984289447) (lf 112160655638556) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745223) (lf 891803996086911014) (lf 57730333745223) (lf 57730333745223)) (lf 128108541542600)) (node (node (lf 1543675923) (lf 6442999872) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221931) (lf 98967321215016) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679505) (lf 11812323342) (lf 1679505) (lf 1679505)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 79172353916944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424767508519) (lf 112161863598126) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270018969750) (lf 127556637229126) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 125906229469349) (lf 6198817663272125448220) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028280) (lf 10403020812) (lf 175926223028280) (lf 175926223028280)) (lf 7315726437)) (node (node (lf 112710479093893) (lf 918823944785068062) (lf 112710479093893) (lf 112710479093893)) (node (lf 8560081976655523119240) (lf 774706003769131038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14564270277) (lf 1044942876092203076) (lf 14564270277) (lf 14564270277)) (lf 62129722662989)) (node (node (lf 83418980840614172431630340) (lf 14227767363) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524493969) (lf 783720897457799212) (lf 97318524493969) (lf 97318524493969)) (node (lf 48933972254741) (lf 118757188632596) (lf 48933972254741) (lf 48933972254741)) (lf 1941725)) (node (node (lf 10330573028832560988180) (lf 7379400274593406222360) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647496) (lf 1044931881714122790) (lf 119311374647496) (lf 119311374647496)) (lf 3522861))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 101715094462601) (lf 6198817661073102192664) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 963869282746941492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 1071957878195994680) (lf 778333) (lf 778333))) (node (node (lf 40133315338247) (lf 3424627) (lf 40133315338247) (lf 40133315338247)) (node (lf 6641602578041397330052) (lf 7526983236581629083676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 882790748511567884) (lf 680003) (lf 680003)) (lf 7315693605)) (node (node (lf 7527046280383705464964) (lf 107212987826206) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154485291) (lf 7527055295275178770462) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1108013062084804712) (lf 128106595131529) (lf 128106595131529)) (lf 15906726061)) (node (node (lf 117108525670547) (lf 1335392) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409680) (lf 810742495222071340) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632852) (lf 101165136543766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16510730430))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302683) (lf 756688307798474776) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 117659958689846) (lf 101717107875993) (lf 101717107875993)) (lf 120960373571738)) (node (node (lf 110511187370117) (lf 9663963152) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875314855) (lf 94568469331996) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 1044920335768289302) (lf 117111747289221) (lf 117111747289221)) (lf 7449944167)) (node (node (lf 9731956871) (lf 13087637548) (lf 9731956871) (lf 9731956871)) (node (lf 11068532865973856010252) (lf 918821190502973470) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249052438445024641036) (lf 972874285662797832) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16040911023)) (node (node (lf 7822230220957683957892) (lf 7822122127965194256400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286629) (lf 954857685445673004) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 107763280150566) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 10551960965571011592206) (lf 7896017195049270280216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 112163608428616) (lf 1564827) (lf 1564827)) (lf 1585320401457348696)) (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241161) (lf 918820090991345692) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 16509747227) (lf 13490512007) (lf 13490512007)) (lf 16577781927)) (node (node (lf 149534722342920) (lf 13087703092) (lf 149534722342920) (lf 149534722342920)) (node (lf 1433647) (lf 10603986974) (lf 1433647) (lf 1433647)) (node (lf 1663175) (lf 107761535320076) (lf 1663175) (lf 1663175)) (lf 1108019665060905138)) (node (node (lf 100615582834823) (lf 783705504295010320) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973625493) (lf 918829986595995694) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 118759604551736) (lf 119311441748119) (lf 119311441748119)) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 29140078370853) (lf 7896125281440327368728) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 698139315229851656) (lf 4228309023) (lf 4228309023)) (lf 1925351)) (node (node (lf 95117487743115) (lf 756694358199435294) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318121808009) (lf 117658213859356) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 118759068229720) (lf 57729259970569) (lf 57729259970569)) (lf 128108407095464)) (node (node (lf 12013723795) (lf 1335360) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 109962437656616) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 127552879132686) (lf 5839167571) (lf 5839167571)) (lf 1684411688424226870)) (node (node (lf 1253401) (lf 112159850332176) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 129756868477016) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 918834384642506806) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 7969885253729721565240) (lf 778323) (lf 778323))) (node (node (lf 40134926016521) (lf 3162487) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113556504708) (lf 86871887822876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (lf 15906709733)) (node (node (lf 25839664226315) (lf 783718705078321192) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745452171) (lf 810734798640676894) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 90169080578056) (lf 128107668906121) (lf 128107668906121)) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 5756068777307456864272) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 819749696624312364) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 135249997512726) (lf 134704470319301) (lf 134704470319301)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 6715389545532692463640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717040758936) (lf 954875276826345536) (lf 101717040758936) (lf 101717040758936)) (lf 6510321693)) (node (node (lf 110512261177481) (lf 734172511369134104) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875298439) (lf 783712103512260636) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 1441947) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927751)) (node (node (lf 96217938911371) (lf 107214061174830) (lf 96217938911371) (lf 96217938911371)) (node (lf 95119232770189) (lf 86868935311390) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980293) (lf 7969876220142187741192) (lf 13758980293) (lf 13758980293)) (lf 202317723713640)) (node (node (lf 47830836387863) (lf 6420178585559972954128) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325524299813) (lf 117659287601196) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834291348) (lf 135251071254566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 855771350710796430) (lf 7822239225953552613400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 104465551409306) (lf 116561923440716) (lf 104465551409306) (lf 104465551409306)) (lf 193520556818520)) (node (node (lf 1155085) (lf 107212853215260) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 85769423683612) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 828752501791981604) (lf 14430036103) (lf 14430036103)) (lf 62129453998121)) (node (node (lf 9731956873) (lf 12214362166) (lf 9731956873) (lf 9731956873)) (node (lf 61027123585063) (lf 94569274638376) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630351) (lf 134149814779916) (lf 1630351) (lf 1630351)) (lf 13724904574675183108148)) (node (node (lf 118208171532435) (lf 7527082309176361648144) (lf 118208171532435) (lf 118208171532435)) (node (lf 828761849185206420) (lf 95665028333614) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116164807) (lf 134152767569976) (lf 135804116164807) (lf 135804116164807)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 954846690329395224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 747682759421771784) (lf 1564855) (lf 1564855)) (lf 1990891)) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 112711552835723) (lf 112711552835723)) (node (lf 128104447385737) (lf 6420223629252828135454) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 1071957876786708536) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 954855486422417448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309199059) (lf 972874286065451022) (lf 16309199059) (lf 16309199059)) (lf 16577781975)) (node (node (lf 31337759301641) (lf 9664593936) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 963869282075672628) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 135255500439656) (lf 48933972287513) (lf 48933972287513)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 972861642219094152) (lf 7895918115857467949080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 8560262136579375169606) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 92369446043676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926090784102505085681668) (lf 10403086356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443613413)) (node (node (lf 25840603750407) (lf 11275624488) (lf 25840603750407) (lf 25840603750407)) (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 107761266884616) (lf 15772262603) (lf 15772262603)) (lf 62129856929839)) (node (node (lf 99516339626117) (lf 6641512492847125954576) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 94564442964012) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 101166076067876) (lf 121510599237781) (lf 121510599237781)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 121506572181645) (lf 94568200896536) (lf 121506572181645) (lf 121506572181645)) (node (lf 499739) (lf 963886874261880896) (lf 499739) (lf 499739)) (lf 1810645)) (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 7527082315773431414812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 12349038648) (lf 1630279) (lf 1630279)) (lf 6912794663)) (node (node (lf 10671480967) (lf 963865988708352046) (lf 10671480967) (lf 10671480967)) (node (lf 130304007577765) (lf 7896125284738862252062) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738501) (lf 8560262102494514708488) (lf 14832738501) (lf 14832738501)) (lf 7852679219)) (node (node (lf 84023517438318590189256710) (lf 86871082516496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 810743594733699118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 14496956504) (lf 48934106488855) (lf 48934106488855)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 855771350710796430) (lf 918817891968090136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 963886874932985940) (lf 4094074925) (lf 4094074925)) (lf 876647)) (node (node (lf 15944059559941) (lf 954852741669879836) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104447402149) (lf 7822338307344378200092) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 1044925283906158628) (lf 48933166964805) (lf 48933166964805)) (lf 13282128667113555558440)) (node (node (lf 11879456909) (lf 112163272884288) (lf 11879456909) (lf 11879456909)) (node (lf 11142328850567594852366) (lf 783718700582027304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 82472901722126) (lf 16040648847) (lf 16040648847)) (lf 16443662517)) (node (node (lf 118209782210711) (lf 100065222246416) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 7822338317239982850094) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108004270019068102) (lf 127556503011396) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3408159))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552453) (lf 963853890657894424) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 1044920334828765192) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990819)) (node (node (lf 112710479126669) (lf 107212987432990) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160329) (lf 92369580261406) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 972885277557686299) (lf 13490512009) (lf 13490512009)) (lf 1941613)) (node (node (lf 46732801155093) (lf 112163273048140) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 11275075624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 101165002326036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1007731)) (node (node (lf 48929945329673) (lf 6420169582758764707864) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418983) (lf 7896107282434980642868) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764505) (lf 828759099465728036) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 972878684850651272) (lf 756688304577249304) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 954863183003811894) (lf 35737953443865) (lf 35737953443865)) (lf 1810587)) (node (node (lf 92918464454791) (lf 878297594512916496) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059377319) (lf 7527046286976412385308) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 828747553519894548) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813)) (node (node (lf 96216999387275) (lf 107213926957100) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068316684945203691532) (lf 819742000042917918) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 135249057988616) (lf 1679437) (lf 1679437)) (lf 16040943791)) (node (node (lf 6641530511650192507012) (lf 6346382602065745772560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 127554355527716) (lf 134705007206597) (lf 134705007206597)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 120956816408716) (lf 95667712540696) (lf 120956816408716) (lf 120956816408716)) (node (lf 417835) (lf 117655261069376) (lf 417835) (lf 417835)) (lf 1810589)) (node (node (lf 1138699) (lf 774708756574732316) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 819740898383806492) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 15570526312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257831)) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 116558836432926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480269) (lf 90169349013516) (lf 15906480269) (lf 15906480269)) (lf 16443662515)) (node (node (lf 118207768879251) (lf 92368640737296) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 7896026214343152943150) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 16376004724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 10201071640) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 117655261151318) (lf 4362592311) (lf 4362592311)) (lf 1925349)) (node (node (lf 24740957888517) (lf 107212853608476) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716168335497) (lf 954848889352650780) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964745) (lf 972868789379727398) (lf 48933166964745) (lf 48933166964745)) (lf 128108541542568)) (node (node (lf 3422724115) (lf 13087014976) (lf 3422724115) (lf 3422724115)) (node (lf 105015240155303) (lf 819747497601056808) (lf 105015240155303) (lf 105015240155303)) (node (lf 1646737) (lf 101164599672846) (lf 1646737) (lf 1646737)) (lf 134705544077493)) (node (node (lf 7896026205551489900690) (lf 9664200720) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 30239992635415) (lf 954858784957300782) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 129755660517446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011896) (lf 738675560435449868) (lf 175926223011896) (lf 175926223011896)) (lf 7852597349)) (node (node (lf 112711552835717) (lf 918841536971112478) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 94568603549726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012101) (lf 972886381565771846) (lf 15638012101) (lf 15638012101)) (lf 62129722466349)) (node (node (lf 86321931657363) (lf 14228676692) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390276241) (lf 7822203208151649861676) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327403610133) (lf 135249863294996) (lf 64327403610133) (lf 64327403610133)) (lf 16376496348)) (node (node (lf 10330573028832560988168) (lf 7526974227183351070744) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135801968320663) (lf 918833286473154612) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647448) (lf 7969822193439333613606) (lf 119311374647448) (lf 119311374647448)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p29476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c1ab4f078d420a3a2c8c5910c4d3c1609880269e0707340b383d508593c0623584009dff05840ee4efd81ba2b6a43cc81510f11e2e3c5887284df096401a831d04dd3bee0b081a49df3066c1e94ef7818604f277ac0c3020d396e1138e5b0c4d3bc60c38ef09de7097c15cc6c70571204e22088231025201e44a88069de318e423f4eef867e0d14185810484ab11c412a4eed81860412775c22b044a0412774c56f0e8d3b9e130830b004d3b961ee829a9dc71e843c5c78b105e12f2770c0190cf13b7e35b84bd890612f276ec48300d212fa3a8c68b04e61d443f2888b9102222a76dc393089d3b6612f86c30cf13b5e72087a09dab05a42e385769da702543f0c7e11da322643d14ecf9c8221ca766c82f112e1e82422c89510893b2e24485051d9301142594ec78cf21d043134ec58d721b7a761c0090fbe225c3c44ec188aa11e224cc481093112e624184b89d7f1f7c75ec897105d3ae66ca8db90582368a73fc25904dd39b603680b49c931cf43134da987521a0c01c827090131a0427186d68fd710843f588971011369e18480c90279095e0b081a08217071412b4109821200340854d8388da39226b5c60b0c9535a61118467035a09226b3c7590eaa19e26aac6410fd31934305c47b0a5b219c434881e84a7089c12945298a52182c29642eb8b7e06a63cc87d88347068c00781a8817b0974021869f07920bac14640bb817a002c05d47c780da02ea3c7c04f095d1e36004878f0f1914c60638531020d1aa644a87c6810f11cc3c340858d2612b2002c25f07de0b8415b400380b2016c02e8057027e021c04280051ac6362c6da8da900aa0d8412f86a90d4a1b1c361800305620fec3c347bb8d0609ba001c0551d763774001800105a2366c34187ba8d53015475d8ddd04be000c00082b505720b441ff8d9b1bc61a0c35487bb8dae21d43c787e104de0c5c1c3400580b2015c002854f1aad001600280570a9e15346b54005810a020c043805b00ae015473f80051d721eec75d854f1acd1eee12f86c906c2359c27a82dd0fd23a42002ce7f010a020c043805b00ae1eec75c848b00aa1b2473e854f000a134c0e58a628f7739fc6c180850106021c02d80571d720d84364825f0916015400284d30f761fa66d382b68f770a7c60b400584be13cc2758d651ac21fa473680051ab2148c6aa82d11ad2013419b869b05151e4e3c987ba8b3f1724269458f8b1e167c3134ebb84be1afc16e82b49d630e6c2274e91891613d435e84d29bc30e4c201480b9d3e202a6efc16103c1369e0e58a209b07016402d805700aa0f646ef8da71aae360c6c283611cf9377e1ec8085010e016c02e805700aa000c0008d631b6a36a41b0825f05720ac432e86670d4a1b0c35f82d11bc237746cd86830fd21b5c74888750f1e1f841378317063a3ac46ef4da780b6015c6d38eb98a9e356a75bc5370c4d369e02a83d91cfa1b24245813f00b6015c75b8da709d6134c2e885470a9e322c31385370ac53ade1ec805504be1b2415b8e7d010a021c02b8e7f06c60d8416e82d11ad6359c3f48d589cff017402b8e7e9d5f12247574eb58912097402880269d6715b43134eb18a721c4a757c4b50ab612ca756c6350c4d3aae75286d69d531e4c4464ea78a8e17443134ea59d3e21d2751c6a100a212c2750c85d10553a7e44c87e09d3b16c42f94e9b8e761dd23f4c6a70d02000c0008e6d0dae037443c826f0f2f1e5c3f440cd84560332002c57d00093a661af8359089d001600280010d021a9c36b8e6b0935214644088509d0f09dc013479f8fba19343cf886a8fab3a1c3ea4e978d361c4a6d3cd611b660d846d34e9585721b0c36387869d271b1c15b4e919ba639f46d34e8f84be0ae2746c16703b53a2e0b081da9d130c241bc83729d0f227442f4e858332061c01341938306064c0134e8386120dca11ec63904793a0631a85a69cff35742a78db484ab089c09d82549ceb089473a4e7d84be1b2415c4e6d8d4e39b273dc225047d1ee644087b890fb224443e4e799132209a73bc6c9056d212644e884890971ecc43047f791361fda3ccc799109539be1128e6e9ceb18f411f4e73905621743f34e718c761512716c63d1c5939be31f823e9cdb0014000868109321b5c735c827113221d2734c30906dd1b9e35d86dc8dcb1b9432e86e69107067425385ae8f371e6c4414e6788920dda732c26104c6113a731c30906813986388877e9cbf0b046d04e4b88be392a3e5c8190f67226c3e5479d903e05143ce87b29cbb09d419e4e5b82d2094a72cc8191003226c4004e57891a123c3134e558ace16fa729c0ff04fe0d0a728c3931c9f0c242274e4d831a11fa725c38f07cd392611381c304a5391e17983889c8b1a742594e438fbe390644b87ea9c7f033c0a24e3d82263572410c79f104121b63c5886d0cb51ffe44e87fe9c7705840134e39844e095271bc56d0b5138d613d82fe9c67088c231847b049638c640b8e2f913a1f52716c225020208fa715c4611c531154110847b01b2207c11a87d18f3a1f42713c22101b208d4712c1451c471f2c44d87ae9c4338845d180db1385388606c80e313cd08f6112818f047911fe112823c88fb11fc219847c9c3f0884317845504653876111864308c60922328c0b1043d193e32886070c9d386e20a845f08f9386637a844d0c4d) (ReplayFast.packedGroup 6 0x884119424584460912125c223049509b612c826c84e70964139426b84b209aa138c25904e108d61108234845f08841174231844208c224ac4810929125e240849690b7103c725424984460922123c223048d0a7612d829c852b096c14a44bf890612fa14cc25b05310a5e12d82968983120c260482389c63ed23eec8230fb91f4e41187d28f6b208c3da481590d2219a3cac8150f291e9e40a87a6906f217441b483f910a20fa3d8c8850f61215e44a8856901f226c407479191361e4241dc89b1075204644e88109007227440148599102224a3c4c8970f111ce6444873890af221c39c465b90e2196a30cc85b0c31215642c86189023215430c480f90ae1862220c81108811e46407844080131e4400447898f1200223cac795001108ee112823a9ebb018c7ae42f784260bda7a8c0691ea1102624584089eb3137c7ac4f0784ba3c1a137c68704dd3b562478ed49dbf01a476f410b844e042a6d4c2cb1b511e3e244878e810b1224042416b845205aa18ac26106290ad612f82b48567097c1594239844a08e2120c22504810a3e12e828e851b0974146428984ba0a22145c25d05150ac612f82b0895f122425744b5891212d2269c48b09a50e76131839c8aef123c2bb428784ba0a1a128c22704a1093e113824e8963122425844ad891212b21ffc07907fd3e1e3628f86800b01e40024f5b84c23d6a75dc0751d7539f603e8e7c9d4712247514e618c7639827e4c53b09613f1e224844508053f162b685d68f8f0b6c0a687c69f8706ec0134fc1823a009a767c4e31d9d3efe16f8e7685371ab412d8e9305353ef6037825f05b60d8415a4fbb8a3a189a7dcc72b0da13cbe2718f2e9f6f05347a44fb580763cba2a0c6990a8139462358e509f670e7c0d247f3902a1fca7b4c2c51ed13ec61f4844e9e4b01142828f248f171aac3c54ecf807620247358f2e875b0b141d64e939d9e1b5a1ffc25f07fe3a4a7d7c78d10613eb631085de9f570d1c08d4fa984be0fc436382b2856f097c15b82b507d23a6211fc63d047d3d5e12f8f569f4f2184421c89b10853cbe24086811e5d3e9616c8e7690f3016c36b88791f293e8e3e584769f23120c7c84fa19c92189c0b485769f3f059431345918b42164224dc48109353e7633f86d69f37096c14d4f6984b61ab47b44f5b8de23d6a7a0c25b1eba0d447a04ee38d563b8a7ccc14101290ae603c825f07fe0ae27cbc6ab097939de12f8e769f2b00b40fb80969f2704cc0134f918b6e12fa73bc3ef1ced3e3e06386269f1b19fc7854f578d8e3d5a43cc8790f4d3e2e39480869f131d9c04b4f7f841a3dfa27cc07b09f116362c686269f0f122c03d85d509a53e1617a86e0800f001c08d48998bd629ca43dc89910f53e0e28a862691231a242c0874e8f53225c3d4487f912221fa7c0c20f1eff010405c4f7d8b3218027a7c6930b363d3a406c89d101a11027bdc15d03da15f401d817c9ef33dc47ae4f759eea024a7bbc68f01313dd63d38815107212ee24184ba9ee70f6c7a8484f841e010405a482f905e225c42785f290a7097c73b45af840202e22d5c5ab0c3616ba3e1c15d0afa06e42f987c3102a214a259c48909653dc608d87ab106508ee31c823a9edf1a447b6c6bb0dbd1b8e35f82e30a0e1b8a7b5c03b0afa057424d81b9104a1ef644b87bc9ed30f6c14d4f678c42175a2a0c489009615027b2c3bd089d3d3602e8f4d012d3c8e0ae81b889f31af424584f91e453d8e2b886269d770d8475d4f618cd619b401345418a8612c2299c5410a66189a7afc5cf0c4d167e24586bb09f2167a7aec6af09793d6e1ad832d01920c527acc05d1e950ff61fb83fd089d3b9627786e090df2264437865a9d53097c15b482b9d5220aa447c897111d1b8e34986e28d6b1d9c049409b84b6016c35a8ee481331bbc38940018132000404d4f5787e20ada7aac4810062126a6efc2031bbd3d3e2448f4e9da31ecc3eb48278622113a3b3ced1104d1d963b386590ec93d4e0188f389e9f013c7a74f5184b61adc14d40058d7e00127a7c50309653d0641b8f4105313d363d3881510723b7a7a5c4830d6616d425f4f4984260bc405d4f1d88ea094a3f5c8770dad0eb61ed83ad0fd63c727a3c00b00361a742cc84b29e8b0cac2274f439cf220c27a0c85d0fe13cfe33e86d69e7b171c3134f3b8dae3af44394f3989021a242bd849a9d93122c2788ec89e6f17dc79ac56d0bb51cee39d869d0cf13cbe2be849a9e5b120403384d90b763cb479781b89e67181426185fe9d971a742cc8eca9c8b12247224f31890612fc0db8f2f8f8220d2796c6b30b7612fa795cf0b00ba3ca643b8f27812e1e9642e87a49e4b082403680b888131b1403884d2880f101c22184089b5309646d44f1d84b63c723f7c7ef0f5722443d54f238b96134a790c00f0016076a78fc00b03b93c76356806505351f0644087c085ef0bdc28780ba9e3709ec0ce83d69e33130c2eb4e7780fa39da78bc18f0c7216a278ac4ff0d261b720f1c1e31aee07dc6e341e383ea07ec6be41df83c6005c0ef4f139e263c546cf82c91b913c5616682cf1b2d3c4e68e8d150596343a788c4630c8635aa787ca4b083e2fca6b8cd711afa371c0f58d8c9ae33c3c6bb81f31ae13c3e0fc81ed1b0d3c360b0819e847f03b411f47f9910a1fe23fec8230ff93c2e35586d69e13)) (q (ReplayFast.packedGroup 6 0xad22e4c5c90809452e23184789e9706bc123482f8b6a20bc7a5501f8d9201f480f514987920a228a3c0e3046945162f589e2a287098412f836ca28318e40658626a27f18bc85a513d9cde011c882513b839e075401351398bba177c2b68604a1ff0f3487f5137861e0dca89ac7570eb619e2899c46d03ae094a898c6690cba1d82897c62f221944b623681c3049d44ae0e28250a2530714129512788da074c12751258c5e4434891c84b0c954486317910d223f212c326511d8faa193a88dc64f028a1ed63da886aa233023c0a451178d3a3ed4259911581fa0902889c24b064f1f543254323864e10d419151118bee43d2887c10d0ab13eb67d68558a21b116c06c8234a21714542a25109854a101a883c5670bca161a882c63f08fd440e0c683d6a203114c86d50ff8d3e0a3a87ec63f1c9943ee21382a505f143e6267855886eb1ca41b8c375088a0dc211dc18f047543de14f84069c131dcc70450f5831e169a879c1c9043943c636382b2a1df15d40b550ed80ea0ac2704c1cb0809381670287791c1143ae28e80cca1d3063411c50e78d360a2a872c16521c71d042bb50e187de01e474550df8e86000a1dac43f0769437634f869b0efd39d607b8e74a1b70c1c19241218a3a048286cc2ab1e01435e37b8342a1a303cc86850d586120dec096872908e60dca869c275079d434607380268243048406650cf86fe09d417c50cd87260f4a865c699096543261528400a18f1a7425848478d860aca3e9c7d3108d431613a90c121871de419f50c184ea0f4285fc56d0bb142f607a8e6ea17706541e950b980ea009a85bce490ec142d60b98232a1670f54858c449067d42be308852aa15b066c23f458b8b16189a855c38f101942a6293883f0f9d429e34f8288a14b124429250a381ea39ea7b9c04f1ee5428614f836ca13f0374089909d8496426e0a287b10fb5426602d84df0d6e025c76684bea12f010c1454fa189f63e82772c6931dc9425683083ab0841424e02381a7044a08dc3134e3b80e638ea848c6b70531000e0b1839c8003025c0018000a11f00c40fd8f399f123ce27e9c6950dbd3cbe0168f950ece3cba2c0c5811fa50dae03a836aa11b1ab436b48098d5a2022845c047034e39947a05089805a1394813508780920a2a801c4fd200541c63509070a10b1f841385069809a41a27d9c68d1f651cfe39f839ca03f1a84028901ea107013434f83cd0519420602584aea0ff00b40fa8888a0fb1a8402884b4a0f700c404b50798cde197c3b0505986c241627ccc02b00ae3e6283bc161078e069283ac5cb09da389a839c2e507920a32838c051096541be2e18626a0db402413847eb8f4a1faa835c5930b12152c31350218d2613fc44042d780a20b5a7dac04f1f692206025888085af0b5c81050498d264122834c2ed0d2a419e1e3828ca0c30eac83050658d221b72831c68d09313b5e358802b02823b5a830c68b04e1417e27f86e0a0bb145c37a505b8726101282cc1510709202e26a86e48843202c2105009a01205f282bc16104a541563588298a0a73f6c3d0505180fa0ada76bc351012a3b5c14c504f82ae0e2a826c5090dc9046e06083510235412e15b865d051a0a2c1dd83291d32113c1f682b0a09313bc25850478d920ad2822c329089d410e1b28e46a08300ac0a0903f80ae3d747668092a07b01bc05c4e6d841239b281dc03b075209c281cc06507b63e6a81bc69f051940368068874a06b0e4c23584049c6f065471b5033837e05aa818c06d040e02e2817c2ef008601bc810502d8d2a0a2a815c03d0d1a409c1d49029905a1e5c13850278afa126a812cfdb0fbd408e3468e7f1ce6126a810c6bf0d2a407e75482b5051a3944145501d8d420a2a80dc335051540660f690179f2216dc4174faf82ba03040198faea02b01b410380b29f5f120c7d78f90a027010c1434eab9b521a0c75550118f2a20e4260500f80de0b6c059500d9d3e09c2805c07109f602da804c7b90fc9401e0228507016d40160c6863d08fd400e29d8562a0031a0c36b4fd98d5a3f627d9c03d093609c42bc8fb29fff1ab416382989ffb1e4440283e69f83016c1638f949e0727ac4f685e313d13bfe0b08fc11dfd0dae1b58f028b2f009c0e6813c8b1b165c2c64f9180ce3e427f6c6f11fd93fee325880f10c13fe61c983ce9fef1b1c15a4ff58bd227aa7f9c39b1dd13fc618886789e873d0c7ae4fef8b4612d27f6c0c5062939ae73586d09fd71ae47f4c68f0dbd3f9e237844e9fcb39442174fe38f66387a7f0c69909693f7e1f581e09ed301947b44fdd879616927edcebd1dbd3cee35584bd0d023cea7ecc6810dad3f5e340829a9fab06240b54fd38d12126a004c00902353f46022869309613f3e236824e9f9b0e540b54fcb85c601bc05b40098f5600227e4c2db00de3caa7dac5a31c893e86038889c9f1b14640664f319e623b7a7b9c69909613dae0b08e4a9e8303940134f3190721fcc14c4f2b86c63c0e36182b49d2b11d471c4e4b83ba07842368e389c4f1b24269489d8d7a134a44dc1ed1ed5225e0b08f02912b395c7d047c383da1f0a15bc2d9056d224e0338f3091131384795475184b21d42443c45b1c4d22163578f409107097c74a488189123f22438c4dd1f1921a635c8f848e77122439d486780d23dca3ddc2590f75217631a88828467) (ReplayFast.packedGroup 6 0x1a0c4444ccd8afe0ec40be473f82c61cfa653c05b1ffd329673c8e9f1f65327e0278fee993b19f47dc4c999f4213ec3498ec919263f4264ac03d0d1a126a649c6350a2a3aca648c6bf05c61b82647c2c51fad32260d781b11645321663e8141191532061d8827098ff1a648b34c7b85ca0f4a63cc3db053531ce3468c7298df01a46374c73807a31ca442c069110931de01e868d1cfd31d600d8ee098e712647398e7e98e331b40fa8f270fcd31be35b8f3098db1a3481d49a198da265c0ba89a098db05ec0bb898e98d31f7c3de81b898cf05dc13848918896188c3bc874690ff1a0424c482f8ee6177a3e1c4eb22bd1ea627585391d45001e0038cae87e70124417400799820fcc003471b90fe1c6a35ac04d19b50fce34782bb088e3db47f58786800f330441587c3057608a411386b5000e099434d8cdb066e01348a4800b00520a241cf87a922f231cc63b8c7518ce31e434084e3204e15f441487b910a2222c7bd889118d21cd463d83f303b607940f38e9c8f53330400382bb0d6a336c00584471eae3cac3c3400799aa1f0c6368c6f000e002c03a8c8f0f5204fc0a08c7f19111ea615d882b0d6a1f0c6368c71194a31bc681800700fa34042db84df19ae00bc0f880591ee9001e15d882b0d6a1f0c6368c71194a31bc66b802f1a0607c402c86231eae341c2ed8c81000e1e8404984d509be389c68040078b7207c402c82bb1d7a1ea43de8f591a02411c429834706c20f646478007037132063e18c6d18de089409f8c91191e050464483390a7e0422638c2290c46089c03c83ff07de39dc2eb81e498df0b3465446b58f861ad46378c9d19bd31be6388cd118ed1ad63e18c6f10560aec66d8337009a0124005802900a23cac82c8c6b0f8631bc15d8c811926015c35a8d0319da322467e84e503f603040a08093207e1e8468087a91f56411a35ac05719f20b3c64f8c8519d233ac0fb882302821ad2637ccd318ee31bc1628c70992733bc1678d04990332541678c9298ff08941158c8098db33746368c769057333c2af8ca719aa333c0ab82bb19321a6c66d8337009a413415d8289073e08ac1148eb518fe32e465f8c97058e0b3c2738cab196a3d5c8a48cc9198a1cd42c0882b1121326666a8ce119aa0aec64c4ca799aa0aec0058cdb199932668c08c98991f32541668c8e994b329c1668ca499ab1f0c6354ccf8f8631ac15d8ccf066e0e2a669ccd319a9333e15d8ccd99c246042848c999932333c16482c31999333e66c82bf199d338665482cd197d337e67682cd199d32761678c9c99bb337467082bf19ad337616382cd1999335667682c719b131b663782c118d9334e16782c319c1334616582cf18d9327663b82c919ad326635f9098992308ac11383610279321e10080b299030ce4081482f8d360cec14547c399a21f0c15d8cb5197e0b2c6548c99195d1f0e15d86231902079c1068213040e324464e825f1eae321c2ed8cd30f86389c6798ca3197632f464b8cb91992019c41747c384be321c1038213041a08a411584d5014e3d840138ea909160f646518cbb192e019c65c8cbd0b6e1f0a669c68f22e1327664e8cd18576328628686e499230aec035806f00e2324464ec2bb195e326c64c8ca8992318946484c81990232ba648cfeb0ab1320615d8c99190208a41138ca300da07740ed83f307de32a46488c9a9933010c66d4c918dca188c27d850f0bad320664c82bb0176320402080450a1613dc31181ab0bb2187c2d38cbb192232f264dccab058232fa640cc81193305646574c91992e462c65c4c81a2b606ac15d861f0c4602ec05984d50a16143427b805500d601bc2ec8fdd0b4e326c64c869b19b60a2c19d8c8119fa3284680918b1a05320612d86ad192232046738ce51f5e327264cc6230c3e169c0d585d919323344669918b19aa0b046814cd39a020b046694cd199a20b0467e4c9999420b0464c4cdb866e439a64dc6230c3e169c0d585d919be337466d8c9b231716dc2be81ed14d946263b38f94a0e71a7c8394f2d82ba07a479651618b464582836c68b076241b28c3c69505d21b823f0c7e11b51459634e9164a30b390c73f44bd89b612f28c1c04702054606179904ca2ff16643b04ed38d1a00f47698e7ea2fb0afc04a517b87de0ac28bcccab058e32fa8bbce3108f133e627384e919f1411e03e9046a2eb1fe440e4e219c4226aa8b9c5211021426634786e099ff07c42db909899e733cc8b984d909c633fa679ccf319fa137467c5173a2e634028adc699008a14048ad5153a2a632e28b9c4d71a05321e114822b091201140134c7f845208ac63f8eb5190d45c635f86de892f1d9c24b516589fa4592643c02b0062321a8b6c6bf22d920be2be882ea2df32e426d8cbaa2d745ac2ac516d85c21b7a8b5c22b044e157c09e4c7f805e00ac63f50ff809a43fa8b4c5b1097d458e34c9162a2cf13f429c91658b3212b2786c04f1e19458e29c8098897f017425f5161879a069a76cc6ef1db13f7611482250c3e188c0d08fdd033d457e34c915aa2bb09fc19e515b8a7212c28abc05d0592455a8acc2c322af07ec04b4f61845208ac7b046d38e561b4a8a8d15104dd455602c81e90121454e65d84d9197d45463f387a5000131ce6398051008a31b2639cc73008633428a7c64322253c8e2d883d900b207a4791514d8d7e))) (q (q (ReplayFast.packedGroup 6 0x477c88c8bd2a4432f04206922910321ecc913813f070e4882913c63b0c6e489a910c4551782103491488190fee1ecc214923507be2e3c06c8e9d21b6488460f43df87be46cc8769239a35635721efc3df236548d65a680d9060e3a741928b6f24431bdc910500995d62f0422a847b10321ecc3fb900923e618ec91850099782115423d88190f66205c1108bb31d3a44341838c5d0c1a4022918cb8301b23a741178bdf02da1d74858c77f07ae1bdc8585009a01220328efc75d232140261c68f2687bf11d442391df2315057e09f83df08520e24575840d08fa20643d988171782079c22a921f1962088418b839f1cc21c441e483cb067e0d146dd8d951aea0c1406786870072203411a827302be18c4804522f81b638921efc3df15d5469613691a50e050f7e5e0813f08aa11ec40c87b3246248bc13a921f1782115423d88190f66205c73087110eba0f7c1a180cf046a181c3188bdf167a48ce0898e3287bf0c1422483cf02da08cc306863117be307c1ef8b3ca4632f0422a847b10321ecc11384751cca48c413a9235246608d4117863102da46b43ae83d6a467115423d88190f66335c4bb8275019e48e43bc9232a47311d48ff90c1246f0e549045233a4660d0a91ac475044e399431d87111cae48cc2278343072a03fc904523388ea11241e7818103224822918c13f245f47dc916c3891b6148ae0c883ce87bf044c1ef522988ee3b2422a8aa4a44f11548d68cd71d3a2e82912d07d1b85488e22a8cd6a4431d743bf521f95d6335c62a521d80d601cc10b521b825e38e290cc30f089d485e0e484cb0bb9485630d86210a89484e13283d6a423118c8f351cb84c6472a907c1c51ced473e39491cea41b0c3422743df844638bc3ff83df10193f0e0e08fc2a41701ac05b52099e0a38e28e3c101238d481e5458113155d481623a810d1c713c1609b8f049e2f17dc2b68f16a40711a41254f9382723e4a900c229072a393a097c135025d47fe13f819107ad47f60cb9114a3f7044c2349154a3bb339c0e191dd056947e63fc87cea3ef2ddc2098c28a3eb2b0c66b8c1aa3e72abc66b8bdaa3e33bdc0058ef4a3df01e415a51ed8bca31728f5c185032e009a8f4cc29082a29ea8f3c7cb08f547960e18e76a3c738c412551e188c2118c58546ef8dde0cfa8efc2b91106477603a8250a3b7220c03a8e38a3b311242268ff0943329d40da8a18a3af11241e8412f825e009a72dc2531cb607828eaca51184606bc58f51d3872e1d1a8e8c3d107a6013414549238f362072490c921124619e28e7c47323160c2409d8e771d120ffc1bb433b833618e4120833b07ad473628d86f4a3970e5401351c99c9e39941cb867887bf0d4c1ef8244a38f18f412051c587e60f528afc77122bd46f61b791bd06e5173e04386270d8a1d042e78774a38711cc3b8876d1fe339947f8844ea383118c22f8b1ea37f01248164bc188c22f028dec0751d5146ee73d847f008e3bd28dcc7cb08f946de6ae91b596c22f3460990ed23670a4c6d151b184ea0bf25e0c45f17813a0e2398e82a35f0e5c22751ad95be335c62651ab97ce044c5a351a98cc219743ba51a7a1720f528d2c87d0fc5468e2278e65061a19e28d0c3bb2089467e02584b4a33b00740f04e439c8609c28cdc06b04a1466631e853f1cf5465e03782b0a32b06ac1f3519381920c528c8c49d0bf616aa8c7c33f0776113a8c6c715231711d43c35179833609028b3c7250cf1457e3b686789eaf18e47ab5159861a41728abc2711c863e6a87ac5fb21e94556322824aa2a3118c12551498e2a1cb28a3c1010681450608981ad0489445e38f905ca22311b4227501b8092406a87dc1b50c8a09221aac71506a9439e20f847ca1c30e4c86050b988920d0a85ac34506860c241c450b184ca0c8a856c7ff102d428613a8302a13f11a484f504b85a6412a666c039199932462868c90a13308948a0509180b6456283ac4df22ad418e01a91509e5f138c79750518d9241427bcc0631ef13b5e0308ed6991f138c6474f3b89b23cea75ac69d1d6933b63208cec993b1a9c64e4c818d16320225ec05d097938262378e08a0bf028487d50598ada44427a5c6451e9540ee0169154a04f116485a400180560002404c2c510113f062748fc0a0471a4c82f4fdf807a408a42bc1671fbd1dde3bb88568e731ddc39c43ad83d60eb27d5c3791f55407622d8f749fff00f48314fef80d24242772c6bd1dc93d4e2728f528b0300ec2c04fdd840643827ebc63921593f4603d90748e7f0f1439f4c9f8d3a327a7dcc0512039389e03e8e269e0f01447834fb3844a1dfc38587050c4e15cc33c4fab88e61c941518e689ef718b432643b5876a0c7a7bac633228d3d8631984790f96451a7acce7b227a041a7abc47f1cf6030c7424f3183320902793c1950eba0f4a770c29f1e013b2622984769d6b12b431e91169d3b18c48864cd78c66335a73bc4710276093a739c6c50b9e134a683c0f521d134160d68e1c9a071904317864a85d70bac1244d01888a0dfc19f4cfd882611f267cc645035e0922679c10d049533be0958e3899db178c72a4ceb88d64282674c52d0c99339e0e1846d080133962248ce184ea0cfa66fc36f06e6030c85c4cdda1620f4266cc0751de5335e06d823499ab01bc16d80b699a7010c1738cda99a3145475b4ccf805e) (ReplayFast.packedGroup 6 0x470485c529788aa46b41198cd702ea29a2754c63f1cde0ce43bf4a51a52a095494a9291251a32d47288c131d5229745968a51035a361c0368e8ca52b4844927c13f0711107e20f924f16c14a4e318845524b705d41194ea996c2297492d8c128e4f1c9c754836c94a304fc5b08a5d18262944596529182be310a86cc1c721b148466218db102be4842947c44907860cfa946d21118854a2e1b680211db14a261dd8330a50f05d4883528598ba05d45755283802e0682927d24f18514a063919134a4ff036c1184a51811606b420b8d8714a2345293ec0eb019949ee7828250a4f3473433c52778e520dda8dec7291f161b1c8de45578aae177293ac3930801466e036919a86630cc42275273811631aa938c25300e638e2937c19701f608e2936cda31aba0d446de526b807e02ca934cf05049d499e30e8558a4cb14542ac526380da076a930cec50dbe497e35d8786a4bb369c77b8340a4b7022c20b8d14a4b33c8403680b2a4af15dc3135255a4aa0b241618d92a4ab344415e8d0ea4a7494c16282c31a39494e6d682cf1a2149466f38de90e563792927c41714f5493618691cc94a301b452880b2a49705b410d4ec984a63b2471c4a5184fe2942924c27f032e0f3a6abc07500f2355a913d22700da0782923c0731b4d49161b9836d0d8635be0378ea89aa7354c69381411add490e0b683d4a4830a9c20150c983a64322804c473201148fe1c683d4a47b11c47274e558bca395291dc1d7080948de0d683e6a46b06ac12945ef989617bc62e51798c7245e2918c0791f5948a622f841508f12d7e0d68d8494a301041e74a25a44e078220fca25083e10545af4a2594a2104c51251db88ea476a913c39502c20f3a910c47d08f6115450184151585487e22483d4a4371dcc3c3521194f6107c5bb520786ee0b441b951f7902e11f28fac45508a62a928f0c443246d477623d88190f6644028d2cfa3045d44065758c5d0c6208ca862cac308aa47d285ccaeb18aa339622a8ce4a16306541eb50ada1720f3a804c7250e3e4722764c1bb1e093a4628a85450ab641c271ac3112399316e28d871d0de92f4e39182a90f0e1aec17f4b6b88ea154471c415fa1fa057a4a6cec906d345d48804007800e31f40d9ca9501b62daa0afcaeb02be0e4c21281b306d23c9c704894d08aa2ecc5a38c5d24223a721b4c46b044e070c673844f06d209424a6c393061239444a68c6517a611545754bd38c4a089c2358b4718c22ddc3228e330e52001c0868cc306ee156439582ab1d2232fa4a6c30906f243120d9c1b302bd0f7e8f38cd6836710941c98e09036625341ef8aa515c62a2c90384531763191471943df836625348f08425072638241ef494d88de10941c98f27044e070c673844f04a20a44182810d129a2abc552846108a60d4c856847a929b11544a6847b08c22f7c5c18631110d253622a881710321ffc3d987f7244e48c42308352836710941c98e0903662bac8f083df88aa11ec40b8e2f17ce2d1c8fd8c60836711bc2128393044e070c6738e65089e1014363830d23ba43043bd8e572269057e0af83df15d604fc21481b30716103423e88190f66115466b894d02122e8406c8d42929b103423e88190f66489c40e87b1195e1ca428a85cf0ab204340a280d917651bb63ae83d483672bac239840d08fa20643d988171c5e079c22a82552382487c1848317073e3984388875d07920f2c1df83431c9e033c6608ca9192e08d434380390c0e18c41398c1f167a1f9412487b9036605f21efc15f07be1bb46328aeb1c6a2ec47938bd3195e11542398e65089e0c14858881908f6117c8e0894d171e316c06c87cf0ff20c7c13283cf0302064490d4bd388aa47dc23991a5044e08a422691c108f61ca440c87b317a60f3c12e827b05a2262c80451a588aa11cc227830506b642c440c847b1c72470288cc27b079d42c622a87b30fee2f4c1e782651766036418f4e3588aa487c22a87cf0f661fe440c847b0876117c60d8b8f0dfe036c1924bb1872a112c131845523ee18ec85887790e0a1c2c5d891c108f61ca428a88191cae173c3d9855917a63e4c13d83d697630e541cb844b0892098c72b86790e4a0a8c8c58bb10d76029471a50b18c760e541cb844b0892098c3bf91170eba3e2c28a8e570c4e44d43b785768ddb1bb457550099f260dda376c6ed1b612ba6239872506de1b1c8c546ed88fa2064574813f071611f440c87b308aa2f4c3fb88170dda1bdc3bc83d704ca2ecc06c832297a705b40ca8bd2976311cc72b8679025e1c941bb46eda44e115466b822108e632d43bf875d18b6117c376844f06ba2ec41e7816d17a708cc117863101b22e9a5d8c2e91b9637343958dc88ddb1dfc15d839f071a0f0c65b8dcb1b2e2034376868706364692574c7f70f662ec45748bd301b2489c3ae819521610f7e1ef815e99cb3e8c66b43df95d60c2409f83df1b6247dc7d58e5d218a339413183970e221c1c3bc870d0cf247fc010810487bf11cc1bc91f7196a393c1ef875d032a18dc8ff83d719b61dfa1efc47d10321ecc22a8309243e317473087110c620f0c11a80cf0685057e0af83de98b72e3c74e8c1e97a72ec474e8c5a87bf04fc1c3900908522f4c5618aaf07be2a525e9cbc1081a48a440e87b110321ecc214845524422d5c8f98b8301b23a741178bdf02da)) (q (ReplayFast.packedGroup 6 0x18ec8814efd800e0f3409f8387210e3bf2881c53f0efd438631a8eb29a23347468882c11a1d3ea628e8f589dfb1d747d48b60974304245d08d42912f225c51e4ba19dfa2a9406d8ba0952b280c0458a94a1932ecc06c8aeaa18b49ac01f801502052d3651a808b1699421e1e68007027e057c214838123650da61b48ea09dfb036477e47f9a33602d2220c63d23f90f3622082250c7e0f3423a8e571cca441489e87f91d293db62b685ad0b5217d42a04ef98aea189a775ce5724110f362208007027e39bc1c38eeb1b624a3491c91050c7e47c477b806b00ea0be41e691990efd3bae87e84409d43114c23d4c838eba3be25abc55b1c4d0d56148835494d31fec84383ce8ff70f3c34f83d28ff3061478247f588da43223e8c39322211f362fc85628e970f4434d91d088832bac5348007027e08845f383870e96116c06c83070fea1f341c68c830efe1bdc19287fb0ff21f44886860d16ae11842204c83860e036422d8221027e18a431d8e2b0212320c5ab4dc9a3f20c925e0c07303b51fd622d87c90fea08bc5e0831e8f9b116c1e883d304ca05b43e64c9783120f4a3e6c7cd045d2f060b6921296af0e341c9880d08ca304a534caeb0eba1d2c6218be718ba18c47154977872648ea44bc08b16ad1f368fc831e8e97001c5d94657a326113a06bd2531a2a36941638dc8819706ac0fe4007819618fc06b877f000e1f34112827505760c5c1cf91051cde195c6df8d95077a0ccc345826d089e1f943c1888b1b821cd43a547cd8196035c0038275220643041c98c4323d23aa46d840d78196035c00387cd019608947288c4302be47a475047cd8196035c44b80cb0c7e0894003846f1cca395c3e6489798864a448f480cb08fa20743d88225220a39bc6d883c5019e3d1423a91ab02891f361c98eeb08de48323b4c6b924bd035e1e5910481972bac7b687070e1a1f347308007027e032c1bc8caf01ae18dc3b484731f56393c8e483bd091e12242d64769861209d41bc833d21823c6c22183971dda04149458e8881af032c0038379061209d419e8c430f9a398494887690f66206406b840d08f9035e13a90c107ae0e548d640cb988611543e68e612522001c13a90e10c6e035c206842308fa2f0440b8819185238bc3d98cd723e625d4534897722822ce411384751c7249c4129889703c215b431380cb004e06742aa85a90b9a1e1a06bd0e10af2310c22a87cd1cc24a440038275062e0e7c86083d7071a110c1c9816d178211ec40b88191c5e200c3d990c519ae08bc64b8a6901ae10546e78d970ea21cd48ca8252a1c3310c22a87cd1cc24a448708006a36f20ec3d8852b028a144c8874f6d8f9a4a4400382750efe0a5c31b8f6d1f522b328d6c04703413db600387cd1cc21dfc31b8275052e4a447b6845521c31da43d9881908fa11ec20690e117813db600387cd1cc21dfc31b862904ea0a5c9488f6d18662f3493f80db0f9e1ec40a2810d02263a5459647cd8f9a001c1bc8caf1ca24a4462191e91d420efc8b8c4731c9d3a861bc8db08f9b2bac8b887110eba4a440038c4308aa1da43d987cd1032108c75051718eba4a440038275052e3ea46214fe58ba6462a7d4cbe714f62bac62e846108aa05d48ee4eeb88de0e4c3ad913522be49023e6c75d0e924a44003827508aa1da43e787cd0f661ec442288191d420e4c1e7816d14f6315462e863301b6441c0a28c61226646aa750d1e9178211da1e1c56705d71914175429786120de419f41b38e3a4a02003c13f078606cc32b82970dee1c4419c8389000e3944948842e992f11541198cd70c0e29a46b48b388caf44141e58ea8852f06cc1e1840d062e0e7c750834706124a4421783d91ca2187c660877f07961d743ad83c9192e0d0c6548687007209cc3ef87e31c8221f47b6847d10321ecc775851f0e06195c3758cc306c63b146558c9b052d3bae09f8eeb0ed200fc54a927314053db652e91b71599388e71181489ddf18c492d4ea1a49e06ca3b4c455252e18c48d646a59dee002c77641b383664a441e18caf1fc906ce94883c3195e1a940d991051cde0ef4199844f08de10ba0d9c6a50e221c34657929107860c5c1cf813f1d4236fc217839308de113c94483331b2a0f546a1868b006a09cc3ef888f0ed23bbc0d9476987b2411c7d483ef22e236d46e08d851b721aac2dd87350ed13bbe6ca8da31d720afc7b68d130816010480a4ea18ef21a925b0ca5d24222b32352c3c30d4a18fc88283cb0efd1a9694883c3081a2d843528e610efe18a431b847d10321ecc94b8aea8d4b0f0c9488dbb195e0c5c1cf813f07960f246ba833f1b2a0d1401c8261061a1a1c13987df0fc61f9c75e887d1d421a94777851f0c761c0c3758dbd1cae4a02352c75d002600fc02591351a2636cc35290891b6e18142ff84d50b62132425f8db496c34a441e1813f16c22974566808b1a264844730877f186618dc06d8c391a8605d4935803f250635d2908c3cb0eba35d48dbc175187146d64298558a367304c5b08bcd236a46dc8d9811305622cb485cc1c104a1294626185d887874a54948928d196a0c5c1cf8a510a3e39843888dcb08e6393c1e183c51b2e35dc343803904e61f8c43e87030dd61ca46e64a51a4224a54948928d196a11cc72790b904aa294285cd105078a3aa2528d29525224a3465a8e5114a2) (ReplayFast.packedGroup 6 0x4acc62051f79c5e47da96bc18103223e4a96ac5ed0be23122969c1c50bf21762968c2bd1b294b3e2a385d8a28b45144f452cd88861e1a965ca1b0bda2cfa964cb450bc62cfa963c46908ce2ef2962cea115fd4b0e321824aa583190c23192b4a57f30ec2f58c2ca57b104c59152bb94be17b461d52b988d2453a95bc643048d4ad63cf824aa567178c61d52b18482009c30d816aa55f26dc889c64308c6444a956c6210ab14aae2f485ed18b14aa63208d6aa54f17a4620519d802a467233ac1c51d9219d43358774a14718e485152a5825644aa1a4c46904460d223e5d01d0f963a82951c46d19dd47560958e948747038c37f83a287cb157462a43499c5e200c406824506920f921fbc3f71d31286650c91d4a0b318e482c4c71806231c28a0c6391cf52f0694d8bc09433450450c52a18c72169a94cc0fb031608e21fcc3f925314a7e6a18d130282357294ec5f914a14a6e00e801702793b1e72b8ec6a533059c94bc743073904e609c8370a4b744140bf925b22594a5631b85a4a5230434896528b8c7a062c88a4a69837a29a2942c11324e60512941c41918853cc631c80fb1e613a3603c8e8ca50305fc8824adf82e62b7a939c0cf1cdd49ae22883b6a4bf043491d525ba27a04ba929c6391d6542e678290b9004d1b163628ec6a49f0c1c22b8790a46f0e3c2089236a443142c427521ba20a44f40d252198fee1e441d28320a423106c8dc9026a3fb103c8bb51f9836a36128fac01f003204f28eec46f22061c743c351d18e0e1c348af4ba18f622e82712c4590c66036c712823487cf10441f350ab88ca42aa881c67922be1c8c3c351018ee63cda3a2c7450aea0e726ddcc431b7630a287dc16d0765436e1cd84029cd30de414f846b1cd10f7e22a83dea1933a441a14adf82ee2b7a843c41b1f46409a81bc277014a0c0a17dc25d04be0bea7bac03f02093b861cc8404819717840654dbb881e302a653c7731f1531d60d781fc8f3b1e7423e4b5786c62d5c9324ba788de486a5d0d20502890e8e86d91f91ee90c7e1d1831e96c338c41f94a6987323b824afc399089d253634a828c86b30d647e3475383963cda3a6c26506891c9e22c863102f608ca1f9c46721f50ad63d9823282bf0d0419f8049206d001e09f8007056a1d341c9846b02be089431f9105089e0c3c7ac83f307961dfc3858ba71f150fce0af863f056a1d342358393044a43f41f9829f08061c9c1e8827d174d1c9e2358393053e100c63a8ee087e704fc003815f21fa1d4a0afc2b50e9a11ac1c98007027e057c211838b195e113c18787270c7625343bf908702060fcc02383d4929b0e4c6578425081a1d743ad877907922d846dd8d9523ea11f440c87b3129a0c746a1921123863e2a393c13f0e9a057c211800707162e820afc2b50e9a11ac1c98007027e1c9c0af895f1dc20a7c2018c7507a60f4413e827b04ae18dc5348ba698eb0e4c3ab875b0ef21dec3b987710f022e9c1138623045218940ee8e1918e92e9e72b91c294d3432463e495f82be04fc003875387164a346d8415f827e001c15a874d072611ac3938a691dc247f40af81c7037a257c4ad8753004e31f490c4a69827e001c15a874d072611ac3938007027e0e2c0af87531a851c9e5cb81030e4e08ac5344b978092011c1e7474d856a09543a64aa59e7a36da4a6ca35154a3bbc5d3474d800e1d34737839f056a0d1c94891b5219235146a1842f05ca0b6417982f1057634fc6a08d4d194e34223a9cb9701b22b323a6c7530c7e44144a6874d0796440a3a6c94d056a1d4c94891b508e6001c882863f044a1d3415d8db122060d1c1cf83c521fe1de474c844f1b2e372c6d2835b06ba1a1c6af8dcd00c21ac414c87ed1d3e09c401e853b1b85253615a8753227a18fc1128007027e041c77a80c70e5225323a9c007027e042431d9103000e4a443ae8c4323ea470491088190f664774880474da522001c09f842f23a119563a986550e9929a690c8a68a483114c1904c7b98f60f5291dc5592473130c2b1522b88a60c923a5c74b0efd460e1e9804d07a129a68c18a68a42700540058106a42300840098102a41314542ad84b31ce11c9e39381030456113a8fec27b245547ce3ae86370efd47a601f8cd4a3bb4a1453d4e4396de010c1e74ca7994e1a0c0178e428bdf17bc53d51d1883e47261c58db0a36b47a462151b3a36a0dda8d6c37710a649928d5c13b1cee1ca47c5919ba4ca156c7c35199861e03b47c6519588be11da8b3c6950d220f5a8a0c1b1035a2d0288cc66f0cce1dd2740c49d1d0144463638774a18b0c3c8754fed84c2097c1b74efd8a363aca5b7c3cf0ff60a2a5a6c72122cd074e2b685f50c6a12742d241cd83a6073401343cd879a2a5603c836c929b173c2ac4897808e01241eb472788920c3c081804722310f363938372856b001c09f83cd081a3bf41c98423070232bc15a863f220a39bc1e580cf12990ad600383cd027e3bf42118381210e001c1e6813f1dfa108c1c08393195e11bc2278425021243147f680c50c76344c3bf831502062d3444b8a9507921d743ad8b610cce002c71586df056a18c475c8b6e9dfb001c09f83871dfa39bc843d0c91a853bf600383cd027e0e1c657840d019e3bf431f910507960ef44a6c77f0dee3fb4227845d18862f9c4a68bb29dfb04fc00381091dfa)))) (q (q (q (ReplayFast.packedGroup 6 0x25bc2ad85511d2a24343948d65127e4e1c234898b0c86088c2458e950c52122494a93850abe358c6b08c8d04961f5c3ed87b112f6260c45685b3028a148440753878916123c3c085d69acb1ca42a88e951aca4e1694a855f127e243408988aca707118c22a847aa7034c5c718914a9c27190c70e824908d224ba314c6291c264db2175c60905d54df6317937ca247448c393537fa6da23ec468895126fb115475648d98c5e18ac46c537b907e21929bcc4d50c0a34ba296c52d08f14b8e9718860905f122c24781cb105d4dde1138e56a2df45bc63553758c5e221a9b9ce9511ed4dc6112863d1cad4dbe0b981fca6db18bc31688d4a6d7118423b47d38e4e1f4c2c3536981ee45e2950c489091e4a82894c47522514d9e244848f0eba4d9631b85aca6c7136c68e53618912123c9afc6370b4d4d76112863f1cad4d6e13a83d6a65b20a444586549bd737ac6e383ab1b39495692a932ca52b34bc4b74e13844a395a697ce131a5e4a549ad848b26ba138c6ee535d891612246e9535b8912135c26e8dd6a52b19ac33184891f0a4a5426b8db2a52b122c6da4e139c264d6c6f24e13a52a122470953038d4e1b4a94ac48b1bb5384e26c8dd49a5f12242458d2f26b6384670884df09d213947094d3189ae13746984d378912123c94a4d2f8cc619ac26a8d2f0912122c98186dd1a6d34be331866b09aa122c69784d726b934be244848b09aa19ac3318d2d1a5e137436e8d309a6b138c69a535d89c61b7469a47d58c86119c3ea535b89aa19ac33186dca6b309d490f8e5ca6af157c4b7535586fe09d41a250a981b642a27d8c3ed1f614d4e32e86670e253dfe0378f7ea6a30504048534f80b24d3a36ac6830da94d3e01781ef0592025a7bcc0c102823de26c5c75d2175126634284988b734d3c57b45b58b6a362c2dc8de28b6b16dc2da8d8e9d870574761534f8d9e2d229a6c5070d2621a29a5cb7718ca1b3c6255349807a126a643c06d190d4b7627b815925b9126601b8498a68f07cc80b534590e63af425ec6ab09794d0e02e802d03ea025a9a0c1592675419e10980ba8fe7013483340bb82b202ea04dc2c301351b8635c86e0853b1fcc14e45c990a61724713533f80b207bc83d5077809a41da3c5c78b10e13d5634084e71ea9046e02d814102351b1624586c49f133e247aa467d8cfa22228b0c05122c112662918498a0f7139c83d46d38cfa1b4a99ed15b1be14cee037804305aa02da99cc68109b23c2a99bc3c100054cd634a82e9066e0a226c9cd11059a0b1c6c953339c4e151c759434988c611441c784770692205a756c4630c861fa23a7c5151d5916be03680410b5d196632c874ea37f0ba48df517d805e45f28dfc335237d4cc62d88edc9f0b14347c24edd8d6e3b72997c3d91add4cb66cb8da5057e3452139c03d04e54cae8f38e1ea65318d42d25327835a119c19350bb8726109485d53258e5a1e6c43253238c5e26aa93fc5e70c9d47a6296864ea0bb1c1482e51df8e161d643bf516d8c6649fa89fc19523bd43d631c90f4999f0b346675075805e41d211fc225047d29a62138a68a22f054c8f450c58622445a640c03919013fb6348916c9c6b116489f413382664312390c7211c693ece31f8fb299bf3fb466f43b588ae0ed27d7c0631f5d3bfe0398efe8b2f01cc2cb489b8902226a98cc45526314c8651b85e9175d4c7e22d8234a63b47dc70e531ba03a2e2a98ccfa3046940ce0c09032a573044c95c531788c633e2760c4631d81480e0899202a62b005400581028fab1f5432652798c86447a8cfc26324f1150e2a1919ea4f311241cb927896d318b43158b689bf737ec2574d339c2234ca989c4550fd134ce6978d331a6d4c4622d8232a61f3d9c2ac530d8c9e4c2e296847ca3c3007400781069ddb18fc3bf4897912e3bb27fbc0751fed325e64b83d107ae098c0ce91e0992f04dc098825d04fe3c148e58c969fab15c47ea53099a2636e41638da2898b131436547d1844e1f427b0c45b1ec14c1e7da90aca60b47ac23f4e17819e385622a82349c23384470a84db1c2d4c0e7088d2f1a6713646994e1189c2139c7084c2f8c5a18ac6174bd78c5a18ac5eb5301a24a2a1297fc1ab0bb94ac68f591cb25614bf602e8f3aa06715d481952fb8f6621843274ff7a1da3fdc82d49e58c5a18ac4f252f9a57a11f21dfc2250c7e113c1df877ea5ef3a8c256878f0d3a0f5a8ddc63f23754bd622a8453154d30de97a8a590bd230da97ac5ed0bc6296a56bc62f0c5a18ac56b4dfb80a237ea4b9c62d0c5625ca979d1350efd495e1ca839724ad0ae615c85d68ceb11d433a8252a5cb097497252ed81b629fa123c6430f3e091a33ac475231644a46c192ed0ce94bc61c9846f08013f561ca8fd496a711a45a950978d36425a819c39520654bbe231847a8ebf1d7c1e84ff5801a002c09e45959fea26722c5c5950b154bb633b866d0ee94bae32592e990c21ecc973cc351732407456852e584be0be2971c7b320394b8634c84aca33f1a648cf52df80820f5295ecb31257a2bda86dc46f0eda436a96ec071008602da3eac7d504910c9e32183270491478e23191e2a5b70e4c7f352d9971627548928abe9bfb06440c08f049bf7012c02791a69a534aac53c85e314e5348e6928dfb1bfa0b3c6914d25a5b234a41628d24a5b30b1c1618e02a567) (ReplayFast.packedGroup 6 0x34b66988d2ca2df45dc124515f8e22451a89dc5270c2e161289ac4610f954176188905c86771d7419d91f2a22b18b47565103835e17a419350f588e204a412750db8f6a051a869c5e90c95434671c9271130542e63208ee6a1171dbc3b58678a03f17a4681500d8c86480a804c0d91b9244ba7f8c19526b53f8e31f8199222919ae2f185670c923e9c2c345b3861219ac1bd836d1cc616cc19e4e838e523a0a786c5a91e1a16927e1c1ab1f6738bc70e47d38c6205ec3e94f938e461c7433c4f8187de465a7bec02f057e016c8c28f9a9eaf1aec3a186789e83029c05180269e3f030c02380129e0b46e48864eff82e6106c8dc822e98cf00e473c8e9f18ce4d2277ac1e911f51d9e34688fb0ece4d22773c62b0c953b6636183631f620aca0a5c14b1de93b4e96d87749c77012c2a184b50d3a1dfa009c0131c753b2600993049d7f004c8d14ea580264bca749c013233d3a1e00991ca992f004c64b4e8580264ac26fec0131bf9395e00992d69c27004c8f54d67802647420e6c0130399359600990b89ac7004c7e14d618026440a69bc01323b934be009927a99bf004c92d4b4d80262d320d9c013036533060099268994b004c7644c8d80263e4a638c0131e0904be009812e9873004c8044b5d80263fc252ec01323b12636009915e9317004c8e1498380263d5a4bfc01319bd25ee0098ed892e7004c7d9496b802644ea0c9c01303252596009913492af004c74249518026422a4a3c01321a125060098efe8b2f004c2cb493380263b9a497c0131acd19e60098678804f004c013409180b207bc04847eb8d5a016c34182c9005e24bc7cd87eb012e1044806908c8fd71a0c3f5492f8d5a1a0c1648e928cb31454751414f829e482a300c67f0cb23e72102c2050b9613b42cd8600924f0b4480f491f85ce4b72486d1892111241e10584fd22ca3df429b852f1e7923fe03782db1f0123ee0178059012d23b60b0820100823292369c6a71d4a1b4a474c40f232923961bc837b016d0b8e03782e31f01237e16d903c91b3016c8be48d589d22d9a467c36122f5232e0a98f48918b493c40c48b79d7e39fa459c2f1017522b622a862f24f208d242dc41b270108c60ba8230908b004c1a0833f01863a1a41ec449079d20be133832281e3004c0788f40900f361c68a81e91aed19c65148b5d08362d8a245cc37091516ce009869b1db1125e0188497012916360078f1e891f004c86d8b4c891730e461e85e514b9122620c847c8037063486940138026262c8f4801b121a25ac9c186708027006c48685e11316004c24485b3091623940c792a08917262c24485b30c8625ac317848b02da447c70f448b8bc24d82244c98b0c861784009896b0916123c2ec81ab1c3a38bc42f880726ba16343268489227e2362403c98b12d6123c24585d9035638743ec88070bae1d8c009882f108a4d7441e4845931625ac247848b0bb206ac70e8e2f10be190c317864c907b25ac462885b119516362f092948913262c0098489091e25cc87a936c8037006c009458b825244b2012c8451079004e4c58671045a1634009858b0c9d004e2f0802500264d8469b875d033d162e2c5858d0c5e21843d9910d115a247c4598e3512824d9c8f9816d0e2245b44ab48ad8c5e21843d9886b1042163422a823302da11f49b388ce8b17162c456458d916e16340ba897e8b1b25ac2c692fb1c3d23467f188608cd70c241bd83728cc7114420d84788b1719ac2af86630dba4d5c9bc8d2f091612248a9858a919f22dc4b5841b128d23061648c709147043493648a19b5e37cc1a88d6c913f06b43ea46758f6a1922338d35d11c916e622d8eee8b6725fc2f189828037006c00986748b1b22dc2f6897e8a430174769448da5f638d2010c4631d41006e2c6801b0a42178438a802113164d7431d85b30c9e21843d98927091a44bc80e91d5114516ce4c5864f10c21ecc2dc85b3124d18a6206905a8b67193c43087b3091a40742d9448d91be12344b745b9919e247c80e8956804317849bb8e57044a3304010898b0c9e21ac41085b912ca247c37f89568b7316cc2dc89070dfe23b22dcc46326fa3a8446045b391aa4df447f4021844a4ddc010898b0c5216ca2c6c01b0a42178438a86710cc61bdc389858d26ee4dc44c5896f11be25949be89068b672544468937d11f5163633886630c761c4a246c8df0dfe2352010c013091a122401085450ac2040a00dd35d131616cc4c685210bc21c54245848f003605641bf837b0aa23a542af855d26fe193c2c6885f10ca162c3c08e2f0f3617f439785df0b7206ac709401b96d616cc2af898b0cd6198c36e8caf0a421784245801b091e193c42f8e2f0e52162c2fe86050f02177c41781ab041608247478e131a460c0447445b38e52263429085e10e2a262c472864f10d620842d988a1113e115447bc46108f516ce4c585e10c9e21ac41088610f6618bc24684890b66115466b823508f625bc06784610dee39c449945b39316178432788610f66217c3ff862f125e25bc37b85b311ee10d41ab810d02264dca47bc48d0912335c11a8957019e39c22d9c43308d2335c47b85b312ad25be992864e927f05b406782308b1b122c244916e8b171234244848f0b1a162c9b247db82ea45b2314c66b0cc6122c24486dd22a516ce31d93768747116c1d145219a5e)) (q (ReplayFast.packedGroup 6 0x2d5a470c46f1ac122fe23392369153021c82e908a914b15b42fa8a508a5b39843888101238e420c85a43e3831e471a1f0cf8b0e5241744c643dd8a5a192a17dc46316a50066657826104c60064227426983564ada0edc1571cdd008e2298455117d006623a89670032097c6d1847308de1e0c477892b1b8224e41ee83e32639006612f8da304d21174008846f0f061e146e088a31b7a0d2c48b8cad1962097c6d1801900460bec206847d102e229447983e107c620346c2845103b610a447848a588fa205c717900b048a190c1f1894a8b4718cc98c426984ba097c15d82691d710bee336866505f64b9405786dc8763118c8fe83f2802322a44b38011130d04f6207838f24d5007e72f8dae802304f446b813f0762004400f85a308e6097c8fa88ef0f0a49b22d1c13d11ae11cc09e8e6f019e243a008c3b1027a39bc06788d7002223ac48184731231004609e88d708ba3a8440b8e2f08e600441d8813d11ae04fc12f91f5070e1e143c18da324da3704484892b07c638721d8c911027b0ec412a88e112ce0ec44c3862f08aa04f445682350f662064430847b0c9a168c3208ca7120104f64b3898704c2097406780db01b24df409e88fc8763261c1d888a5125a233447a88c38c5e1e7e321879f201922961d88987118611844c383b1027e230c65588b90c5e098412e83df114a38a447e80cf027b04f44754cab827e47d413082630226322c6ae844f003e0e1a461c8c326fa23ba647ccab19160d446614c7d88aa4caa633c6210aa6175a4a1c453246524ee3178e2a926f116466b4931879610b2494d22f2445249622a8efe922b10b46bb491188ea235a463c10d1c7d04f63888342803f239c3c28019003e11cc3c1846f027a24244c388a90c86098412e88c7125a40344818e2f019e217c1a18f7b0e222552463d37d118e230c73780cf1221231e9be864304be228408989032016356c06783dd1cde231a488c8a9121f24ec481d00d0226426a452c45508f6205c40c8e2f0f6608d4303862f120624e490188a491cf098412e88e702ae0d0a105c20b085d239e23a837f02b242f448788bd9222239c45e937d1229246e22a86330465243e336825f04ba3fa40a148f99c5e4b0a2abc55723151f4e2b387d29163108c8bb48af8c8635a21d8c22707611a2e22a8fa3252516de321862f19d211e22d1c46308be23ca2cfc0d9045d0ec623a8e6487030aec134c66d0cca1b7a0a1cd931a2236b415f8d9e82073a9c98740b39bda16ec6c6409b88b2421a008c26304ba09a41c0874907a2250c09f825d22fa09a41c0809b0762004204dcd3f07563512008c09b07021d24134813f04be004400c826304ba02d467381031cda072c6f585a30166043404d808122fa050c3d8892512ce207401040b384d2098c12f8381013604fc0088019016a339c0818e6d039602cc235826124ed02ce12e87491bd604fc8fa80b30b3e044c2d1c8f91202179c481459f926224dc2f38938820709a412f8263013604fc0088019016a339c1c0825d1e0247d40599189121102ce6af83ab1ab1026e13480b3027e097c131809b1e0224a204dc25d0166097c13482ff07020aec8be801907b2040c69f8d411a8a342434583ab005e09c43ef87e71c821e947a8809b1a9235442cf8f871a9613548484103827e02cc134825d04be0be4008801f020608942db438184d202cc8be83d91162243c236846b027e22bc63383810b4624a4286838705f5168e2d1813f0cda199412f825d1236097c0088019003e02d411e8c8e870304fc4578c670cca097c00880190cee007c3b08381096631f405a818d191f08040818d3d1a8235146a58d4700ca323c6a182f51a9931f6336866504be097448dc6dd05fd0e0609f825f04ba246c00f813f0022008c05881a1070239ba633c13f0032488409f892984be097448dc38705f122be09f91f50022098c12e801f079e44140818d3f1a8a34e469d83a9115d243e8be813f0022007c46b810318fa3992210c3a91b5207e421048d7844a3992458cdbf027e33142dbc5b71cc922be478811312510ec6008801f0703156c0834269827e004400f83d922fa02cc21184271fce39bc12f8d4104ba34fc15d86650022008c33b819f1a7600e41c088b1076209a46a788af0ec205ec6a182f305e2353468486ad00b63e6c3f687f11cf21e947aa8fc11a8e16646a548b184be350412e8d3f0576350c17982f11a9a342434186ad00b6455a134c25f1a82097469f82bb04d20ec40b981771a9e235c6a182f305e2353468486ad00b607dc0468f9b1a961fb42cc8c671a8d0e0648d88b102e622fa059c917016604fc1c591851b6102ce8be813f0cda199412f825d07b20e0469f8d41122e02cc16082bf1a9a3e146844381827e004400f8103044a19b4332867704c60f6448780b323460e02487c225233e19b4332867704c6243c8d1c46b16b9467e09f8011003e45f41a3919f1fcf040c112826104c63f9a8cfc3811a854626089893aa017478c23e45b788d60e1a17bc13f071502ce12f8da304ba365412f8eb90576004400c82bf1a26405417b80b70166402c8038d851b6e13541068db51b6601942db8d750d1a226a8c2c25f04ba4b446d1517d819e39bc47080d912490f9e1c783e6a2f7114420c84769c6f1d7471b5177853e37824bdc37312f60db24f0c00713c1) (ReplayFast.packedGroup 6 0x1f7c7208589053114c60a78d7f190209bc6fa8c7f1be1134e0a78dc119921f0c6f88659062e0c746a888810a76055c32e9081242614c42c9906f09a519660358def058235fc01c82910f761f7c72082990a9a16262a788a0849b053c664824d09aa140e83885930b121964313442189aa419a126cdc1029e01ac6f7824d058e347c2828f490aba3a8a126cdc100a21a84172828b19920a348d0901b1aa241cc6fa814f00d637bc6bf824d1a3e1414833424d8cfe016c01986d7053621cc43b83d91c821e9414c8097012a3e641a381e703d204fc6b68d8f049a2f020a7cdc100d637bc6bf8cc91bda053c68f84e90a06378c2108dd10da61b846d0805120e6249c6fa8daf0cfe0b1c43c46e180d637bc6e085031bc610846e886d31bda053c68f84e91afe1a0c16686e110f236ba370c06b1bde053c68f82cd1b82140c6f184211ba235fc6f681f709d23e9416c821709d62882369c6ad0d4e36bc6f9807d0ca70b6479544218a06378c0358def1bda053c68f84e91b8235fc16786531b421fac75584211b5e1a9c1ec8df306c639f2329c06b1bde37b40a78d1f059e140c6f184e91b8235fc66489271b5e1ab47e087a510ee3cfc3d48df08a0735fc6f6814f1a3e01ac6f784e900ba140c6e882cf0aff3b8c9a1450380d637bc3558d7f1bda053c68f81f709d200b46e08cc90a06368402890731bea19fc2bf888920320b1c6c78daf00f2412a281c1f7199d053e6f6814f1b421b4c6f1806b1bde1aac28186831b8235fc32986e11ba221a441b88770dae0b046d78fc91be6327499e486980d637bc35580451f22363c28090308dc30b2c755465385760bc432946d39bda053c6d08d7f00d637bc6e080450a0613c403881590a9a02dc6f982bb05e21a9c329ceab1ba1140e0228dc100d637bc6bf84d509ba378c038915b02b215346f880b71be60aec1788dd10da636a20a7cded1b8201ac6f7814f09ba140a0a7cded1b82053c281c91f1bc5053e0358def0d561a846e082e7203635440228d7f0a0205640a7933b016e35b46d7806d04b63ebc6c744ef9dbe36ba1d4c59920e10bbe6f9811b8a9a378a042cc931c4d01ae6e0806b1afe046c04242d7a07e37ca08dc5031ada40848c08d511ba200cc4b38d1f1a8e046c15d82e905ba0b5a08dd0211aa21a4c81186e11dca1afc6f98de31b5e0b0c08d408580d635b43498d7f199237b40428d1f1932011428382f510d2378c6f9848300c61abc8108c9102b235446d780b70066030412d806d1b1e16d40ae9010810b37b40358d7f005a07dc04282bb05e60ba416e8dd105af36841d48daf1ada015c8108d5126a21e8c3d08e9f1c8209ac138826f062e194c6f8829922c62282042cd6d0d26408427f86e11dca35446f98de309be4102035cd7f010a002c039806b00ee01d46c78d1f1bc636bc0f4802d1a9636846e082e9205a253416b8ded1a76137c44e8ecd1db90b5e17485030dc902160428da105ae37b42818dc105d21b9216bccc9010a36842778de305ae36bc0288d7f05de347c01681f709be3704174902d129a414c44ec05b199242440498dd1027e410c8d044ef80a213bc44e9049192641c2177c05105de141c0a740859afe02146d78ebb1b81021669f8dc1029a347c15f803904b21a4c66484830d6e054481084ff1aa215446f98d4d1a9e137c6f691811ba202146f88687063a09bc3758f7d0fbe21b41ed87331b1e152c6888d59095a3b5475b4d59894e158a042c4ff0a7241ac0424d4f857e3d326a6c1f503ee37448c08dec9a9737040a68d1f057e00bc349800b00e601dc6c78de319fe37b42818f4f1e8e12cc6bf8df50af207a40ae906c9a933f6c6f14d4783f607d46f68f4f1afd35066408df4829b01ac0a682f5200d34fe2a78de29a7b15346f9457d8b9637b21e3c2cf1a3d0d862858501017b37b415d84d51bb213dc6f186ab02b202f46d78fc91be60d846e882cb1b42334c6f88c9d10ea21cc73c8ebd10463e446bf850f1b1d0d867e48df30d560f1c0208d7f1046209475e8f911eba363c6b683611f010f1e807901503ce08346c790170afa35fa0f6c06f0086412a05ec6ab05760b041628da11ba2010c66980bd202a37c46fa8d8f0af63e4480b883103da39e46bf8499078e354419a90129013202435593391d9e21cc6bf8ebd0a1e3e446c748098d020bc417382db1ba236846d78065205620246c788ed9afe23b443a4d3b80e601dc2da4d3983ee07c46bf8f1f1b1d34c62b7874e8a6708942b6853320b1344625884b30a6e14bc2c486269a1300c47c44ce98062139479c4cc589ca423a3f7c00f0016078235cc04320790d4635c918682370d4408d87ef1fdd0db6235837b22860db2661ce351096407a2d9c46b07320e6c4a385b286db11ac184836d0556330c4a3822912bd330e2358309195e3ac42d94cb188aa35aa656c455102e206471787b31c3a07b41194909859e41fa032c0651211216e2fb8e368c63114442d42318c6208c2655c2272479328626f8d30990f0b3c99f4c79839644025abc643213d2d4e1318f568a1f010464342e38a1e0b8a52ec2df1efd261e101907692cf0bd4650494b8c76477a139c68d04e524ae2228a5c92331c248ac491788ae4862488d2711cb5243e1138eea92130b1463c490188e646f21b4c46106d123d69708dfa91e7112c92b48f186c2))) (q (q (ReplayFast.packedGroup 6 0x3af47ae8d6c810b13f4000406b80a207ec6678da10d420b4480d86b51aa237c4015867c80cb13ac000c051009e3ed46fa867f00d609340328d1f0002368401790611d3e21d404290cb1be24c0c6f981531e16046a0a9c4e1023502160008da1049a01447da8df500d6019468f802f20c23a7c43a87e511160eac2bc859b0c0213a46f6400180ca347c000825f00a23ed46fa824d00d619fc0278cc920e23a8c2bc859b010a37b46f184e903f61aac80b888914c6363c0158183032a01e46a8802701de3c1a032c00100a2013c03780651b421a8483882d5051a065405c406580ca37b4000824d00d601447da8df51992054c2d082051d3e21d443893331bc508160288fb51bea418401a820482a70144000806b009e432c6f8815304de08166a891171b81054e028804f219637c40328ded1f6a37d40358e9f10ea21c498182ee80cb000402888ff1b8100060288fb51bea093433f8daf0002166c8388da102a601943f58d8f1a3e080411f415380a200042cd90711b4236bc126806b1f6a37d40a98d1f09c200bc6f19061040a1f7c6c78e411ed1054e6d780510002166c126820f047e363c7b487ed1d3e054a11fc04f096619940b0806d047e009a0a9c0510002166c8388da1009e432c6f8878f00d609bc29d8d50800336bc0288fb51bea0934035804f1bda000427484dd1a3e378c038915b0a9a37c46f9930310ea21cc74f8e411ed2363c0a985ae8003093436680511f6a36bc3568df500d619fc0278f9d00ca2d9c43a88771b1e3a7c3d280011a3e01b40a9c201016a370417381531b42354401a9060800310340288b671bda02040fd82ff0602000453190711aa2065419a8f06849b01446e8824d1b42053e0a782e51b8109366e8824d053636bc16c8dc0847f013c3c7823f04ad0a6e6e882d7049a01ac0288fb51bea19fc6638ccb0d5a37041788d1f005e016c1628ded211a0a6c43a887310ee3a7c72087a50f7609c414c8097074a0ebc232830703e23ff2162c05119920b1216bc24d00a233246e082f11a3e13a46f682c58422166c16282d70f1d09360288cc9049a347c1d48daf075a13a42708ded1bc6166c71385c319a21e3a1d6c06b16cd0ea61268d1f005e01ac0288fb51bea19fc02d83a903ce08446f684e91e5242321d4c24d1a3e01ac1d488d51bd90ea6028859b0f1e332416282d78a5e14dc7cf42c5809e166c3c781a10a7614dc73d424d80a2083405d8dc080d7014415d806b1ba2053c6d082cd0582347c52e8dae829f1a843f9406b8576014402782cf05960b1468f8da11b5e1ae43509071032a0a32028c06b1bde37040a780511ba2108412682bb059e0b2c1628d1f1b4236bc0228ecb0d721a84838828b051a01bc47290bb232d09361268de308420b5c6c783a900a237446e0806b1bde35fc2698df512120eb468f8daf008a056466a44d3884209346f180511ba2053c0358def1afe3b2c2cc8d1f20e213849a187e11b4110861268de300a237440a7806b1bde35fc26a85051a3e0b3c02e857e85af0b5c1d4c14f00d637bc341867f1b420ea46fa42d780a237440358def1afe09346f1814f1b82242468f804505ad09360a78cc909da09342818da0849b053c27680511ba237040358def1afe00e4165824d1a3e01147658df505ae363c1d681eb1b5e425436482db265d0b5e0ac8e6c849b09340288dd100d637bc16b8daf0b121faa16bc0511ba235fc0358def1b521f9c3d282cb029e13b46648fd11c4e363c2e1903b027e33442b1424d80a237440a78dc100d637bc6bf8cc90d561ab43538de31b5e37cc27689271fa2389c7e483631b42363c2d88d1f1cfa36a402c81e902ba0f6463440519b8201ac6f7805100ab1aac3698de280a3053c6e0806b1bde35fc66480551b5e0b642108d1f049a00b46d080510d42249c825901b0516378c03a80791aa20ca42708d6d1b1e3b640a081e905ad09360a780551b5e370416c84211a3e01ac6f782cd049a354426984fd0a61134e0358def029e370416c84211a3e0b346bf84d30f7e3a7c29d8c8122ca37d2298cdc100aa36bc16c814f0842347c2988f2b1be601ac6f782cd049a35442a08df10dd61cac3418d7f0072096448986d510ea3a7c4378c8104e21ccc6fa839f0d3a45fa298c06b1bde0b346bf814f00fa01e46f18d8f09c23bd43d184fd1d3e3d1c6a04421808a1414109903c849b370402a8daf05b2053c6bf824d1bea3b2c68f84210cb23bd47cc8d8f1ada355c46744219b8201ac6f78d7f09a614c43df424d9b8201546d782d9029e01ac6f78d7f19021f7c3de824d09a6108468f44d389aa0b642708de31f4a214c7138f231b1d09366bf8c811d3e21d403590011bdd01560358def1afe096c1268da10582164c02a8d1f09a6012c6a886e11bea32043ef87e70f4a3e646b68fdb1a7d1b86269804b1aa2096c1268da100d637bc160859300aa347c0a78d7f1992196477a89071b1d19663d185319d3e14c2269c25b049a36840358def0582164c02a8d1f029e134c6fa869d0b3213f425944d380b601ac6f782c11afe053c64087df09fa134c6a440559afe00e40a78dc1008a141476582f11f6e084c79280b91196244c6fa8d6d1b1e01546a88c8101823b0a2c9c24d1b42053c6e085891a3e0bc4210458989aa01ac6f782c10522016c2708de309a6012c2a68d510a62) (ReplayFast.packedGroup 6 0x376434280051b5e1ac403580511ba2016c018825b0902331c665809320d2368415f80991bea15ec7a98ce91fbe209441681f11c8221b43cb82991f361cdc138834f249e20141f34099800a36bc0288dd1012641a46d082bf05e602546f880011bb21a1402d80990cd21b7a04cc3cb05e61d842bc8d0903ce10c2049c0051b5e01ac0008dd9012a37c43428d7f2112209475e805b121a0afc6d091bf1aa200c40fb882d0f4e024c0a081211ad9025603580511ba200146d7805b00023764018809505760afc6d08dc120d24cd419b8d7f079207dc6fa8581105a1e9c17b8092812b01ac0288dd1000a36bc02d80011bb202546d090691afe24343448df507924cd46e04095800a36bc6f986b100d601446e8805b000237640188cc90d1a370448682f31afe02546a88ed71ada153c7ad81511bc633fc6c7820301320c5c8128e7e813301cc1c2834706ca0a6422787f110ae20dc99840958672413a042cded23023702035cded1b8201448c08dd080a300146d7805b0002376401882c300d601443f887a5106e424404b8ded03de363c27c811a80d702146d080011bb2135426d8de30d7a01aa028c0511bc600146d782c300b602542a680be812b34fc028c0851b4209740028daf0586016c0008dd90062219c7f78f511b1e0d1c1ec809910721e9c8488051012e02546f68d7f03ce04fc0268161017231c45e040b9810a36840028daf0586016c05f850906a2370204cc00509dd02160028daf0586016c0008dd900621a3404280b90f461e8473c8e9f1d7a31dc138906107420e9c04c81218a9e046e76f8de2813337d43488317000237647ff851f192a3af472080051b5e1a3412d8481198e332c6b680bf013237c418d86fb0a9a378c35b8fef1dba21b41a6856710261ce205fcdaf1be6228482a40b9800a36bc02d80011bb202144608d7f058600c4848934f1bda363c27c8de3000a36bc0008dd90d1a1424812827120c20e7c6fa90650b3a44c2042c0051b5e0b0c02d80011bb200c426a84db09ca378c6f686bd09f2153c6c7906507b637d483087df1c820a542a688a0800b001416e8dc080a3136c9a14005800237640288d7f00ca347c05f8da11b823aec6b68057000a374440588c0800b370405f8da10172019468f80511afe001404291811fda363c4148ded1bea05743dc8ccc817f370405f80651a3e3aec8df8d6d0282354205fc0b900ca347c0008dd900a235fc01d86bf1b823aec6b68057017e1e8c73c8e9f010a374408d8fd31b41046e1648c6c817f202c04940b980ca347c0288d7f03ea07a46e880051b1d01964b38dc080a3014435f80011bb202e468f86e50a1213d46f68de30b6a017400291ef1ba201946628df50d221b7a05cc0510b620b8c2868fa11bda16bc2da405180a202e468f850d14b902e60008dd9000a363c042882910a241347f68ded1bea13940f8857b0be502160008dd9209a3fb46f68f531be9014602886e480d7461c6e0405180a213d46f1406599920b246d08dc1009a40b44a6835f0782393a028c0511a3e017426a8dd1000237642848ded097620c441c8e790f4e3d4c83a8df521063682028c25f00de01048a6834700a216bc0b0850f09aa13ec013813f023e378c05f8d6d00c63dc425d405180de453435f8d6f08d640d4202850d0082097c03786bf1ade0e640138449229a11ac664902f1b420b8c6f680011bb23f2c05c811f0b6601446f18fa10ea625440904051896e135c2ee8b6517ee099c5cd400180ca347c0008def00a21b8c6d7405180a200046f78f4f1bda019468f850700d6378c14880690d6e02142d78d8f0b6a37040a6934d114202ec10684c11ba220e41ed829c810b00046f780651a3e0bd46e0400180ca347c280800080d7019468f8cc9193213c40008dee80cb01440328def00d61a4c0278cc909fe14bc2c884b280d701440328def0d26013c27f84b080cb014400084d5023636bc0328de30d56053c64f8df509fa37b40358da1059a333c43881fb03e221cc6e88d8f1d7a01e41f791691bbd01ae028814f000213f46f6811b1b5e01946f186ab09aa1a84035808520fa01e46e88579268e363a0a7c00109aa014427e853b0a7237b46a88df1029e3684166906303ce07c40a98d8e829f14dc29d800109fa127c24e811b1b5e0204028804f00d6021400b8079043a39ec0d0411b8002135402886ad058e046c0a787a30f423a7c75e8183093a13f4275853b0a7237b46f18d511be23e441378d8f130e36820c1c14f0f4a21dc163800109aa014464f8df50cfe42320a7c05b058e000426a8051029e3684017809703ce13f42758ded1bc607c46c78153193e1e2c6fa4153809e127429d85371cf6095a0a7c11b029e014208dc2c7000213546e887eb1b8236840a9811b1aa20cd4783853b02ae41f47eb810882a71ab400084d500a21e843d28e4110ee3da47ce8d8f1bea058464f90ff1c5a458208dc02b09aa424408d406b80d63702042c2d30fe501ae028804f199201ac16782cd1ba2412c6d0406b80ca378c00080851be6194c6e8806b023713f46f6408580ca378c355825f00021354028804f199202146f6806b1ba20b648258da1023635440a98d8f03e23e4476688fa82a7097c028804f02c23f741f782b1068e04bc7bc8d6c823702146f6800109aa014429d8c9f1bea21c466788731a72)) (q (ReplayFast.packedGroup 6 0x35920a9c0111ac5054600888e0829f004469b414d802234ba0a1c01119bd04e60088b4c825f00440d941218022330208dc011194902fe008890e817b004464640bb802231c205cc011025d02de008898c813300444c14095802225ca049c01112d50216008819280fb00444b240718022255a037c011128d01ae008894080c300442cb405b80221cea02cc011125d015e0088678804f00440134055992a1a3481440518e6a1d4200cc15505f900460088018808f35a47188e1a804711441d840118046157400840238022011c02b805900c24754028802311fa25549be88d2804718b402d802300aa3ab447587cb1171016e4b1805b119901860ed8010808f04b4023405b923a0e8c49640598022098413188e706fe113c46b82271179015e008815904be09741c0814280ab118423188ee80a319cc33686650cee256c4908975127244d446d404784be09842399276806f09e414b4031854204e200fc63b0efd00261fd83f5089d001602f80c1001100060008dd9000a37bc01884d509b2139c2718de31a3e37b40238dc1006e247c00f4047800a37bc0008dd90062139c68f84d91bc6011c6d0891f1b81011e0238dd1006213540008dd9000a37bc26c8de300b6138c6f684e71a3e0144104820f1b1e35fc6d487df1c8240e46d780371b8101460238dd1006213540008dd9000a37bc26c8de300b6139c68f807109c637b46e0803702b236bc42780b51afe003c6d487df1c8240e46c785cb0a9e392a023c0051bde00046ec803109ce347c2718ded09aa084c4598dc08063014468f8047000237640028def0d0200c43d087a51d7a21dc25e80608063014468f8047006200146f780011bb20154279854f0986131c6f68d6d00ae3cbc83d8d7f03ce07c47b58d8e80ab00046ec80511a3e011c00280951bdd01466e08047006200146f780011bb2142c0ac84f71bda20246f14047808e37c402a80511a3d015602a8daf057600146f78cc9059e0b346e08dd1010a3682028c031000a37bc00080511b8101560028def058e0b0468f806b1b41011e6e08031000200146f780471b5e0b1c02a4047806200040028def008e368416680559a3e014628580bc808f00c402882bb000237640028def0d0233240238f2b1be61a9c395904b00923544735849880a300146f78dd106c20f1a023c2bb000a37bc0008dd919920054005807500de01f46b68d1f1bc60b3c6e88051066a0ca46a88ed9008e1262028c28705160eec32e865f1d320acc18a8fb0806300046ec80051bde1a0466480511a3e00c402c82bb059e0b1c1668dc11ba236bc6d08055010a37c404986d110ea39e443f84990a3e3544024833502ae484c825409399920aec0028def1b820b3c6e882c71b5e0b346d080851be21cac6f98363108e0e0c1f483ed2089021634d833719b60a24006800b07760adc74c8667062a3ec41584059810a014468f88731c8202646f180931b82332402c854f0a9a414405f4099800237640288d1f000a4bf46f74095a5fa378a049cdd1000237640288d1f000a37bc042887310ee4d147208de30f4a321c6c7854d0a9e35b402b907b017e07ec2be8e26810b00046ec80051bde1a0478580618dae378c02dc0051bde1a9c69e405980b601646d78fa51b1d015600280551bdd0146028808516cd014604280051bde01846f186ab00a236bc0008dd905aa0b7c6d08dd101264ce475588ec8127363c03380051bde000479d8dd8810b00146f782bb010a36841658dc11ba2024c8338dec812701446d780051bde02146d082cb1ba229746bf8dc11f9237cc0308de30d5600046ec8823104a3af47c88f5d1b1e35b410387c6810b01446d793411b8101866e080511b5e389c2d886c900de097c0008dd9000a37bc34082db222e3ef442990471ada0f6409980371bda01846bf8823105a1e5c04280431b4236a46e88fbf1b1e017c44d408580de097c46f802703960e648774061808216bc01381650bb500de88b82db208e04cc1af834710a60f643648fbd1ada389c2d8806f04be00146f788ff0b9635fc6c7815d00be00dc6e885c903d60e640dc80270f7e010c74f8da91b4100de88b8d51018200046ec8037090233240f68f491b4204fc12c800880a301446d080611be201ae6698dc080c301446d08043000a37bc0008dd91b820b9c48f81590176378c05b80611cf212646a8833524264c54802828680c301a44188f9680a301446f180051bde0b0403588731c820a442a6854f1ada018405f406b800a37bc0008fd91bb10196337871280a300046ec80051bde0b04028883710ee4ce2028c0051bde01a47cb40479e8637ca002c00500ca347a002c0011bb201446e8800509ca0212002c0511ba200146d780011bb201ac04980471afe02546d0869505da3b1204ac05b0d1a0afc4864047812601ac0288dd1000a36bc8348da11b820bcc04a80471fd637c204ac2f30d223b12023cdc1057e00046ec868d0bc2016c0188cc91bea15ec7a98ce91fbe209441681e703e20c5c18e8e410f4e1e5c6c78d5111b209c40b08047027e0e7c0cf81a5070a08dc1a3836706ba169414a844f0ade0f64001409380d601446e880051b5e016c0008dd9012a37c46e08093013241a433286911b4237d415f857b1ea633a47ef882503e20c747208d8f1aa23c7c05f40999be602546f886eb0002) (ReplayFast.packedGroup 6 0x471c227933706850f2623183c880ef005c2bb400580ee0012243c0770f29121603b8788890701dc32d448180ee1e32232c415184d10f6231846116111086046814887f7117c5df43ef817246621f6d0a12362108c8ed43e98a3a49f21f3d2011ca207821f0d1af1da50f6e1028d288793117c58e43c79a5217fc6db43c1a3fe046a0b5d105047e39ba0aad26f1c9a43a40c6861b01d6054c129844302d605521ddc0cf04710ec630386110eba47cc2d586f721490ebe31d8e610a2a1c44313873d242a163c34e8eaf001e15da1d6c4610fd10eae14083d0865324cc87542d7861214b41bc915e830f061c74042b7a5c63dea03bc2d7075601dc4c48969075a0adc194897d254a483c2f588ab127a25b41b0855b12f10ade1d6896905ae17841d58475044e01dc2b68c93075e1dbc31b82b71d6622ac28d851d02560164103824f095616921d7c3ad05ae17841d58227231618dc6338eb2875b26244c0864107564754455807712d211541d589890c5e1fa415b8461235624f216bc969075601dc1d682b705ad0eb603b896908aa0eac4c491ab127a118417b43ab921625a41d5898900ee18bc75643ab80ee11544b443a988aa06d4322916e874f15cc8e943a18ede081c03e870d0502469a1c2c51b0e0e38621c0c5f705890d9e25284a704120b3c0908365a336462a1b0c46107bd0b1631a82c480ef01dc4c4435181ea0902052c0a514d20284013424f8126093a1a7ce5902790c6e2ab825080ef01dc47142f18d7606661ae86de81e314ec164407780ee066407842b386363ad4178823881ef072407b40fd814603de0918e6e81e303c42ad85e106520d3c078834d044a18fc28a86270aea25a4894890b08c6190c73780cf01ee03f40919145039217743b78781012a4ab475a80bd0566240c3158934869b089431f85150c4e15d42b984c3099a133c04a8eb5024608e4738818d0d2e1d82091c0ed01fa009a078c5e106520d3c894890b12d2118c321812305920d441a686210566133c078854d24be4b02078c0f11cdd0ace2408487090612146788cf5101e1f5c125810d255a1e0497f82b2869b0d4416485e1069e0ca431f82250c4e147428d834d09863c6411b82070a220d76348868f1dd90d361a88e6f044a18fc313834f065217842a38563069a17621a8d2810651066603b823d0c7208942f08fd7116a17c42f4896d128a26048828e6f0ada066431389691216031c228841b0c86118c038916f099606ac85f4329865222d21a7c9810bc625f2061c0c3042e487401f8026869b072407843298bda25f20ccc56d030e066419490990126009c26590be865315b431c822504a239ec7c780928637013c7da90cb1dd90bde8f4847a85eb15b431c82df0eba47cc0cd91790a8216b2178c5431dd901de03b898885c708e431f8f6d1dd902663b982e3174d01de471807712d20bc44be829d1216118c321862b013210e43f442f191c60bc414e890a85e318fc112856d0c4e25a41788f17116a0bcc4a78773174e0bd40d582e285eb118c193862d192625e2179c643008d0bc64b484630c861d743aa8759128a11441048ba7129e103c8b781ad047a22d2177c53304750b8e2a985de85bf18fc2b6875d033617d42d4407780ee260216bd1d511550b5623a877312ed0b1e2ba81cf030a3f3203bc07711c5047608e8250824718ac3168970823b048c08e8026852f11c414b407780ee1204243823d220a05b44c4864112fa18ac163407780ee22d20d4c123224d0266243848504463fea03bc2d5035e01dc45d81b1119211b491a407785aa06bc0d4897d121606c40d5894f1f9e441404c807705ad0b3e167874e85b31d2473042d78902120c6e9859b1bb50b564c48483090e19042de879910c6193a167c57101750b2e7b180ba859318fc71d8239009e327c25a86991dd90b1e2c28fa70c8d06a60d4848709060b1c46e88bb0c823b9c42f88490b7a06ac78e42c7858e19042d8862b0c7e15e42408487090a3b9c2ff885f10c2210c2c2858302da1d241208eed0a8633ec67b8810858f241414ecf1d1cde441411f8e948353121c2428223035219140d7829d109a1e643ee8249087a2154315895c804b149c0128584858b1454759856d045608a416281c9099e42fa162c085004e129c2d342c38eba39820d4c645053a06a498b42b7856e25e215fc393084a382215ec61b0bb10ade2408485244618cc85442b38446121c24286190fba0922150c57304110a762438483035e16f214dc68d09ca342214cc3f106c61e1a14bc0b9049d0a561978106852347cc3ae91c4851714544a58fe3044a18dc3138d31027241742b88057017a466493284d1004d0a264258936850f0a1c208841517e50a1e525840f14bd09c60bf80f080ab0de4675403d807a0152137d1e70469098e4f08bf884c3098469582bf1bf1098615e82c31a41067e013819f034a03ac8a0425f9c5a158a12ec4431ccd096612c825d13fa05ec530425d82e605dc5694259956a290c0ba8bf480230044454424d80220f8211fc0111e3d08de0088f40841300447c942078022422a102c01121a107ee008884481e3004407841f58022123a009c011002507c60088ec883df004475241ed80223a120edc0111d8d07360088dfc8373004472b41b38022384a0c9c0110d89060e0088d6682b300440e641558022))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c205453b8e1e1c2402b453780b61442296c52d004d14ce2f6899c8a63436c327452f8c9e1ed40a4452d92663e32294c4c900ad143e0f08eec8a1b15cc3a34507a55a1762282c5731e31140e22888e889e30724278450184820cd6075833489ff18b461a44fb8c5618b462744f98c3615d473d847f01f6069227bca1b0cc62c5a0a6c14d088643ba27ac62b0c5a2cd2279c5f9242d13c60df802687d317e41f444ef846e14421f4c027046e43ca0f8c0eb03e1075605d81d5012624cc1f444ed881e26ea274ca791c6a3022271c83d21860f5a263c2751cba0d143bc91d6896714fc77640658c7e08947ac80c50007113c39f80031dda198403244b18a22158a24fc01700160692236cd2918c102fe82b80be88cb106c0b991a4889718b42f584930c920fee9bd852884df1154137439988a635aa1c6c0db11590d961c98425195644b40e1846d1fee339a18fc7f708a21184183831f249d0cd607d802680ab0154630429988aa114455c4187817a4ab202ac18700aa27ac1cc8299187e2b943178335239e2eb4714845f027644b4612433595ca4df45a142998732061c02a89eb05320cd41c68ae7235618bc22a849f1c2a1f3c3d987b11032051423d810d08be09440e18b8d02ce306219ac2990732061c8e7838c853327ac1cc8187159618bc14c8b9501b244bc89087cf0c22190c41f8b2b235630c437f852a8533061c1cc8309159618bc4f591cf1656190c326885f10c2219471787b30f620a6461887111cc20cd42198467046a3044067824d0d3e0d0a19ac72908e60d941258caf021a23c41bb4299a39e2cac394830908e6036c66b893722da05140a4843317de05b408683651d063a241bb844b0c4a321419a91b305320f3a1dcc3af0f66385a1cccc41030e01541dc89eb071a2b9c31783fb17024dd41cc8e2887f718bc7158bae877331044f5818700aa0e3411384e3075e033c07780ff02a6094408681450f5e1ecc573862f1c290e6694883fa830f0ee43948f8b13d60e64620863f044a11942318643030e14541458627094e005c73780cf077e043484e4187853a061a1dcc399188201544f584650c860ee431584b108a648cc5f244b197022e9448183bb831e0eea1dcd2c11d5a044c2298b80873312c423982250612113c620829d13d63e2c39483b909b639bc1cc8377019e0f24086814508ca23e43d644b1988227ac716846518a618b4960811317c9119614e8b44877f49942ad8e72877311cc1128309089e3e2c39484db06ee02f407d8e6e86cb11cc227824b021a3e2c39484db06ed015602a8c60864b08947f1894b1a620b3c104836504a101566208325071a0c944f580551d2a04345d7937515cd0c9662089eb00aa0a7473780cf030e2ebc5a2845312063ab45f2862b051631620c3cbaf08a612c20bbc571030d059e229862d01ba1bfc0bb8f7b0c2214ac42088210ffa059a0bbc45310c221ac3fb882102cf023421d8ea0827b05dc0fe408d81ba1bfc192408b811a349a02ac9eb00aa022c09e816714ea30f40038c0715c62d0420d921108c63394345860718a2315c0238e610eb209346114167827a01541c68c40827b0954045c08b00aa27ac53a8c3d17c6001c6038ae308c2114420d866302e63bfc1ef8819019e314440087111cc21d2409e874d0771022e04587111882015409e83c723e613a2045cc4100aa138c4f5405593d6059c18483bf14ea30f40038c07083611f440e87b1053a39bc0678145029204340458b7306f201540ef8a191b090efe0b382d708ca31041df8c0908a212c62598b4488cb473c0b343bf88e60c24112839f1ca246bc232842f077e10f67d581e18e1a1c1c02b416793d6059c53a8c3d17c6001c60384610cc620743d8829d13d64a145a0416782ce27ac09e829d087a38b41e38fd71812114423d88171c5e12c488a8b4482cf0a744f5927303c104f64f58167027a131c53a8c3d17c6001c5a08c0715c610f414681130136181c80544c793d60e345e58acb11862caa1c6cb4506574df4573413d844a44147378e2d1d5205b4067832b0e9204f423792db1e8a0e342768a75187a301c14684c689db0784604843d08a211ec40b88191c5e2004258926b222a106c50b413d8e9239bc067910502da38b411281df12621cfc227845d027a46d4272ca191b0d04f60f0846508a211ec40b88191c5e2004258813d222a2c720f0cbcb12062caa0b3cc6102ce0e240f08c4109ca13a2275c0ff075d13a66048a7917ca2b9c230862f0135139623a822707b7108c1c990c1241a1d6c3ab815083c3059c1c481e1188211d453c828d07b64c320f0c227084609d41c992db107a1fd4924830b030a009a0b3c475044e27ac14e825324e207840b38f45075e3104271cbe518a60d8457344dd8e2e1be4396446594f23024232833b1a524c3226dc3fd0e86444226bc18d26b502e6238929909a602e471c44d38376094a268c62d0fd1131e23e8e5924d5130622c8234897b212c91144b3a22a314a1fdc46107f5046e23a9299023512c659b900d17b112ae2d583678e9e15c4698847506cd129e28a8f8b21c6189a252d2031da244ba24cd2550932035a24fc49f01ba036c551449f973e036456c44998d2a4982247c6ff06d10a3620d8c08820311cc184914706f2471c0808225091e0d0c33091af009a0a32247c2250202) (ReplayFast.packedGroup 6 0x346261850b0002034403040d7857610c478940d180020c5c2d88e7f0fbe223c3b240619b3636046cc8d9f1e5a343a01fcad7174e1c8c2379133194e076401f92470d4a3fd4030822b1d6208240f0925d0afe0d0a01fc50903a207640d585e1174e1c8c2379133194e00fc4998027045614748758eb1089e002479e9003041207841f5850b0ef6035c351827915ee0bec193403f8b8e130c26a877300022e9c18b810507361d1c3bc877b09fa0344021803e81a300a42a48f3d18d632e465f8c850d02012406841058052130c26a8723062e08240f0867b09460a0c351877b01a200fe054803f216903462d885491e7a32ec6358cbf19521acc25f82cd116d025e019806d00ce130c5d387230ee644cc65381a31e32177430d857302d206ac0ec820903c21dfc348869f0d3a14442ad800d010224cc1a180cf012e028c2998d7c812f052429787ad25763ecc965400d89860034251828309623dd405483890689019e0198773174e18142b1806700d3153489c4067974e15440e881d90e221dcc5d38c67007603fc2a68e710bae12a4150403b8a5a03bc01340338b62062c26a84c3085a0a1c6e28033068e3e2c394876f0ed637340f086af1b9612e4375871b106500ce034806d034610b41438d770146062c0a0855b0b62130c6e284d51b0e019c25d883110f635dc0ae8f1d196a0c5c56b803b0d4a4a6c6a28033012e1e043b7876b0f06336494b8dcd03c248346d28dcb040e096c375867b090203443814097821a16c42618dc509aa361c03384bb106a1f046bb815d0aa21e1c22e850b03e2201c0db403b8b62130c6e284d51b0e019c25d88390f4e20c473c8d771abe00ec3c085c52476146c2858509020a081c68a880700520a0c04b403b8b62130c6e284d51b0e019c25d88390f4e35dc2ef8fad0c3615cc38e872300ae078427e850b0a121dfc6e18d15100e1a7c01d80979e26025a0a0c19f0ab605020cfc5cd178215448c541418b6213542618dc50b9a000435984b9106239e42e38e951abe3c84082ccb509aa13f42858dc31a2a16040a08dcf1a8a1dec7dd810480d301b40d1842d050e35dc65a818b03aa01a47c59171252e0fe42ba8a5080d34aec2618db108fa0e2440b8e2f00d2294478e85dd0c424b2c3c08643221e402a034c2bb2576130c6e284d5035638749658e9523b6073c05d8da5015201a47ed8d150f423e520c5c06d034610b414386051b8e35dc96a889904b1028e4d089a7133605cc4e8406d80da028c2b686391e620f8c2fb818f0a86090407584f114a1058e22883ac814701b405181cb0ee639bc31f8e2d01d6067c0b184cf0f9a17720b1c027066a062a051c06d04be17e4261849f031a38b40b18a510bba186c2b9876f0a02028c10d8429059207842888f6f1dd9058e0b1806d225238b44f284f9835626dc276c7d513ad127e12f84c300da17e424f85dd0ab60b242cd8e6f040e03ac1ae84ee8317062c120449f89be01b20cfc2250aea05fc77c85df21de154c966407980f213b44dc40798832104c4e5406d80f208942b6863900d901e603c8e6f033e1814799863f220a127c3b9876b0ede17143c081e1070a3bb40f7873f12620a1c2ce449f8c7e177c31085730aea13e419a859921f21e1c03a84450a1213140f091cd03dd098608681f0833f01e412f8a51033e186c2b984f9047f1dbc3c081e1249a07ba0eac42d050e371a0b0c96f13dd01e60ea85c70b9a3ccc302910502c2486c31f8e6f0b320cd43c3838500f2142422186cb00fa07bc28681e083ab097c26184d5220a05840b18533047e1dcc3b5876f0ba607547458073093e1e0493383850b25075618b8475239e07548ed819700820134027842d050e37fc6fc8e0b1c1e34ac1308520847f097c26191051e323d9c30d855b09f239ec2cc823f247507c632192b4833f176c0f884f882c7058c26f819f0ada3cc41f185f70bb2130c2a1419f82c6067c2cd8e6f01d638b416484df0a8e169c2ed85dd0aea133c19a45a79c5a137c103835d247213be2ec85630aea13ba2a3ce2d0f9a058a26fc1c9037e151a0cfd0fd02c718fc11281630ada01b679882f50c4e38b477891051cde067c28d84cf0b4e0a1c21685a11b8a17842ec85d7047e01b403c878121be1e0c1038d5f1a2a36946e68f4506ba137c69288848b4f076404c45a1850e10b46e385838bea158a0b1c63f044a160c882921b09f205840b1862701320a1c21692cf0b3b39bc1128f330bbe1e0c7a28db08b371c1c83c8eec8b0718fc14e8e2d220a39bc0c280cf066a0f1426785990b064aec96584630c86240c84e8bd7021a19342cb8fc310bd160e327885f1c5e16645d3829d220a06147378335099e033c716863f044a158c2c1930b081a446c08685590b2e146c0d5806d00f2387495e827505fe0d7428482070205160e327885f1c5e0a741e285831661166609787231dda07843c083a68b2f3eb42ac876b0ede146c2c9c1e103dd0f168828185227a39bc112830908e6393c1e28eed1d521c342c8cc3912fd07560ea8120850f155c1438c148b1f2cc42c4c6430c9a217c7178583a01a2f422bfc2790711155e14385568afb07640e880268aaf294c20d8bec86d70dac2a04547866a39ba0f8c5dd0a8e132c0f88e7a8a87150c82c4501831a40cc28045478c36176a2a1d0c71e2d14ce29989e88a83)) (q (ReplayFast.packedGroup 6 0x1d6c08587570e22073428a812f029e24642ad81b7099a44e45e0855880e73c8412b4061847e0034894856304b21e0c3c0876b0ede07842618061239a07bc103861b24ce0a0452880731dee0d0a030c4c30ed61dbc0f08449089a0c3403082bd03dd096611f802b001a158c15f912900da4c8c26184f90bb908fe11f800d0ada1d748f986370e0e1c342d285a9040e3dcc2eb83a70a5108fe0158533001a16c42b184d5098609646ed87811bd21abc11f4259800200ac299856309aa00342d884c31bb61acc11fc4b910623a7c11f8247871236da11fc39f062e0aec13a8d9d04e609b41358dd50cf600a425a41f7895a1a7447a410b8f02042a0eac56d0bae01ec79a402b80560034161802b001a051e3ae91f3007f1c1c3868207074e07842b684cd0b06175a015c03f001a074401f814703aa00aa0ecd223167507569be84551676335c3d98f8b194e20643b7876b03c21c84103803725f100fe015937d028e115401f88f7161900fe0a3802b0c5e4df400688190f66488c70a8e1f019e05b459d8e610eb61c440979209123200fc1d08786828f09540a3800d039b3c7428a82270c763984313812f1fc9062e35e85dc828f00ac22a814710c221ac3d98821244623dc5ee4147a26600ac22a814708f605a622f84611785051e74a810d005644a440c87b31c3e488c40e87b10c9e051c0fb8a6a805701b40e6802b02d2217c0068e2f0316074639480110eb639820e6c02b02d221ac410800d0a2a095423e840d1d2a074409881cd1e3a024c07f855b0c0a36dc1c482750c76398438893070a890736098813720660734013827f01fe1c4485641d1805601b40e2c55b028100ae2b184c300da00ac0b488650f62217c717800d03160c243948f8b0ede1dac0f08721040e07bc1409267118e0d0a0c5cab1201a2a3a015c16910d62084036825508fa10342b184c309aa003474a818b05aa043409891db223614c4040802b1e3a024c13f925515620434435882110be1ffc230847b086a0d4c1ab918d033f0e7c18b8f1d0b9a024c6ed827f1fb636743ef826a82d301b40b4819f0ab62b5a0dbc63b03dd067e036819f034f19343218a8e833f05a4327818b80da178400684c3031617b450281c525a60c6c30d8573047d062e0368ae082d301b4327814195aa17ac570410b9232081a081c1390021035e3b9840681a318bc3158ac8819318bc3168adc818730d406d8ad080b727a439389aa801b01b402d800c81471284288405b8ada019c02d85f7058a3c642b1405b80ce01d402d842d050e178465a8c930b4101d631b8ba70e3a1c8c02c877f1fe60782033c6370ada00ce3b5876f0f0207841c2803280b718dc2b685db0bae3c3426687590eaa01641048384806701643bf400d80da0034019805b00ea4c8c4db864300ce193203ac5f90986089c0e2847525a63a5418d861b0ae615d4098876f0ee64a5c0f08237241a1dfc10386910a6d016e00691450c9e27a443087b300da016a033c8610f6627a402dc9ab0e4e274a027c57303c1003602d806d009e019c28a851f006600342fc83170e22398431d913120f2419472280972216069c06780ef09e2009c26780a30b8a1e04103862724ca1a7c6548cb922a601d464d8c728147178432784cf0bf23e2c0518215010214ba051c40d0426028c06180c909b24d8a064cddd09ce3462061cdd31bae138468b40a390d6208442f8e2f08fa2f148068b2480b7019c07f85150e22398431d8e711d2212a41a18761089a3922027c06700660714027851508ea18ec04b8120809f00cc0e2920f044e019c28a800d01fe013c2e2862704a614f401f404f80b600cc0e280670bbe15cc02791311cc1019e01987cd0019016e019854f2255013e29d80ff00b648542a8804e807702ec01d405ba41e00fc085404f923212a402b403f888a0d041a18277071100360068515006601b401f87111cc218ec8989079012e013c03385dd034e1e0402d92650186442a027c515099e013c2a7803a812f08a477c404f81fe1514022804f042d00fe0068515006606fc0e487110c7600fc03384f1126603bc86440679cc241e4898871101fe39c4254805b0ec21cf42eb403f8a2a17442ea8627088e15343c3400d8ac6130c019800d03961dcc2ee400d8ac6130c019800d14a2177430d86210c4615cc2ba876f0f064a5c3c08559241a078422782070efe0324348805b09dd00362618033037e00342398f8b0e521dbc3b583f900c20784115861f0e4208dc278877f040e128c01f400d80660724261800d0f060fe43c080610c4a45aa030c76b0ede07840e281c9037e130c227920d1b4e0c2c499820724ce08dc251877f007f1a44288400d80da00cc0e281c9037e06ac2618ad71e32186c3118573073a00343c38103088a04347fa86a5048e069c01f842b257a48b201fcff50162194401f925d067a078417682d3098900fe72382e50a223f841a1400d9e3215cc311861b0e461e1410481e1089e1dfc4998691001900e622a83ac806701b40d185b100660f643b9800100ce1354261803f0146156c01c403f9af61acc25c883510b21d9201cc06d15ae025c2f0803300ce130c26a877300022e9c39183d903460c5c01f85df0aca186c2b9820903c219ec3bf87490d221a7c34e850b0c9e218442180d70282018401c80d08283161c6b98fdf1af1) (ReplayFast.packedGroup 6 0x208403483450ee611bc23186630042065a1a2cea116f50ca615c819f0066190c316864d10d6208411f84630cc6217c7178d05049206ac0348b910ee611bc0cbc47d0c522e22034c033057218b496084630c8619344358821033e198c42f8e2f1a0a09240d5810d001a01a49be8ac5032e2fb20cfc19f147d065e07a8196833f0ae401986430c5a19344358821047e28dc31692c108c6190c326885f1c5e09240d5810d001a067c034cba70ee601a2135c89914c5067e006864d10d620840cf80f5032e0a1c23e41978b32065a019c26b167609ac0198b0c807b208411f403384d600cc00682b9068a00f2019c2b904d600cc1948345974e1c545a48aff047e248c08c432986520b7c40f88150c9e17c419ec55f16650ca6230862d141e28242298307047e44d41d68819103e27c43098615102a1e44327838f141a0bd4965431b88a60eb2019c2b908c209ac0198ba70ee601d4965864f10ca21ac3cd88211436439c331831b15ea2c54211839304ea04bc1e8431ba1ce1c54230872d08fa13dc57b86f7081a0dfc13a812f19b900ce50d82df103e205432785e10be24b2c599856d0c6e00cc78c42df9c362c8a15cc26b0572003416f8bc714722c144e38b7d0c5a190c890864d1556217c112863f1cde38bc7ac91e11ad2031c0628bbd0c4e4b6c2b6921a85bf09ac15c800d007a2e9c38a838716620b7c4ec85511c790b7e321862d0c9a1e7c43289c113ba1e6c08c42b997a2311416f826b05722cc45d38c350c861c547bd88650f3604645cc42df84d60ae45988469174e1dcc03a8c2f25760c9c0d58068857309ac27f8b310c86193442f8e2f14be07b66b48c14832f08e431f8597032e0614267832903d901a62af806885632a148138b0e854318b44f3429388c208fc23c841517210a3e14986cf1c0109e680e9027170d09ae8ea91330079097e98d8abe847f118475041e9a5262f820e7c4552329067e01c8a0482c309f41ea41198dfe1cb2060c09304a5018e8ea8b30809b21848db886480831fa422989c2807b158c01e8041178222947fa929b021a130c26a831b001a16c48dd81a115ae154402692cb1b6a35d46c28dbd1b6e057435788930a1607a4689404d83e24b049634041807a158c26184d5063600340208109009a142c12f82b124b2498c15d8575012e0ae42a4823e809b130c26a85b1253e4c8c6da8d5d1a86344c03184bb018220cc41c87ab0f4e04647cc84ed057606ac21782a08083013401e856309860c6c006822505be18fc19e8f591cde11fc12f80150a3a03142f0850b0a1209ac91d93090c9e1c5438e87230f0a21940f78f650f361bdc1808b690e5a067c0b0403d9d2a089c02685630636003423a91db051e042478e81cf007a15442a5918b057a1dbc2e985cd0c4e1df43bd91831d260a1425183d70d46010436d925504f236da054d1670dbd00f61cf84d5085e0aec054827b05fa1da478a85091b6e014c4988d951b6600f46df428f801a46ea01ec57b007901362168287063636c2024c28f009a012411c4343857a42da19ece6f220a484c745431b801a0e1a085c10b0c4d0ae673e85d91cfa0ae217dc35d0db90b962f88bd485a709dc36f42cd861a1bba162d29d0ac50af631b8eb28563130c30d92670f023c62150c1c904be142c2848d22850715b49af4279945217b45b8427789921aec2ee4273872e0782135cef31d1e1b0c7d64269907a397212fc4c30bba29443c092ac84b309d42714247899601fa0e7c253039e02ea11fd26d1b4631bc6da41e383c6342c68a81f91a350746311810a839339f48768847056243c4918419f96b21e7c57a414f86821a6c19e410b8e8a113a004c933001100fe31785eb224500ae5e7900d165d00a62ad92be801b00ac4ef8029001a11cc900802b04aa3e2c39481d10ed61dbc0f0872103de01f4103861b0c3a0a0401b923b216a043405e80cf00961a8c0a2911b0dca1eb42f08b3114a238bc13440298056277c0068029007e041631b885a807f00a4894800d007e39843ad810b020a17e40e4410580564afc0068e610eb61c4409789190f0e06dc22284cd1ca64994904810d00db033c88d403f805244a4015806d15ae163a014c00d00521d748f98e61007d00a6006814f00564aec006806d0c9e217c4308e2f0f6600a4082900d17922aac5e387db147104165948a8514221f6c59340298ac6135474a81051e3a073c89991db1b56153c2a881310176462c014819f0576091a0e6c71524bd069e1e9918304ad0186383870d1872081c043402b80c20034239830900da00ac99182551f16329c394876b0ede07440f0872103de01f4103861d050200dc8d98343019e225c206847d1032207c3d988151c2a069a0a3c55b0c0901860a3800d1cc21d6c085863b00c21784036802b2646145409781cd12321e1c03e8447099a3cf42cb810d255d051e03087cd001a051c03085e1005600340368f33020a08fc2318461135d08fe99189b722260c9c08681ab047e1e049338596847f177c7d6861b0ae604bc39181e10efd041630291331d2a3c7409885cd012600048c5827f025e1c8c38e83a703c2015c08286db0712082c66e4061847e018412c800c84b7156c8a24259a25239843ad810b039339843ad871123e614540978919036e13342ee855903923fd477b9208847f0184006814f9cc2))) (q (q (ReplayFast.packedGroup 6 0x4a9c20e84750c5a476c62086410c96218c35480a904ea04ac78e848d081a07fc0fe808102da0fb43b484c9059a01f413990b2899311d43b4918b1d3644648d48b5307a904ae0d5812b04a102a631686410c96218c354842f182a06c45b1841703fe07f4040816d015109ce13983d4891b489c17c441d8066435420e42058bd230540d8932704091076316830b0bd213249938b30840b2bc420b842f1b0d02a66918769015104f608e862d006613f424686410bd2192c43186a9083a27544e681b1264e04f44da89db08ea081220ec41d21aa1482264cbbd010e2c62246c4fd13d60c2c20ec0f51e3a428c3f7848c861718b420e41a980aa269466189cc823b18b401984c9072604747288cab044a056402a89a5195e26d42f4901f06f2440c65e8861137a10cc41587b31dde47cc4ed41599ca20dec657411d899218b4019811d188219042f4864b10c2218c35489df108608941c9846f0c5a03d40d491790a7608e40b691070e923bb419883d1081a14a208ec4c9072618b40198c410c8217a4325885f10c21ecc421811d134a271c118808713b626d43e8836b1e3a0c2c0ac819d0dd9047631685e90c82192c43088430f66217c28487d106d60c2c08e8c3b04622b42285c39308de108c285411d87261d7408e83d48a1318b42f486410c96218442187b310be14dc118853b0eba14248f9453b9652021c5e4436b84ea0daa08ec19d0312056408e436b8fa20c2c2378393044e4834140827f016e05648c5836b04a114de55580871509142e860807d0ee20a9c6f044c9899242f44ef44c98a1618b401985370c8217a432588610f66132431685e90c82192c43087b310be38bc1b6810d02523d2c1584537a1aa27aa280c70d0ef21402298c6410bd2192c43087b3056214c40438e35155514b60198c408a1700cc285852d188114c65878087176d14b614e85218c5a1482294c43f16611486598850d810e2f42285c03309fb13f462044c9934a409c4e642318442159c777823102ea1322284c70d0a031c1c27fc1831fe6054227ec62d0c8217a432588610f662fcc71a8ad089d31ecc2748ae689df0c3c22341a981ea49bc11c81a9030a13ba27cc0f506fe108c13a8e5d107a0c2c0d9809f054a433a1d8c64f0bc20ec2277c9330fa113b622483d289af17a497544cf89b60dba264c585087245ca21fc5e918e91076595889f18210c8622b841d04ce20bc19080cf087e135a262c75d21990f9e54e8457098a2a421e6ca9507cd0bce09483cd21e907ce89e8efb2209021e23491028067021c535803303e6021c2648b3b05e630720f9c087186907ae22a862f0c86118c0f9864b07ba07ac19344c584ce0c82258cadd204e300209ec4110279058637f816080670954019408780660954043416188a61f2c21d84b0810f05840438a1a839b4d4c7f4408782c2021c00680330c8618b432681cd227a39bc8dd8107018e1ca491d408782c2131426740318c7e11cc043837300621dbc2248311085e138603e874a806311cc0188086899f18b4321864d10d6208452f8021146d025e04b921a8977114c88a41cd90d6208443087b3039a407401089fa839b27d49be8a3082c305840e684bb001a2bfc5a48167166112ee26781cd82c2003431680330c861384326885f1c5e35a425d84ed0c5a190c32688650f361ec4430883b039913b66538b90897718b4321864d194e12ea270c6430c5a193442f8e2f1ad205840198ca713ad136614f82fe899f05844db41cd81ba1bfc29581450e5a144c0e6444788d63b6a0b0c161088e21ac41084cf0992058416f44d7a1f608e2267c16116610fd608f81f9824a009a0b0c6431ef61324321885f1c5e35a4435882102c200845c8885f10d62084019806108c6198c3218e2f1ad22fb20b0c4c903d900c61b991370ed61dbc0188449062224ac0d9807d02c107b6321885f1c5e07b20f9c45503f20fd48a587c903e63eca0fcce1f08aa0fd40fc914a888f193c2af84468993329c019406990d6208443087b310be38bc316827900d23872262d0d500650186239837b240232bc239837b06120184731833f01e60a042c844bf883a3c3a25dc85f1c5e35a461544b9a04e40745c444b5856e2bfa258d01d01c63722256c5f10cea1082251c7150a56144c91d404d8986013224fca370bda2ea2246cefb0471120606e92ec888f2ccc2f88a1a88572aa480e8b7a85cb0b9451f407195021234580405987d6147431b82251dfa1334267805900e1101e7d4923a809b1c5402643f98c860ada135d2d504d507ae0f588d080eb1dcc03a43a988ce0ea21fac62f19590e16320838487d7089492940998c4202621b3c22706cd006e214801a874310a426b41bf8bc642e207bc1bf01ed0e761fa8e8c8737003402a439988d622c21a4c40f06910e16315866a86af118c8b7435388b640221a2c463064d0ca6315839885c711842318b068573105460e41cf88c2118c586419f8c5e11541ee4197882a073a0b1c62f0c5a2ab2038c07105c501a622a8e1f03d6452a019c06917ba01a401982b914d60bcc0b184630c864df45d18add183a114c11f82251d5a205c27d8e2f0ada0af412481ab0131058e15c803300d229ac179864326fa2b7460e8ba70ee601d42cc84fb02c63002034c3290066190c316864d10be38bc15c819f1a0a118c12481ab10d6) (ReplayFast.packedGroup 6 0x9d421482688663115416f8fa312350c2e2fb86370ada019c14185a906161a743bc8755099a082402b851b1c310c2e2fb8fc48603184c1a4429997660e8c5f3428d86fe10a414c416f87ae1de48564009837a071c81b80090601045e3b4828d0dbd03863b4828d0db9035631b845508c211ec40c87b31236206c40e879b102e38bc06a80e108de302c4c28c6102de455408b855f090e4d2c26e87310e5e1bdc37e87150e321dfc3c384830e921d8c1c885690eed0b7e605817b18b909fe13f8026859b1afc17d42b9a52e1e1a158c461081e0e3c462810e8533131c49f8258852718cc70a429189263832146c70d0d221dfa13cca5f140a0d844ce40378e1a00da139c431088e10ba12fc30908d6257a118cd331c2234b2071c0e301ba036c4fa40e3931e038c4c941ed844a45c208ec11d005600cc62985e903da30d420a930c83db303c15c81ec840b11d478e9271144907b69868c0e823b047414e81ec83ff11bc3c38355081507b6019802b18a617a43278033005607b462941758eaa1d640a8411d805600cc08e8add18a6407c430886b0f66208461a8e1f252605b41ec81750846439c5b6411d805600cc56e862f023907b642f8e2f186a4c5c59d411d823a314a0f5c9e7189e2e8c74e8adc83d347cc3ae86f107a20cc474b41a98c6e1d743a54175983a1314627411d808e21843d984b0821f114c9b5408988364dba034ced125cd011e32090d2805701a414e8069005618b40198047011219042f4864b10be21ac7178821262e2bfc5a4823f21ce2c3416f816715ee03d44db40898c5a2ebc5a2807188a63ab2023c2250c5a011c32085e90c96217c4358e2f10424c5c8738af700e20c2423991711f161ca41bc84ce80e3439c57b81cf09ee0b7c23783da808f015486a80550c5a2d145f286431ef60eb4435804708a2208461390e700e1020e211927480e32dd427c8c0880d301c4034802b0c5a00cc5538ae70c8217a4325885f10d638bc4109317047e2a3c12a8ab080e300ac22a80690c5a00cc038901f10c221ac3d98821203a409c48d9293245205b4041810f04aa0222087c0710c8207ac25a408988562de45bf90e70eba2d2c21190cc8107246c0b69293203a1154316846108f20a4c25c8ba9081a1312038c62d175e407407187cf107e318c08e82b680d300ac019862d00d217a4320864b10d62084038822708ea473c0418ab1239e18b42f486410c9621ac41090e710c2210c3d9885f08aa488c118891b1c2a48a40b680cf021e02240f489c516a21d741bf9358821f409c8e78bba8107439c23083ad0cc6386c22a8ac5157a0f6c54b407180d218b42f486410c96217c7179317151e18b4034810f0bd21904325886b1042439c42f8e2f262e21843d984552446409c48d922902da01c404190d50e5226b473489b280e301c486a89b0821f17a4320864b10be38bc98b83ad08aa2a3a034c05521aa2f94316846100d22b9c22a8c7d075a11ec0b681751032207c62c883b102a0ec2044c475044e0e4c1b5920d07aa142c3ae8b5481072bbc4d78b0306fe108c12c4069851a0a6423c84e9103100ae0d4802b00d204fc316803300aa4a9c320864f10be2184424883b010639dc7c581ab0ec616fc30b8b9901ba14ac37f8c44810700cc0d492a701061c540f64083806601a4015813f00aa4a9c32788611076217c42486410c5a462c3b181ff01ba12b488d852f021a02240418251035633b42df86170ad614ac29386ff0e02126c4b08bcf104a043c24241ff83522e620f6cc4517321bfc4b741a980560a740158069027e0e6c2f4862d0c82192443287b11d2a0434061814480572cc40d48069027e18b409e85e90c82192443087f70f66217c4248e2f23f6440c0d78f4b087610cc0868cd700561ca47c587630b8212dc93385590a3a3d6454e808d159d00ae5be808d005506a6598862d00d204fc09e85e90c82192442f8e2f220606bc7a5845d021a06a418487291f160ddc74483ff040a328c1fe41a9a3f62f4209ec03300a902a62198cd680d302a40198069027a0a7431681a880d314b40348b310c5a00cc95386410363192c42f8e2f02570fcc60a4069806601a4095852d254e2cc431686410c96217c0cd8849035e06c47c587631caa30ea0d8c62d0a19066e1c9819b22f2320c2118290825702a43168033025606a632084d682572b2c59583f9172901a6034829d025504f68ea89ea82572cc431680a900d214b432085e90c96218c354885f109238bc7a5810d0a4206bc31f85e90c823e2c39487630b8212dc2ac851d1eb244140b6843f097e0a1c33880f5825a03d2034c03303524754034411d8dfe42ba034c0a90c5a00cc03486410bd214c4325885f10c238bc3d987f7056209e48818f4b264e2acc54e8acf0876043412f86ff07ce03d61be829f06e901a65658b2b0c8601a47bd40a9823a04f405489df006603d40958f1d1d2a1fbc0358238825700cc07a9179186e0c2c31686410c9607b459840a9823a04f43168033015201544ea89a50c8217a4993901f136a217c430822708ea3a5478e92710f66210c8ce87ef1d0e08c400989db0eba47cc1ea928907a502a620e84750c5a00cc95380a906f60dfc8ed842f188219043258863182a1aa40d88b6306fe105c0ff8081093102a620e8475044e00cc054830902520f3412840a98066)) (q (ReplayFast.packedGroup 6 0x13e3178cb0806b1c5478440318be2193a007c1bd1dc1002e007800b03c900262ae91d5001100660f3835480130cc40ac80190012079c018837b061211cc03091b503be28640378ca3085e463c8d7843c803300240f381590032107c217806f06620e7c01883171b62013c2bc875d23e6373c383870d066e0ce41038d971a8a000401a8050809f0c6400481e702b2006420f804f165a2a2c59e91c10d1501be0ef84e4809f00240f3831902b2006420f842f1b620cc4018804f1b9601bc17181571a8a05bc291922480df079c0398c431b0e47040d68ac30d16307a027c159066200240f380310e0e1de419b830d06420f5a00cc1590012079c8da803106fe0cc418c801904ea2cb45458b39163e47040cb868b0b46206459e80cf0f661d7472e891b0892490a00cc03106fe0cc413a80190eba47cc02783d5088611241cb83951cba078403782a9013e1da417e404f80620dfc198801923e632bc3ae800903ce0c640ac91b504ea05b40ce8189009e0ef40ad80e7066601bc227809f0f0a1e0c77481e105520bf435e86d900fe44e406580130f8a49b43d98bcd17b6246c557407f83ce077c093807e82b70cc40c4819d00620dfc72e8933013e056a027d1f30eba0dfc26390c100de0e5c04f81e10552433a00cc15900620dfc1988275009e1de494787570eb64d54680833f089a3afc18e876900310c761548882809f00240f3831902b246d4018837f066209d402793552166033c0398b5f1826470418e401980620dfc19882750031013e018837f066209d40ac800903ce1c1c386830d009e077c0398207074e0f540f08443072a0e743b4926305f9013e004804f065a3172027c0310e0e00240f3804e865b079c2ff8d8d0bca11b2190c0731b0d0c360d5803102b200240f3804f14310566198803102b20c32171c2e315b50c36196833100620e4418683210eba47cc38684fe864300240f3833108de00c418c832d072211341ed928d06422baa1c8c03125b60dac6708390865b00240f3803106fe4a3418c846f06620e4c5758391089e0cb48f98321988631740e7868a85c730cc1718320872311bc018861f022e32fc2af934a86d71c1c386818311220542157c63f1dda07bc1e58771055e3f1a198c33121aa00c21aad1ed08d90d2638687591dd9032e2b681d50196177a027c70d040e157c30291390bb613340274331988600240188c5518162f9c23090bd01362baa190c68b18990c7e2228449084e100218ecac30b46306a0adc12702b500262ae8008863342f4018430b823e44da0fec63b0732108c09681fd0efd00c60188c428503117c2298477103208840b9838f050100c601883e486031a0c84242b18c7610941c981fd0efe1d2c096839883fb11cc3ad81fc82071ecc98f822f0c1a0c7a008c0110e0a1c2c08182070eae0e9a008c63b0efe43140db875b0e4a0042148c75502050a0640087b3046608bc1d983b70c1a0c7418c891683fb1d5c0fe81391bc24174156807c83fb1e0482e80b6838301d4605412d8e0a1c2c05b410f8e1606da07ac307047e45d4920403181ea00c408791d523820702087c031053a2d1a07ac281006331945d981fd0a3e00240f3810f236a03d4229816127022bac394812d1f16147c00481e7236a302c63080310ede157c17a837d05660bec6258c5d085e4d2c14841fd9766058457584630a3e0024750881b0d52079c08791b508a64e0407a8c0b18c230a45f382f5035a123c067823902da07f42af85ee821f31945d984630a3e002437f8ea1102e2074717879b19f231848a48ba681eb03d4087851f0012118c228841b08f2205c4018f8b0ec622fc614410f8a3e0024111841b01ea118c2288479102e38bc1588be7021e30a2158cb83171e35a40d68300821f35a430982b081eb118c28f800901ea026e319809a81eb03d408740498c7e437402440f588a2147c004841b08c603d465384790c6220645b98c5f15c62eac3fb88010dfe0c82087cbe70a3e002420d846318ca2ecc0878817103a38bc3cd8cf918c22e9c38a811885e7110c16fc449072e25ea14cc2150b9a087a004c00918a902ae1bd830901550a069518b4684df18cc1374219800a092a0e0cafd0f962a2a0bac309067e398c2399201050225fc392871f1872187c0f740098012310a094c3930ee202dc03e83aa81c318dc3bf817501ab0c3462d40aba1ea162c238812903760704179806f069101d69418b768013319414c90d506aa115453d91d5001201d48e08c0b185211ec8ea8b47102e206471787b307e6246c1498c6102da033c08282690abe31740fb8c4b0dca4d2c2498dd680eb475422a8b471816073c2128d8b057e318423d8645102e206471787b30492246c0d5816d0abe17f410c4009a3aa11541cf8b47039e00246148dbb004611dc1988c6110321ecc48d816d061500265f391d5168e073c1cf800916ee4a0c8bd8331103201d43d980d505250026237845506fe02ac2138caf08f620643d9891b02da0b7c2af82150c6e03840044355a17a2baa14cc29918c90d26055837d02b50a6614c8255053229ec1a4816117650d265d98f8b0e5211cc1a48021168d0d2637f812d10321fdc57582250c7e39bc8828e4d019e05fc915830506e6113c1bb83f7252d0a6614c8348832306040c8802686932bac73780cf17ce123c5d9426986fe) (ReplayFast.packedGroup 6 0x18bc31580d1102e0084550403d801a26dc01e81091a86120459d403d936e2cc401e8afb12762a22083c03500fe02b402a810702aa063400681050472033c8f884690c86003448189e50c9a2184432883b0f3601044ee89c113b21bfc251811882ab0154082818d0c7a090406784690c8600344818155008218ac4f44155820a40cc0c6863d0482048c23489db0c5607c428a810d21f204bc2594107806a01fc056805502aa06da025c04b020e031c1f541b7831a08e40678b49001a2cc457f848f1675055601a807f015a01540068105167e2cc401ec03d027b17ac2ad8b32807b193c435803d15fd02b602a800d070e04f405681b702aa032c0de41b7995e324a0aac13d00aa00340aa40ad80aa00341c38fd71cde033c0db813d120602b20dec13d0f3e02b629980ac836f0154006813d1fae05561c392cb015b05546db407f80562eea03ec64322410146189807c805700ac01a8051161a02b45f285e70bc62f545f0913f1b162f7403f8bc2815b00d4586802b21fa190c5e8846301590606094905a80ff18b403f40c5884a0e4c112818d04724b6c1e78b97018a0a52028c03500a22c32056c04f1561014601581050c860afc0db8bd700a217840c090fd17a22f845e18bdd1562118c2f58f7b08aa2f543ea8861015a06ac3d985b712361034925418197d200345e889c917ba059c5c240518056041415f81b7030243f43218bd70c9621ac41088610f662f445e18bdd1562118c010819f12360a4c5c2841302da033c02841818c862f5c325800d10d620840c041b7820a15740068bd117c22e140cbc62b00e106065e88021170900ae0158bba80ff06d43ea402b8056157403f416f88a618ac78840bf839e11ea015c02b071200d405f839b0302003403f80b384ea0aec18b851f05861c442ff8de71b3a1a1c13687e310fa1c0c37486eb036e142c6f486c103be1e040598dda805700d405f816f1fae0b0c015811d1476282c4ca838d13ed05be00683c6817f05bc0c083870b620f1c7eb875d017e36fa0c0c5e9147d02fe1c385b1078e15e43208db7017e180c08e84d50a3e12746d98689265a12520b7c055070e00cc0aa8db70ab60b920aaccaf1926051a061cab1225e2e12015ca3900562f1a05fc99513ee4494515409f8c5e48144434035813e00d45f9409f88ea33bc05f8035013e277c0aa823d22520154320875d15a2398431780c30c9a2e844324155a2524acc4ef8155044e3a54086911b019e0ebc061416390c206fa05fc09f006a02fc74a810d02b7277c9ba8b98813f475404f40b584fa1d7a04fc035013e003405a80e3823a297a04fc38702b6027c14e8109023a350c0718a56813f0e1c04f83c682b73c741c382270066324c28a92bb1b6e18ec79e41598bd2297a093cc410bce30b2073c5e315c102fe87e8ad08177157408e408b8bc63012028c26916b500d68ea8035177600d44e4803500a20e6c320800d011643f40938ab102c62f7488f92228117003451f80b5023901fe08e8a3e80a32e140288ab121fa28fc08e80e7088202ec2ff8d29070e156c5ea87f901150146317912f1c523c143d9843b08be1034430835317861bdc16a864f23e601542f18be0806b00d41138051053a2af2028c9d30c5e1154715836111ee2e246008819001a0ee201cc55b17f500d601a805100fe003487e80550c824c8c01c89aa80ff43f4230807f017e1904894805480ff178487e8461135601fc63e816d02b23c0c3ae83670b550566082825a817f4c8c0278d6b08a6267a03fc9ab1c4209bc4f34051853a00d42308051001a0e6c2ca80b50c8201fa028c227070e11d4129805100aa16541e38641013e01fe027811d131d01460198c930c7614542998aa4806b00d405f90fd001a049c230815915ae0e6c320807f0fd219341b08439086e21ac57088210bc6159c9868ffb081a144c0288365152e33f4562405188ea0144479877b078105666c5875d0736190406487e90c9a11544358ac5104233f423e8a97081a3fc2093c2270c761c447308515075e47cc3ab84750c4e23cc44a80cf0aee113c7a2825103020cbc08684e3081a1e7203fc64115ba01fc62740bf806a003411380bf1a520f1c23a838904ea0f6c986840d040902fe11386370eba47cc23a82531c7249c464b928910ae0f540ce80be816b089c31d8e610a2a027c44a8f1c806b00d405a90fd25ea23dc40c87b3019205640f58361154e059c093415981924bd423081051aaa015205ac03521fa4bd447b881f102a02d4065864f0ab605047158157975217ac5ce412795da38ac5da40b5844e1d740ca84ab0bc2193a01ac461006a00cc02a8641023a28dc535845309a100d601a863f088214541c380bb00aa190407388f31a5217fc23080b50c562ea48f4823e816b35ac325845310d628dc4108e1b261a439c5c8840d169e1fd42ad80b501162e72073d1f30a7e45e205dc38708820bd4163855b017609ac3028475049e1fe40768d52806b00d408e827914d500d697a8461013e032c01a80551a524aa201ac09f044e18ec28a862725ea23dc40b87ff08c200d2065c62f0c562b8201ac2271e3a3a541c38f3d0ba604346db918b006a127a04fc5150c76089c8f982bd129634c4382847502a2244203fc5e3009d01ce40a81be80df0c1c1a940618c5e4c4a028c275079e43040b687490709)))) (q (q (q (ReplayFast.packedGroup 6 0xdda057c0b3008601bc320811d015e00cc08f8041073e000469485ff0c9632f443087b301d20174206811880bb0e4c74c844708d60d64978898b0eb60172059c043023e0e4c1cf800108d604740ac91f30eba32bc2238827061e07a43898423039a1a6c05983d50312009c1558eb91446287c4f98a2702c228720acc04300660f1a08cc641023a28dc0198d2901c611f4229881f1e2220543158268817700cc694811d01760464536864308c606da08fc043023a00cc020811f00de05bc50d81592642118c50287cb14d5047e02180411fae047a0b7c11d015e01bc3208a1b0c96217c4358e2f104200541f9819a823f00cc694811d023e286c27d825302ab118c2338a4c823f047401980bb023229b432183c9036d03a650989f1203a2822066c30f023e146407480cc825b049416f40438aba010a087c65d0cbe043a021c39f000204b47eb8043002201542ca93210c8217a40a3d1211409010e096863500820e7c000814723e61d74021838b03fa077c7ea85150e52156c29c8603197a217499485cf030d010e096894b073e0004126812d23e632bc382894b0eba051c1cf800108e618d402081df1faa055428a87291f163e0c2e781db255a0a8c05e85390a7e01440ce827b0086014a0aac39f000211cc21781a9089224040284147873e0044000412d82aa04b41cf800108e614543948f8b028e18ec00881fd20ba17fc47991a9197a113c0c9835b24c9051e1c5812d82aa051c6db40b3833a0a1490f40af8c5e18b44ff405d80ba113a048c2b510c1021e69982311c22328469a406f823a00cc0fb8a77023228040b08a328087010c96f406b88b618bc119405d83d2069a028c449072e04e41b7404786f60c248ae4041873e0954000401d9ef629aa00aca1107e62932000c03500fe00f40008015003a297c017ca1b26fa281200ecfd7143600741128a730b6234a4234862b037e0c9c43581ab036a208423e840d14a60e4c237920d0301007631f85b10916296431581bf0ace4ae44308e2d1332210c52b835102da157c2c2849314a90056000803d0b6201fc01a85e9002a04741618e6101661d2400e8469010e33e4317862b01a238bc549881721cd0076083804710c221ac3d98843104200748738a7d25262bca00eca85250e2ca200ace2d0239000601a8051007a16c403f801508d201041c9846f00020e1c1c1813f08460074211846f072616c469485ff197a4b6c02e802f0356163412b87fb1ff20ba416884030ec602dc1e186f30de24944538402f8846371c15d8d8d01060b4416d82dd1b3a346c6f2802f0602024202ec4230b6206bc6c6858d04ae078c1738ff880030004020c4690b62077c0208387070601bc02e806b264205645298b611d4101ae234864100d609241938e2f0c5e205c4fa823f13f501762bc82bb027e11a432085b1023a021c2f481af19f2147c3048d8d0fb2180c3cc84d5093a02bc2de8d891a1a017424b406f8b62077c69485ff1b1a06bc03540418b62077c020825080d706d45294041835e361200ac03500a200f42d8807f00de0e4c2378001070e0e0c2118015003b47cc3ae8f1b18f60f4416892f1080601ac3c0812d191e07a496d40158c8216c469481070482192c430886b0f6620840208af9165216e4542400188de0e4c2d883c7195e47cc96d86f123260c546ae8015003a07740008781025a228c1f881e8800336141c98001080a15042dd8423208e36d2037c07f006a00f42d881df00de286c08e85e9191236342b0860280df16c40ef8387078e36148f986f7191228244c8806f13e1014601a803d0b62081403f824f08d208940b783831fae34a413592db084601449788fc703561d8c175832680a3108c1c982d1054a0a9c1e883cf00a206ca135c5b11fae34a42348e75023a13ec1294269823a3dec53242538c82192c193886b036a2084526819b804228ba0b7c035007a16c403f824f02de066c1e3416f806a00f40b7807e84a347e4529416f8b62077c7eb8d290bfe09446c881b5149a293c0b78a2e84a311a488e8cf8849f19042d88205049e34a41208e750239093e9b491f322f2047437b80cf14220da450442419422282450a8461065108161c38fd7078d07de08e8a6683d7190c88e92028393157459d41bd989e17ac62341558ab609aa083c62f0c562a2205dc11d142d02b632189dd094a2b3a01ec07f007a00d405680bb020e0cac6204119823a296a083c0bb006a01fc01e80ad020e01fc2ae811926fa00cc082855f02810466019810515ae11a4321804f1e22192c229886b104211f4206855f25ee2b8456e8aa715aa0afc2498ac508262a5c1bf8db2820f311403f80bb006a00f4056855d00660414083855f257d041e03f8ad10066041406886430c9621843d9855f18764b9c61a8c2d057e0a340fb8493182a0724372828f16c502ee01a8b45006a01fc01e80ad017604640838105167e17ac19e410788c22a3c22a82f6817700d459840ad817602b473a8d07023a29e205dc155020e190c87e80bb037a04745338a330c5a0c6a0ded0fd26d234a4234864318b206de3158d6b08a62eba05dd0fd0176296a0aac107168902b668380ac823315740194107a1fa02b673a803280831184962403d806a01fc0568055001a0e1c0838105007a11a4321800d02324c8c02089de8233190c901879f1c5e) (ReplayFast.packedGroup 6 0x6d43d98821203a08fc2ae8c0e80fb0e7c002803d0b6202ec01584690c82013c5cc4073873e001401e802b08d218bc19381b5172101be1cf8005007a19042d88035005601bc9648d0310d620840399125047e26d2039c39f000a00f4320803500562be4230806080df0e7c002803d0b6200ac037838726fa18bc11692b3015a4ae46db83a30bfa156c4ec406f873e0014015862f007a16c405d92b9138500461cf800b800a00d457f4005800a00540058255047a2a3c12a80150016362c0028b2300222bfc317807c80230044002c0150016362c0698463016a041400a800b000a08f40ca86370eba47cc06685e100de47a4750406f8c8601bc039864a819b11cc2d585a91f721a64311856f243e0f5409c87872232136c389825d019a21740928e8680df217c717806f1721034e00a800b1b160054005823d15a218bc00a800b23e61d7431b80b51732041411e8643032a034c32585e1024e16ac2d4913f1f72188c2b79353243e3b4c7c540d390be38bc0698abf07e62b2a069c8610f66217c71786430af20e7c00a81e708b608d411980df01a6041c02fc24b0492017c0ae817d0f6e12144a481b512b1041600a800b020a0012083c467182904161be8429032a1d748f98f271e3642c42768443072e0e5413e813912f60c2c0fc40b5802a0414005400580161d7400a8195000a10a478d8f27216213b42218397072a09f405a40e98bce2b5205ac139017a481a059c64d00e718bc553401184aa2cc2005c01521fa09540058aff00162a9c9be801080df0fcc5d740119732002e005801104aa2a3a008c255001601cc03792c9169205840088b3a80df01cc12a800b020e005403e806f056202be5a48161167501be59081611636004403791250aba26ca03ec25508be38a44db8b4902c20722039c25500162cc2028d12113bd002e0058051032e2b82035c62b1d590146568800ba6fa002a022c62f1e21002e61d8643224218bc321800b0c964acc15b80111869002e43087b310be38bc00a800b25ce3104158812a801718bc43087b3262205c498f80df203a217c71780150c860d1c15f8011181e254c23382190491001600a800b00a200140ca91f30eba425c1eb921f07aa084c1c58443072a16ac922804501790016005801500e643f40029145016a3c0a002c073002a002c0288255068e4c8c4db86430c9621843d989e91356229c4e189d700d64c7c233817102f20012039c01521fa01cc00a800b015e190c03e903301d202cc0ab407d817601f4080c0e715cd02ee05d8bae815f002c040825515fe2a3c06c8e23225d01ce00a90fd015e190c00a800b00a2040489280cb158a2a5c5688467082601ca080c0af01f32a9c9be8b98815f095408380af0c9e21843d9910d151d01461c9842500a103a681980b322420502068c0bd235902ee2f18ba8816b40cc059c2370266156c0844005864e00148a740af84aa2bfa028c0411c8500b60a0855b15b9002e05989df00a200540058425005a041405980b5182a119c95f90fd0ab6034408480ae816b02cc4ef8015001600b408290fd0166034402884250c864b64233914f021a02d40088108816b0e2c94f40b380a2190c00a90fd00161034231930d0bc202cc4e1845308f20d5c40c81ab0f66085c0b68e1f135502ce00a802d020a43f4065800b081a005401690fd00a24c34082937d0282156c00a90fd0212014423180af8716098494f4073833e192c1ee886b08a620845a78cfd1535014600a802d020a43f4005840d04aa041c059402d802a002c212840d04aa015487e802d0bc20144039819523e61d7431b8217071616ac2d48fb90d3215c41ea81e50886487416f40738bc6039c95983a918410146547862f016500b600a90fd00aa1094206805107161d740ca8579084a079c1cf8dbf1b6e35d4689820b005a36140ae817d0f26223432a40518c8202bc02880d103610146320846300a211f40cf881f00e62b02057c1070c9621ac410847d015d02ce54789b716623c1457f40af95f24c044da4051a3ee0fca021c1b506ad01061c990d9003a0642005c01504aa01041c584730e523e2c00581b906e20dcc42986c708920c4493384e0801711cc10a829907fe002c8d4805116dd010600a839321b200740c890cd0eae0e4c00a90d9003a06443fd846b071632bc2238b5d055a1dc47e3401d845613ba00ac043073e000486a839f0002010c18480151ca2187c31287291f160dac37a877103dd0056041804307360104057839f00020f14320801d10be38bc00a8a1b07e6055403089f8815f010c1cf800108e6480400680b3058618ec6948cbd094d020e021839f00020474057839b0bd200340418e51197a02ce16185fe815f11cc900837b015e32bc8b840af86120dec07c80cd008e0d040a7812d004d020e021839f000211cc900811d0612010416187110022394c08092ab03be17fc0ba81a1197a0de41398d7080df19042ae805480bb2afc0358b8a803b190400e4043808600cc020839f0002047408f846b072601741128fd7227a441422388271a5217fc05d8185061e009c15582af1b561de4389835d0d3637948eb8d9d081a108c1608119140d0176021811f023a0e7c000806f0c8202cc057805d081a038c23e881f102a007202ec75d072611ac0d4805d219a460c14f8083016a08ac22681f50026)) (q (ReplayFast.packedGroup 6 0x191c308860f004901a641d88432275012e010801700a201a4042818f20b2012c11c4085810a005c27d807080d302140288021002e08f4882913d1cde039413884f1013a0b24231864308a601a410e840d2296205c40f8e2f102a092c086864f037a13cc26582470a221dbc170819880d317840344085802e02b203bc34f11d101763208f7a8043014411e805d0976008202ec021002e314c00b805d00d313ec2298f1080bb178c6274021805a2d140168051002e2cec96484f50c82192c4358821005a00140248021005326dc0b38b48804308fc8828e6f04e22c5c2448503161a2bdc591837d20bd005e02e80170042014417780290c9d017600b80210ab601da00bc05d002e0084028806910be38bc321920305de0d340428ca717a10216321885f1c5e2f4460a872908ce33cc932401780ba157402a864110be38bc010805100d2480c00b828b17a1005e02a885f1c5e190490188650f622f44112863d1f063e2c39484a7002e39bc46383be80ef049c3274069805a0084598405d80d20086028802100ee017404280af0c8615740028b8908a248cc05940af88c6190c42f886b1c5e2084901847b08a20a2c03f40858042029a03bc02100a200b402e807715fe190c03e845108c64bbc40b8e2f1c3a092c0d5810d0c9e178405780ba80ef18f4112885f10d638bc4108aff0c86118c806824b021a4bbc28a8f8308a201fc3948f8b255a1d041df8f5f00ed01be28a834280bb00842ae89c2804315740288453010a190c02e80212466207c40a806f0167089464980550c9e179c145855b17a901be042864308c6008440b8e2f0496043470e81ab103e20542ae80510c9e17840378055015f0d342ee87810a0d01be2f185e70ab6312202ec051044a02bc64980af010a1574028800500de01540c7864f0bc2017401089d302ee464407e8819004608e43a487f71002275c0678123038e086c2068427076a099c4df40af810a1574037825b0c863b9c4f440858aba01440168005162e114c1128085167e324c1458055017e207c2ad8815015e193a042c453044a18f42bc813d0c9e4c34435840f083220845918af7017e329c04240af8bce2cca042ca69094d01a62ae89de80a718b43cf405180a62e64057805300d202143218050810b014c04240af95a2014e02980af00d200b4059937d15fd02ce9be862f01b244347148f050f9e1ecc22f840d0f622184890864f0c8205242f08055010208740e58b22815f014c9be802d00d226da029c02d00a6030c0578a8714fe059c546405380d20014029864308c6033454c845108f6207c40a80b2819b008440f88150c9e033402a8381038903362ad80e8818726ac034c0d30186190c034855d01be03345c940df8c860adc61a40d380d22b42066d2e91ef5030e0168069166102d62ae8adc80d301a42ae937d015f190c00280af153e2a640518f7a815f190c010881f102a3dec56e40ad805a2cea053c02d15fd028e22884630c1502160168b3080fb00145c44043881e010a039c4511d5901be231886b10423a82034c55d00a600b40578afe80a72a3c016c02d047a4754002802d00d201cc74a8109044e18dc2a582cb026e04c404285630a9e128405380a300a6087c176806e80e701a48ea802d0bf6158a037c4a10b56429c0294069805a089c649802d000a3c745b5918b044e18d47c18571235611d40e1919b22324a5c32b405f8512193202ec5e713c500b614e802c800701742388227220a18fc0a18f59061e000a02ed28b00ba06ec1f7815280bb11c42698296805b00b461d8255005a47544f48ba915c218bc7158be0805b475474a810d005a056c01691d51d2a043422a8255006a1c9c3d9881900ba23dc9ba8b8480bb01bc4e4402d95a22a9c12a803523aa26ac02e8aed0c9e059c016405d88a2218443587b3104223dc0614011884e43da005c2290ae23e0a002c015002208f4005862f00ba0e7c0028035151d002e0088015047a00443ae805d073e00540ca8005007a190401a800b00be17842f385ab151e2ccc24e82b71675017e005839f00ba001401e8641006a00ac325886b104201f2005c39f001601761cf8005005611a4008803d002a1d748f98d8b0dee08f402f805d0bce01cc034823f01ea205c1328e2f21620fcc2068ac5182e3d8489f8c1c80d300546c585b1024e305489f806907e501ce00a8011047a03e202fc39f002a004411e91f30dee1d74002802b08d2088c0ca860d0c5e2b445538307047e114c07a8817101a099491f405d873e0054008823d1b16001401584690af200f432085b103ce453c3258327022a217c430886b036a38bc3d9882100e608fc55f805d263e037c02f4073802a004411e8d8b00e62a6a037c23f1385004600a90fd01960e7c002803d0b62004400a90fd020200ac320864b10d62084037823f15a101be008801521fa2a9a008c39f000a00f42d8803500de4b24681886b104200ac008807d847e2cc2037c39f000a00ac037803d0b6201f405685e3256644d42ae8c4e815b0e7c00a80ad084a01f43178005007a340c43087b3262205b4866875707261fec2d8806f005611a419381ab229e043423792f1080a02dc104851b0abe389c2ac40ad80fa0e7c002803d005602b42f18c2118760fcc718823e815b01f41cf8005005611a4037862f007a340c193886110d6) (ReplayFast.packedGroup 6 0x21ac3d9882108fa103420c80370e4e2f846108b7100770de401d405b805e010c019805b002e017602e8a0480b700cc02a864108a2032c04683ad10c221ac3d988210a06016c23e840d083200dc3939223189d00de5588ac5006e2a5a021ca5f15a230ec00b872707361ecc0b1402f853a0086010808500c602440178e6112961d541cd864108a202b43178a8f0086020c56240ad88a21fa43268ead08be073c4358b2302722084734847d08322bda048c063010a008405980c90066015404688610f6619042288091015a4df40ec4063810a008452f8ad11662005c31786430736018c3264085804201ac22880851c5a005c50d899d0c8648cc1458a3e810b008403580b300660154320834908a202143168b3b0086020c60e4085806601543208451011a3ab41d687e910d62c3422f8821164611f42068419010a2bda056c03300aa190422889b70086029e04189d680d7297c59880170c860e6c1f18c351ef6018e42f8e2f07e6020c60a402180d60084031800d005f005c017406380d6008422880cb015e0154320809100ba005c730874900c64df459f402194be029c010406b815e0e7c05684511c5a005c50d806b14e502b64ef8b31187602b431582d70b1102be0198055015e0084228864109f6023443087b301221c9c26089e901b6313a048c091151d00865688b3118764acc01040af8066015432084fb073e023442f886b1c5e208403d8503015e02cc11291711f161ca403e802d164604348a840b3802e28dc50d84bb14d501f67c5876d0ee21ca4112859b22e201f40c18e690a1e02dc01680bd0d3e03ec85a40af88a202fa03dc03314be30d44ef8b312566005c029806d17a100ee1848ae908ea089c74a807d1d6204d40574029801a002e7308755129611d4113800b0e9e13ac01482090076048403d92ac815f07843bf81fb02bd00de01b808480db08948b88f8b0e5200b4086806d1cdd003e213800f066a071c88440ad8c7e089400b80aba43644140b28f82806700cc053c00d002d028e2ae804c813b2b4471a87b30ab621840188c2c8123118c3f4408d8c821932042ce69053e07d2039c005002e28b45228a0d16ae265a038c62d0c562ff2016c02d04b9018e2f187d280bb005452585ff1a52068c539817b1af9014686f9104808f157401280e300a2011c2318025002a190c019804d00ba2914523862d1ef601c40f8885f145a0434717836d07e6290202ec025009a29ac3168073008d01460128015009a292c026802514d611440238643009a009431683ad147d011e01291d5009a286a022c001006a283201fcf7b162100962af8024807b017459d402b88de10940c04025804a011c015937d185900ae01291d51665009600b90d5008e18bc00b8025007e0e7c01e802b0bce11a419381ab036a01140428c14807f009432180470c5e005c0288bd117e611a401f864d1876217c71782490356020c60a83f31882019c79b4051808e4df4012404588aa0112012c047002e018c1cf803d004a01443208b31039e013a031c063008e18bc110801708aa47545868b17039e0eb423d8c7d0c22184c3208817103205b40bd8b450f6620ec0468b3f0bee15742608b231676033c1c7880d060a0a0c2488ea321ae1492046cd83168a31e459f40518bce014458b4047802e42f45688047011a02442ae80c88123190c228801721aa0eb4558408da3aa2a3a042c42508de021482d4047808e2af2041c50101c1011e0418643016a3dec4358821008e01fc23e840d0c5a0eb421a846310be38bc12481ab0ffe005c02883f3158a0e4c04281fe808f2af40238016810b060c06a81288107005c0128a8e808f0dec2398047240205d41fa870d05e632bc7274041884a010200cd2ab0031002e31a800a808f03cc023407d8452097a034c07f177101660f3808280030e7c0004051873e00f2015c39f005501360f3811c809701641a6402d8892136a014c227059d0096055803480431164315817b0c860244325401780422e64034807d000a00840128017005a15e40f3862d0c86277c5f98c4501ba193437f886110ca00a43fb87b1105e0c8c0a2814902220a6a016c07d002e15e40128021005a079c0028b3113be2fcc622862d0c86192c432879b10c21fdc22b80dd0dfe0234417802906461cc4297843b09ce1d9c1934017804a008400b8051005a012c5988643185e00144ef879f0c9a2f4443087f7107618fc5f98457186a03749598c2f044a311423986ff011a14ac1828513194e042a025c04b00fa008400b8025005a30bc59889df1876311432180dd0c9a1bfc225896f009a30b2025c005005a014400b8021004a01f461782250096192c43287b110c21fdc42f8e2f00aa2cc44ef8bf3188a0fcc06e879f08ae1bfc0468c1517a225bc0a2830508de1c540868f8b07fa0dda012c07d0042157c0128c2c80fb008400b8c34804b0084028823d220a39bc0b680cf004a30ea034c02d00422cc2025c6410c862caa014c3fb1ef5008600b8021174600a4321862d0096028c326404b804201f2014c0a70043008425d804a80430084025802d00510086025862d00e201448828e6f0042033c0b6823d0096005c0168069167e00945994069a20a39bc138809d227a0394278817f047a0b242fc84f307d2132c288814b05e20b8412340258c5a124c2f5806910c2))) (q (q (ReplayFast.packedGroup 6 0x101a020c02900aa17e4882817f227a39bc10e83e901ee05ac0638f77247500fe2fc90790ec2081c282403d8396035a019c001220a00cc1068211047a00fc1598563189600a402a804b010d00ce8828033007e05fc0078e6f007a02840918562806700fc882817f001e0124112803d05fe00cc1c38e9906be0a7c1b182b8807f00a402a85f9220a08f4737803f041a130c0788510807f00a402a85f9220a05fc89e823d001e39bc1f480c701da424c164803d016208742e88510807b00dc8e4403b85f61b9c0c5403981620b4a01bc001038100d60008c4a80670be41668302801f003c16b802900aa137c1848473194e0744162400f80022f9c000811b002a005c73780cf168e044c0078dbb0f39003e000910502fe39bc19a863f005201543b9846f09e6003c08b934b071236e2017c45100ed00a60168002802311ac14f8011063e1e041bb40038002000c605402780022dda012c001185100760008bb28007007401280b9000500960178027003a11cc2d8910500520092013c049002a009c018c001168d009e0008c65003a3e2c231864508a211cc2d882251c6611ec0868817004e262c227835d060a0c3c0188427014a1362018c0010e523e2c231822308a201d41c5837507e2381c7018ce31bee1cac40683a51c0900be017801d03da01447c5402f803a16c4041807c803b0074015802d8002001c4f6402b8002302a012c0651cdd007614e801d004300045f3401d800200545a384510c8a48cc00b401b8002317200bc00113d900560008c42801b0e1c6ba400587d60152000c001002e00148e78017000a005400d800108e6480400e80250736190400683091f161ca4010810d037202f4937802b005a00bc3888e52805f0324046402d90be21ac717882122a24be2015c42906f2096200dc017000200148e78001002e00142399201002a0074184801b0e223984729810f02ea1d5c09c837908e6034200dc017000a0054012801b00020e6c016800508e6480400a801d004a00347c5872900420434015402d8c8202347bd862f158d00ae00a8025000a0e6c59888610f66217c71783f315a245544ea80a9181d008618483771d121b1c8d9862507c10076212801d00820e4c7fc90d904fd006e00b8005000208942399201002a07b4012800d24de02f40134017808e006c00080170056008455e937d005900ae000801700360084017802b005b46ac58b402b844a18ec32184631cde11fc067909d021a3e2c39485151f0600a47af85c52336141a014c2250c763e2c7c1828b21c9005e0108c0d00660154320801b0002008400b8029005600bc8e78a83162212f401f402b80424df455e4017809a005c516899702ce2912014c04d0042292c010829d162e00a411d80cf000200cc00d8463069207b411280550c823e2c04180270e86446408680571f56402c84e807880530a7400081ed044a00cc02a801b004201c4045802900da26c2014c03322260434013cf8b0e5200b200dc02117e500060238021006a000402c8b170c86000402c804d004e008403f8029003648cc2298b8880370004010805913a500060108001008a005c1cd8641001a01fc0138461006a00ac00d82c31c5a4b240278a8e803700ac0108001008a005c1cd802700fe00d4018803d002e0e6c320800d08c2018454780c5031a08e407580cf24de219443587b11042052423e8081081a4af41d0801b04ea110c7438757025e2f4c3ba8786806300840008035136d00ae0108001006a2c5a000c02100fe009c0158029000100ae3218005002e28b44a189968053008403f802b006218bc1cd802905864c8c07381ea80630e6c4e9900d1c5e217c93f80388057008403f80271cc21c441cd800d0c861184010879f13a600a408782c30eae3c0c1a2804f036a268c06a81508003009c0108001006a01fc039864308c200ac150811320161034064833b09f500ae316862f0c8629144e78071156e044c1dd909c8003008401a807f00e60e6c013808d004201fc230864310be38bc01a8073073609240d583f323f621ac410847d08f6103422a802f000200c44d1846f20b600ac0c180d48063217c717839b07e647ec06289d6805f00844e940278042009c012800117e5009e010802700b22fca013c021006a2cc4013862f004201fc3cf89de804f009c568802117e600a67168004804f008403f8035004e2a144d28053158d009e010803500d6008401a807a8043009c0518020804f008401380290836013498685f108fa20643d98e350ab62b52014c09d0099009e010804d0052252c7f1802f083608947378ef101da009c98685e10bd2015487081d50a2e081a017c021009a00a4192804d1296277c5988e6f019e240c5e8802f0062193c61692a70522074a017c04d10be38bc457824d182900a61cf802103ce0134112863b015500860238021005e00a400b8a37133a027c50240298042010c014802f0086008401980550c8200dc00b8a37028e267201bc05b08a200cc02a80c90c6e0234430886b0f662084281805d11ee11f41cf840d083200dc9118c1d17ba00ec5b6405d80660154046886b1042140c053405b8066015432080c915a2277c02f8c34808700841cf802f0196010c02d8063002e28dc4ce8a051e0a3c7402e81d7050d018e31d839b0c821144065839f0fd2118422f864d10c2) (ReplayFast.packedGroup 5 0xfe2288459008d00ee0008030803f14742be8098801b088422880d90205000614e809d2252089c01d801f008601340228c9303460004899804700e6114403b82d90019007e894913304aa023401d809d003e033c020803f00ad0106894822701fe03bc64980c10126068c0a6403f809601640b48040803f44a4899825500760274113801f00ae014c0348071009e324c23084150d16014200fd1292266095401d809d044e007c0258059007e01b4050921102d21a2c3068065057a3a548ed842d0aaa021200fc08d013a089c64985150c763984388855b1ce2007c254806e811b025404680d90039023600e803b00ea027c1138095192604fc04e80a500a23a743e787b10842156c04640a5812a116c0b9822f0f9e1ec4210855b0069027e894804a801b025409f8255001900ee04f91331d2a44a40258095021a04ec0528411013a10b465b801523b605a404d803b0aa20212052ce2500e50186034803b0e4e0182051c8190f6600ac393801a8143016402b840f00d9021620784510a0632cc6d28dcd102e0d2c855401fa19612bc722801e80831154232403d8ada15d40d240378142012a014c0a1009610340428015005200b400b8037001e00cc22a807506c2008414f803d23ca029a014c085014600a4007803280530afc003805500520102051c015010a115405180a50ee600b4053c055002a021400b80370062118c3229233004211ec40b8e2f22aa092408681ab002102967c5802d014600540e78455010a005c010847b102e206471787b30062044c31d80a5191635741c387111cc24554125824500aa181c0d5806f0132189c70a869d019e4852052c46f0aa21e1a051cd83010b00b404240a1802a106c04fc02b013b001c04ac009002d0246040808508f100060008ade811b0004131408b80024d2a043c001143102160008dba800f000400340818002470203fc001146901f60008b8280f700045854079800228f203ac00118a901ce0008ac280e300045f5406d8002306a035c001182501960008c4c80c70004537406180022f7a02fc001163d01760008b1280b700045964059800230ca02bc00117fd014e0008a4880a30004601404f80022fc2026c0011405012e0008a7a8093000457e404780022b32022c00115b5010e0008aba808300044d4403f80022f6a01dc001155d00e622d859e80670004575400980020022007c033001e00a402a9105041e08041ae80390075003e01f80331cde003c0208eed05f614fc9a94041847a00cc01f913105f500fe01480550bf2441411e803306ba39bc007803f1dda0104101827700863bb429a809480873bb431f91bb1eee)) (q (ReplayFast.packedGroup 4 0x8c0184025804a005400b8009006602041ef8074804b005c0048007007e00cc0158015012220643d9872700360e04021804a8047001c02380230049006614e8008802301240194009801200540198017005a00a401c801108aa00ac010846108ee206400680830039004600c803918f2015400b80290066005422a8f8b0e52479423e8817103238bc3d99223006201d4231864504922ec40d5810d24ca00442ad80270dca022c20480351a3900e6014802d002a00cc051847c8033006412a8009003200cc00a8031006e3b0440b8e2f194e015498b804a803300dc01980391d2a005400480172266043423e892910361aa40258009002e3c740d58041124a022406c8019003a002c03a404982e6010201cc015013a00fc01981cf08f220643d98009002e012401c807900a60034393807f0106018a01cc009002e00cc0208173204e00e4303923300fa020c03040498012005c3d9807b00ba1c9c0068b3f0106012201ec03d1f0500be04e805d0c7e089402f842d00b635dc0178e7b227a00f46d887490c4e3bb475480c70a6a3d62027c1ad0049010e0b98025002a117c04d8043005e01d416c801c809b155c0358411009d011e02e83f300e100d6047803480070e7c0014045827e003a021c41505010106003802a807f00fc02784550085) (q (ReplayFast.packedGroup 3 0x8a003c13f000e090c009801e800f005400380170026002400c91050026001c0f380111229007e8828022802f079c026841b00320172009c0130013001c09f800900aa00c400a86310055004e78e80090032079c3f7919d00263a52004c0090075001609f80010046001400b400983ce009400480058b6204fc0138005227a007a013c0070c7e44f400f8096804b001c12181e7050e005e09f8007002e10b4011863d196a441489e803c802f008c00b8007008a44140b6804b005210b42b180251b0e021c027802e804b39bc88281f303be3a2c2fa921300ce0752011c017000e00fc004802500aa005404888171c5e) (ReplayFast.packedGroup 2 0x95002a001c025809d0056000c04e813f001e00cc01f802908fa20643d98cd7000201d48d587270042006c006800b0039000e09f80070022001402a804b0006008a002c009006e0012004c13f013a0022008c13f013a001c0298009801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29476 : (runProg 6 (evenMask 217) (s29476,get4 s29476 0) p29476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h94 h103 h104 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s29476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z593,Z4915,Z593,Z593⟩,⟨Z1407,(R (R Z5622 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2292 u124 124),Z7591,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z927,Z5059,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6054 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2525 49)⟩,⟨⟨Z293,Z4230,Z293,Z293⟩,⟨Z1040,Z5222,Z1040,Z1040⟩,⟨(R u104 Z1857 104),Z6578,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2753⟩,⟨⟨Z488,(R (R Z4683 u60 60) u124 124),Z488,Z488⟩,⟨(R Z1248 u96 96),Z5425,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2156,(R (R Z7293 u16 16) u80 80),Z2156,Z2156⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4942,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),(R (R Z5690 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2322 109)⟩,⟨⟨Z175,(R Z4008 u96 96),Z175,Z175⟩,⟨Z968,Z5095,Z968,Z968⟩,⟨Z1753,Z6210,Z1753,Z1753⟩,(R u113 Z2558 113)⟩,⟨⟨(R u103 Z330 103),(R Z4350 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1117 u24 24),(R Z5254 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,(R u103 Z2829 103)⟩,⟨⟨Z507,Z4755,Z507,Z507⟩,⟨Z1309,(R Z5476 u112 112),Z1309,Z1309⟩,⟨Z2180,(R (R Z7409 u16 16) u80 80),Z2180,Z2180⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z722 u94 94),Z4979,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1483 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2383 45)⟩,⟨⟨(R u1 Z195 1),Z4132,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z993,Z5131,Z993,Z993⟩,⟨(R Z1791 u39 39),(R (R Z6330 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2613 113)⟩,⟨⟨Z354,(R Z4428 u96 96),Z354,Z354⟩,⟨(R Z1145 u94 94),(R Z5298 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1968,(R (R Z6933 u16 16) u80 80),Z1968,Z1968⟩,(R u113 Z2933 113)⟩,⟨⟨Z543,(R Z4802 u96 96),Z543,Z543⟩,⟨Z1341,(R Z5527 u112 112),Z1341,Z1341⟩,⟨Z2214,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2214,Z2214⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5014,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2508 113)⟩,⟨⟨Z265,(R (R Z4178 u60 60) u124 124),Z265,Z265⟩,⟨Z1024,(R (R Z5175 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4537 u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,(R (R Z5368 u96 96) u112 112),Z1180,Z1180⟩,⟨(R u104 Z2069 104),(R (R Z7072 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z2996 u124 124)⟩,⟨⟨Z562,(R Z4863 u112 112),Z562,Z562⟩,⟨Z1375,(R (R Z5569 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2242,(R (R Z7457 u16 16) u80 80),Z2242,Z2242⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z600,Z4922,Z600,Z600⟩,⟨Z1411,(R (R Z5640 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z7640 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z152,Z3841,Z152,Z152⟩,⟨Z931,Z5066,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6078,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2530 49)⟩,⟨⟨Z297,(R (R Z4242 u60 60) u124 124),Z297,Z297⟩,⟨(R u93 Z1070 93),Z5229,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1861 104),(R (R Z6716 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2770⟩,⟨⟨Z495,(R (R (R Z4699 u60 60) u112 112) u124 124),Z495,Z495⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R Z5440 u60 60) u124 124),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2164,(R (R Z7297 u16 16) u80 80),Z2164,Z2164⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4949 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1453,Z1453⟩,Z2329⟩,⟨⟨Z183,(R (R Z4038 u60 60) u124 124),Z183,Z183⟩,⟨Z972,Z5103,Z972,Z972⟩,⟨Z1757,(R (R Z6294 u16 16) u80 80),Z1757,Z1757⟩,(R u49 Z2577 49)⟩,⟨⟨Z334,Z4370,Z334,Z334⟩,⟨Z1122,(R Z5261 u96 96),Z1122,Z1122⟩,⟨(R Z1947 u40 40),(R Z6823 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z511,(R Z4763 u112 112),Z511,Z511⟩,⟨Z1321,(R (R Z5491 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2185,(R (R Z7414 u16 16) u80 80),Z2185,Z2185⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),(R Z4986 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1003,(R Z5141 u96 96),Z1003,Z1003⟩,⟨Z1799,(R (R Z6342 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4469 u96 96),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1160,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z6937 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2946⟩,⟨⟨Z547,(R (R Z4823 u60 60) u124 124),Z547,Z547⟩,⟨Z1348,(R Z5535 u96 96),Z1348,Z1348⟩,⟨Z2223,(R (R Z7438 u16 16) u80 80),Z2223,Z2223⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z901,(R Z5024 u112 112),Z901,Z901⟩,⟨(R u29 Z1567 29),Z5966,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2512 113)⟩,⟨⟨Z277,Z4192,Z277,Z277⟩,⟨Z1028,(R (R Z5183 u112 112) u120 120),Z1028,Z1028⟩,⟨Z1838,Z6494,Z1838,Z1838⟩,Z2681⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1186,Z5383,Z1186,Z1186⟩,⟨(R u45 Z2095 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z3025 u63 63)⟩,⟨⟨Z567,(R (R Z4886 u60 60) u124 124),Z567,Z567⟩,⟨Z1388,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1388,Z1388⟩,⟨Z2249,(R (R Z7470 u16 16) u80 80),Z2249,Z2249⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z607,(R Z4926 u96 96),Z607,Z607⟩,⟨Z1416,(R Z5657 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z7734,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z936,(R Z5077 u96 96),Z936,Z936⟩,⟨Z1712,(R Z6122 u24 24),Z1712,Z1712⟩,(R u113 Z2550 113)⟩,⟨⟨Z305,(R Z4270 u96 96),Z305,Z305⟩,⟨(R u93 Z1083 93),Z5238,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,(R (R Z6780 u16 16) u80 80),Z1868,Z1868⟩,(R u126 Z2780 126)⟩,⟨⟨Z499,Z4734,Z499,Z499⟩,⟨(R u29 Z1261 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,(R Z7336 u24 24),Z2171,Z2171⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),(R Z4955 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5719 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 Z2336 45)⟩,⟨⟨Z187,Z4062,Z187,Z187⟩,⟨Z983,(R (R Z5112 u60 60) u124 124),Z983,Z983⟩,⟨Z1761,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1761,Z1761⟩,(R u49 Z2588 49)⟩,⟨⟨(R u103 Z341 103),Z4382,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1128,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u104 Z1954 104),Z6842,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z522,Z4771,Z522,Z522⟩,⟨Z1327,(R (R Z5499 u112 112) u120 120),Z1327,Z1327⟩,⟨Z2189,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2189,Z2189⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4997 u112 112),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1501 29),(R Z5802 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z251,Z4152,Z251,Z251⟩,⟨Z1016,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1016,Z1016⟩,⟨(R u103 Z1810 103),Z6362,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u104 Z389 104),(R Z4516 u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1167,Z5328,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6944 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z2971 u62 62)⟩,⟨⟨Z554,Z4831,Z554,Z554⟩,⟨(R Z1355 u94 94),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2230,(R (R Z7442 u16 16) u80 80),Z2230,Z2230⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,(R Z5038 u120 120),Z907,Z907⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2516 113)⟩,⟨⟨Z284,Z4202,Z284,Z284⟩,⟨Z1032,(R Z5197 u96 96),Z1032,Z1032⟩,⟨Z1848,Z6533,Z1848,Z1848⟩,(R u113 Z2714 113)⟩,⟨⟨Z466,Z4595,Z466,Z466⟩,⟨Z1197,(R (R Z5400 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u109 Z2116 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨Z1395,(R (R Z5603 u96 96) u112 112),Z1395,Z1395⟩,⟨Z2260,(R (R Z7481 u16 16) u80 80),Z2260,Z2260⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z614 u80 80),(R Z4932 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5674,Z1424,Z1424⟩,(R u45 Z2312 45)⟩,⟨⟨Z166,Z3868,Z166,Z166⟩,⟨Z959,Z5089,Z959,Z959⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z322 u39 39),Z4314,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1101,(R Z5247 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R (R Z6784 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2794⟩,⟨⟨Z503,(R Z4740 u96 96),Z503,Z503⟩,⟨(R u93 Z1292 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R (R Z7401 u16 16) u80 80),Z2176,Z2176⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R Z4968 u96 96),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1472 29),(R (R Z5733 u96 96) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2362 109)⟩,⟨⟨Z191,Z4122,Z191,Z191⟩,⟨Z988,Z5121,Z988,Z988⟩,⟨(R Z1786 u39 39),(R (R Z6310 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u103 Z345 103),(R Z4402 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1137,(R Z5280 u112 112),Z1137,Z1137⟩,⟨(R u104 Z1962 104),(R (R Z6886 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2916⟩,⟨⟨Z536,Z4786,Z536,Z536⟩,⟨Z1333,(R Z5516 u112 112),Z1333,Z1333⟩,⟨Z2199,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2199,Z2199⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5005 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2496 49)⟩,⟨⟨Z261,Z4164,Z261,Z261⟩,⟨Z1020,Z5159,Z1020,Z1020⟩,⟨Z1821,Z6406,Z1821,Z1821⟩,Z2664⟩,⟨⟨(R u104 Z398 104),(R Z4529 u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1175,(R Z5336 u120 120),Z1175,Z1175⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7068 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u126 Z2989 126)⟩,⟨⟨Z558,(R Z4850 u96 96),Z558,Z558⟩,⟨Z1360,Z5553,Z1360,Z1360⟩,⟨(R Z2237 u111 111),(R (R Z7451 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,(R (R Z5044 u60 60) u124 124),Z922,Z922⟩,⟨(R (R Z1629 u16 16) u64 64),Z6018,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2521 113)⟩,⟨⟨Z289,Z4214,Z289,Z289⟩,⟨Z1036,(R Z5211 u96 96),Z1036,Z1036⟩,⟨Z1852,Z6542,Z1852,Z1852⟩,Z2737⟩,⟨⟨Z477,(R (R Z4611 u60 60) u124 124),Z477,Z477⟩,⟨Z1228,Z5418,Z1228,Z1228⟩,⟨Z2136,(R (R Z7192 u16 16) u80 80),Z2136,Z2136⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z581,Z4909,Z581,Z581⟩,⟨Z1402,(R Z5612 u112 112),Z1402,Z1402⟩,⟨Z2277,Z7515,Z2277,Z2277⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z594,(R Z4916 u112 112),Z594,Z594⟩,⟨Z1408,(R Z5633 u112 112),Z1408,Z1408⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7637 u24 24),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨Z146,Z3829,Z146,Z146⟩,⟨Z928,Z5060,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6055 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2526 49)⟩,⟨⟨Z294,(R Z4234 u112 112),Z294,Z294⟩,⟨Z1041,Z5223,Z1041,Z1041⟩,⟨Z1858,Z6630,Z1858,Z1858⟩,(R Z2759 u62 62)⟩,⟨⟨Z489,(R (R Z4684 u60 60) u124 124),Z489,Z489⟩,⟨(R (R Z1249 u96 96) u120 120),(R Z5426 u112 112),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2157,(R (R Z7294 u16 16) u80 80),Z2157,Z2157⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4943,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,(R Z5693 u112 112),Z1441,Z1441⟩,(R u109 Z2324 109)⟩,⟨⟨Z176,Z4016,Z176,Z176⟩,⟨Z969,Z5096,Z969,Z969⟩,⟨Z1754,(R (R Z6234 u16 16) u80 80),Z1754,Z1754⟩,Z2574⟩,⟨⟨Z331,(R Z4352 u112 112),Z331,Z331⟩,⟨(R Z1118 u24 24),(R (R Z5255 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R Z6806 u24 24),Z1943,Z1943⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z508,Z4756,Z508,Z508⟩,⟨Z1315,(R (R Z5478 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2182,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2182,Z2182⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,Z4981,Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2386 45)⟩,⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z997,(R Z5133 u112 112),Z997,Z997⟩,⟨(R u103 Z1796 103),(R (R Z6334 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4458 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1146 u94 94),(R Z5299 u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1969,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1969,Z1969⟩,(R u113 Z2934 113)⟩,⟨⟨Z544,(R (R Z4810 u60 60) u124 124),Z544,Z544⟩,⟨Z1342,(R (R Z5529 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2217,(R (R Z7434 u16 16) u80 80),Z2217,Z2217⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5018 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2509 113)⟩,⟨⟨Z267,(R (R Z4179 u60 60) u124 124),Z267,Z267⟩,⟨Z1025,(R Z5178 u112 112),Z1025,Z1025⟩,⟨Z1832,(R Z6451 u24 24),Z1832,Z1832⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4538 u96 96) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1181,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1181,Z1181⟩,⟨(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R Z7073 u16 16) u80 80),(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R (R u104 Z2082 104) u112 112) u120 120)⟩,Z2999⟩,⟨⟨Z563,(R (R Z4865 u60 60) u124 124),Z563,Z563⟩,⟨Z1380,(R Z5572 u112 112),Z1380,Z1380⟩,⟨Z2243,(R (R Z7459 u16 16) u80 80),Z2243,Z2243⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z601,Z4923,Z601,Z601⟩,⟨Z1412,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z7690,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z932,(R Z5068 u112 112),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2531 49)⟩,⟨⟨Z299,(R (R Z4243 u60 60) u124 124),Z299,Z299⟩,⟨(R u93 Z1076 93),(R Z5230 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1862 104),(R (R Z6749 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 Z2777 126)⟩,⟨⟨Z496,(R (R (R Z4700 u60 60) u112 112) u124 124),Z496,Z496⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5443 u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2165,(R (R Z7298 u16 16) u80 80),Z2165,Z2165⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4952,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z5702 u60 60) u120 120) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u45 Z2330 45)⟩,⟨⟨Z184,(R (R Z4039 u60 60) u124 124),Z184,Z184⟩,⟨Z979,(R Z5104 u96 96),Z979,Z979⟩,⟨Z1758,(R (R Z6298 u16 16) u80 80),Z1758,Z1758⟩,(R u49 Z2578 49)⟩,⟨⟨(R u103 Z335 103),Z4374,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1124,(R Z5262 u96 96),Z1124,Z1124⟩,⟨(R Z1948 u40 40),Z6832,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2841⟩,⟨⟨Z512,(R (R Z4765 u60 60) u124 124),Z512,Z512⟩,⟨Z1322,(R Z5494 u112 112),Z1322,Z1322⟩,⟨Z2186,(R (R Z7416 u16 16) u80 80),Z2186,Z2186⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z748 u16 16),(R (R Z4988 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1004,(R Z5142 u96 96),Z1004,Z1004⟩,⟨Z1800,(R (R Z6343 u16 16) u80 80),Z1800,Z1800⟩,Z2626⟩,⟨⟨(R u104 Z383 104),(R Z4494 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1161,Z5313,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6939 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z548,Z4826,Z548,Z548⟩,⟨Z1349,(R Z5536 u96 96),Z1349,Z1349⟩,⟨Z2224,(R (R Z7439 u16 16) u80 80),Z2224,Z2224⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R (R Z5026 u60 60) u124 124),Z904,Z904⟩,⟨(R u93 Z1590 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2513 113)⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨Z1029,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1029,Z1029⟩,⟨(R u104 Z1845 104),Z6506,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u49 Z2682 49)⟩,⟨⟨Z455,(R (R (R Z4544 u60 60) u96 96) u124 124),Z455,Z455⟩,⟨Z1193,(R Z5385 u112 112),Z1193,Z1193⟩,⟨(R u45 Z2096 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 Z3037 127)⟩,⟨⟨Z568,(R (R Z4891 u60 60) u124 124),Z568,Z568⟩,⟨Z1389,(R Z5593 u112 112),Z1389,Z1389⟩,⟨Z2253,(R (R Z7471 u16 16) u80 80),Z2253,Z2253⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z611,Z4928,Z611,Z611⟩,⟨Z1418,(R (R Z5658 u96 96) u112 112),Z1418,Z1418⟩,⟨(R u45 Z2304 45),Z7735,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z163,Z3855,Z163,Z163⟩,⟨Z941,Z5081,Z941,Z941⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,(R u113 Z2551 113)⟩,⟨⟨Z308,Z4275,Z308,Z308⟩,⟨(R u93 Z1088 93),(R Z5242 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1871,Z1871⟩,(R Z2783 u120 120)⟩,⟨⟨Z500,Z4736,Z500,Z500⟩,⟨(R u93 Z1281 93),(R Z5455 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2173,(R (R Z7398 u16 16) u80 80),Z2173,Z2173⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4960,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5720 u96 96) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2338 45)⟩,⟨⟨Z188,(R Z4080 u96 96),Z188,Z188⟩,⟨Z984,(R Z5116 u96 96),Z984,Z984⟩,⟨Z1762,(R (R Z6305 u16 16) u80 80),Z1762,Z1762⟩,(R u49 Z2589 49)⟩,⟨⟨(R u103 Z342 103),Z4388,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1131,(R (R Z5274 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1957,Z6849,Z1957,Z1957⟩,Z2893⟩,⟨⟨Z524,Z4772,Z524,Z524⟩,⟨Z1328,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1328,Z1328⟩,⟨Z2191,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2191,Z2191⟩,Z3397⟩⟩,⟨⟨⟨Z87,Z3732,Z87,Z87⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4999 u60 60) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1502 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2490 49)⟩,⟨⟨Z255,Z4154,Z255,Z255⟩,⟨Z1017,Z5150,Z1017,Z1017⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,(R Z2650 u60 60)⟩,⟨⟨Z391,(R Z4517 u96 96),Z391,Z391⟩,⟨(R Z1169 u24 24),(R Z5329 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2015 103),(R Z6975 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z555,(R (R Z4835 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1356 u94 94),(R Z5546 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2231,(R (R Z7444 u16 16) u80 80),Z2231,Z2231⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R (R Z5039 u60 60) u124 124),Z908,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5990,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2517 113)⟩,⟨⟨Z285,Z4206,Z285,Z285⟩,⟨Z1033,Z5201,Z1033,Z1033⟩,⟨(R u104 Z1849 104),Z6534,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2720 113)⟩,⟨⟨Z471,Z4596,Z471,Z471⟩,⟨Z1198,(R Z5403 u112 112),Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z575,Z4905,Z575,Z575⟩,⟨Z1396,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1396,Z1396⟩,⟨(R Z2266 u60 60),(R (R Z7484 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z615,(R (R Z4934 u60 60) u124 124),Z615,Z615⟩,⟨Z1425,(R Z5675 u112 112),Z1425,Z1425⟩,(R u109 Z2314 109)⟩,⟨⟨Z167,Z3875,Z167,Z167⟩,⟨Z960,Z5090,Z960,Z960⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z323 u39 39),Z4318,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1102,Z5249,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z504,Z4744,Z504,Z504⟩,⟨(R u93 Z1293 93),Z5467,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,(R (R Z7402 u16 16) u80 80),Z2177,Z2177⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z4970,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨Z192,Z4123,Z192,Z192⟩,⟨Z989,(R Z5122 u112 112),Z989,Z989⟩,⟨(R Z1787 u39 39),(R (R Z6314 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u103 Z346 103),(R (R Z4410 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1140,(R (R Z5282 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u104 Z1963 104),(R (R Z6902 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z539,Z4787,Z539,Z539⟩,⟨Z1335,(R (R Z5518 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2209,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2209,Z2209⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5006 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5843 u112 112) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2505 49)⟩,⟨⟨Z262,(R Z4170 u112 112),Z262,Z262⟩,⟨Z1021,(R Z5160 u112 112),Z1021,Z1021⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,Z2670⟩,⟨⟨(R Z400 u80 80),(R (R Z4534 u96 96) u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1177,(R (R Z5337 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7069 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u126 Z2990 126)⟩,⟨⟨Z559,(R Z4852 u96 96),Z559,Z559⟩,⟨Z1368,(R Z5554 u112 112),Z1368,Z1368⟩,⟨(R Z2238 u111 111),(R (R Z7454 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,(R (R (R Z5048 u60 60) u112 112) u124 124),Z923,Z923⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6022,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2522⟩,⟨⟨Z290,Z4216,Z290,Z290⟩,⟨Z1037,Z5215,Z1037,Z1037⟩,⟨Z1854,Z6543,Z1854,Z1854⟩,Z2744⟩,⟨⟨Z478,(R (R Z4612 u60 60) u124 124),Z478,Z478⟩,⟨Z1230,Z5419,Z1230,Z1230⟩,⟨Z2150,(R (R Z7193 u16 16) u80 80),Z2150,Z2150⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z585,(R Z4910 u96 96),Z585,Z585⟩,⟨Z1403,(R (R Z5614 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2283,(R Z7567 u24 24),Z2283,Z2283⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z595,(R (R Z4918 u60 60) u124 124),Z595,Z595⟩,⟨Z1409,(R (R Z5635 u60 60) u124 124),Z1409,Z1409⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7638 u24 24),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z147,Z3830,Z147,Z147⟩,⟨Z929,(R Z5062 u96 96),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2528 49)⟩,⟨⟨Z295,(R Z4235 u112 112),Z295,Z295⟩,⟨Z1042,(R Z5224 u96 96),Z1042,Z1042⟩,⟨Z1859,Z6658,Z1859,Z1859⟩,(R u126 Z2768 126)⟩,⟨⟨Z491,(R (R (R Z4697 u60 60) u112 112) u124 124),Z491,Z491⟩,⟨(R Z1250 u120 120),(R (R Z5428 u60 60) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2158,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2158,Z2158⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4947 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,(R Z5694 u120 120),Z1442,Z1442⟩,(R u109 Z2326 109)⟩,⟨⟨Z181,(R Z4030 u112 112),Z181,Z181⟩,⟨Z970,(R Z5097 u112 112),Z970,Z970⟩,⟨Z1755,Z6238,Z1755,Z1755⟩,Z2575⟩,⟨⟨Z332,(R (R Z4358 u60 60) u124 124),Z332,Z332⟩,⟨(R Z1119 u24 24),(R Z5258 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1945 u40 40),(R Z6818 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z2831 127)⟩,⟨⟨Z509,(R Z4757 u96 96),Z509,Z509⟩,⟨Z1316,Z5488,Z1316,Z1316⟩,⟨Z2183,(R (R Z7412 u16 16) u80 80),Z2183,Z2183⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z745 u16 16),Z4982,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5747 u60 60) u96 96) u120 120) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45)⟩,⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,(R (R Z5135 u60 60) u124 124),Z998,Z998⟩,⟨(R u103 Z1797 103),(R (R Z6338 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4459 u60 60) u124 124),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1147 u94 94),(R (R Z5300 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1975,(R (R Z6935 u16 16) u80 80),Z1975,Z1975⟩,(R u113 Z2939 113)⟩,⟨⟨Z545,Z4814,Z545,Z545⟩,⟨Z1343,(R Z5532 u96 96),Z1343,Z1343⟩,⟨Z2218,(R (R Z7435 u16 16) u80 80),Z2218,Z2218⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z5022,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2510 113)⟩,⟨⟨Z275,(R (R Z4180 u60 60) u124 124),Z275,Z275⟩,⟨Z1026,(R Z5179 u120 120),Z1026,Z1026⟩,⟨Z1833,(R Z6458 u24 24),Z1833,Z1833⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4540 u96 96) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,Z5376,Z1182,Z1182⟩,⟨Z2083,(R (R Z7075 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨Z1381,(R (R Z5574 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2246,(R (R Z7468 u16 16) u80 80),Z2246,Z2246⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,Z4924,Z605,Z605⟩,⟨Z1413,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z7691,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z933,(R Z5069 u120 120),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6111 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2532 49)⟩,⟨⟨Z300,(R (R Z4244 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1077 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1863 104),(R (R Z6764 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z497,(R (R (R Z4712 u60 60) u120 120) u124 124),Z497,Z497⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨Z2166,(R (R Z7300 u16 16) u80 80),Z2166,Z2166⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z671,Z4953,Z671,Z671⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R (R Z5714 u60 60) u96 96) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2331 45)⟩,⟨⟨Z185,(R (R Z4040 u60 60) u124 124),Z185,Z185⟩,⟨Z980,Z5106,Z980,Z980⟩,⟨Z1759,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1759,Z1759⟩,(R u49 Z2579 49)⟩,⟨⟨(R u103 Z336 103),(R Z4378 u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1125,(R (R Z5263 u96 96) u112 112),Z1125,Z1125⟩,⟨(R Z1950 u40 40),Z6839,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z518,Z4768,Z518,Z518⟩,⟨Z1323,(R Z5495 u120 120),Z1323,Z1323⟩,⟨Z2187,(R (R Z7417 u16 16) u80 80),Z2187,Z2187⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,(R Z4991 u96 96),Z767,Z767⟩,⟨(R u93 Z1496 93),(R Z5797 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z244,(R Z4146 u96 96),Z244,Z244⟩,⟨Z1005,(R (R Z5143 u96 96) u112 112),Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z6350,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2628⟩,⟨⟨Z385,(R Z4496 u112 112),Z385,Z385⟩,⟨Z1165,(R Z5322 u112 112),Z1165,Z1165⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6940 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z550,(R Z4827 u96 96),Z550,Z550⟩,⟨Z1353,(R (R Z5537 u96 96) u112 112),Z1353,Z1353⟩,⟨Z2225,(R (R Z7440 u16 16) u80 80),Z2225,Z2225⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,Z5036,Z905,Z905⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2514 113)⟩,⟨⟨Z282,Z4196,Z282,Z282⟩,⟨Z1030,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1030,Z1030⟩,⟨Z1846,Z6510,Z1846,Z1846⟩,(R u49 Z2688 49)⟩,⟨⟨Z459,(R (R Z4579 u60 60) u124 124),Z459,Z459⟩,⟨Z1195,(R (R Z5387 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u109 Z2110 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z569,(R (R (R Z4895 u60 60) u112 112) u124 124),Z569,Z569⟩,⟨Z1391,(R (R Z5595 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2255,(R (R Z7472 u16 16) u80 80),Z2255,Z2255⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z4930,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1419,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z7748,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z957,(R Z5083 u112 112),Z957,Z957⟩,⟨Z1733,Z6146,Z1733,Z1733⟩,(R u113 Z2552 113)⟩,⟨⟨Z314,(R Z4294 u112 112),Z314,Z314⟩,⟨Z1091,(R Z5243 u120 120),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2787⟩,⟨⟨Z501,Z4737,Z501,Z501⟩,⟨(R u93 Z1286 93),(R Z5458 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2174,Z2174⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R Z4961 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2360 109)⟩,⟨⟨Z189,(R (R Z4111 u60 60) u124 124),Z189,Z189⟩,⟨Z985,Z5117,Z985,Z985⟩,⟨Z1763,(R (R Z6306 u16 16) u80 80),Z1763,Z1763⟩,(R u49 Z2590 49)⟩,⟨⟨Z343,Z4395,Z343,Z343⟩,⟨Z1133,Z5278,Z1133,Z1133⟩,⟨Z1960,Z6850,Z1960,Z1960⟩,(R u49 Z2895 49)⟩,⟨⟨Z531,(R Z4773 u96 96),Z531,Z531⟩,⟨Z1329,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1329,Z1329⟩,⟨Z2197,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2197,Z2197⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R (R Z774 u80 80) u111 111),(R Z5002 u96 96),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1503 29),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2492 49)⟩,⟨⟨Z256,Z4156,Z256,Z256⟩,⟨Z1018,(R (R Z5154 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,Z2651⟩,⟨⟨(R u104 Z392 104),(R Z4518 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1170 u24 24),Z5333,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u126 Z2978 126)⟩,⟨⟨Z556,(R Z4838 u96 96),Z556,Z556⟩,⟨(R Z1358 u94 94),(R (R Z5548 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2235,(R (R Z7446 u16 16) u80 80),Z2235,Z2235⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,(R Z5042 u112 112),Z920,Z920⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6002,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2518 113)⟩,⟨⟨Z287,(R Z4210 u96 96),Z287,Z287⟩,⟨Z1034,(R Z5204 u120 120),Z1034,Z1034⟩,⟨(R u104 Z1850 104),Z6535,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R Z2731 u125 125)⟩,⟨⟨Z472,(R Z4602 u112 112),Z472,Z472⟩,⟨Z1199,(R (R Z5405 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u109 Z2122 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z579,Z4906,Z579,Z579⟩,⟨Z1400,Z5610,Z1400,Z1400⟩,⟨Z2270,(R (R Z7486 u16 16) u80 80),Z2270,Z2270⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z616 u80 80),Z4937,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,(R (R Z5677 u60 60) u124 124),Z1427,Z1427⟩,(R u109 Z2315 109)⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z962,(R Z5091 u96 96),Z962,Z962⟩,⟨Z1749,(R Z6186 u24 24),Z1749,Z1749⟩,(R u113 Z2556 113)⟩,⟨⟨Z328,(R Z4326 u96 96),Z328,Z328⟩,⟨Z1114,Z5252,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z505,(R (R Z4748 u60 60) u124 124),Z505,Z505⟩,⟨Z1304,(R (R Z5470 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2178,(R (R Z7404 u16 16) u80 80),Z2178,Z2178⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z720 u80 80) u94 94),(R Z4974 u112 112),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1476 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2364 109)⟩,⟨⟨Z193,Z4126,Z193,Z193⟩,⟨Z991,(R (R Z5124 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1788 u39 39),(R (R Z6322 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨Z347,(R (R Z4411 u60 60) u124 124),Z347,Z347⟩,⟨(R Z1142 u94 94),(R Z5293 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1964 104),(R (R Z6917 u16 16) u80 80),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z541,(R Z4788 u96 96),Z541,Z541⟩,⟨Z1336,(R Z5521 u96 96),Z1336,Z1336⟩,⟨Z2211,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2211,Z2211⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5007 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1553,Z1553⟩,(R u113 Z2506 113)⟩,⟨⟨Z263,(R Z4171 u112 112),Z263,Z263⟩,⟨Z1022,(R (R Z5162 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1826,Z6414,Z1826,Z1826⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4535 u96 96) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1178,(R (R Z5349 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u126 Z2991 126)⟩,⟨⟨Z560,(R (R Z4855 u96 96) u120 120),Z560,Z560⟩,⟨Z1369,(R (R Z5556 u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2240 u111 111),(R (R Z7455 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z924,Z5057,Z924,Z924⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6042 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2523 49)⟩,⟨⟨Z291,Z4218,Z291,Z291⟩,⟨Z1038,(R Z5217 u112 112),Z1038,Z1038⟩,⟨(R u104 Z1855 104),Z6546,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2746⟩,⟨⟨Z483,(R (R Z4663 u60 60) u124 124),Z483,Z483⟩,⟨Z1233,(R Z5420 u96 96),Z1233,Z1233⟩,⟨Z2151,(R (R Z7195 u16 16) u80 80),Z2151,Z2151⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z588 u16 16),Z4911,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1404,Z5618,Z1404,Z1404⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7572 u24 24),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z599,Z4921,Z599,Z599⟩,⟨Z1410,(R Z5638 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z7639 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z148,Z3837,Z148,Z148⟩,⟨Z930,Z5064,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2529 49)⟩,⟨⟨Z296,(R Z4240 u120 120),Z296,Z296⟩,⟨(R u29 Z1044 29),Z5226,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6666,Z1860,Z1860⟩,(R u126 Z2769 126)⟩,⟨⟨Z492,(R (R (R Z4698 u60 60) u112 112) u124 124),Z492,Z492⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5432 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2159,(R (R Z7296 u16 16) u80 80),Z2159,Z2159⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4948 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R (R Z5695 u60 60) u124 124),Z1447,Z1447⟩,(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨⟨Z182,(R (R Z4037 u60 60) u124 124),Z182,Z182⟩,⟨Z971,(R (R Z5099 u60 60) u124 124),Z971,Z971⟩,⟨Z1756,Z6270,Z1756,Z1756⟩,(R u49 Z2576 49)⟩,⟨⟨(R u103 Z333 103),(R (R Z4360 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1121 u24 24),(R Z5259 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1946 u40 40),(R Z6822 u24 24),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u103 Z2832 103)⟩,⟨⟨Z510,Z4761,Z510,Z510⟩,⟨Z1318,(R Z5489 u112 112),Z1318,Z1318⟩,⟨Z2184,(R (R Z7413 u16 16) u80 80),Z2184,Z2184⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z746 u16 16),Z4985,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z999,(R Z5139 u96 96),Z999,Z999⟩,⟨(R u103 Z1798 103),(R (R Z6341 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2616 113)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4460 u60 60) u124 124),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1148,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6936 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z2942 u125 125)⟩,⟨⟨Z546,(R Z4815 u96 96),Z546,Z546⟩,⟨Z1347,(R Z5533 u96 96),Z1347,Z1347⟩,⟨Z2219,(R (R Z7437 u16 16) u80 80),Z2219,Z2219⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z894,Z5023,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5962,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2511 113)⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨Z1027,(R (R Z5180 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1834,(R Z6466 u24 24),Z1834,Z1834⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,(R (R Z5379 u60 60) u124 124),Z1183,Z1183⟩,⟨(R u45 Z2084 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z565,(R (R Z4873 u60 60) u124 124),Z565,Z565⟩,⟨Z1383,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1383,Z1383⟩,⟨Z2247,(R (R Z7469 u16 16) u80 80),Z2247,Z2247⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z606,Z4925,Z606,Z606⟩,⟨Z1414,(R Z5654 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z7698,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z160,Z3850,Z160,Z160⟩,⟨Z934,(R (R Z5070 u60 60) u124 124),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2549 113)⟩,⟨⟨Z303,Z4258,Z303,Z303⟩,⟨(R u93 Z1082 93),(R Z5236 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R Z6779 u16 16) u80 80),Z1864,Z1864⟩,Z2779⟩,⟨⟨Z498,Z4733,Z498,Z498⟩,⟨(R u29 Z1255 29),(R Z5449 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,(R (R Z7305 u16 16) u80 80),Z2170,Z2170⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z4954,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5718 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 Z2333 45)⟩,⟨⟨Z186,Z4050,Z186,Z186⟩,⟨Z982,(R Z5110 u112 112),Z982,Z982⟩,⟨Z1760,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1760,Z1760⟩,(R u49 Z2587 49)⟩,⟨⟨Z340,(R Z4380 u96 96),Z340,Z340⟩,⟨Z1127,(R (R Z5264 u96 96) u120 120),Z1127,Z1127⟩,⟨(R u104 Z1951 104),Z6841,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z519,Z4770,Z519,Z519⟩,⟨Z1325,(R (R Z5496 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2188,(R (R Z7421 u16 16) u80 80),Z2188,Z2188⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4995,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5799 u60 60) u124 124),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z247,(R Z4148 u96 96),Z247,Z247⟩,⟨Z1009,(R (R Z5144 u96 96) u120 120),Z1009,Z1009⟩,⟨(R u103 Z1809 103),Z6358,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2647⟩,⟨⟨(R u104 Z386 104),(R (R Z4503 u60 60) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1166,(R (R Z5324 u60 60) u124 124),Z1166,Z1166⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6943 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z551,Z4829,Z551,Z551⟩,⟨(R Z1354 u94 94),(R (R Z5538 u96 96) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2229,(R (R Z7441 u16 16) u80 80),Z2229,Z2229⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R Z5037 u112 112),Z906,Z906⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5978,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2515 113)⟩,⟨⟨Z283,Z4198,Z283,Z283⟩,⟨Z1031,Z5194,Z1031,Z1031⟩,⟨Z1847,Z6518,Z1847,Z1847⟩,(R u113 Z2708 113)⟩,⟨⟨Z465,(R (R Z4580 u60 60) u124 124),Z465,Z465⟩,⟨Z1196,(R Z5398 u112 112),Z1196,Z1196⟩,⟨(R u109 Z2115 109),(R Z7111 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z573,(R (R (R Z4898 u60 60) u120 120) u124 124),Z573,Z573⟩,⟨Z1394,(R Z5602 u96 96),Z1394,Z1394⟩,⟨Z2257,(R (R Z7477 u16 16) u80 80),Z2257,Z2257⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z4931,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1421,(R (R Z5669 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2306 45),Z7776,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z958,(R (R Z5085 u60 60) u124 124),Z958,Z958⟩,⟨Z1734,(R (R Z6174 u16 16) u80 80),Z1734,Z1734⟩,(R u113 Z2553 113)⟩,⟨⟨Z317,(R (R Z4302 u60 60) u124 124),Z317,Z317⟩,⟨Z1095,(R (R Z5244 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R Z6783 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2791⟩,⟨⟨Z502,Z4738,Z502,Z502⟩,⟨(R u93 Z1287 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R (R Z7400 u16 16) u80 80),Z2175,Z2175⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z715,(R (R Z4963 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1471 29),(R Z5732 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨Z190,(R (R Z4112 u60 60) u124 124),Z190,Z190⟩,⟨Z986,Z5118,Z986,Z986⟩,⟨Z1765,(R (R Z6307 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2591 49)⟩,⟨⟨(R u103 Z344 103),Z4398,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1134,Z5279,Z1134,Z1134⟩,⟨(R u104 Z1961 104),Z6863,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z534,(R (R Z4781 u60 60) u124 124),Z534,Z534⟩,⟨Z1330,(R Z5510 u96 96),Z1330,Z1330⟩,⟨Z2198,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2198,Z2198⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z776 u111 111),(R Z5003 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1505 29),(R Z5838 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2495 49)⟩,⟨⟨Z258,Z4162,Z258,Z258⟩,⟨Z1019,Z5158,Z1019,Z1019⟩,⟨Z1820,Z6378,Z1820,Z1820⟩,(R Z2652 u60 60)⟩,⟨⟨(R u104 Z395 104),(R Z4520 u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1172 u24 24),(R Z5335 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z2979 126)⟩,⟨⟨Z557,(R (R Z4846 u60 60) u124 124),Z557,Z557⟩,⟨(R Z1359 u94 94),Z5552,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2236 u111 111),(R (R Z7447 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z921,(R Z5043 u120 120),Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),Z6006,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2519 113)⟩,⟨⟨Z288,(R Z4212 u96 96),Z288,Z288⟩,⟨Z1035,(R (R Z5205 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u104 Z1851 104),Z6541,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2734⟩,⟨⟨Z475,(R Z4604 u112 112),Z475,Z475⟩,⟨Z1200,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1200,Z1200⟩,⟨Z2133,(R (R Z7191 u16 16) u80 80),Z2133,Z2133⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z580,Z4907,Z580,Z580⟩,⟨Z1401,Z5611,Z1401,Z1401⟩,⟨Z2272,(R Z7501 u24 24),Z2272,Z2272⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z617 u80 80),(R Z4941 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,(R Z5688 u112 112),Z1430,Z1430⟩,(R u109 Z2317 109)⟩,⟨⟨Z173,Z3996,Z173,Z173⟩,⟨Z967,Z5093,Z967,Z967⟩,⟨Z1750,Z6190,Z1750,Z1750⟩,(R u113 Z2557 113)⟩,⟨⟨Z329,(R Z4328 u96 96),Z329,Z329⟩,⟨(R Z1116 u24 24),(R Z5253 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,(R (R Z6791 u16 16) u80 80),Z1924,Z1924⟩,(R u127 Z2828 127)⟩,⟨⟨Z506,Z4753,Z506,Z506⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨Z2179,(R (R Z7405 u16 16) u80 80),Z2179,Z2179⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z4976 u60 60) u124 124),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1477 29),(R (R Z5739 u96 96) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u126 (R u109 Z2365 109) 126)⟩,⟨⟨Z194,Z4130,Z194,Z194⟩,⟨Z992,(R Z5127 u96 96),Z992,Z992⟩,⟨Z1789,(R (R Z6326 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2605 113)⟩,⟨⟨Z353,(R (R Z4412 u60 60) u124 124),Z353,Z353⟩,⟨(R Z1143 u94 94),(R (R Z5295 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1966 104),(R (R Z6932 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z542,(R (R Z4796 u60 60) u124 124),Z542,Z542⟩,⟨Z1337,Z5526,Z1337,Z1337⟩,⟨Z2212,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2212,Z2212⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5853 u112 112) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113)⟩,⟨⟨Z264,(R Z4176 u120 120),Z264,Z264⟩,⟨Z1023,(R Z5173 u112 112),Z1023,Z1023⟩,⟨Z1827,Z6422,Z1827,Z1827⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4536 u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1179,(R Z5358 u112 112),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z7071 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2992⟩,⟨⟨Z561,(R (R (R Z4856 u60 60) u96 96) u124 124),Z561,Z561⟩,⟨Z1374,(R Z5567 u112 112),Z1374,Z1374⟩,⟨(R Z2241 u111 111),(R (R Z7456 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3821,Z139,Z139⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6046,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2524 49)⟩,⟨⟨Z292,Z4220,Z292,Z292⟩,⟨Z1039,(R (R Z5219 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u104 Z1856 104),Z6574,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2750⟩,⟨⟨Z486,(R (R Z4664 u60 60) u124 124),Z486,Z486⟩,⟨Z1239,Z5424,Z1239,Z1239⟩,⟨Z2152,(R (R Z7200 u16 16) u80 80),Z2152,Z2152⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R Z590 u16 16),Z4912,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1406,(R Z5620 u112 112),Z1406,Z1406⟩,⟨(R (R Z2291 u112 112) u124 124),Z7581,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29476 ok29476)
