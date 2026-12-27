import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94565516541968) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 98963563380788) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 11140530214) (lf 64327135043605) (lf 64327135043605)) (lf 3391773)) (node (node (lf 109962438189190) (lf 819740900531290140) (lf 109962438189190) (lf 109962438189190)) (node (lf 99517816152213) (lf 117656200904790) (lf 99517816152213) (lf 99517816152213)) (lf 6376054815) (lf 3490145)) (node (node (lf 5704687637) (lf 86869875097630) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 16846225512) (lf 1728707) (lf 1728707)) (lf 16577781959) (lf 107212853723164)) (node (node (lf 1302685) (lf 819749695819005996) (lf 1302685) (lf 1302685)) (node (lf 59928820162629) (lf 7231862344203410636812) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 107214598307894))) (node (node (node (lf 1597587) (lf 100064014286864) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 100062001266742) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510272597) (lf 114362363281476) (lf 6510272597) (lf 6510272597)) (lf 3227943)) (node (node (lf 112710479093899) (lf 85770363469852) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239992635415) (lf 1130533257969762312) (lf 30239992635415) (lf 30239992635415)) (lf 1892547) (lf 3457393)) (node (node (lf 100615985488019) (lf 783718700582027304) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630279) (lf 1130537660042870852) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 878301994170105896)) (node (node (lf 125905692598437) (lf 963864886713696300) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707800064226900869260) (lf 127552879132686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13798700558169410289718) (lf 117660831105108))) (node (node (node (lf 13221601413) (lf 117654187327504) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 109958679658568) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608356753915930) (lf 7674737355146901635140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359035)) (node (node (lf 9961376916589078724614) (lf 774706004842872862) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3825639465) (lf 1130537656821645332) (lf 3825639465) (lf 3825639465)) (lf 7315693605) (lf 3359103)) (node (node (lf 188425) (lf 900812292772921384) (lf 188425) (lf 188425)) (node (lf 5436416071) (lf 81372987424776) (lf 5436416071) (lf 5436416071)) (lf 62129722662957) (lf 878300894926897196)) (node (node (lf 100617059377319) (lf 7896125293534955274286) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966907023) (lf 936830091722686484) (lf 14966907023) (lf 14966907023)) (lf 2056435) (lf 13087146080))) (node (node (node (lf 10134610055) (lf 6420241642551826022428) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 112158642765900) (lf 12148170899) (lf 12148170899)) (lf 6510321749) (lf 3391821)) (node (node (lf 44531361882121) (lf 918821191039942686) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009373) (lf 891802896575283236) (lf 4094009373) (lf 4094009373)) (lf 7449944167) (lf 13087014928)) (node (node (lf 10478164998020038606868) (lf 92367433236520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035209) (lf 936823494652919816) (lf 128107132035209) (lf 128107132035209)) (lf 62129856897071) (lf 107214061568046)) (node (node (lf 57727112241189) (lf 95665968349230) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 11006312484) (lf 53331750363153) (lf 53331750363153)) (lf 3293443) (lf 85770362912784)))) (node (node (node (node (lf 1106053) (lf 95663149137936) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 963869283820683316) (lf 1400875) (lf 1400875)) (node (lf 5839052823) (lf 129753513033766) (lf 5839052823) (lf 5839052823)) (lf 3522845)) (node (node (lf 13624254603) (lf 918820093407363100) (lf 13624254603) (lf 13624254603)) (node (lf 99517749035156) (lf 8456732784) (lf 99517749035156) (lf 99517749035156)) (lf 1826975) (lf 3260771)) (node (node (lf 810733704834072708) (lf 6715389554328785485864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 46734412128261) (lf 16846323828) (lf 46734412128261) (lf 46734412128261)) (lf 1908841) (lf 900827138461597726)) (node (node (lf 1351843) (lf 900814489917128748) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 9395699724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224480056519836713138) (lf 109964249792584))) (node (node (node (lf 1409392645) (lf 109957605818384) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 963870382258569270) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 794711) (lf 130855172161606) (lf 794711) (lf 794711)) (lf 3375405)) (node (node (lf 112711552835717) (lf 7379454321087469649950) (lf 112711552835717) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 16845471756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1925283) (lf 3277175)) (node (node (lf 118208171532423) (lf 7896017203845363302440) (lf 118208171532423) (lf 118208171532423)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368) (lf 107213658685480)) (node (node (lf 125906229502117) (lf 94566322405420) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415751) (lf 7674521155976508391444) (lf 14027415751) (lf 14027415751)) (lf 16577781943) (lf 7516880963))) (node (node (node (lf 1105927) (lf 8322416656) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 109959485063240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2056413) (lf 8707800059272789360708) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 9961448981879698046982) (lf 783713202218582046) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499739) (lf 16845553686) (lf 499739) (lf 499739)) (lf 107598678076773038304034852) (lf 3473791)) (node (node (lf 466965) (lf 918826690477129768) (lf 466965) (lf 466965)) (node (lf 5436416069) (lf 7674521149379438624776) (lf 5436416069) (lf 5436416069)) (lf 68726792233005) (lf 107213927120940)) (node (node (lf 127005875314855) (lf 918829989951537198) (lf 127005875314855) (lf 127005875314855)) (node (lf 999913480043151502) (lf 9076536757075279380502) (lf 999913480043151502) (lf 999913480043151502)) (lf 14020088513050675216444) (lf 13087244384))) (node (node (node (lf 13355901063) (lf 774704905331245084) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 117656200593492) (lf 16308920467) (lf 16308920467)) (lf 6241820749) (lf 3244369)) (node (node (lf 1225023080250851336) (lf 918821193724297246) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228309023) (lf 1130537657895387172) (lf 4228309023) (lf 4228309023)) (lf 7986864231) (lf 878288799225069596)) (node (node (lf 14832345237) (lf 7527055302971760164908) (lf 14832345237) (lf 14832345237)) (node (lf 1044945627757707400) (lf 9076680864566774104072) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407344877742) (lf 98961684193332)) (node (node (lf 31338833158153) (lf 819754095744565300) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396644407632368042000) (lf 127554355527716) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3514795) (lf 918821190502694928)))) (node (node (node (node (lf 1597573) (lf 95665967710224) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 98964503003188) (lf 11611234443) (lf 11611234443)) (node (lf 135804116164759) (lf 13153894456) (lf 135804116164759) (lf 135804116164759)) (lf 3473695)) (node (node (lf 1155085) (lf 85769423847452) (lf 1155085) (lf 1155085)) (node (lf 134152566636692) (lf 1130493675550572552) (lf 134152566636692) (lf 134152566636692)) (lf 106994141370981130044981282) (lf 3211625)) (node (node (lf 98966516703364) (lf 7895981175048344272936) (lf 98966516703364) (lf 98966516703364)) (node (lf 97926681115941660810297348) (lf 138002668585016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960349040680) (lf 963877533244899358)) (node (node (lf 1351717) (lf 918828890439909420) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 81373390077966) (lf 114912724082885) (lf 114912724082885)) (lf 64328208916533) (lf 112163272949836))) (node (node (node (lf 4630683653) (lf 112157702848528) (lf 4630683653) (lf 4630683653)) (node (lf 95119165653132) (lf 100063880413238) (lf 95119165653132) (lf 95119165653132)) (node (lf 696393) (lf 130855843250256) (lf 696393) (lf 696393)) (lf 3359023)) (node (node (lf 918828891447050372) (lf 6420241643651337650206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 1130493676355878932) (lf 135801968418967) (lf 135801968418967)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 963857191810515078) (lf 810740300359565352) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 127008023060679) (lf 1130537662458789992) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059) (lf 92369916395560)) (node (node (lf 8412490009117514285188) (lf 7896017207143898185774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040730823) (lf 8560027921910960783380) (lf 16040730823) (lf 16040730823)) (lf 1112522164304265398) (lf 8456405059))) (node (node (node (lf 4764852231) (lf 711654509474201628) (lf 4764852231) (lf 4764852231)) (node (lf 96218677297294) (lf 112158508220492) (lf 96218677297294) (lf 96218677297294)) (lf 1826971) (lf 3293509)) (node (node (lf 96217938911367) (lf 7379508364282998194206) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056371) (lf 1130533258909286422) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 107212987154448)) (node (node (lf 253979) (lf 92365419872296) (lf 253979) (lf 253979)) (node (lf 7047094345) (lf 9127264264) (lf 7047094345) (lf 7047094345)) (lf 130307833233612) (lf 107213927219244)) (node (node (lf 6715398561535624495238) (lf 963865984212058158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770662473870) (lf 127553416003606) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 14093884496544902529086) (lf 13087260796))) (node (node (node (lf 2751602697) (lf 783712104586002460) (lf 2751602697) (lf 2751602697)) (node (lf 64324987412517) (lf 8322416724) (lf 64324987412517) (lf 64324987412517)) (lf 6241755165) (lf 3277145)) (node (node (lf 12013707411) (lf 86869740781598) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 1130511269750145062) (lf 8523341855) (lf 8523341855)) (lf 6912794663) (lf 878300893853155356)) (node (node (lf 1302559) (lf 783720900679024684) (lf 1302559) (lf 1302559)) (node (lf 5167996939) (lf 8560226073697495678984) (lf 5167996939) (lf 5167996939)) (lf 62129722695761) (lf 98966986162228)) (node (node (lf 10920724715757726105608) (lf 900818889037381684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102158438002440724053245970) (lf 135250937036836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3211535) (lf 86869740339216)))) (node (node (node (node (lf 1597575) (lf 98964502642704) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 900819986669961270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553951382) (lf 15838576696) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260709)) (node (node (lf 42334217707533) (lf 963856089681149980) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170178103) (lf 1130511267736879112) (lf 65425170178103) (lf 65425170178103)) (lf 1876163) (lf 3195245)) (node (node (lf 3691241495) (lf 6641611585233067819048) (lf 3691241495) (lf 3691241495)) (node (lf 918844288368394372) (lf 138005219033144) (lf 918844288368394372) (lf 918844288368394372)) (lf 13282160193960214593576) (lf 107212987940894)) (node (node (lf 88255274378863047984037892) (lf 94566322176044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 7231862345302922264590) (lf 130306155323533) (lf 130306155323533)) (lf 2023543) (lf 112163273179212))) (node (node (node (lf 11074084997) (lf 6443139088) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 918844280784126024) (lf 129753983254668) (lf 129753983254668)) (node (lf 761931) (lf 134156257230956) (lf 761931) (lf 761931)) (lf 3424565)) (node (node (lf 17043571204107) (lf 7527046288075924013086) (lf 17043571204107) (lf 17043571204107)) (node (lf 135252212596886) (lf 137998641856532) (lf 135252212596886) (lf 135252212596886)) (lf 7047258181) (lf 3441021)) (node (node (lf 1543675913) (lf 900812290088566824) (lf 1543675913) (lf 1543675913)) (node (lf 1646665) (lf 1130538762775740532) (lf 1646665) (lf 1646665)) (lf 68727060930667) (lf 92369916510248)) (node (node (lf 30239724216359) (lf 819750796135940142) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730767) (lf 108861583835156) (lf 16040730767) (lf 16040730767)) (lf 2007273) (lf 117660831416406))) (node (node (node (lf 9597689991) (lf 756690504942682140) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 112158508318796) (lf 1466419) (lf 1466419)) (lf 2056395) (lf 3227975)) (node (node (lf 783713206178758790) (lf 7527091324072197799966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 137450900242586) (lf 11007123492) (lf 137450900242586) (lf 137450900242586)) (lf 16443547845) (lf 112163272884240)) (node (node (lf 1269899) (lf 963862686750916648) (lf 1269899) (lf 1269899)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (lf 130307430383788) (lf 107214061338670)) (node (node (lf 8486322024707295297670) (lf 95665028595758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 936831191234314262) (lf 62128917192781) (lf 62128917192781)) (lf 3162371) (lf 85767544340496))) (node (node (node (lf 92368171745412) (lf 7896017197248293535772) (lf 92368171745412) (lf 92368171745412)) (node (lf 64325255864341) (lf 117656066457686) (lf 64325255864341) (lf 64325255864341)) (lf 1826911) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 963857189998084126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 2056248) (lf 680003) (lf 680003)) (lf 15638257831) (lf 89620667432988)) (node (node (lf 10551960982613777399822) (lf 810742496564248620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1925323) (lf 82472767504396) (lf 1925323) (lf 1925323)) (lf 7986913395) (lf 107214464335924)) (node (node (lf 128104447402121) (lf 918833286473154612) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158341) (lf 8560172045895129923620) (lf 64327135158341) (lf 64327135158341)) (lf 3457297) (lf 783720896249823248))))) (node (node (node (node (node (lf 90119) (lf 94566321848336) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 98964368687156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726246480931749908) (lf 107763280150566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3440925)) (node (node (lf 109962438189188) (lf 900805693824106524) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322573477) (lf 8322416736) (lf 134702322573477) (lf 134702322573477)) (lf 8523603999) (lf 3514795)) (node (node (lf 46732801187861) (lf 86869741010974) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 15838576667) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 756694358199435294)) (node (node (lf 1294492) (lf 7896026213243641315372) (lf 1294492) (lf 1294492)) (node (lf 44535388872717) (lf 7305649320498383061004) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275) (lf 107214598438966))) (node (node (node (lf 7158066364012550996100) (lf 918844280247222288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 100063075008566) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167561) (lf 129755526299716) (lf 5839167561) (lf 5839167561)) (lf 3309863)) (node (node (lf 112711552835723) (lf 85770229383196) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 1130534357481406472) (lf 65424633258023) (lf 65424633258023)) (lf 1892515) (lf 3482023)) (node (node (lf 118208171532435) (lf 6715425583125804515368) (lf 118208171532435) (lf 118208171532435)) (node (lf 12027736550504451858498) (lf 1130538759554515012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15638241449) (lf 918826688060915747)) (node (node (lf 99517145063557) (lf 94565516967980) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132620) (lf 129751902421006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880279) (lf 6443139107))) (node (node (node (lf 11074183301) (lf 7516979216) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 109959484964936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1827037) (lf 8560181070686570725444) (lf 1827037) (lf 1827037)) (lf 3391803)) (node (node (lf 9961448974183116652550) (lf 774706005648179230) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1405154423445291048) (lf 1130538756333289492) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7852564549) (lf 3383707)) (node (node (lf 466967) (lf 900812292907139112) (lf 466967) (lf 466967)) (node (lf 57729796874311) (lf 7674512142180183867400) (lf 57729796874311) (lf 57729796874311)) (lf 68727060930637) (lf 900814488306286627)) (node (node (lf 96218610196615) (lf 918829987938271278) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040648847) (lf 90170020102166) (lf 16040648847) (lf 16040648847)) (lf 2056427) (lf 8322285603))) (node (node (node (lf 11208351879) (lf 6715389547731715719196) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 117654187327572) (lf 16308936883) (lf 16308936883)) (lf 6510321741) (lf 3457357)) (node (node (lf 1224988445433233416) (lf 7896125284738862252062) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389107757) (lf 1130512369127571492) (lf 8389107757) (lf 8389107757)) (lf 7986815079) (lf 13087146000)) (node (node (lf 10478164998020038606860) (lf 92367299149864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1044949476249747652) (lf 7305793433487435923464) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826572574767) (lf 107214061666350)) (node (node (lf 31338833174537) (lf 7379517383576880857140) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843385361) (lf 107763145932836) (lf 62127843385361) (lf 62127843385361)) (lf 3326211) (lf 774706000279355408)))) (node (node (node (node (lf 1138821) (lf 95663954444304) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 963869284760207412) (lf 3154485291) (lf 3154485291)) (node (lf 7986667543) (lf 134151559610406) (lf 7986667543) (lf 7986667543)) (lf 3359007)) (node (node (lf 11476787339) (lf 918820094212669468) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751396) (lf 1130480481410842632) (lf 134152566751396) (lf 134152566751396)) (lf 1585320401457348688) (lf 3309923)) (node (node (lf 85771907383428) (lf 7379472340983537303592) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115943860034904130) (lf 16846340214) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 62129454227497) (lf 918841536971112478)) (node (node (lf 1368227) (lf 918828887621337132) (lf 1368227) (lf 1368227)) (node (lf 100344827885064449117683724) (lf 114358605185036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2007157) (lf 109964249923656))) (node (node (node (lf 2483134469) (lf 109958679560208) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 963870383332311094) (lf 95119232770189) (lf 95119232770189)) (node (lf 712777) (lf 135253218738246) (lf 712777) (lf 712777)) (lf 3391789)) (node (node (lf 112711552966797) (lf 756691604454309918) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 137998104985612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990851) (lf 3342711)) (node (node (lf 118209782210711) (lf 810740298346299432) (lf 118209782210711) (lf 118209782210711)) (node (lf 12027736550504384708614) (lf 1130531063778312272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449976939) (lf 963877533915988008)) (node (node (lf 125905692565637) (lf 94566456623148) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730827) (lf 90169885884436) (lf 16040730827) (lf 16040730827)) (lf 16577650871) (lf 13087146068))) (node (node (node (lf 4764803079) (lf 8456634384) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 109959619280968) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827027) (lf 8560226107782356140102) (lf 1827027) (lf 1827027)) (lf 3178821)) (node (node (lf 96217938911371) (lf 7895990176750040891422) (lf 96217938911371) (lf 96217938911371)) (node (lf 516139) (lf 137998776074262) (lf 516139) (lf 516139)) (lf 15906709733) (lf 3506559)) (node (node (lf 466953) (lf 918826691282436136) (lf 466953) (lf 466953)) (node (lf 57729796874309) (lf 90169080578056) (lf 57729796874309) (lf 57729796874309)) (lf 110016382146554406048989228) (lf 94564442800163)) (node (node (lf 100617059360903) (lf 95663954755630) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071971074081079438) (lf 91269531746326) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 14020088513050138345532) (lf 13087260768))) (node (node (node (lf 13356032135) (lf 774704906270769180) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 7516979284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8389369941) (lf 3195219)) (node (node (lf 1225023080250834952) (lf 918821193858514974) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8523341879) (lf 1130538757407031332) (lf 8523341879) (lf 8523341879)) (lf 7449927751) (lf 756694358065217564)) (node (node (lf 14832345229) (lf 783720898799976492) (lf 14832345229) (lf 14832345229)) (node (lf 1044949476249747592) (lf 7674737322161552801800) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856946281) (lf 107214463991860)) (node (node (lf 57728185999397) (lf 900818887158333492) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432137) (lf 129753378816036) (lf 14027432137) (lf 14027432137)) (lf 3383707) (lf 86867055984656)))) (node (node (node (node (lf 1138823) (lf 98961684070416) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 98964503134260) (lf 15772000427) (lf 15772000427)) (node (lf 135804116066455) (lf 13288128568) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 24740152582149) (lf 85770229153820) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 1130494775062216712) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 3228009)) (node (node (lf 1237015) (lf 774711501327269928) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 138004279394360) (lf 112713432342661) (lf 112713432342661)) (lf 108807456308923179341512744) (lf 107212987695134)) (node (node (lf 29140078370853) (lf 963864884029325356) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 82472901722126) (lf 130306155323589) (lf 130306155323589)) (lf 16443662517) (lf 963882483530252364))) (node (node (node (lf 4630814725) (lf 112158508154896) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303844) (lf 100064014630966) (lf 129753983303844) (lf 129753983303844)) (node (lf 794697) (lf 129757942218856) (lf 794697) (lf 794697)) (lf 3408175)) (node (node (lf 918828892453707914) (lf 6641602572536254922782) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968320663) (lf 1130494775867523092) (lf 135801968320663) (lf 135801968320663)) (lf 1876069) (lf 3375485)) (node (node (lf 963870386419851410) (lf 7379517376979811090472) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15503909063) (lf 1130538761970434152) (lf 15503909063) (lf 15503909063)) (lf 16040943819) (lf 107213658914856)) (node (node (lf 8412526037914533249156) (lf 810743596881182766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027382927) (lf 9076536755975767752724) (lf 14027382927) (lf 14027382927)) (lf 2023669) (lf 13087260756))) (node (node (node (lf 2617434119) (lf 6346436651858344083484) (lf 2617434119) (lf 2617434119)) (node (lf 130853629149350) (lf 112158642438220) (lf 130853629149350) (lf 130853629149350)) (lf 1728715) (lf 3342661)) (node (node (lf 10671480967) (lf 7896017198347805163550) (lf 10671480967) (lf 10671480967)) (node (lf 1400987) (lf 1130537656955863062) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 92369915805712)) (node (node (lf 1286299) (lf 92366493614120) (lf 1286299) (lf 1286299)) (node (lf 5436416009) (lf 107761266884616) (lf 5436416009) (lf 5436416009)) (lf 130307833233580) (lf 107213927350316)) (node (node (lf 8486322024707362447522) (lf 963865985285799982) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 129752439291926) (lf 1712209) (lf 1712209)) (lf 14093884496544902398014) (lf 774704900767711248))) (node (node (node (lf 4899086345) (lf 783712105391308828) (lf 4899086345) (lf 4899086345)) (node (lf 33538930286629) (lf 8456634452) (lf 33538930286629) (lf 33538930286629)) (lf 8389369885) (lf 3359067)) (node (node (lf 14161191059) (lf 86869874999326) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 1130531060959739942) (lf 565315) (lf 565315)) (lf 16040927463) (lf 900827138327379996)) (node (node (lf 10551816850382935736334) (lf 783720901484331052) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1679563) (lf 78074720927756) (lf 1679563) (lf 1679563)) (lf 1657386792662171752) (lf 107214464221236)) (node (node (lf 10920940896786378424328) (lf 900818889842688052) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16309215443) (lf 882795691481956388) (lf 16309215443) (lf 16309215443)) (lf 3244303) (lf 86869874556944)))) (node (node (node (node (lf 1204363) (lf 100062001020944) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 900819987475267638) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 15972810808) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861)) (node (node (lf 42334217805837) (lf 963856090620674076) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 1130512367248523272) (lf 31339772698647) (lf 31339772698647)) (lf 1876131) (lf 3285391)) (node (node (lf 5838725143) (lf 7379481348182792060968) (lf 5838725143) (lf 5838725143)) (node (lf 8412634141899923931268) (lf 1130512371275055172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 774711505823563816)) (node (node (lf 88255274414891845003001860) (lf 94566456393772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 8560027918612425900046) (lf 130305886822541) (lf 130305886822541)) (lf 69826975260727) (lf 112163273277516))) (node (node (node (lf 13221568645) (lf 7516880912) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 918844282663174216) (lf 1433647) (lf 1433647)) (node (lf 778315) (lf 135255768875116) (lf 778315) (lf 778315)) (lf 3408183)) (node (node (lf 25839664226315) (lf 774706002963824670) (lf 25839664226315) (lf 25839664226315)) (node (lf 135252212498582) (lf 1130511268542185492) (lf 135252212498582) (lf 135252212498582)) (lf 7047258149) (lf 3473789)) (node (node (lf 3825393685) (lf 7896107275837910876200) (lf 3825393685) (lf 3825393685)) (node (lf 44535120453701) (lf 76974940848136) (lf 44535120453701) (lf 44535120453701)) (lf 68726792478765) (lf 107213659029544)) (node (node (lf 88859811084653856798556166) (lf 900815589428756526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040681671) (lf 127553281785876) (lf 16040681671) (lf 16040681671)) (lf 16510779624) (lf 7516979235))) (node (node (node (lf 10134560903) (lf 756690505747988508) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 112158642536524) (lf 3691421747) (lf 3691421747)) (lf 1663131) (lf 3260743)) (node (node (lf 9346855575561) (lf 819742000042917918) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 16845668388) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 5637693456)) (node (node (lf 1286173) (lf 963862687690440744) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 129751499767816) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 963877534318641198)) (node (node (lf 1384489) (lf 95665833902126) (lf 1384489) (lf 1384489)) (node (lf 53331750395921) (lf 91270471270436) (lf 53331750395921) (lf 53331750395921)) (lf 3187075) (lf 85768349646864))) (node (node (node (lf 109960357789828) (lf 810733701276532764) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 117656200675414) (lf 64324987297813) (lf 64324987297813)) (lf 8523620447) (lf 3375457)) (node (node (lf 1220629) (lf 963857190132301854) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 16845930564) (lf 1614019) (lf 1614019)) (lf 16577847527) (lf 107212853477404)) (node (node (lf 10671546511) (lf 810742497369554988) (lf 10671546511) (lf 10671546511)) (node (lf 1663115) (lf 6125057699778824273932) (lf 1663115) (lf 1663115)) (lf 7986896979) (lf 100061195821110)) (node (node (lf 128104447385737) (lf 918833287546896436) (lf 128104447385737) (lf 128104447385737)) (node (lf 7852433477) (lf 9076680879959936892964) (lf 7852433477) (lf 7852433477)) (lf 3375385) (lf 918828887084204048))))) (node (node (node (node (node (lf 548871) (lf 94566456066064) (lf 548871) (lf 548871)) (node (lf 127554691580040) (lf 98964502904884) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761367) (lf 114360350015526) (lf 1761367) (lf 1761367)) (lf 3473693)) (node (node (lf 1006739467) (lf 918820091528314908) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 8456634464) (lf 134702322573461) (lf 134702322573461)) (lf 1827031) (lf 3162467)) (node (node (lf 99516339626131) (lf 86869875327006) (lf 99516339626131) (lf 99516339626131)) (node (lf 46734412161093) (lf 16846258284) (lf 46734412161093) (lf 46734412161093)) (lf 15503777959) (lf 878296495940796446)) (node (node (lf 303139) (lf 819749696624312364) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 8560027917512914272268) (lf 59928551661581) (lf 59928551661581)) (lf 16577880243) (lf 109956800512067))) (node (node (node (lf 1089541) (lf 109956800512016) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 100063880314934) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 712789) (lf 130855037943876) (lf 712789) (lf 712789)) (lf 3326247)) (node (node (lf 95118293049477) (lf 85770363699228) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258007) (lf 1130537656016338952) (lf 65424633258007) (lf 65424633258007)) (lf 1990891) (lf 3211639)) (node (node (lf 118209782145171) (lf 7379508369780556333096) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027664485213765386246) (lf 1130517868967493702) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 128108474212521) (lf 918826693899681832)) (node (node (lf 125906229469349) (lf 94566322274348) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854107422429315212) (lf 135249460641806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880247) (lf 6443139139))) (node (node (node (lf 13221666949) (lf 8322285584) (lf 13221666949) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 109959619182664) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1810643) (lf 9002902928456405270596) (lf 1810643) (lf 1810643)) (lf 3522875)) (node (node (lf 9961448981879765196810) (lf 774706005782396958) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 516157) (lf 1130493676490096662) (lf 516157) (lf 516157)) (lf 7852564517) (lf 3408255)) (node (node (lf 3825377289) (lf 918826688598081576) (lf 3825377289) (lf 3825377289)) (node (lf 7047028807) (lf 82472499068936) (lf 7047028807) (lf 7047028807)) (lf 68727060930605) (lf 900827139401121836)) (node (node (lf 127005338443943) (lf 918829989012013102) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040845455) (lf 7231862349700968775702) (lf 16040845455) (lf 16040845455)) (lf 14020088513050675347548) (lf 10939760736))) (node (node (node (lf 13355835527) (lf 774704903452196892) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 117655261069396) (lf 12282388627) (lf 12282388627)) (lf 8389402717) (lf 3490125)) (node (node (lf 10035389073414974177288) (lf 918821191845249054) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107741) (lf 1044925283906158628) (lf 8389107741) (lf 8389107741)) (lf 7047274567) (lf 13087244304)) (node (node (lf 85837127663780156267462668) (lf 92367433367592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 936859236700815496) (lf 7674728314962298044424) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943791) (lf 107214061682734)) (node (node (lf 57728185999399) (lf 7896026217641687826484) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 108862657576996) (lf 62128917192721) (lf 62128917192721)) (lf 3350935) (lf 783713199668314128)))) (node (node (node (node (lf 1204357) (lf 95665028186128) (lf 1204357) (lf 1204357)) (node (lf 7181033515) (lf 98963563479092) (lf 7181033515) (lf 7181033515)) (node (lf 65426780905495) (lf 135251071254566) (lf 65426780905495) (lf 65426780905495)) (lf 3408159)) (node (node (lf 13624270987) (lf 918820094346887196) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 1130484879457419272) (lf 134152566751380) (lf 134152566751380)) (lf 843877) (lf 3506533)) (node (node (lf 98966516703378) (lf 7527046293573482151976) (lf 98966516703378) (lf 98966516703378)) (node (lf 97926090784102505085681668) (lf 138001863180344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129453998121) (lf 86867056287774)) (node (node (lf 1400995) (lf 918828888426643500) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 127552744914956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329300565) (lf 109964250021960))) (node (node (node (lf 4630618117) (lf 112155823800336) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 963870384271835190) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510256201) (lf 127557308317776) (lf 6510256201) (lf 6510256201)) (lf 3457325)) (node (node (lf 774704907278172292) (lf 756691605259616286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617327796375) (lf 1130493675953225742) (lf 100617327796375) (lf 100617327796375)) (lf 1990819) (lf 3449251)) (node (node (lf 118209782145159) (lf 810740299420041256) (lf 118209782145159) (lf 118209782145159)) (node (lf 14430052551) (lf 1130537660848177232) (lf 14430052551) (lf 14430052551)) (lf 16040960235) (lf 92369916264488)) (node (node (lf 125906229436549) (lf 94566456721452) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027415695) (lf 7231862348601457147924) (lf 14027415695) (lf 14027415695)) (lf 135805995245751) (lf 8322187331))) (node (node (node (lf 1543626759) (lf 8456732688) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 112156629172300) (lf 131403384971431) (lf 131403384971431)) (lf 1827019) (lf 3195205)) (node (node (lf 10671480971) (lf 783713203023888414) (lf 10671480971) (lf 10671480971)) (node (lf 94905178124558540946620442) (lf 1130511268676403222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 3539327)) (node (node (lf 1261038683465875464) (lf 918826691416653864) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 7047028805) (lf 91268592222216) (lf 7047028805) (lf 7047028805)) (lf 130307900154029) (lf 94568939520044)) (node (node (lf 127005875364007) (lf 95665028497454) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978771065159822) (lf 10066788374) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 114852565098911132447113276) (lf 13087244400))) (node (node (node (lf 1122313) (lf 7895990175650529263644) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8322285652) (lf 1482805) (lf 1482805)) (lf 6241820701) (lf 3424597)) (node (node (lf 1204243) (lf 86867861733406) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 16845684774) (lf 4228243487) (lf 4228243487)) (lf 7986798663) (lf 878296495806578716)) (node (node (lf 121506572181645) (lf 7895990184446622285868) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044949476249731208) (lf 8560181037701221892104) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856946257) (lf 98962489499700)) (node (node (lf 57727112224777) (lf 7896107282434980642868) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027423944) (lf 130852890460196) (lf 14027423944) (lf 14027423944)) (lf 3244301) (lf 86867861291024)))) (node (node (node (node (lf 1204359) (lf 963869282075574288) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 98964503232564) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951430) (lf 13959299128) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178789)) (node (node (lf 24740957921293) (lf 85770363371548) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 16845438984) (lf 31339772796967) (lf 31339772796967)) (lf 1925349) (lf 3309929)) (node (node (lf 2080563219) (lf 774711503206318120) (lf 2080563219) (lf 2080563219)) (node (lf 125907571875973) (lf 138004547862584) (lf 125907571875973) (lf 125907571875973)) (lf 13282128667113555558440) (lf 107212987826206)) (node (node (lf 55528894275589) (lf 94564443127852) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724033677) (lf 6125057700878335901710) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829) (lf 112161125564492))) (node (node (node (lf 9463472261) (lf 112158642372624) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303820) (lf 100063880544310) (lf 129753983303820) (lf 129753983303820)) (node (lf 1549291054145634376) (lf 130857453863016) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3457327)) (node (node (lf 918828892453707908) (lf 6715389548831227346974) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617260679318) (lf 9933119508) (lf 100617260679318) (lf 100617260679318)) (lf 7315726437) (lf 3391869)) (node (node (lf 963870385950048390) (lf 819747497601056808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430036103) (lf 1130537662727225452) (lf 14430036103) (lf 14430036103)) (lf 9224444023324234301610) (lf 92369916493864)) (node (node (lf 8412526040113556504708) (lf 819750795330633774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845521) (lf 91269397528596) (lf 16040845521) (lf 16040845521)) (lf 16577896681) (lf 117660831187030))) (node (node (node (lf 4764917767) (lf 6641584557038233780252) (lf 4764917767) (lf 4764917767)) (node (lf 130853629149326) (lf 963882478899740748) (lf 130853629149326) (lf 130853629149326)) (lf 2056403) (lf 3162439)) (node (node (lf 11745222791) (lf 810734800788160542) (lf 11745222791) (lf 11745222791)) (node (lf 2056363) (lf 1130538756467507222) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 107214061027344)) (node (node (lf 1302683) (lf 92367298920488) (lf 1302683) (lf 1302683)) (node (lf 7047028745) (lf 108860778528776) (lf 7047028745) (lf 7047028745)) (lf 1067481769849749676) (lf 107213927448620)) (node (node (lf 8486285992611741450374) (lf 963865986091106350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750395977) (lf 130851950936086) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544365527102) (lf 810733698323546128))) (node (node (node (lf 110512261111943) (lf 783712105525526556) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638464533) (lf 8456732756) (lf 31339638464533) (lf 31339638464533)) (lf 14832738461) (lf 3391835)) (node (node (lf 12013723795) (lf 963857188119035934) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1130537658029604902) (lf 581699) (lf 581699)) (lf 16577798375) (lf 918841536836894748)) (node (node (lf 10551960965571011592206) (lf 783720901618548780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15772262603) (lf 6051198665889813790732) (lf 15772262603) (lf 15772262603)) (lf 1657386792662171728) (lf 98966986260532)) (node (node (lf 92919941079177) (lf 900818889976905780) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 1044925280483213348) (lf 14430134419) (lf 14430134419)) (lf 3326223) (lf 92364614205456)))) (node (node (node (node (lf 1335435) (lf 100063074762768) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 900819989354315830) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553853078) (lf 16375513144) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326245)) (node (node (lf 81000833945388945089052676) (lf 85769423945756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424767508519) (lf 1130517864806744072) (lf 65424767508519) (lf 65424767508519)) (lf 1925351) (lf 3375473)) (node (node (lf 5838921751) (lf 783718699776720936) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 1130517868833275972) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257833) (lf 878296496611885096)) (node (node (lf 99517413531813) (lf 963864884700430380) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 9529917454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975162423) (lf 112163273293900))) (node (node (node (lf 10000375941) (lf 8322187280) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 963880277192114248) (lf 25841409253391) (lf 25841409253391)) (node (lf 1007711) (lf 135255903092846) (lf 1007711) (lf 1007711)) (lf 3424567)) (node (node (lf 25839664226311) (lf 7895981169550786134046) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825655861) (lf 1130512368053829652) (lf 3825655861) (lf 3825655861)) (lf 7852630117) (lf 3506557)) (node (node (lf 188437) (lf 900812290893873192) (lf 188437) (lf 188437)) (node (lf 4899528773) (lf 5534662808028219293704) (lf 4899528773) (lf 4899528773)) (lf 68727060930661) (lf 783720896249823267)) (node (node (lf 88859811120682653817520134) (lf 900815591307804718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729743) (lf 129752305074196) (lf 13624729743) (lf 13624729743)) (lf 1024123) (lf 10939662432))) (node (node (node (lf 11208302727) (lf 756690506821730332) (lf 11208302727) (lf 11208302727)) (node (lf 3691405331) (lf 112158508449868) (lf 3691405331) (lf 3691405331)) (lf 9224371956932425629850) (lf 3293511)) (node (node (lf 44531361898509) (lf 819742001921966110) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074909) (lf 137999715598372) (lf 4094074909) (lf 4094074909)) (lf 15369543845) (lf 13086916624)) (node (node (lf 10478020865789331144716) (lf 92366493712424) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 114912455598217) (lf 130851011411976) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574827) (lf 95668451147822)) (node (node (lf 31338833174565) (lf 95665968119854) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418129) (lf 7231871364596804927524) (lf 62127843418129) (lf 62127843418129)) (lf 3195139) (lf 85769423388688))) (node (node (node (lf 900812293645844612) (lf 810733703289798684) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93089501971846011145191444) (lf 117656066588758) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510338079) (lf 3408225)) (node (node (lf 3557007381) (lf 86868935573534) (lf 3557007381) (lf 3557007381)) (node (lf 1630403) (lf 16845946950) (lf 1630403) (lf 1630403)) (lf 16040911047) (lf 107212853608476)) (node (node (lf 14966579351) (lf 810742499248603180) (lf 14966579351) (lf 14966579351)) (node (lf 15772246155) (lf 90169349013516) (lf 15772246155) (lf 15772246155)) (lf 16577896691) (lf 963877534855512118)) (node (node (lf 92919873962120) (lf 918833288486420532) (lf 92919873962120) (lf 92919873962120)) (node (lf 5704818709) (lf 8560181053094384680996) (lf 5704818709) (lf 5704818709)) (lf 3424537) (lf 94563637493776))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918829986595848208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 963869282746941492) (lf 127554691563656) (lf 127554691563656)) (node (lf 7986667591) (lf 127554489745446) (lf 7986667591) (lf 7986667591)) (lf 3490077)) (node (node (lf 9597722763) (lf 918820092333621276) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 8456732768) (lf 134702322458773) (lf 134702322458773)) (lf 14967038111) (lf 3195235)) (node (node (lf 99516339626117) (lf 6641602578033813061672) (lf 99516339626117) (lf 99516339626117)) (node (lf 55531042086981) (lf 16846274670) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266164902) (lf 878301993499017246)) (node (node (lf 319523) (lf 900814489111822380) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 9076536751577721241612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16309182643) (lf 109964249694280))) (node (node (node (lf 4630585349) (lf 963880277192015888) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 100064014532662) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510272585) (lf 114362497499206) (lf 6510272585) (lf 6510272585)) (lf 3457321)) (node (node (lf 112710479093893) (lf 6346436652957855711262) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 1130538755527983112) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3252619)) (node (node (lf 100615985488007) (lf 810740297540993064) (lf 100615985488007) (lf 100615985488007)) (node (lf 12027736542807803314182) (lf 1130533262130511942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638012073) (lf 918841537642201128)) (node (node (lf 99517413499013) (lf 94566456492076) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898083468) (lf 82473304375316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781975) (lf 13087014996))) (node (node (node (lf 13221798021) (lf 8456503312) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 963880279742267464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810635) (lf 9076689904751377694788) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 9961448981879765196806) (lf 7527055295275178770462) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 499755) (lf 1130494776001740822) (lf 499755) (lf 499755)) (lf 6778560549) (lf 3441023)) (node (node (lf 172041) (lf 918826689403387944) (lf 172041) (lf 172041)) (node (lf 4899528713) (lf 675614714654539784) (lf 4899528713) (lf 4899528713)) (lf 62129722466349) (lf 918841537910636588)) (node (node (lf 100616656707719) (lf 918829989817319470) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978771065159878) (lf 7305649325995941199894) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 14020088513050675347516) (lf 8322285635))) (node (node (node (lf 11208417415) (lf 774704904257503260) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 117656066375764) (lf 16308953267) (lf 16308953267)) (lf 6510321693) (lf 3178833)) (node (node (lf 1225023080250851340) (lf 918821192918990878) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309039) (lf 1130531060825522212) (lf 4228309039) (lf 4228309039)) (lf 7047274535) (lf 13087260688)) (node (node (lf 10537312397) (lf 92367433465896) (lf 10537312397) (lf 10537312397)) (node (lf 8560226109437932765320) (lf 8560172030501967134728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040911023) (lf 918841538447507508)) (node (node (lf 57727112241161) (lf 819754094670823476) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078755400) (lf 114360215797796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 3482023) (lf 810734797835190288)))) (node (node (node (node (lf 1335429) (lf 95665833492496) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 98964368785460) (lf 11745468587) (lf 11745468587)) (node (lf 118211661586583) (lf 7305793449980110340134) (lf 118211661586583) (lf 118211661586583)) (lf 3440927)) (node (node (lf 7453250302387237781643) (lf 85768350105628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 1130485978969063432) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 942181) (lf 3178857)) (node (node (lf 98966046916740) (lf 774711500521963560) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 138001997414456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282160193960349040712) (lf 107212987596830)) (node (node (lf 1466531) (lf 918828889500385324) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114897932) (lf 129751768203276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727329169461) (lf 109964250038344))) (node (node (node (lf 2483200005) (lf 112156629106704) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 100063075106870) (lf 130303739076749) (lf 130303739076749)) (node (lf 794709) (lf 129756331606096) (lf 794709) (lf 794709)) (lf 3506477)) (node (node (lf 918820095354028164) (lf 756691607272882206) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 1130485979774369812) (lf 135801968418983) (lf 135801968418983)) (lf 1597603) (lf 3187075)) (node (node (lf 819742003734659206) (lf 810740300225347624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15503794375) (lf 1130534363923857512) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 107213658783784)) (node (node (lf 6641602578041397330052) (lf 810743596075876398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966988999) (lf 7305649324896429572116) (lf 14966988999) (lf 14966988999)) (lf 135805189939383) (lf 13087244372))) (node (node (node (lf 2617368583) (lf 6346391615862070296604) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 112157702914124) (lf 131403384938639) (lf 131403384938639)) (lf 2056415) (lf 3227973)) (node (node (lf 11745222795) (lf 6715425577628246376478) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 107212852920336)) (node (node (lf 237595) (lf 963862685006069800) (lf 237595) (lf 237595)) (node (lf 4899512329) (lf 747672308692598792) (lf 4899512329) (lf 4899512329)) (lf 130307497500845) (lf 94564442988588)) (node (node (lf 127005338427527) (lf 95665833803822) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978771065127054) (lf 108861718052886) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 14093884496544902529118) (lf 13087260784))) (node (node (node (lf 1140924423) (lf 783712103512260636) (lf 1140924423) (lf 1140924423)) (node (lf 31339638579237) (lf 8456503380) (lf 31339638579237) (lf 31339638579237)) (lf 8389369933) (lf 3211609)) (node (node (lf 10134659219) (lf 86868935475230) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 137999849816102) (lf 8523341871) (lf 8523341871)) (lf 7986798631) (lf 878297595318222876)) (node (node (lf 990878240020267148) (lf 783720899605282860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 9002902895471056437256) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 107214464090164)) (node (node (lf 57728185999369) (lf 900818887963639860) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 134151425392676) (lf 1728595) (lf 1728595)) (lf 3162383) (lf 86868935032848)))) (node (node (node (node (lf 1335431) (lf 98962489376784) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 7527172402059630149686) (lf 15772016811) (lf 15772016811)) (node (lf 999917328870719638) (lf 15570108472) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 42333143965709) (lf 963856088607408156) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508531) (lf 137997836550152) (lf 65424767508531) (lf 65424767508531)) (lf 1990885) (lf 3342697)) (node (node (lf 2080563207) (lf 774711503340535848) (lf 2080563207) (lf 2080563207)) (node (lf 1026932878649893058) (lf 138005084799032) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13282160193960348811304) (lf 107212987924510)) (node (node (lf 88255274414894044227608610) (lf 94565516869676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 121510062301325) (lf 90169483231246) (lf 121510062301325) (lf 121510062301325)) (lf 134706416615604) (lf 112163273048140))) (node (node (node (lf 10000343173) (lf 117653516222480) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 100064014860342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778333) (lf 130857722298476) (lf 778333) (lf 778333)) (lf 3506479)) (node (node (lf 1171471) (lf 7379472335485979164702) (lf 1171471) (lf 1171471)) (node (lf 135252212596902) (lf 16845537300) (lf 135252212596902) (lf 135252212596902)) (lf 7852597349) (lf 3416479)) (node (node (lf 963870386419851398) (lf 7527172394363048755240) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8486466154191170060422) (lf 1130538762373087342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 107213659013160)) (node (node (lf 1368103) (lf 7896026214343152943150) (lf 1368103) (lf 1368103)) (node (lf 14966988943) (lf 9932570644) (lf 14966988943) (lf 14966988943)) (lf 2023657) (lf 117660831318102))) (node (node (node (lf 4765048839) (lf 7379454319987958022172) (lf 4765048839) (lf 4765048839)) (node (lf 130853629116558) (lf 112157703012428) (lf 130853629116558) (lf 130853629116558)) (lf 1728667) (lf 3211591)) (node (node (lf 11745353871) (lf 810734801861902366) (lf 11745353871) (lf 11745353871)) (node (lf 2056347) (lf 1130494776941264932) (lf 2056347) (lf 2056347)) (lf 15906676901) (lf 109964249595920)) (node (node (lf 1269907) (lf 963862685677174824) (lf 1269907) (lf 1269907)) (node (lf 110514274869385) (lf 114358336749576) (lf 110514274869385) (lf 110514274869385)) (lf 130307833036972) (lf 878300895061114926)) (node (node (lf 8486322021408760414342) (lf 963865986225324078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388905489) (lf 135249997512726) (lf 44535388905489) (lf 44535388905489)) (lf 115457101795695841518534718) (lf 918820090991050768))) (node (node (node (lf 110512261111941) (lf 810733700471226396) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 117655261151318) (lf 64325255864357) (lf 64325255864357)) (lf 14832730268) (lf 3539291)) (node (node (lf 14161207443) (lf 963857189192777758) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 1130538757541249062) (lf 614467) (lf 614467)) (lf 15638257863) (lf 85767544659996)) (node (node (lf 10551960982613777399830) (lf 7379508371979579588652) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758980235) (lf 6051207673089068548108) (lf 13758980235) (lf 13758980235)) (lf 1657386792527921232) (lf 107214464319540)) (node (node (lf 128104447402149) (lf 918833285667848244) (lf 128104447402149) (lf 128104447402149)) (node (lf 1089988771729391762) (lf 7305793448880598712356) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3408145) (lf 92365419511824)))) (node (node (node (node (lf 1597579) (lf 100063880069136) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 918834387058524214) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 16509747256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 95118293049483) (lf 85770229252124) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 1130531058946473992) (lf 65424767508503) (lf 65424767508503)) (lf 1990887) (lf 3408241)) (node (node (lf 47832447049751) (lf 7895990182247599030312) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026932878448541828) (lf 1130531062973005892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108608430249) (lf 783718705078321192)) (node (node (lf 95119098552453) (lf 963864885774172204) (lf 95119098552453) (lf 95119098552453)) (node (lf 8117504253868195217548) (lf 114358739402766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826975031351) (lf 117653516222531))) (node (node (node (lf 11074117765) (lf 8456405008) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 109957605916744) (lf 61026049777679) (lf 61026049777679)) (node (lf 778267) (lf 891820483057057848) (lf 778267) (lf 778267)) (lf 3277113)) (node (node (lf 25840603766799) (lf 774706003769131038) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 1130531059751780372) (lf 3825655849) (lf 3825655849)) (lf 7315693637) (lf 3539325)) (node (node (lf 3825393673) (lf 900812291967615016) (lf 3825393673) (lf 3825393673)) (node (lf 57729259987013) (lf 78074452492296) (lf 57729259987013) (lf 57729259987013)) (lf 62129722662989) (lf 810742501865848876)) (node (node (lf 88859811120685952352403462) (lf 918829987132964910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845511) (lf 134150351650836) (lf 16040845511) (lf 16040845511)) (lf 1040507) (lf 7516979267))) (node (node (node (lf 13355786375) (lf 756690507761254428) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 112158642667596) (lf 12282405043) (lf 12282405043)) (lf 1810525) (lf 3342663)) (node (node (lf 44531361898505) (lf 900806793335734302) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107765) (lf 1130511269615927332) (lf 8389107765) (lf 8389107765)) (lf 1892455) (lf 6442999824)) (node (node (lf 10478164980977407000588) (lf 92367299018792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574823) (lf 107214061436974)) (node (node (lf 22542605918217) (lf 95665834033198) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 8560036937906308562980) (lf 62128917192777) (lf 62128917192777)) (lf 3219847) (lf 85770228695056))) (node (node (node (lf 900812293645844612) (lf 7379517370382741323804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337364) (lf 117656200806486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523604055) (lf 3473761)) (node (node (lf 5704491029) (lf 86869740879902) (lf 5704491029) (lf 5704491029)) (node (lf 1663171) (lf 16846028880) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 107212853706780)) (node (node (lf 999886538786652302) (lf 7379517379178834346028) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679437) (lf 738667308461096972) (lf 1679437) (lf 1679437)) (lf 16443662547) (lf 100066497658934)) (node (node (lf 127554691580068) (lf 98962489638964) (lf 127554691580068) (lf 127554691580068)) (node (lf 7852433429) (lf 9076870031144286797860) (lf 7852433429) (lf 7852433429)) (lf 3375389) (lf 94564442800144))))))
set_option maxRecDepth 524288 in
private def p21091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8660c6821883ab062c0ea41d38316074a0dac189036906ce0c481b2836306240d841d18316074218cc2fb06310c7e17d831e8a6b170c29a433785fa0cda135c18f04d506be0c481ae82ff05540bf4c5d85ca317218dc2fb06350c5e17d83169933019c64c4cb78a0232da643c06b190d328e17d8ca29adb0e5418d4d6b859e0ada191c4e505ea34541914d6982d202d26b1c5ef0c9534d61a68d629a5b02140614d1180623442653c52d0aa106f627281bd194e33da694c4d51a59189632386248cab079469a461f888a10520dec18705ea187c32a81bd1a520ca26b3c037198135961b983a29ac700c421c8c7f1a2132660c582b319313586229841e9a230bcc25c8d109ab30bd46ac457f86f215421fbc57f08ba03dc1fb4d5f81e61172338c4e30ce10c4617983109abb061c0de4d35830e139c69a46ab852616820ecc06703160acc0ec46718d2e1aac338410982ce04226adc0cf0045356620483289aaf12dc67b43c18782117265bc2fd00d2104c19b469988f632da1e7c6b10d310f2e1e5844d079d355601d807e8bdf1abc2f74d53806e01fa6a8c17b0261353e01d807a8c831b0c32082cc9a9b148c2584d4b891a0c9a6a4c29b1a4932160c58c849a8f00dc03d4d458b560aea69fc0851a7d34c602b8d309a8716ac20d431d85f60c726a0c03700f134fe68f80c31a7b17cc32c4d3b88a6113420a4d39806a01e269bc03500f534d614d81bc9a67114c20a4d2d85f601046964d319a3e346c277c18709dd34be25084a30045103617a82a7081a349468dcd1b0cb934b61cd831a9a5705ec0994ce1890a1172157c2af05b11a1e35886870921075e0c581d689df13bc6704d29880a0a4c09a4d27842e0b62692c18709e206f2691c1671a4300f405a4d1f85ea13b420383289a3b00540854d1b8cf2188a68cc4a50ad1345e25a85149a2b1454662868e9a27059c0854ccb85e6130c1fd8310864b0bd4192441d85fa0d5c665441b8836112c20e457d8afa13642584d1187fa0c4262dc2fb18b5343e01e816719c91036276840d065134360be8cee9a17016c03f4cbb830a32ea684c0391a0f017c03f45f38d4e17ca682c00d001204ba681c009026134060a885bf08f60bc42e98c4f02ed33fe242832d082932160358c84826f121c20c4133826e00540994cfd831200fc0d7455986e60f222abc559092a155a67dc5bd08de02641c78549044e33e635d862d8d4618b267bc4e50a2933d6105824699e70acc0ff4cf1810e02b2677c0ef026133b624984950ad1316626a839b0ab1066612385bf18b100ae0c2802b043e0662675c0ef021d30c604380d8985b30bc618856b18591b360c581d98a060762363c6cd0c8b0b3432486448d5b0aac363863d8d5a18f2674c2fb09ba0c7a673c233047208440574ce5810e02ba671c18d0422008a670c29d0379337e00b84b099bb13c4193c2f5064d336e17a80570651336612f82d899af01140854cd5831613fc2584cd380b2022a333ccc50ccd33461078250999f2c5c13a8ac0999b1ae4336c6ad0cd931562de8c54999700ec18e4583896217042c1845c999311942e2430f85e60c3a663c2f5064533163578654998706140cc45c78b7a171a660c05b00f517162de85c4997f16f416f85c68aff17042bf4cbd85e612e41a5830e8aff15fc22e4cbb84ea12ec017819a887312e41a685148117083c04580d8816b03bc08540b38166002c05a43ff82a20ba408c8176871f0b8c2a485ca87170e2c21c838e822311bc2a18c54821b053c1ff81608107043400681108103020c00480808bbf011418c45dd800e177c2ee4cb98822117265bc48b0baa32d6303867a8bfb1ab42fe4cb389a207dc2944cb18116092c06c46718b42123c28a4005800a00043384caf84ce0b62656c25f056d32a60bd8ca901b132ae022810e9953006c0984ca78d5e1a3a0b7c15302dd18fe0778134881f1a6c31f43af85f60c7c1f5831c87530ea41d7840f08b9329630b869099471374023831a8c3b05ec097801b01b1185e35886168bcb179430e408f82b2023a338c4b90a2a31fc18846518d3619c2305c6510c1530f627084e3187932860cf802299370ecc64d4c9f88e6119c4d24c8f991e182a64ec55b04a917ae30585eb0cf6122a64dc3b104a9326628181d6992f062c0ec4c9581ea04ba649c0ef025d324606b8254991f1b0c33d4c8d81ae322e1078254991332042454c87831614140ec45ed8d4e17b2326c6b10c99321628281d69907180433e462b8d6e18aa640c6b50cf9194636186b28c37194433c861a8cdf1934358866e8c7318e4356860298ff1934358869098fb14b42a946c18d8215d263dc6390d5a1ae263cc20f04a531de2f486bc98eb024429b8c6e8d831b04361869c8d4331942a286bb0aea179e2f386a098cb0b846324c738c0e1aca638c18d031e0b62637c20f046931762de8c5c98db179c2fc80e68c031adc3004c6b833a08c2634c2ff06021172629cc530aed319e2a2822698cb11cc2a285ca98c7097c630c20f05b1317e0a7847302c1317623985c898b7136418e46858d5e187a2edc5db0d0a124262cc5d50d9218d635186348c631b0c3184c5781de008a62ac5750b96314e34f86b58d6e1ad2628c6c30c15313e36586138d06184a303c6c30d8117a62f48606989b053c04a816301ce17de30086b70bed) (ReplayFast.packedGroup 6 0x17be26881b08bcb00cc26385ef04ea194c2f2819a8bdf0ff418843f780722eba1d3c03900f50e860eb81d50366318c0d8435f8d8e174219dc4dd0361031601c81ae8187121420a40c1807201e2042c3a1088e0e9a02ac24f009f13fc64b404d849e1ac2014c0551ab1000e5cb802900ba2f9c06281f91a722e0c01480c5009e0d7c1ad833917ce1924001805d03f213e40ea823b1a7201340428b7702862dfa042c051010a00b4061833b0be6102432c8324809b01442f7804d1a7a0c92001c64917ce00a406281f900ba34e427c81d50476013c1af83391932014432783f719de05c400180c10be600b432c8d1f170d0fde1fb8b7f02922dd21fbc051010a00b406183f70be60ff432c8d1f1765193e0288b811a7e2fea324c0c5009e0d6c5f245ef88122f121fbc08507062dea062c0c500a22f9c190804f06720d8c01d83f717062fa42728327198a1a3c5cc8beb09aa123e1cd831e87ef2fa40628321009e0d8c1fb802909fe2f9c0628051009e0ce42728327198a1a3c32d867300760bec02e818b00f2076c5cc8cf70cf2123c2598b9517c22fac5f784070a5a168425882bd0b2620521fbc32107950efe2b78bec818f140c0ea40c5818a2f92026cbc51702013469640c5818a031a076c2170961031e014805d1a8231345f040c5809e01dc014805d06ae2b8c0ed82fd03162f9c0628b8317d22f8c06380ed17e2138c69a8d231755031e5cd8bed1756138469a40c583b6141417e8be7018a0eec1df80ed018e2b9c5728bf5176216ec6b483f6818f031c5f18bf109c610e4348864d0d2e348c5be40ed8a0a0acc0ec8135049a055c07a85b10b820b62063c0ed175a138c5f840c583162e6c3278be717ba325c09a81330476095400d817102fa083c1e6837301622f8c324864b0bde000e063800301892f760ed82b301da2eb427084e317fd2eb669a8baa81db03b45f9464f97622fd222dc45108b60f220c3c49d0aa103b60a48bac813b31fc2874029972e2f6c5ee8be7009e0ce43278ae319ba195c0c3805105ea016c6928b83013a2df40b8808519de04c45d580ed00512f765ed8be7009e193c5f2835b00be0d5c69c8be917c62df42738be90d2e1934348851708712f2602f8078978f0e0465e4baf80b601e25ccc4b50ae2143a41bc4d5063d1956217883680a7014c32a46498c921a5c5ba464f809e0ce40ed807503fe0d6c5ed8be517c2193c6338bc3052604d40778c4c972b2fc42d98bee970b139419384b91a292dee0618d6306190cee5e38bc516ee014404283830676030a027c04f15c72f0c0a18be095c312dc28a4697805a2fe22fac5f50d2d1ade244817e8d4f07e4040464f8536319a310c26101f114660fc805d00f9145e35b8be0891b146424685168be3017c353437786ee023a2f6cae115c61172276c29b053a2f22027c04f01010306028809d0182326427c81d50476031c2f885f30c9a1964193848d09da2fec5c38383061d03060288b7b17ba17b404280c1067717c42f9864d0cb2352c187404f809e07e466081db00b6003409a829302620cec353803500762f9c5f28c67172a2e0c2f688230912156219dc05b009e1a9c660803b0d5e2f9a027c04f01010276028862119b9013e5cb833b17ce016c660803b006a076c006813102e204d4149804f006e02743278b8381ba2df2327c1db00b60a4c027805117d2139419386218cb217cc060808516f917b65bd838317b902760128bfd17062fdc5d780dd010a0e0c5fc864f0bda027407f88248677016c35481fe809f2e645c280dd010a013c19d8bfd06962fda027c3370d52137c5ef804f1aba18842f980c0970b2e141a58b809953144c25c80310d2219341884b9b81de3434011837b0799144e25c851297332e6c1a58b9897bf2f7c1a58bdc98cf3374632cd1b09812fe61c18cbc86770d0c19d8bf8805300a42ee4bb182922ec2626c14917551b0e225845307911ade5f481e517b51ac627f81d48d5f0d241a08bf68d47110c35146a98a0a0cda353c4f7066d1a8e22383c8821b119c08643f798d20fda088c5bd02211a862de86a08d370b84626468d85c633ea345c04719d11876030861c8d130184654468385c6319a340c2fb1ad919e61a28d568afb0bec2be440d80ae103233bc0571a910e3e2de838e82c3053c0b0417382a205ca0bcc15102f117362de85cc832f06140cb419b830a066a0b1c14f02c505960a7816482bb053c0ae415f829e057a185c2f306150c36179830c82ef05440bb417582a205d20dfc187037d0ca617a83288377061c0dd45d18b7e17422ebc5bf0bad174e2df85d28b9f16fc2e746758b7a31922e4c5bd0b910cae17a832a8b9716f42e545d58b7e1752324c34d1a21182632486088ccb1a0c34046478d0619922f1c6470bc517d632385f48bc319e42f0465d8cf21972331c6a30cc5189e35186268bf31a8c2fc45d98d6e1762166c6b70599198635b86608c871b0c32146738d361aa2334c6a70cd10fc635883f0800f1abc00344c98d1a1322248c68b092119ae3448490888319dc22046438ce611022ecc67508810fc633583f0859b190c16640078bb2001a2f0c5e1000d178e2f180069adf12942a94d2580b634e2260c0571a4900ae260802a99bb015c66e4cbb83d632ea2efc2fb0bbd32ce27c8cb29963018c65840f982ae03e22c4c5c10b11)) (q (ReplayFast.packedGroup 6 0x16541484c6d98da1842732c96f1bfa21ba723c0d31c8d398e29b85c69cc309643204e5f85da05e26adc0d51ab539760ab826118c1396e23982e51ca6058272cc3af06d138e60688e389caf041c1634e55973a34f46004e03817e0bb47014e5398ee3172728c62d0c0937ce1158df29c9f019c0ea4e4d88ee1172725c105020e008a29ac5350961392616782810461391e06680229c8b149c2f74e438a4216542dd4e41836e32b271fc5270b75367e146828b1b3e0b622e4c58b0b9211ac5354e3d84120b62169c2cf05a603b271dc2cf051538e606580229c6f28a408d88da9c63162c7184e3588d6172a719c2630b1138c62e385c90a8a11ac4ca4e2f85160a3402181b09c5b1d343a884b09c571ef43e084b09c53162c2e48c5d08d6223a713c3790a69389613080229c473184638826309610a8612082a102e5370e17184731b8637f2710c47502dd387e048816e9c3b070c06882569c37094c70d825481db31c407682d89c37018c0eb4e19833a080270bc26305b1385623787949c2702fc0bc428f9bf20a3a708c2d918e2084c2584e0f928e36f442d4e0d80ba0742705c9511226382623585450b95381e68d898d0a8a172c2358a4c86eb084c1ba4e0587d60212078c04301e1380e24081789c0318046de4d6587d635926ffc0ab0469314e2a183dd18a6346e2a18d1a9bfb11cc6bc46758cea11cc63b8d789be337c42e54dfb896237d40e682b69bf30b3c11b4df7851206441124df58b4a16a42584df382ce0a226f8c46b14dd37be0ce82069bdb12141e64d85813236125fcc32d08351a661778bf8867f16fc34c4311867e0c42327c3610a31131e263864e970b0cfc5c24cbd85de32f25efc2dd17bd2dd60f28b749aa301846a843f185f20fc26f5c2e108e1378e2418de297670bac5d9416385ca058a6d3c05f1b4d196601986589b5b13ec6d641bb80ae06ea674c46b19d137a602d8cee9bb312246ec4db789ae36da19dc04706751aa603586a89bcf0bc462886070906378c0bb8599022610626f2c16f0d0235da6c9c46307b2122a238c4711b25378e17885d297fb0b9423986010d6a05845fe8c5c9bc311ac07f82e502c1377e0e082b4976711fc5d94ddd88da35e26edc48318a2181c0bb829f0ba536f62388dbc9bb3035c0bf4dd784c22fea6eac12b0d6d10fe30385d50ba210fc15186408c3705e430d80e89ba7120408d81769ba311f42df848b0d3219ec2ad8c51191602dc0bc4dcf996a174a6e6c2cf033a08ca5fdc25304aa021c5fd4dcb97ba0a2a6e4c19d17ba31320b1c47302c5371e1ee80e69b8b058c6e1c6090d7e172a6e0c0630d9931ee0228c7a9b7f17ac0bc4dbd812e058a6ddc593096136e6144810519c536de01f822f03690c4627284b919ee009c348868f0c9a3314188804b884a012a6d3c3591b4d36d6267841c8c7f016c31f4db387d615626d8c0590791330e01984c71985337e00c8cde9b5f154405485528fab040407f87d4891f1354020848e9b5b14b42b44c899912172a6d5c03f09ae08bc0d84da9806e042a6d3c03500f9369624181789b4711cc17285ca8ca701ac3294da1899614a218dc4d500760d7418d4bf389062fca6c4c0431b1132961fd872889c73294271404b80960ca26cfc15702a6010c0854d9d8a5a33526cdc15302aa060a271c4e30a2934be0d3823086370e4c18d415982ae05646974d998c4619741954d97853a248a6cac56b0a21364e04d81629b23121c2d5812b0831363e2e1853308b936362338bde9b17048c09480228bb311ec2df814f08ce17626c4c2871ae5361e10a82549b0b01c40754d8388ce35e26c0c4671af235fe641848a858f029c0b7422988a6113420c422584520b1c1124d7d8c0e31441788d1f02f2156c6bdc0b707a135862428d6107a134062cc81131a0135e6170809502c535de1b983a49aeb134c2a984a50b2d35ce26d81b49ae3121419a83d09adb35640fe4d6983820aea6b1c1c11abb35ac1294d5989a206d26abc6310481352e28181d29a93082c3464d3f87ea03e269ec06303a134b62b18d1f85e2120c2ea4d1186f6023a5fec0fb17f9059617081650b1e182435f8d1081e303c40874d19893e346268dc46f0b95327605b8c9c8c6f184c31b4d158416089a688c54908de17321c7c46f071d34360e1802299f7072c15a4ce985be163c2e44bf58d8215d421d8bf50d3d32f62b185d498f7135418e46478c8e0e1a13fc2df04fe172262dc6870cad315e11884d7036531360ce828a97ff0ccc2584bfd8b160a325fdc06300452fe62b186c097ef02fc5c9411187ba0442360c6c10ba92fd6330838c97e70bc42e98c4f02f12f7e07e816084ff31ec13f4bdd859e08ca5e2c54911452ece2cf85d288d3096c320416585b611a404d810302c9191e32386bc97631aec5d6c66307192e6e1188b99842615425cac4a50aa12e1e02181ae9703044c2cc82b896ff0704128461b8bf218422f8c35b0be1131601984c50c36332a5bdc06118ad06ee27881ba96ef03c4135405580c60152026c06300992dd6273843895cf0b642c0c58104d52b9602184db050e06ca40ac4dd008e0c72340c04518b50f060208680877b0ef41e046b182ce33c2262c27709891966263830e898b13140cd437586ea14d2329c50503a9193e019833f0336329467b464984be0ae22f9c4430831) (q (ReplayFast.packedGroup 6 0x39ce0ce82e51ce63134144858b01f6317463b8c5e9ce711cc17282cf1b9a31ac29b8e729c1f383c755c5b91899383e0ce8b5d859e31ac0b385b905212d3e749877f80b604ba3aec0cd033a07f40ff81811d3e0674293851d0a4616e403d8c4d1b9238ec0098019002e098c6358eab015d0336066825f056e0ad43bf85a90ebe1d7412f81551ce237d23bfc0cd04be0ad415b815f0efe16a24a3caf915da078c54a45a984be39bc2d485ab0b4a16cc1468cef0306337c0a98e708eff097c15a8155030204ac738825f056e16642d9828b1c1e06246fa40cd82be3b3c3bf80cd1d9a03345a78ebc852b022c6188234819b1dfc06680170032055414a893500e22d345a881dd03ca2d2c5ac81a9145e28cc2b1814916ba2d0468c84f3050239c425842958302034c14a40cd819a1dfe49089b906bf01c415f8b50819b06040aa80cd052a1e043bf893500e22d445a68b3f03ba079411f8b4b16b22d740d484f31a3212c40a48e7105022d0214acb4f0b7a216c4ae894712c2053c1728563052a2d445ce807301be24f41f58c14852b3b8414a8b4d00e6037c49e83eb18090a5614a835e9dc3052c59f40cd830205ec06689351dbb01c45a88c0d82862d12066c0cd03722d346008bcb03de0a7c60385b71819033617380b70e5e1cb442d895d12c23b141728563019a3b7407d8c5f0bfe181c31885d104920a741538bcc9dbb0a4414681a71c493b3e7708edb00b63b3c49089b9119a0afc08c8bcc9d9f3af47668ecf1db93b961968ee3890a0f1a770cedb00b63a6a76fc1b91dbb0afc6004edb9a8234e403c81a705123b6616782309d3f067401b80351d3d37d612f8df49daf016403c8ed580160362769cecd13713b4630986cb1bc53b3e0dc8ecc823f12041788bb3023e39da766ca2f11b628cc765c2ed1d5d3af6490895d126a22b44b082e71d5d383e3e587b50df60bbc23f8ebc928f0b940ad8e0f18ee251a764c28105b13b1e1f180e8969f01c45a7435f85ce0a7411e835e9d8b216c1728e2912a21af42f48de09d870ae428181d500c61ada760c1d11a7a3afe03386b69beb39bc6fa4ebd8ba62ff43624ea7834e041c1444b4f83720afc5a746c1814a1b02706c05b026936be01a8230984b035c12845d78b32175a0afcc250f921f140af8daf1c1a0b5c7484e0d9b36318a6d7c8ff13b60bb47064c1f80c2022a0afc15f12be28c415f8c1e98b7069c1198daf0461307e0af8c2511fe28c41748ea7150e313c642895f1506083c3e387c318263af470d8c1b09be140c27c855d183e305c2cf859b0a1a142c62d8cc69d7b28c475dc55b1d73347c36586131d31313e107825118f202dc2ad8c4f1b493ace0d48dca9d4f28c417489db1c1b2a1c61eceaf150530d602d805902fd30960aa815f0f921f1461a8e9112be01c40aa825f1ce21f243e289db150e39bc6fa8a8305720adc2b1812703aa13fc5838c2516b9031e12f8b5115f2309415a82b900ba031a612c25f02aa049c0908c24986b057c4af87c90f8a28c403882bf186a083c5a88af91cba30f412a825109fe34be02e81d6987b083c0688e391a7234ba61ace0d16a130966a08e6882bf1f243e2815f11fe2a1c1788a831d5e276c1078c6b033a30d46128eb8986b067410782331b3607fc63c85230a3a14b47598c298b82388a612c20f18d600d40ce805d03061b060b3809f1c4a0a220afc7c90f8a05547428181033a1f243e2815f03fa081c27c85230b72313471d82911b96098c1308c6b007a3acc2588bfb0a9a325c00980ae82bf06043e487c51d4e28c454382eb1506060444f819d043609b44ed8563032e149c2dc8a491c760a446e583e318d603ec29b85750d82024434f84370c02057a0cbc1db03fe321c02e804f1d6a30a461a8bed187a131c25d8c25032e00ec30b807b0d220ce428a4e8584be313473785931d093ae610385b9189a0a441318261007a3acc5fd4ea7841e31ac01a8eb90a4e07e4753807a9d73083c635819d046605540ff81c51d722fec6eb8e5d1cde39c42e084b09d7314b46dd8eb7816a376275ac05d0d993ace0ce85230a3a16e4258852d1b95013e02e804e9d63351c1484eaf8ac6384c627cc4f1a3d3a1673884b11bea072415b4e0d9d0a38346004ead88fe32f2755c54d09613aa66828bae9d4f03441284ea5814a08c2751c5ab1d4304ac15c42ab82320aaa74fcc6b1d3b0b3c1444e9b80b21ada74cc48307fd3a5e36184169d2b352c64381d100ce106a748c25f1cde318c2e08e909d27098407782889d0b3a145184df382a637cc16c4e9184be318c2e18dfa8c5f02540a7862f0442064414482590c823a3e53685ff1bb918be31785e91bba29b26ddce671b760a426fccdf905113a362ca81a50521389e1b983a51aca205221ec2171c4d0a8662880bf054210f40bc4e8b83460a22744c1a305213a1e0c8828a9d0b257c0dc89da9d07248405f88ac9d0322fc47e867510a139fe5178675110139f610a82d89cf70cb41e54dd7859e375a73ccde31cef313c0bb4b819bc62e040bb4e75831e38924a3c95d1a36251a64ecd1f193a3692739c0911b89387e22f8e1e9ce3170c10982d89cdf06a42ca828a85430544628863105421902709c4831c2510fe21f824280fb016403e4e6d92de19d44374e6b8a8a082c1114e2181563882734c2d90512069c6714e678352) (ReplayFast.packedGroup 6 0x1c44af461583fe081c02e8c968a7b305460d856f182d10fe71e80bc844f135c63e4007800e21bc063822686570694145422790ce227c44e854505c6082c4508e0f05de158c11382470c6618d435a86c9047b3a442e542278ac616f4171820b016e009430382211d5a22046ea8896804b1514314869d004908861778631087d042e030812e817b0b84145828d032203ec3604007844e001c06380bd04be0a2c146819101f6042c4d28dbb05c21f0a085c2e50306317c2ff86050c0e18b4085809504160882085c9a3134e0bbc2b18ead0ba218544ce40bd844e001c05e820b021628c4173820d0b7e2a1a106c09505c2053c31780fb02ba17fc30286410c5a096474382208217082c04a82e1029e16f46fe85ff0c0a18b41108683032228bc14582e71cc102f60638227134a327c4d18183134e39a400380bd05220a2c130810b001200dc0fe820709f2325a05ec0c7130a0b9400381a31cda096413082811bea158c4c282e705ca16f43a6874b0e9e1d440a785ff0c12181c32086bf1d5a174410685cb0b36167429e8e470d0e265432b80ff172202f411e832b176a321c5dc4e6d8ac60b9c063828d17fa1b147568cbd0ba2267423c8599021602d407984189cd326147608edf122537d669e89948f87082c360ce6902b918562cc8ea0844f031c1134541890e05fa12ec2bf00e20532113c9db1cda276206ec2ef0ac6091a05dc3e301d5001e6fa858b018e001c44f886711421b0444e82e304160bbc2a285c70d661aec318862d0bce091c012c68301ba15d2003cdf51d02082c7428a8715060bbc2b18007048e18c474740079d0a2a1c6fa8a8305de16fc0c18e81041602dc05e80bb0d6e1f1c3e1809505c2053c136862f14da3a0c05a8ddd03b600942ff86050c8218b41138221084a15040cd8a790c2a3754003825d14613a167428e809d2310dc2ea4e858b16394a741c95f14da01c435b80ff1bba044c30185fd029a109415f8a791baa28c2740c58b018e269462e86bd0bd239fe6f08994854331441508e13146539e62f486ca9c1f39cc6f98e0f1cf22284765889c9cf3082c04a8dfd0bfe1814628862d1c261a0c5424e778d6615142e34c3d950e30f447f4e73934e22fc76589a29b8b2e7c70981b71b89394e7298dfc9cd339441104df58b16031c6fa4e659cfe2612719c1eb180d383e74088fe9beb276c4378e531cc937ce17682ef1201371631b82409b77269404a889e9b7319842fc838d01ce0dbc6bd4d4b841e08ca5fac3dd05de158c5fa4d3d88da03fc0b04d2180b201741284d1d81b62d4262dcc1d07f630420f8c07103e1313e5d78e9b00f131360d38dae9853350401b8d1c974b13fc2b44ba19da23a625cfc48305e2097c15b8b730b32044c73c46c1913a158c43745a985ca36f21afc55b1a3d065e1728c5e82bf0fcc2d185931c6503e617884831cee347a063c35f0316031c107815f01f2067463581c30466060c36080ab0932129c2a840f982be031c1af818b03062e840a98197018e057c0c1835f190a083c5cf815301f2075c70d80190aca16a25cfc1a91cce059c11845a99852335207cc18b041e12842b385030b52322c6ad8261020a397422a844f01f210540994b5d850e16ea0afc0c706be2d740c0815f1ce61bec1078c6b033a08cc0e2818b01ae322c2968dbb1a4237625aec0c706be2e840aa818b041e2d7412a8b9f032f3a4463181970e5d2e7e27f81d700ce37625aec0d7018d16a624e849318b50d7e5ae835f033a07fc707818286bf031c5ae820f04a216a45d28b9f12c20d7c5194b9f973e01c45a882bf11b630961788c4e974b016476d45a984be0adc2d48b72973f22b449a82e9189d2dce12f82b496bb031c5a3c20f18492cee04582d883a70b942398dc4832f01c454a40cd9c8e1ada063c15f019a031c0ce819703a6097c0e38c4d0512162c0c181531d4e059c0b4810518d608e416a8ce30a6e16cc3af871318d21e9c15c80bf08f211ac08981750c1617120e9c19d03a6081c755819d03a6081c5ae818283a706740c5805d1d3e325c25081830d8231ac1678db8832f057c0638e73019a06040cb8e730302062c0aa86fb1d09065e0ce8197040e13e459d8c96832f22840fc819683a315446734197833a086c437826d032e158c44e40c7819a062c0638ba10306054c0e8825f1ce2074c27c8d3d03a9038659f8b7301c22e7a0e9c0c7019a060c0a98ba103a2097c738818b03a61d7c4908e551be60b645d28cb10ebe097c753865303aa13fc5a341d38306054c5d081d104be39c40c581d31a7b00645d2c0671bea0ae20e9c1831742074412f8ea702a6194c0ea84a109fe074c72a8df305b232c45a3cce3020a05bc3aec443088e0f420e9c8ad12ba3b2c4b041d1836e074c6a581d11a7a13e4033875d124226e44668071057e04645a3475d974a1d7405f835f11b5395654a8af903de2c025d2c9351d062e4c72a829f1749031e06680c709f2075459dc0631d7d05f659f8b3b01ba2d5a063c0cd1d82097c76180cd1742057c760865300ce05ec0be812103aa128427f825f030205540638e69034e0a2c0388ec49d7b0dcc1e84e6999c60b645aac45907a1031e12f815504da2d6454a80c716aa39a416c8ce3034e01145a58b5303d6131a5d0c05d1db51d7659f8e5503de2e82066c0cd033a07fc707875d0305)))) (q (q (ReplayFast.packedGroup 6 0x97414b84d70aa50a5e2a2828b05c62c143e1862d0d76389c703425d851a03ec0038a2f150a23f40be8e99023217ec30986cb1766378c53b859902be09744ae829705310a8e0af81208533083414581a51c550a5e28e85ba812702f406d82e3000e16f40c080c70b2a164c2d985b905461acc35d86bf0bf218b42f3817d0a8a024c142828301c6156c63e85730aea306461d8bbd17d60f8c65d81eb0976138a071c2d1059e063c00380c704aa094c05b80630542325414b8207038a01b4071809102de110c23a82410aae10f425842979c3612742a98c1902862f4a049c15304da1724106855316062c145c78c19187630cc16c80930412088c0f584bb0336186420782c3052e0a64322417d945e2a1415288fc81b7001c0c080c70ea21d3445f89851346269c08c8e990c1a184c35a86cb1a3e2ecc2ad899d02be036c090891302fa0afc5a88ea91799048609082cf04c209546ad81071d1104860a986c9041a0a341458105034a356c25881c504ad036e2ad858b0b72265423585c50a6e150c2b6898d185a0fac2188988817b001c06385e901b6060c0908dbb113e10fc2ad825f02aa083417087c90f8a3a8c2ce8a8714f20a3405e847f01f60b2c0ae86c19cf2175221fc00701b6097c0c18155041a048444f87c90f8a17a4063843f0b3b097c2ca85931bf508362e18d26824304842ad818301b6097c2f48007018e3a8c106828d0516010c2ce889d0a8a37146fa8b8b0d822d6a2cec0950cea2ff405e8a8514ee1b14165853b88fe1752090c5e90306055406d825f000e031c29d828d05160624021843f0df6048221fc28d0516010c04a843f05aa2aa467882548a77036c12f81831d4617a4106c58b1ca6223c212889681db092c15a40db8bd2036c44f8183018e36ec51887c90f8a05540038a870b7e0bac0768511041a082462f86f902aa035c6ec85650ace14ec2ce84b08df328c4433895e8a231f243e280070b2a164c1afc5650ace12c2076ca31000e2a1c17585bf113e03b41068209192103b63e48155000e16542c980d704aa095c74182cf05aa03b206dc0c7000e39940c185e917e60d7c28886f90df622742a28da902aa035c6ec85650ace14ec2ce8c7d09622e3c5d1826302be036c146863f16b5167674681a50a4603bc71d82071c1a344401b8d8a8a77306c62f84b11a463a32288c55b018e399400380951bfa394c6e186750bfe12f429d87c10f761efc3de8a850c0e0bac6ab8bb30ba2076c53b859b0b3a057c34386911bb215942b3851109623a3429180b5007a2e321afc007018e162c2ca85930b662ffc7298c7d0a8a1bec60c8c3b053a0d7c6044bf3800e031c7328bf31b0e1be437d889d0a8a36a470e80d71bb2327c12a8135059e03bc1464da990b60afc60c8e0f0d81361e00380c71cca02546fe86750bfe1f043de8a850c0e2ecc53b8c9f1aaf2574433c867057e2e225f9c2e3000e162c2ca85931c52394c35988a10df6181c5d98897090e035c12a825704120b54169868d0a0a3af44434641893a154a1afc56519a90a96303835f0b7e0ba40a88c510c0e369415280b70c82082412a4867987a2fca2f4c0c7134a355c0c180c71346001c433825f0bd20a34093c28b00863ada090c0d71bb2361c09381210045355e06389a50306031c4d1898510ce001c2f489a71c2e355c718826304c215942b38e2d1d1a06942918da9040d38c65fe828b0d8a06945d9899d02be15942b38e2c9aaf1d343a88d569c2f031c4c2800710ce268c2f4891302fa0afc5a88df51c1f0b3c6fbc0d71bb2075c03382509beb0a341458043189d37c612b8de59b0e072c0114dc5816a377a6b2c1c1173d355e6ab86c51766267464fc0d7193e09540d18e3a9aaf180473f45e985ca38c44ca86bd0bd234f2076c1c501d9327e06b8dd91b0e362a152c2eb0906378c152817698bf170470b4c3d807a00fc1484c1b859e0854056803d1d152ffe5418e531139075e0eb825497e733c40568013042a361c0ebc25109fe075a5c5c07110b505f6038891281c305f407080db01be2e2a3cac4751cad1d3e6a08d3902dd1d2e1fa845c8d93041c74545cd890a3af22e4c09102ce37da1e6c52700f5009623a8e271aca37941454007800e060401242a39c621722150c0991b8d091e1e683cb06f22ffa121c7950f2e008a120c15318d211d43cb4025818e1d2c3a78df304820b8c012825f048624045428a6f0a8a11ac2e586b30d76314431685cd1cd6162c7434243804a0b8c1058df3183623f447685450ac611ac12186b30b9500960128ed2848337cc61e4025841637cc171802512022a1415085450d6637c2012c2e30b7a082c12088fd0a8a158c11080250d66091c2e58635086e1b2465e424182a202fc7098bf30c1a18441668635054609023a7c0c70e96276c46689dd13b20b8c2a2874f04be2e044e586b31c691d3e4ec80c70e96276c2a282e30e9e23344ee8e991371306e05f8dc49703120c1788b808caf0e3c67c8656970331443038b80982b0a2426d828c9723166420f486f9a22008a3e1c28b05b206441048222848737cc2de86070c6208842e882431da61664720474f8c1a1ad42e5846b1395173617180bf0416384c0bc8173150a10dc089854516e617340db8d570d651d2e739896e8d830a2c26b8e2e8caf02642a482248c67183c2fe814c8c5f) (ReplayFast.packedGroup 6 0x25c427417588fa17ac0ba400b8016002406c4c8f88ca119c230889298fb062c0fe4c758c0237aa62acc8f02ed30f601c807c980f30f46008c0703de2d3261ecc3d16b207945a84c3d83ce078c60b4c2d80c2018c5b94c2398e2389416c47058e161c141c7871698370e3c3f84a5188ca118c2308a509813114c1e84bff96a2051c5db4825885e2092238c09b0a8e11c25cfc155173e05fa5c5cce9107102f605e8e36855f32c4157401d803a2e2c2584bf380b23b5403d4bb389ae06d25d1c067192d2e7e15882d882172e340854b79833e3a92158c2b116f12e7601a8ce4971b006c00a80d89717337c00f80d897130f0c1dc836296f303d42c2c58504d52d3e05f861a8ae70bbc709424981fa092210ec2db043a09dc13785728c6718cc0bb4a57808608c24d1c12b1bb126362cb89898b460fcc20a45838a02160a1ebc3d701d52576307863d05550b3617482f114650aae12d82bd05550a6624984d70c2909c624282991bd9088e35a85c70c560b3413882228f8b067c3e2489d834207fa437c2310a5a219e26b8550803b007400b80d888d30b9c23443c585ca0f123e2c0a90461161e2c383f504d51f0e13382b68f7f070461247bd838231e21e6c3cd03f909a62e0826905b11eee00d800d015d103e6288607081d09fe2c7846b020209fa13ec2bd04f91e0616f8d1a8e9b058463b8ce88e5f06240c581fe8df30ee435b46c9833e02a411c46ad806a02ba341c4930ad1164e08e85928c73099415c45e983fe17a4102415d8c720572322c4f7096111c668a8e5108e118be29382048c53070431486130d96378c68f85990ab63572314c2f1090609640bb80b7022617ee2fd8b7e8c3333a453745fb859e377a2f4c0391ae517260e08d6b1ad205ec5bf459385d6167c3568bb28ae7191435f85c689c70b040c984e28ab30ab41284535807e13440d9451198a2181c5c082cf081d141e107833b0d8a183420742498202223a122c24905960912271cb51018a2f8222fc4cd0b2d10fe2398bde82c30b74236810302c10cee17284730c021ad419d440f85e232721e2c5a918ee346a19dc16318ea172a161c20f1bed0a96006801500f10a8e01f803d05110a865c48d1d17390a661e8832d07d90a5e29783d085070a34021828a815b007c00880ac84c3120c178817684bb0bc46ed425985e23692126c0db00720a22120cd051981089e1f58487065a035c2ac41cf842a02841bb41ad865a05f62428e96817b047408c88f48127134c2a94025820e06b41484007817a024c012818111fe1f243e2800702a6097c106859d150e0a345cf8107020a059c0e580231ab6038e10a8d10818f06340c58252804b001c05e81530126097c1068181018e038c146828b020e04140b38189039e09040be824d044e15141718153160a00943e18cf91c0d093600380c7117e269c5cf8d5b03960934437417d818e001c120825f05160624106817d0a8a0964011821518be367c6fd84d7160909660e58cfb00c2095a120c25f09321c4c3e58d651c5d07b66ad8df0839f062412f8007018e1f0454288fd173e072c0e08d41004625742f78e551cf905f600380c70ea222fc4d38d5b1bca2e7a071c25f0b2a164c2d9855305720adc0c581cd038216747168e2b00221cbc2a28baf00e22d6a049c0bd0302024c51888ff01c605f400387c90f8a2a1c74c86130d96347c5d9855b054629e20beca3111fe04644af862f057e2d445e683f7169d038e04980bd030214440038a3111fe2a0c06389a50f921f142ca85930b6616e45438e990c22184c2fc86cb176629e424280e309620ccc283841b082a073c1fa812e81c7054c003820d087a0a14141853701c5048617185450d0633e42e340df83da2d4206dc289182a06c2049c007017a060406380db012604842ad817d0a8a09040c782cf04c6098406f8259020e059c12e801909321c4c3c08c9518fa04645e9425d9ab609446888d0c84b3156c0be8545000e0a44746819104b231441af87130f963a643c0425985c618a435982251c3e172a06fc0c7017a060400380db012604842ad817d0482098416882cf031e1514171815301be03ec083816902ce096435d85e70aea0f4c12e83c518d2356a12ec25103ae01740704259800e031c2e58e0b08d628844768a6f057e01c408c82a50bf6053206fc5450ab60b8c148833b01be05bc22f847518aa155c1ee8c39177a308c2008a4c81bf06442ad8091187a36ac11281b10c56126434f8d5b0aea09440eb8ba300ba037c5ad424182a60a34145816902ce089c14b417d945e2a1475c88fc824302f404980db05c6001c0c080c704ba063c16782d104c6098412a8253016e018c64a817d0a8a096470d8241020e05a40b3812108d6172c35d85f90542033c6ad824305f60bfc24c84a70aa60e92090c7a7024109062a2800704aa02dc17180c705223a340c881a304821aec14c42418bf218b41508225012205bc221844708ea09042ab85348533381c2e5847508d605bc3d38bfa84b3124c24e850309f2154c61d8c33186e30645e9856f053e28cc46d813f05e2120c30d417d859e09541298063192a09640c782e30b7a1f045178a8511fa05f417881511d320464359860d071e0b3452b84750f2a375c0b78b79050208745e1425d817a024c06d82e3000e06040a980c7041a0a34145816902ce)) (q (ReplayFast.packedGroup 6 0x12c4325856d09be1a1459785db19aa13ec5798b330b361302280c4f5000a0e74029813d070215c44a444f5800a0e7458285c310cd13be27285710a2512de2e1855087ef1c9c592404b809604f60028afe8097012c1c0838300a62aa46d58b048097012c002839d00a61c9c20e893700860c842e185c10312051c09e8366828f11642278db100f104f62688b2480972ae40028321083a014c16881890096136c2688c1515820d8c3d0404b8642170c2e0844f08aa012c20a8ac3080e1cac49d8e070961012e09e840900962abc2788c99156504f619085c30b82113c22a813d082e32645598147196a2afc32e869516e9051e2e185c109ea12c439485b507f62b0209ec72b127612c427a8362809717042028409155e32645598057064e319c32e82930d2a16c45ba84f5157d001620e8053104e253c272800515ca012c21c8d350d1e33140148aaf027a2b0c64c8cdd156504f62728ae0809700140298ae51576012c09e8acc809700140298ae515760fdc0a38a98800b253c272882709de0c8420e84b7000a14543478cc500522b34280891b00962a62280c41d00a6140449c4005929e209c18884e5083a00141fd8aa5123610e4569868f198a00a2002c94f104e107427280051709253e41384ef06421074029844f08aa2c7c5638b3107f624e41b4891b082e2b3c204894e958f13bc58f8827064210740298ae5157e0ff449c836900722b1a54fca9f02962c4a413c4ef104e3952563cb13175e050c567482789de209c51e891b159d28f60a18b12904f209c51e8ac7166f079457c4ac782862bba51ec8270072014c5d78ac703ca2b2a48dc03900a62eba413c05d0072014c03c47a1928224e42c789248a030fdc1b444ef904e13bc227832108aa166420a84d100a6170c2e081890a3612c457d84070f420ff41fd8ab715ca2c22277c8270a02134402985c30b82062428d84b115f601b458585b509de32645848947194913be0a584ee904f1404413805309a2385c036841d05aa32cc1298947128624fc2b1891a904f014c2688e170a020c8420e844f08aa16dc59b8415080e24ec03888268a03014c2808361187a113c190805309a2385c5aa45018a0228f42db8aa6947b2a9454c84d1064210742e185c1089e11540c48599082a0fec2038a3d0f422c9628d84b08a03014c5728a8d02922a5a20ecb250a020ce440a841c873b014c22c8449073e36ac1ce4b258672014c0404b1d963a0d2419e8b24963b2c6c1a08b1c8a030ce46658d090a01332e6658b2106720d5440a8b1e8a972c84580452b8a5615ac2a5450199960ce42804d0980a63422665c34d1995345e029807e9997014c590834f153e0ce46844b21831213443224027804e2f1a583c5c30b820bf46dd4ae1880e331a56ac5c10a060acc2d84a9d86a22a72029c58300a62a52322c5c30b820bf4322458382962be2280c815153113f625a8d94881b2bbc5658b0f081a2c62277c1411595139e2cf8b1915ee0a6c56a441d883a2a641a38b1a883b0cf41a78a9a85af0d3457d4287868a2c3a029c2d700a60a1c19c881506150c6e1a6835116390c2e1a2834d16350b5e0fd8b00850f017c0298339074d014e0fd8b0109fa07d40ed868515da2be4273805315920c6c348864d05ae2c2c14e84ef09822bf41438afb09ba1072143c001007234d46658ab716120a1c67542d78d0a2be418d86910c9a014c5648cc50b86116416b844f0892062466e8afd05fa140465b8583097a0d6426b84db15f62bfc582830b16110c6e0c4831a89fb07d40fd81db03121a3c5808aed15f20c6e27e8b0b09ce2b8458485c316ea2bec2468d170afa2c1427d831b160e15bc57f44fd89ce123428a8d1709722c1457d84bd06362bfc698856f15fa13f458344bd8b8617040c482fb09ba12c2185c4bd07f60e0418544b7897212dc5904e1d87b2150c6444833906621242a488309067151c2a288329c3713cc27f82009c2f13cc2944559859e1562709c563067d383e1f280bf1c15383617185451911382e23e84651b7d043630086b5021a317266dc05b1aa532d62788cda947711f42458cb51bc520ae0c982c117c10f5651d882b07aa20c251dc3e107b628ea6ebc1e917d5367e23d8d9e90470f7c1f28822851f0674147459384b6164a131c26306be375a703c51b06c51b1e2df820b0d8e32f26c6c2dd1b19038e06780e2887b159421e41bd80ae06f26e8c2f11ba12fee0638bfa9afb120c6be4c8988ca3222134c15704d113362668eb29beb16ac20a4df1886610bc49c4c118d020a22602c46508ce1bfa457c47b08fa22ba213c427085a1e820efcb5703be3012601cb531806078c6084de5889e0f226edc47b08fa1fca6e7cc77071d37163008163012208d41678bfc9b8702fc72f4c09890a105a225c44b1811315662a848a9b7714142584da997021aca6d2c2f1067d1fd621787f4904b10cc4124d9f9b9e122a6c3cc871baa1aa2699cd3307a1359600d800d01610f1e2278459078d3576167825f1c35355e09784169a4f119423087ae9947118c230882c9837306c3f145df99460c5c2ef84d9052134760b48c691c9528e62178a38912b10bc44a4d0d885e10a45334cfb885e29d2442c46708c611844424cf981ae060a678c42f0fd5337e73a828d051606247254c9f88ea0e7264ec1d9082931f60c48c7c9923) (q (ReplayFast.packedGroup 6 0xb8423840b58942129c2b483df076a160c05884b707a6156c24c8021003200442a884770a0211ec245867b0cfa181c30086b50b9e1664061866302aa1be463480b5026a0b4434285c901b6192c67485da8cc702c41e986628a0314043e8458387be0f4c05883890ab60ed42c185b5030210bc3d98da50e1d1a563d585430f211a1600282d50465160e1e983eb0b061e2c3c6878f05aa001423d8e0d0e8a02ac11846838f72380c3b144bf8f561d6436e83930f5d122617f82fb08ea02ac1cf43df8ab6129c2508569016212241c484bf0f1e0f7c38482f10d05122617e82ff0912035c1e44683867e11943c640ad894e126417d80ad0aa60212331c4b708f60cfc24582c505e219f436886e91c021c2a2b6c56d0cc513be27786e28adb0f642b6411d823a1df408d87068cc71e641ed86e28c971bfc0b0877687c31bbc03f876287bf0f7c37183e10f150f7e1f283df0dad0f561ea83d91045191e3728d830ea917be63a867c8bb71d9c3a08deb0de116d623284630f35166e6418d8c8b07054c23a8c68896f119c23186f488470bb45a74243821e05ba058c0b10f920b7c25b41b38a6e0e92058c6e10f8206cc3a884a70932008400c8011003e154c3e484230a8a090c0588099171d108e21186fb08ea1f040d987510932129c17f82fb0aa61f241d2854508461bec2c18167177906ce37084b704da108c37d81530f821264010801109561f2c3e481810e263b2c3af820f081e1acc68d8797015608c400281b305b21efc135434b85fa008400c83010696355a2c1c7a7020212da2b8c25f051915b61f286d88a971ad4674453988f611f438c453187b6122a072c0b701c9144e0fd81b28a0301fc38044ef8e2a02fc3b044dd89ba1e642a4875289bb150c2a28746897b1b3c03f86e4884701fc3e4438980220ce400c807b0711047608c811d0e210e2617d82fd0712109c2db80c30845109e1a38355069e310a1d7c33d068a2d9a1c4c2fd075e0e2419e834d0b722db21d7c2fd07120cf45b7838907f60eba211c4270f6a108c3d340c385fa0c0406144738f261edc2a187b8875f10cc3d3438985f60bf45b1834516ce16dc5b4840708660bf418080c30f690e1623e82e918a90d2e17e83011be901fe1c282fd05f60e2403f834b075e11cc1a48351188607ec0fc8c3f0d5e303c2dc85b7188a311c13b829d097a0f7c25b44bd8ee632b43c1447385fa309a1d7c38505f60d0419e8c2086970d2c17e82fb08e501fe1c283390032004403f8389070a0bf417d83af08e710b45b1834116c910b61a4833d16d50ebe1c4838506970d3c1a5438987120ebc3d343f787ee065a20ecdcf1bd50ebe1e98389075e19f430086dd1bfa1d2435a8da30a6e14c21d7c473073a122a1c4c385085a0e221c9c2ed1c1d0e161c284ee87131d3425b438587121374239838509160e4c1cec47b0f650e161c283af073a0bec33e86010d6a058c6d180910a6e38121c2c389083a19f430086b502c60e146d1441d89ba11cc245847b0f9e0f1437343af89ba11cc28083890cfa0ebc3c8438989ba144c1ce83eb097a0e2423985010cfa180420e4501891611ec3ce438988e6140437185a9012e181430086630cfa0e2421d848a897b008400c8011003e12f412145318c0211cc5ef8dc50ed5144e26e82fb1841140617284731c3a346c2a1843b0c8d13d636e8dbd0f21137626e839c89df12dc3a687a689bb0f4c25fc2fb05fa0d8c1b280190022149c03c44bd894e128424c84ab0dc20f1471544b78dc2001c3b7441d9bc21e421cec7890dae0e741f2878a873b1e24239839d091611ec3c743f798ee368a1d7c6010d6a065c2008c5c873b19f4300819701fe1e1a1c9c3fb07fa396a1a5c2fd05f60d4c1a38c40813b1a5c1a5809c870314b42988254865f040407e88588643249c07f8854862f0b8c2a284650b950bd61c984d3062d009e29686830aa10016013800515fd079e2d38414800b0014023814789ba0eba09ecb3715d9014e57e84071615009e0138a9507a60c840028053008e051a013c06d07a6001425e81e70a96009c1b5813c804f13cc01341e780da0f4c00284bd0a1204f4197836a827b2054002402787a60f1a002c2f516422c0417a81e716420014036813d083a15c457d80270c9a1a4472a848c83cf2c140f3813d00a636ac57d83831551079e002806d05ea2c8409e83d306da04f41e9839d083a014c49b82f5164200140c48b01160a079c26b8b0715d90016002805307022a6c01c8079027a0f4c22c844f1b610e0654a832180a600e45e442f5800a2bf209ecaff027a160c54a413d800a2bf401c805f06b2345a018c2d51936194a002c13d15f600141ce832100a6170c22c85c1089e06241fb803109a213cc25880110bde12dc2b483c9009a035c58283810f3a30943854031960200141fb832108b2113c1e48053009a2bb4018805303ce0bd454a43f7864200141e3430f88b2379217ac0590181012e02e8d4080632bec002839d083a014c2e185c1031213d401884d100960e041fb89368097012c0028149162100c627a804b006200141ce841d00a60bd426d830f09ca12fc596840112aa25142a18ca8897f2f1c63f84ee861f2cac59883810802251217ac4f5097e012c0188005073a0bd420e80530b8617040c4850116560e044a587270e46253418789490a72) (ReplayFast.packedGroup 6 0x113c22a81b3050e341c20b428785a200ec15a85c10b62124c18e41b38a1216ec22a844f083200ec0d98509000a170c168868101260a2418c8d07050e0c2c153839505f50c2e48489171222241c2cf83208207014c05a80050a1207fc09e81030b660b5c0b2c94305a20ad4499844f08aa1064273893a82070b4402980b5056a001428481ff027a0a2c08189330f422c5c57a829b15a5040e00280530a1207fc09e82d506160c6c02f8da7076208c41298d5307a60014168828b089209ec0b7892d126224bc48389190712215205ac0050a1207fc09e82d119b60a2405a810304f62494493830b196e0592081ccdb089202d400282d105120b5422c85c10b2e134c1198d0b006a0a9c1d2816f120e243c486890b10a60c140818aba876b050c56243898ac61a820f0c1eb03c22bba1a1cb2904ee2c3a0b2c2d1056e001414585cf06860fec58b8af502ca2ce21a1c2d1056e2c34578816516450bfe553800515222a5c1688a93056e05960ee8d9680a70bfc0b285c10686117c02984cf16120e8454a8afb07f60d3c4f540538b82170c1c48053094614a2029c0110b82170c1c485b70686117c22784550c8a12c420a84f90742014c4a389288713004463e83888743001457c8adb04ee2c2213dc00504f62b745748279156109ee667827704f62ae2153c00515b62aa410f8b0482cb0bfc353816505a20a9c2db82b6854f16dc02d844f08aa3304006800f026a10543228523010105962db82d10572059414fc4f903f234ba0b2c455089e10642f882d5000a0a9c11885c308b211241d08059010201ec0ed8037007605941f683a50a46154a0b2c44908b205bc00282d105120ae41cf8b1d02ca103414f84ed15ad0a7e1da829b053e2bda0b2c9e310fe25fc50b8a1902ca28721dacaaf0bca2b321d0c44f02fe0a9c22483a102de060a1d0c03700f6005401b8343021d0e2628e8d4c86870014168832f8b720a2a153c44f08aa00d428c807b00be016c02c817f082e16dc153816703050a9e00282a7065e2b2c5628275155d0cbe0a18af886430014575827515850a9e00282d105120ad41908b1915de2b2c20582a713c90c860a18149155d0bfe54f82ff1626330401b8149157d0bfe51e8ace85fb0d5454e42fb96022bfc1a18afc8367001416a82311a521a1205ac03b1a1502c601b8cea815b004411a8233010e328204ec3331ac101fe19783208043004426b8d9c803f0034681401d885e266a00cc4b9013900460088019030212f200cc011097a006400886d10dc602b4058848907a61b9c17886e508ca374470986d4803302c400886d908c615b436880ad0032007c00e80d91ba21b9a00ec0b100221b64231856d0dc602b405a8c8b0daa0bb470986e680230e2403f80ad016a0044645818308ea02ac24483b709e900461c4807f016a129c250849905fa008400c801105fe12ac00e83d10eba0f2c24283d307d604c403d81b30e2a13bc3db878b023601cc59e41b3816206cc38c876507261f420d9c0b1036610a43ad41b3816214e405682ff05f611c434c80ab03650e2603f818300fe02c42b68539016a129c250849905fe12ac0a983a1003a09c42da848b0cf619f462886070d6a0ed41f0838907be10842e2858b016201fc0a983a107be008400c8131094e12642a884a1015a372c6e480c108e607545b944738942006425582fb192e16c461d858307f6300a210c0b1084211ca1f0c2df19d21a542e5438981620e243b943a1815a02d425384a10932008400c80110956083c63c85510d0a08cc16c83a10f7a3734135407f815a060403f80b5191a0f8203fc6fd00fe1f321f0c0b107ca301428081b107c111c6058853907ca11c4374871908ce06c2238c0b105da02fc0bc8c510cf60f942458eaf08ce1c021e3c07101d10e263ab8779069711ec65e430187ca06c61778e12823b11ec29840ad823a02b41e980b1036201fc37686fd1c1a11ec38041b1897a02d417e82ff0dfe1d5423385550d3611e46bd411d815a047405883890b9104760588181023a10bc1ef411d8162060405683ed0022349c1e382fd05f604747228369002212640da81b108e2054c1e980b5095e006400f81f50a72095c129848b076e0b3c33d867d1a3a0d2c1468c510d6a162c3828cc90c9504760588471015a0fb425384990aa60f4c17e802100320c0433186470a4e07fc0e0812f181204745e94663803200440ed80791832375c5ad464b8fa21ee428bc2f11ba507a65f48b5903d2305a26ec51709ba077471946478e3a1ccc4578e0d0e6d176e17786c68aab119c03f8d7f0c8d02b62aa84a709320bfc17d80ad0aa6327a2aac4a7093215542ed8471185d176e2b680b0878f02d417e83c7071202c42ed85c987a60fac3a2878d0b921e3a2edc4a70932154c2388b048b9f001456f83fb15d1172623d8e0d0f15160e39d872b0b3e1c820efc1df17cd13d66cd8c6905aa001411844dd9802078460b44bf88f6173a25bc2eb067d11c626e87cd0eaa151c3cd43df897e1c3a1dac7170d061b921cec5511a95036e2a18574816b160c1ef8389016a036c1f586f281b702d41ef838900fe0fac3c640b58b060f7c1e980b10ab612dc05a80db073a122c33d867d0c0e180427a82c50baa1eca1cec39d0161036e2c180b1096e0f7c1e9855b0dfa1bd4380847b067e0b1470e86fe8187))))) (q (q (q (ReplayFast.packedGroup 6 0x2d641987fb1002150c401402b9b3600aa035c45108ae1052022c04516922f640a28ba8808b01145a1813f1781011609d813916c100ae067802b18c231c41078045046606a401f8262808b033c1078c5f005631c40838e5d045e0a4426981a70156028c054839b0732153415a816503c2348403580b509e6386c1b38cd109ba07940f48044834f041c067822f0522134c0158c61041e39742a8849d0a5a35740b28c4d0b7237ba067c02b18c631841078c6b0462069c12882d3019e075a153c007105109461078231005631bc26b8c5f18e20a1c645806318f1041e107802b020e39240f7cd9b05b101ae032806b04a1011602288a883d3109c21683af16c5041e015803d1cba344a06fc1e9020e07ac06f4107969607bc5f0404592862504283885680570b4416a85c3000a0004145828900561a1411884d302ce123c2dc8551074a0e641af402b85a20014144828b0b860b542e081070056095412885950089041e16880050516162c14485c30b72024c2ca82a7074a0e540838105076a062c1b643b585aa0ed411b8250876b170c2e082d5008a08dc12a43a5800a170c2e081ff0e5e0714018439581f60e546148e54872b245472d8852871307fc1b6c4dd0e350d7e614836c8027004c00480ae868712141968db282fb05f41e581130ab603e2182c30518910c8e1fa812308310c8600d801505e90c7623e8dc286370cb46044021841e0944637802104610c66107809f019e3442188ca2f085e288a116c22d05b10c2e3618cfe85ff021c01e80108163127412f849f092602c217ece0b058a322217dc313014e0e7a008c01116f5098e008826285eb004466f42d780223842169c0111ce90ad60088c2283db00440f6429b80221672143c01106bd091e0088246819b004406642378022356a101c0111c8d07960088e3883c30044711419b80220b4a0b2c01117f502d60088d9c816300446fd40538022362a024c01119c501160088cd48063004425840238022008a017c0390a2500ae01e86b0805305ec5f94001800202c405a80530a12076c72a805d1aa9000605880b50316000458384d900a614242dd80b1016a062c0008b0709b20014168828b09aa1aa4018844f08aa32dc01489f313ea16ac6438dd91a9623444bb8de705c61acc4f58e0913e100a665b818b160e1364035827b008a00a40158ad304ee2b2a015c143028201ec54b4029800a0ed456e4001802202c401880b50316014c28480050b8611642e0844f0892115400085ed09ca00ac01781650a0612c42be84b304f633dc022868f198a00a41948ac5009201440ec82b301de2ab471c8c9282cb001456e85bb0d020524558402f816a000422a8459000a113c22485ed0056014c05880310a120b440178599082a27b460885ba805f004405a800108aa1164002844f089217b401580530062062c2e185c115d6140c25884b3064500ae0028405080e10245758ad5158900060088053016a02c4018818b000a170c2e0844f05a2115425d800109b21a04258828909be140c28a84150d22185c015892513ea27b40cd81c9005e278c2cf8ac28057004402984bb016a00c42e085c3031602c400084d909621a04281802b02ca101c1914165961e09d455e402b86422c62000c01100a602d4058818b0a12170c2e0800109aa12c428185ba8003014c25d80b5006214240158b15164e2cd42728cf704ee1a443478617198a16ec0cd802900022b44194840515a900ae00282d10516014c25d80b5016200c40b2834304f6139467b80450d221a3c30b8cc5005600a40f08aab15960426077810883c309dc0a58ad303c22a920b2c00505a20a2c01881650d0a25da0b2c03113e615144f840b1806202d402980b1027a12ec0b28b0d163607ac2728cf70d221a3c30b8cc5197600a40a58abb159a2a6401b81e180ce01ea0b2caf903d613140b281e106222bf20f0c4bb0b82113c22a8a9b154a131c67b826d0d22193430b86591986165c26985b3154210545538549080e291a0b2c05d03d617946a38ab6827b001456d40b1800a2b6c57c8011016a1aa4018818b00a6142400285c3089e11540f580b1040e32143298941128636442d588a90b76379c2ce86b3124a33a449c40b180a607ac05a818b160e1aa40188509027a2bec584859503d6179422784550b6610640588ab6827b162c26285bb196e050c566403180a60b5c02980b5068a2bf41a8835500622bfc03583b11a9e2a8a018c18b160e135403583550062353c550403186a20d5454a8aff09c2017401881db09fa1a441e784b50a6e0fb41bf852b1a6e0a9a05ac0530a12001416a82d1027a02d4101816505fa079414381e106aa2a44552834d1532136434082f507820a245468aa1151608dc13a821f120d0a1e1aa8a9683cb0d5454941e1800a0b442c5828b0a12080c09e8355152209dc1a282ff153632dc15a8a8f0536248a0b2c0530a12001405a8203027a0b440b2828b0f422c5c0a58aa482cb014c2848005016a080c09e894305a216cc15b893305d6162c0b2893e83671514582416592862504029893d08ca059418b8cc9121614dc342416588f61acc35e86070cca17542b7848a8207040c0f08adc820700140f581e515ad02d60298509000a0b4409e81ff016a040c0d981650b660a2c1d08924836700ec16880b5056a001428481ff027a) (ReplayFast.packedGroup 6 0x4fa004c0150012043a228c55b089511360528016819303242af85f50a290a1e2d48c83050d110624b8d6e83cb07942ba43d798e633a217ec2fd07ad10b6232848b19020e3a213c31d0c1633a2210c47d0bd60c72206c5c1195d0bce17985e287af0bcc24843cd85e61a1a1ddc2f30cd50bf617985e083e70bcc2ee41f180e63b1a0dcc07307ad02ee03980ba82c70b8c70440f581ea29e417e8181026a225c0038a070e9a298a07ac16307760bf409a8181037200ac0f981b90056083c0aa81f1113621e423d82df01ae376464480f50a6e1a1416c41f1867619f420641b9837210bc4c9416387760bf409a8163030207c2147c2df1c3907c60f881f387ca282444c874d14c907c623281f11136282c2cd840c83e311ec245867d0c0207cc0d881f083e728246c6889883e321b46c689b08373109c23d889b0cea29fa0b1c44d030211941e68421081a19ec33e867f0c0e180435a8bfd0c4e058c0cb8c5d1b46097c04880fb0b1614dc1478df9032207c40dc89d7123e26dc03884b7057e15ac0f941b98696256c0dc8a2c83e3274c515895903730afc0dc81f0881b1194245847b081910862328421084e19d423d8a7e884326844b681b1133d0f36232886d11360bbc7098898871302ac63742fd85fa0f3453d42fd879a366c0c1813508422a0447d847d08ca29fc1f2839b0916268433d867f041e31442fc83ff145a0bf44ad807101d203ac05b8091191631bc118802104cf099c11642fd841e0f9423e8b7f005602dc50582fd05be150c1c48a5488430f3409a8a8111f6275c1c98a7e881b10bc53443cd826a10341e68a79000e23d45038a771d962744107840f0d6633a453143cd881a060c09a83cd041e3434210840f0cf61142210c20f08f623dc22883e50cfa1ad421082df0056234a210cd1b0712238a1e6c3cd08ca10b4228867b18a21084220845188ca11ec245844d885e0f94532444188f619ec33e8c5117021ad42b982cf04be274c4d883e505be0e2468d89c0885b232c18088f6884315cc74c89b6881b04d4206800711ea281c53b8ecb13a210b43148420885b281c4ce895700e2138a210ca29026602f415e8bcc881b04d423d83bb081a1194210842d026a11ec213442d88f6267c1f2848b0cf6314474c85111305108623d83cd081a1084213c39b085e2992210c96d1d96267a206c8bd073623da1e6c8f913aa3b2c53e43bb885e299a09ac655108103d607a8cd10ab2019c09a43af8d9602dc309825885f317bc6c942f782e2060a179c2f7079a0bca17bc2f3075e119c217840d0c122f7c17b82f105d61c341dd876907521dea17bc2f3086610bc3c282f307760ebc179846705f20bdc2ec867d08f6122c1e986c5074110361d782f308ce053c17c82f70b7e11ec22043e18b4e168c01142f38f4a0ebc17982f908da03fc36f80070eda0584301866d0806163c3e343c1865a0dcc1f58ee2876f181c1d043af876e1f1c3d283c10eda0edc1d743c188d604041e043cf890e00c40bf43b7876e10bc37b43b7876e0f3a1efc3d3045308a46f643a1865a17542e9855b0b320e82050c0a1014e005a1e8c33518110f3e21787ac876f0edc1e6c42f0f610f0617982f90b1e33a46668402877710a4217879e876f10bc1db846505ee0be42de847b091619ec321815103021c321dbc7a907ca1b6a1dac3f50246041431043af800e1b7a1d4c25f1d450e8669d8ee48723150c6d142ff82ce295c08742a7800e211214dca6f150e22843a68a10852f0e446af8caa850f11bc08e424785ca322211ec47b08fa23ca11bc4630239080e15389ee83df05245a041e58d3a1a7c30386b504790786296829683a7134c2978022801f003c17f40b1801e02c2056c00f015900460078010834f003c14d4199801e0a1a0c6c00f048d033600780cc8317003c11b4103801e080a029c00f03c900c600780528047003c01840178046003e08181db0316003c00b81e100f2251a081c1a702050626177819882070624081818d046614dc0f78735075202440e981810dd507be3818735031a062408183a9012208cc29b81ef03a61baa0f7c103031a1ce41d4809101561cb4369872507420f6c08e81ef0cf6103c38f43a9831a0624118810281bb082c06e43a588f60e6a1d0c4651c290e6e1f28e0c872b044c5c841c38386035412b43899bfe14dc6444375840a00e40ff436d855a0b621b3c2651a7d0d7e2d2826705710cbe30e841686470cb46a14263889a098a116c00504590bee23a82fa86430af42c94221806e2eba084c487064500360068320807b00f4084402f89a200ba10fc54d06e9087610f821c83db16fc11040c7818e07b2123c485048d0a6626582988617132c26642ab85d20aaa0cdc2d5033509fe23d869884c7114c1dd841484a30b746de423f865a0c2a117c547175907be18e80bf18d907a62b180f8836711f41ff418f847e2fb209cc2e31c39040e0c781e10952126c2a9813902061cbc0f481b30e6904e6254849b0aa612b422f81ef074204e458241ef87421cfa0c7c18f03120cbc0f081030e5e1cd40f484a90936154c0d9c1b30e61040e0c5818902062c020f4c18b03120e220f0c18d031e07ba0d4c3a91a65069e0c5800f002e06241e6872e828b0bac4ae8e98827f096c13f413b99820aea09cc7750a8a1dc2083c19f03f9033e04c809710d5)) (q (ReplayFast.packedGroup 6 0x60c0bd810502d616ac26f409f8112002404f85b70a3a06ac242811d03063af40bf81091b0e041c256426381c206ae05481aa813f002404f41ab814602961e78182813f027c0c1408980120294291808903f606ac5ce823f973608e20d5c0a5011207ec28e85230b7200240008d9b0306121c6ea817f0252359c03d8291006a11dc2ac82390afe11720c3c58708b9022600483ed014a148c28e80890b6e0f540c1817b090e042420c83f30206008c0cf8213015f08c46878044811300040708d9b0306004c2438dd5192e07f40ce819f0ab202bc0448e4c814b0024052416b990e1b3420d40a5830611dc052817b020a016403d8035033e126c1188615059e3a8a082c17b02aa0004103819f093102962438dd502fe04a404f807b006a067c11c86150532061a04fc48702fe37546f78207040a068464381d90b25004619684850021023e109801706fa023a010c021046a019e0f08550802308fc14b83cb0d86169c6c7856880131214004815f02a6027c0558e210f2a04147248e6f1ce20f840118333094e0b6410880490666121424d801100b6019c1a18ebd09e63864258409f83020024528802b0356029404f81671cce0c7c0b583d307da0cb414685ab0b6616dc1f082f506d20de402c82710ab610bc18e89b504c60464464428d865a06040048a5100560a1467f8bf907ea112c089844d0ab604b42178263863a146407c88c882d7059c0528e67063e05ac04f8181090a057c015815304c616cc2db828d07c20bd41688379066a11741e48363082201641ea804484c70a1411f800104c50a166188061066a106a131c485031a098c0ab84f5079106ae0c0800902be054c14281ab07da0c647248e6f1ce215441f084b516ba08e218cc32d1cce05bc2228cff063616ac2db8d05175e39620d5c009050a0604242815f0056054c0d581051c9239bc738855107c2008c2818333093604b469d810b079106ae0c0802b02de0a5c1ea808103550a5e222832d063633fc35185ab021506ae0b781810056054c070859b035616ac30e80448357112426f81ab02150a160ce8c6b04723a741428e3a835732b4616859c813b2e34005810e804308d426b823080130084055818102a6002404e81ab041e31bc2b38269881a134a04ec5ab02a61214710847507820274000839f024a0bfc60f81a8835716ac6768d190b2e047427985ba823b34642b484d30a0d00260108e21015600240c08c93013a04742b3820f18de0bfc13484d2823b00840c08e2102a60024649811d013b3884055815300120dcc24284750782087c000839f052e055c22e8d7705fe0fcc2a784d301160f8404e411d99da34645bb8e71174a15a41f084f317f2351c6038205072503560e5812d1a89008601083e507b613ba010c11d0a9616ac06a8bf907da008206ac12d035500862d5820f004203540d58d6905722fe4132808105fe01120d5c20f02a6103418c8125002e0bfc226816f046211240d5836d033231e2010c20f02a610345bf8c8b19a200840e58167089a34e409280448a970474528820f0302152c23e848b0cf6314420783ff085e289a2a5c153041e161c52883190a7211ec2a5848b0ab619ec6458c790c0e03542d183ed19361694604458788aa161c16c45a59a0a04bc0088c9507ea0b6467f85990b66174c13d82eb119d168e06a8485041e054c2d182d9192a161c20b832d190a0ef4251816900f601122d1c4591dca00022a5c47b067e12dc162831111b2387446e408f802e113404744db8b76136c2c9411d83020474217854a8ab30fcc2c38e710045152e4e6823d139e26fc14789ae88df0f842c28e70884f01ec02d846e872710bc1c9411d830204741f283db14ba239c527842713f5047652881810842294418e85590a7204740d8867d11ae152c48144f98ca613e47278d428b3b0494024836c8b37029400580e08b2726342dd44a18b7214742c98e710941164e2c3841508320cd464a4589990e16dc27c8ba308350c7611e848b0cf6314418e88f3036223ba2c1c3e507b62522086c2e5021a1b122bec36300760daa2b6c157031515ae09681250955156647388c7060223aa13fc3e504fd1556291889c8aa727dc501828710ed14c6298883e8a7310bc47945318fc220643a6884c8a5f20fc41d81b11011055e0ab874a8a57137c20c8d7707e6134a28cca27070a23ca28ac42f11dd12ae25580a3002d144e3ea87d901fa204a283c21304690e7e1cf8e208a0708d411c8043009114060308c9289fb11f46df4393923a22ac4aa839312a50e7e23a80ab06e60e7a27ac335089913be2178a4e89db010c0b744e78fd633a43f344e3885e20f226fc4450be51366217883e89a7153c2a68022895712ac00b44cd885e20ea1d1c46508c220f21cfc39f18f60e8a146c5b305190a160a98595050a39c42a844c7800a3b2224cc10307ea1262262c44507ea090a25eccab006e0da225ac51b0a42008a258cc071be112be219842f148912b6094817b006212ae02483768953114c77244a788aa1052251c20f16f1128624880228937169c199841a89330ef4604449187e61622247c44b181112266888016889b027c226447188c211c223cc4851812340420a43af875e0e82239c46108c62382238c46314a511be02f841a88db0cb41b4445f80920b6209fc2310472132c5cc4015857a) (q (ReplayFast.packedGroup 6 0x68419680210b5e0adc6b5826509110086242808f0046084c01040d3827e07fa032cd6b057609ec660405d804e013c02e81c9038e07d40fc821f092e33b41388d370472074c2d585ba80bb0fb4013804f00ba068401c808f031a01942d7813a811f16b43e14065804e12141f685690a5a14cc109823507920cd469b405d83fe16dc6b582bb063208c2013c26307da013c02e8065196616dc09f831903ee009c11440658002013c02e81c70392029410381a1033e366c2ce8315081a0b640118265011e060a02ec04f03fa08140cf85b7056e35ac15d8265063204b4244404f814a013c5c6805d00c632c414a8c310116325c6cd8c6b093e09ac116405d814a013c5c6805d00b2334c618808b1b3631ac002810b030d01760fe8205033a0684052804f090a002c2db8d9b00ba106c20a806103cd01765c6806502060a52027c0d302fe321c02781f503f23ad402e8615092608fc03b8159090a0f2c3ae82711ac211640d4423f80ba087e11f807a82ff034c0bf80a500ea01dc6cd801106c207fc0d0819d03ce33fc18d82b11ce20f820bfc48507da034c052817f0d86090420b417f81a60cd41c9807a81a7034c0bf8589043d05fe31780d3814a0fb424280d3190e116c35186c30796363c5d240d3890a07f410281a1033a16dc6cd84a0815f212c1ec8834814b029406985ab1d460b3c132817b17f203341f683d5033e09ec057410386f208b2069c28d014a05ec0c0848702aa034c1c9810319ca0fd41188417000a05fa146c2d5014a05ec0c0848702aa034c1c9810307ea105c0bfc477077902960c0848702fe37540948393014a121c0bf8129024601246ea815506f609c40138d190d0a08cc0ce828c8727067c1c98589192e081c249823f806a08fa1c9c19f03fa00f401a8523047d022e0458c3104610df620d84151a0a13121bccb9504d50d9e0e58cd086470c6409684ed0b390c7e20d848f0b32156c25f42919a820304148431d82f60c72020c68b008220dc673431d8016187460f806119b20a546188c5684f7067c6d741878b0e0c7206cc4d304f5023624280d9011602340c3431d890a10641e8858516750c660968298861715ac1854315859e084c15c85ad00450c3e23c845101f10c2e15d82b904ca071c25542d781520b5a0fbc2bb057207dc5ee42f5885e294a16bc0a301560292168cb9f0b0e1052161c525063d0a666ea8183052f11340b38281824a0d9a0f7c48507960f2469d837903dd09ee02480ac83df13ec2b441e787ea01242c341e382160c6a0efcc0307f60ff40ef8ae518b62d7c0f18c0a83bf2d045db81e3176907662e084d30d090756222844303cd043608683a083a3115c2ac41bd93460b0a044c06300b2081201ec19f03fd0026004803d030501fe1078c5718dd01e60028206807b01e406b8079090e05fc6ea820f02aa00ac2c38c8b0ab600240448c8f065a0d0c67f80210b662e7c01e827b061e0f4c03f81bd085e154a0dec87d13fa0f1450a407f93d212dc509407980f200240c1407980120224647848700fe02dc0e8832d01a62624023806d1a72030403c82310076084c25a836307d608fc24981d509ba06f2023c32d008e0fac1b5817b0b6e2fe2023c32d02aa07ec6048bf9088a11542db849906d2011c02041bd8b06076407485f90cfe122c23d894d12ce0f1442f407f8012060c0e881df054a00241428e9501120d0c1968485067205fc0948d411a4a0304118823f1d3a12cc29084dd00fe2ee45da81bd1775077e004818301120024142832d090a26240aa8067000a077c2db85210a3633fc2ac82d7050207865ff814b03dd019e196848513120d0c03383690b7216dc290851b096a33fc2ac81e11b95019e0208ce709aa019a020c041062a08fa0e8c089001207440fd832302d70a5c03a81fb0a4e05ac0ff8d9b0342067418d849b0ab10a5e0fd85271bde08141038063034205ac2d58e3f06be165a0e8c0890a4e0024142826300ea01dc14b8eb503ea325c0b585bb093e124c24e81d109563a4c2cb429781120024131807700ea0a1429381ff000a06740d08d9b0306121c0bf812308de012457385ba851b1adc091826b08bd0a166ea818284c7149c10fc20703bf0cb41a1868b06d1027e22b85868113027c0448001001233e41078cd11b36060c083836d1bed027e0448081013e00240ef8edd03f705ec0c141df811237c2082c42f1481027e0448001001202040828263090a0dcc04f81df1d7a35c427b85291b42134411c823301520e5c0ab804883bf33b470b41d990ba25244b2828712c50416044800907da02040c18dd51d2a0f5404f810502be0c2c70b818c820b038429a81df1be1027e00480890102060c6ea8e9509610226004808919f233441078b7f191600ac0008d9b0306041c16c8587090e2e7c091826b0b02105424b84a50b760ec40fc8cb304c60e72044c089013e041409bc05917e601ec24380a900761b242a6854f02f604da082c09f011204142dc85b70a3a07ec0d580a9084d06ae11c823109a60b3c2484105813e022400481ab020a041a09bc49b07c214aa083c5410305041602d8d6700f6067c36481ff0462153c0ec8e9d0306121c6c38592813f0224004809f006304142db85230a3a041c01184d30426087c36482350786028c14280310835041e1f9818302f604da082c20500c6) (ReplayFast.packedGroup 6 0x244096810b0aea15dc2ad85090a1a09c445b836f08a6111c196838702de3024181822106d1011e231847b091619f435a8c1a806700cc1ec83db099900ce0198009008e118c23e848b0cfe179c2fc867d0d6a198402e8099071e0624544405d80120072023c47d08c6122c33e86b5026d00ce018818d08c611f4245867b18a2096405c860704c2045408b8de307fe19fc2f385f90cfa1ad4330862b080a011c04c8d85071e01742a3838b0aee08940dc8671030a00cc179405d82ee18a44b1404788c611f4245867b18a2096405c86071a3e378c27485990ab602dc1308115022e044c0bf85bf07fe19940a88009080a06742ae827100ba0dbc321857b0b421a9433983f1086625fc3a186290c920eec0f98047121625dc29f8591032a142c264419d885e265a0c6c46308fa122c33d817f08c611f4245867b00ba20920c3c485030e0eb41dc845d0822358a0c3c1c116fe061c6b541898a8e0e34073857506de02dc2ad8270830f070424282570bf60eac65c417f81b20fb20becd41049905e65ef8deb12f905de33d8c5107fe0c4209cc3110272218a0acc157002d04fe2a38bc4809f10bc43240318062013c4e48031009e201c4e2800912d211ec1cd89c6809f04fc2388ca3110a06042398ecb009d04fe01882f5085e20b41808a4e82771b2c1d040c3885e262a052c3b70bfd00c601883d307b20f6c052821b07aa2124406813f083a1acc3ee8c51018606043f740c388fa0bb40bc8177016e044c0d640a580620f6c004803d885e1ff2018c463014a030c01e80990082277c2a38433137a278411b867f0bce121419680310ae901062318040807b0294004803c818702940048463080a1fe44b889730e7a0f142a1886112ea11ec11b8e1d0cf619f41628c510d6a367c19f8cc90af215742af896b0b1a0f3435285a11d3204ea052c46302b20294210817b1a922a2448280c3030222920bdc009135626b446283c5030221aa0bac42f14e105ae46083c5109d02960ac80091096213440280a51c1a06046ed41598012118c23d81b1091619f435a813f084204740ac8d491b020604451415993520a1c0c08868827f21241c7880082770604458403d807a203a09bc84d071e2012096c09919210476481838f1181036619680d88217150c2a388c2819b04ac14080cc820b10cc0824107993a3022081c67b01b3181c62884851afa098406c8de281bf11ec245867b18a212146be8a3b04c20366229839481a71f746f588008063156c01840cf819e1f8404d8804814b1f8440280c31095023e2198a38811b113c253408b801203d203ac20f16fd01ae2de821c80d302dc0c4406780121fea032c6c50c1a378c68f826104b216642ad8113016e08a202ec2f1065a1214628860702f205dc05b81131cf61b0c2ad85d7083d013e2318461149d011e184830705f900f63fc8807007a2042022c42f14e50106216838f0a9210ec5d8403d88f610b2018c67d1b7219fa010c15f0b2a008a008c1ff074e0812004c0110056004410780090746136423d80310042122c4128cf107a60cb4612817d08f2093c25440218cf619f420786b5004100c62428011041e00240aa818101ae268c2898083104a0cb455b82d0805330d41484027885e2022010c4e70fe1004600480210fea121401e832d131200440c18027189e00e401a8231059e084c75184b51d2a1372013c0110306366c004802107461fd401e832d008e0a141a181ef1d2a019c02083d303be14ba008cd9b007a0cb400483a3004206046ed80311dae00441e98027091619ec303802909b100c6004802103021fd46cd803d065a12140228e950b5613e46a184a701be0c740184045801200841d187f51b3600f41968c07128e16dc5fc8cff02260c7436183d3004e0c3c26c403d80122092018c6531d2a054c1918e4f09fe1d72014c30f02260c7a013c7ef0fca06c43f940218042009c0188029004e00842938089008a07fc01e819d1b3605ac0f3818103c5011602a83c08053009c0108029006300c45c6804500c6072414a808b09a6366c13340458b5635146b58cad03f60bfc71040318b5605ec75182bb06be0b3c132806303921f1406c40298052009c09b802080530004013802900c6321c6e0858900d6081c6f7819f03ce0cbc2218487011900a6013802103fa08140d0819d006216dc0a98181090a1282013c0210686008401380291baa071c022807b030600dc7104045839216ac18580a9033e081c2dc81aa8053009c64380210b9a13fc16b811c804f008401380290b560192014c1fd040a067c2db856b0575009e2428021004e00a401c819d008a0ccc75e84fb1982107c22283f505ae090c08340458042009c014803906e60b5c03d811d1ae100a624281ff005216e42db82d70355009e2428205004e00a619984f31d79009e10281fd034216dc0ce819f090a074420c841500d212ac6cd812309410086052804f0042002c013802900c6022c6cd8005055e16745fc4029865a1214317805919a630c40458c6b005e16ac26d4027814a008402783ed07aa000401380631962022c6cd836d19b207d404e8044804f0084027802700523512013c3d5014a008405b804f001208142db82bb0226328c0ba8cf08043013c013805d00ee01d46cd8299004207d411882cf05aa16742d582b8804301d414c807701a6)))) (q (q (ReplayFast.packedGroup 6 0x22c0c0802308ca20ec01e87eb001a0c5a011c181104a00c41b980a508ea00241f582fb085203d4011832d08aa11e43f840a599f610bc26c842901160604049ca73133608f41cd4085885e1f6203cc20f18de366c134406999fa2e1c0b7405d80b604c2013c0271365010605180e6806712f4087402994060e6c500400d88fa1acc35e8c510c0e199412c82611bc6347c24580b70226003200ec32d02050046448839b112500362ad859907bd0006000802b0011000601880330052004423e87950012009400080e306220ba408c81b3003a0e12000c00108ca0034075847d062e0e6c70686b500822082006c2e902320e141f2800c800300042308a75144a046407c855b078210cc521400188ea017451b806905e20cfc27e855b016e0dcc24283c11ae2073c000815880bb04641c283e509c5004602e80110a2901760148079006611943ca8475002200240128085118a1f8c45a83e500b90216042842f047902161cd8cf080f3004403c842911f101e600887f107ca1e5423a8009004a037c48288dd00bb12dc2ad8373090a0f04000802102ae073c6b88016805300440c140238686008624283730ad9004601880090022060412f8155041a069c0938570802310a400480d7005200442db85b3001203d4052808b0a8204a4091805d00423ac410340218012069406583e08023002406b800901ea02940af808b0a8204a4091805d002216ec28e8523004500462dc80930022071421e802080bb075c02e8079059e085c04982a30042021440a80c9051102160428d77015e0752011c02301970e0421e407983ae017416782828053002407a81550052149c04780cb01a201e403b805305a6042410685b306560f82047c34301e900a607a8009090e022c04785b30b6e00a406b85410252048c209805d06260da2047c0d70212390c0af85410252075c02e82cf042e066c189817d096a023a02ec05d03ad03be0e2851f040901e603c80d10196055410382050496068c15a40938702024a052c3b50f2a014c0e783ce801310a40044069946a0f9440f40458a4e081a004c0f50012009c176800d008a119423080e31d9629d2006c00d08fa1364412834307d60eba022c2ed08fa370c21080a5003b184c1e9810502760112004c027003a037c08580090a721454077806919e1042e48187f106022412077c42f1175038e232846114e1037e232846111e102961f28420808f044c5fc4027803a009c23e80df085210bc04589cd10120e6c4b54027885e232200ec01d004e0604023842f014a273c4e6867512d5029643a887110c20e944394067892a086200ec01d00cd01a62a2827e80cf060403480330012019c2178c8f06022242034c1811129019e3ee87df0fa6019c1a5401d806200cc0048069003a01a467d80450cea1362034c00908ce038c034842f132e0c043fe406985de11ec052882500d20fac08640a588f636041e980a480d3082c23d882510760d0c2b18068814b0bbc23d84670602360c052810481c7002423384e3060226a417784671b060c042ff860701c503ae217898081cf08441bb40e3886611ec2ea842f0ab60f0452040df885e273a069c2df0b7a088a067cb71068a2daa05cc8bf01722352064c0ef19ad030e0418bb68173064c45640b58c6e33d2059c193126902c61ee8699086e2fd2057c5670a0a0ecc12b408f86620da2037c0971b8e17dc128406798e60c5a02ec215002d013e6758639021d011e214808a806710a407a40318852003407a40258b56054c058825f02be192406a820d004604940d38c15004a005c1458215098d00360238009001a00c441a8a5f13220604446867514c100c60188047001a00cc0c0847b001202cc02e804f00ce0e6c6c0888a80cf0024061404f910a019c02787d680bb121c1e983d501ae038c1968e7b079e26242be85650969013e170848b0cfa180469e882c806700c4023800d030200244c7883108f6221444480331b0217fc1e983d50c0e268c1d082eb143d011e0238009001a20d44758a5f132211f41cd8a60808f0024006847b09de011c45c87e9073623a2023c00d09de011c52883e501be0cb40474047885e20b2020c3d300c900ce4188d79131d0036004800d006200cc1e983d907b602bc1ea847b01ae268c0c08e7b103a034c2ad82eb0d8100ce0198181001900ce004855708c602cc0238033013201040278d811bd610ec23d8605045e2a22027c099027e2e3a019c009008e00240068171006205ec019804f00ba08dc33e86b50cc219ec23d85bf0012118c14385cb199204e416484b70ab6035c138836f070e190c1fc8864809f0024027805d885e2662027c2870a8621a2019c2370cfa18040048463075200cc0274047816a011c02e847b019e0104426405d885a212417c87de808f1f4c401880508f6091a019c5a902f10036019800d07b20f6c3f7400d8066002400688c50fe602640208904801b00c4004804708c611ec245867f0bce17e433e86b50cc218ac11d811d001a02646c28547044a03ac0dc838d01ce15d42bb84bb00de0dc4064400d80620024231847b091619f435a8047023a01742ab810b11863874147816b0b8a0b14459858b067e367c006855b0b3222ec6b181c3025e2fe41f688b70bbe0c1202ec46308f6122c33f85e70bf219f43308009114e01c41e380eb016e) (q (ReplayFast.packedGroup 6 0x6000806f0249042e21281b280d301a40c240ff800e038e0c180e301fb10940e440098012075a076c47f01c7004409a4099833206040924041808202640c0819e81bf02b405f80a88173082c06f80b901da0c4206fc0fd02f102e610680b901fa05e410580ff032a038c2b9860d0d6a037a030c06119dd038e05c820b01fe065407e817901c6144435980df99d2037a07fc01101ea109406f40fd800e0832076c01501bd037616780ec81b70efc5f440d783320b0409840cd82ae03e4052409b833203e40ba4053825e396c085404580220342020c04103ee026c08b404181320254093401183020042019c3f50b6e00ca008c045019a0b940208dd5016e04ac0bf801100a605f469e86050bf216ac5fc820303e205e2029c041008a033421f86090d7e18142fc8dd5016e04ac0bf85ab17f233a402981f101bd0336020812b0b5604745fc84310259030e1ee856301b501060228041002202ec0dc8001057a030a05dc74d002a077a041c1e303650106008812502fe01141728083004e01040c28dbd0c121afc1c8817880830044092804502fe010404bc1790cea0622041c01102ea075c1738125008a0b940be8de10bfe181c0bc856303da17441048599013e10c467f8202808b07ec0228201002205dc07e8083025e0b0406140838022025c020817705ba03f4109814f01761f1410482cf010606c455a81610bfe11a475181d2817700440bb8083019a2edc15e81d28083376406b820f037a048c09480410f8a005a04bc17f012e02540ac409782b20114100817f041606c46ee85ff0c0a18c42fc80bb01960d0c05b80d704260374057406f81fe05f2022c17f045201bc0e981fb04160af416e80fd04a2025c0ae86050c0606442fc85fd047e1adc089814d00da01cc03880cb008a04ba11fc0b71b8d01be114817f1baa02dc0fd806f041508a6008817682ff03ac0c08117002205fc3a681c8821332f410e4011800e060408b83a9043e004410681c901fe08a472d85370a8a162c0b58dc90056042474a8edf0439033e067835306a20d045b640cf819e0d541a38c4a821f0fd408741a9857a05d20afc189014a06a4190815e82c705e40bb816302f908b60b5820d0a8a03aa0aec0fd02ba08b211ec4930c8102d617680bf016a380a11bc0eb043e05fc00a81c883c7084c0f18015004d08d65a0840116a508be0ea8431037108b612d80fd04f903c60c1818d000e083c0a980ab1c420e2411880f1045908a6003801107ee045a045c0cb00a6022a000c0010491089e000829a8407000410140bd800202f2112c0010599088e0008df2843f000440d421d8002202a10bc00112dd085600088cc842700044ed421180020fa2106c0011085082e0008a828403000452c41fb8002227a0fbc001105d07ce00087a283df000421a41e78002298a0f1c0011371077e000888083af00044f341d58002286a0e9c001146107460008a32839f000451f41c9800220e20e3c0011499070e00088ec8373000451041b38002272a0d8c00114d906ae0008a6e835300044ce41a78002225a0d2c00114f1068e00088de83430004428419f800223920cec00111b5066600088d4832b000447e418d80021fb20c4c00112f5061600089f882ff000440b417d800227fa0bdc001140d05e60008a0c82ef00045074175800228420b5c0010ffd057e000898482b300044d24157800222fa09fc001132904ee000892a8273000449041378002244a098c001115904be000895e825b000444141278002221a092c00110f50476000888e822f00043ed411580022582086c00112a1042e000885a821300043fb4105800224f2081c00107cd03ae000884481cf00044e140e38002276206fc00114d5034600088fe8197000452440c98002240205cc001150902ce0008a5a815f000454340ad8002211a054c00113b9029600089a6814700045254093800220a2045c00113dd021600089ba8027004c03287bc8027004c03ac20f02a610343de81c10aaa0662009c7bd00ea0704107808700261eec67286ad015a067c65384cb04010196107886f18dd014e00088830e9a28fa024c00114221864543403d800202e2018c049089a08c2014c3d71bc50076000881717162112008c001054d001e000800680130004059898480030004004400d8d0a014a004c029012600c40068011085203d4233847b00123634300867d09160f4c1f28065020a089c28a4011801a024c008842901161d346c686090d7e368c01e85451075004623d84e308ce10bc6c686010cfa0074245400d812611ec0428429011610bc006801110c902160068084812700c40518cfb0e9a0294214808b01ea002425782270125029600685308147003444a4069968e083c20681cd09a61a140c1805382aa083c63782d90152028c132805306ce005a006c00d000200a6214842f0116204c502897908f600a2011c37319c100761f28a70801b029423d800d004610bc214808b0302007428a839b1175007603480a500460034214808b006203d4219801d020a0c4475d83c080d310a4045803101ea008c00680a508ea0004004862900d200243148433085e00744cb882b12a50076232842f08f60f941cd848b003a261a011c00d02ea00c421480f5086610bc00483e508ea290c1b983eb06862bfc17d8020801b0294214842f01ea) (ReplayFast.packedGroup 6 0x7407a842503620f1433a83f7032e071c09f85370bfe00343038ead036501460568096809b10940dc4041814a04540c9817480570d94161802a807f07045bf818b0b6e0dd201ec011034e109408e401782ae03442a2805102ae03442a282db0b16171c35d862d007a024468a8016807b055c068854518322c0c01e826d171e02540d080a30006035c03582bd033a16e411181ff0382085201ec157033e01042a38b8f002e02c4064401784da055c00b803d01a2000c2a2803e807b014c10a815705b609b4048803d01a203242a28c37183209dc61c81210b7217a42d982cb0382015461d81e5033a167c0478104802f014c01e821504da156c0268db7047a110462c839900be148c29385b70336358c129829f002d017e02981ff0a7a070415e819c80a7055c136813119fa20aa026c0d102ae1514048826d009a00fe01f8d7300a330e42c781c2809b151460c855b05be2fac13b8c390b8e04842dc86bb041230cc10385f904aa15bc03680e4807b08540ab80d10a8a0b7c136819f0aae35941ee868d0cae04446298c2f0412064401e855b0a120fb40b28077040d011606882df0192011407882150446158c0f281050686012e03781c2808b03440cf8d1b0d76179c061821500ca322a01dc03b024a014c00e403b807602ec0e981fb05ba109469e81a50bfe31440578e99008900ee0d8811d037205f421f85ff18a2089c1908e9903ce00440e1403981ee1dfa01ac20f1a4100b608681c30c5206aa00cc03500723b6200bc01701fe032c5a9401796ae0214610400f81c20072001c0031696052c5f04003800600ec5f0814302922f0c5d5802519d5000e5f1801700fa00645be800f17ca000c016865b0ca204d41fe8bab1a462b8a016c017025201f2001c07d00962f8c00c8b7d001e0d8c5f284f117b607e4692804d035a000a007c04b00fa003c1968002801f00b403e835b17d205e4007402d80be34e2007c1db1a6a2eac0078ae280332f8c00b804b17ce01f4016838300a22e5c02c801907fa2eac6a081db010e0d6c5f486970c9a1a440918b8901b5021e5f18051172e016403e8017005a012c5f3838300320ff45d58d4103b62f941b181f917c22f6c02b84f1025a197c31284c1037619dc149823b0c3a2f0a00cc019026901460258be70706024400b807d016e2e0c0288003065a2f92028c051029e049a00cc66f026d005e5f0804b080a000c02c8be700fa04f456c809317ca0d6c1ab83c317d22f8c5f680db09720524270801902aa2eac5be8693006e021c334801701e60ef4081816d06fe1ab2049c07d080e10245f88bc30126076c07182b302f62f6c311805709e20562071c4091786012c2028d2b0005024e2048bc30096101400182a51aa1012e03e836106b22f945f081491756012c203840901262fc45e18cf30441012e03e836117d22f841ae8be306b22f9427280e30872076c5ba8bdb0292012c5d540e380fa0d845f4835917ca033e272816b0d1d024e20284090c7e2f0a03ecbe1019e2f940768be901c62f8c26785b717e203ac5f3803b0c9e2f6c2788057053a024c26081bf03b601f470b818f172d024e0678be501da2fa40718be30b6e2fc420380eb17ce00ec3278bdb09e2024a067c0cf17ce0ec45f6805f02fe0cdc1d9840500222e5c0848be91b6a2f8c05c801d0b722fbc1fd84c303e6070c2db80bf17e206ac0d984e90af2157412b83bb053e19cc355410980be04220bfc05f09ee2fa4084c1091a9e2f8a067c0cb019e2f8c6da8be882f70a4c15984c117b505e627083c317d905ae6628128829f199c0a7404d89d613c45f6804d17b50586674810c82bb014c04c412b98ca04aa0acc65d0255055619c850e829f0ce4108413786720c3209ac33903dd04b619c832882570ce419341298672331a093c3390649048e19c848c82070ce40814085869e0212084c34d010904161f1808481ff0d4c04240fd88560212076c345010903ae1a0808481c70cf404240cf86a20212065c349010902f62188084815b10242038bd6812f2f3c2058c2a80e701cc042409380ae3662045c14b181901a609980bd17a5014e049808b00a6001c03482ef02e901a6003815b02ee060c003815b02aa009c05c83c500d1024e029800703ae0bac0ba408b800e062405c867502ed014e0038177000e014c0cc815b0116009c0ba80b9002205ec75686c50c0200040cb408b800e014c0cc808b06761b140ba8011191a05ec2ad853a8117001c04b405382b60bda015c36b019e0212012c007003b038c0c0818d01fa03d4056801d005616ac0128649043a044c13086130d9634b405c402b815a03ac071821f030206340e4846b1d32183435a802b02d60b8c11685ca8057038c0c0818d043e3a6430986cb003a014c015821d197a02e2029c48301da063200ec0b9046e038c0c0818d015a120c00e86b30c0e144408440098322014c0988007027600241398277026e02e408a812f1d9604e4107840f04661acc73140538302022c09d827504ee014a045c18101fd002609d821b01160af4004408b827609dc13780b9022a04c40a8813b05b6120c2ed813902760b6c2888e77025d02160498085000e022a051c4751ae6362416340858302080c04981a30172028c0658ecb010a041431481d5002a073a082c093020a0204038811785822d42037c42501e9))) (q (ReplayFast.packedGroup 5 0x1c112815f1ba618345e68ac90d6a00140eb81d30a8a01a40698cbf0882082413c82d916ee2e9a002c11f0351000e001800900560604002800b001a17ec6ef8d6901ba099401f400d8526076c07a811b090202e40858e03017e108c30881050c6a00345e5800f016a0332007c5610ade00f45e885f1179d00360db81f9048a15bc5e8400b800a000c00480f50236120405c8007030201d4006810b0056060405f8423172601640058295006200bc0fa8bd1057615bc6d68bd4801b046c5c68bf702150016001800901ea120405c8007005606046f4805d04ca001403a8e2100a60f742118027042602a46d48780800b000c0c0801f00b601ec004852700ba099400d8de901ea001c0a9800f000a33cc00c800d15f10066132801b05b2086425284950b2e38fa002c005036a019c16c400f83b60604212802c800700240018181005603d400c807500661a240a9800f0a4e03f2007c481040e0814002836d0456003c1e98423021500ce08d8b448033046c01a40038066002407a811b000e00ac0c08003003200d60998b44800703d408d80b9000e2d1400f8689167e02fc10b8027042615140548b5b0a2e2ecc30680030d6a09dc65f40198302070410281fd1ab2007c2db8d68801300ac00c8b51003203d408d80b9000e00ac0c08153006a04cc00f8a9500a206bc00180090082077416081e9169a009c0e58cef03c1014602882c102ea026c0f4855b004e31e41568c6080a304540f48139041e0db46124035823600ac5a2401981ea046c003818102a60a9402e8055159200640628003001207ac5e885f10b6e014200cc2a50172001c01a82bf0582075c0ba809b03d2156c01380c70032318201ac0b9022a00240f48003027200d4060405583020a9402e80f502362f32019cb51005701b4019806b00da015c0b4802b011500ce036803300aa00ac0b481e080ab01b4035402b8056060402a806102dd00ce0a08bcc805701c4015812f000e04ec0328181026202dc08a82590c1a1ad40b0402b800e01cc032803300da0604015805700be07040058485065a043c083405f83fa08140218d58805701b4019806500e6001c03181810026002c196802b0a4e017a031c18100c602ac710809d01de01e2031c4750302054c037828102de028405380631ada0222037c06f00860014011c10f004501be0fe81c1013901ae0b381e0806700cc032c05702ce01560a5805480bf11b40a38206806700cc02bc06d03c100ce039832d090a001c0c081670a020df4019831a80ab01b41504053833e02cc76580e6802f005c04c403d80ae04aa006c149156d000600880b9004a06041138001007a) (q (ReplayFast.packedGroup 4 0xcb4089808d19fe05341f784450582100c08a8303030e149c1b1400f8152037c17680e902e6011c082400d801602e4765800d0366084c67486b301b202f2006c171030616ac005802b01aa18a428886b3001a045c0868ce9025d003624280810e9e0cb430f400b82e2060c0158007017205d40bb817d1d9611ac01380d50c52144435981630312083c6128297039a31bc118807f00f214dc34580c1008608d42e24005800e002c00280af02ea00540d54005801604640b88183044a001c05c84831d9603e40078027090a0014006820f013e006464284148033156c64580b70056001c25181c5003206141ee861a803311d40ec8020801f002c74c860f0c7a046411282bd04b60aa40db800d81723b2c00581710306001c0028c250105002e00381d103ae074c0dc8ce90d66036411740098b3216ac004800b03a2074c01481b880170aac0a2863b0d6a0122004c1d7174205d2002c007000a0af40ba818904ba1acc0b140058232000c0158181000a2d445e6805b0072341467f807a800b04642db85b3080a2d445e68c17183a3aa402d8d050826076c03d8c13019e19e2001c1530302000c00480f50236120405c8007005608946e9860d0d6a002c08f8005015e05d4319878101f63884059400b81ea000c0264009826603d408d80b902a2) (ReplayFast.packedGroup 3 0x3a000c0038183000200ea001c009000a000a004c18100960016008818302b6001405c80d100560034012815d002e002c0ce85ab038635d4080858f177e00245af400b800a002a006c00502a602e4003815d001a11d471080ab01e2027402285370d0a08e40218022801b0014003815d01a2032405c819f07ba1e042a186bb0bf2179c0618215001a067400980d502620a5c1e380b700890036068800b802a070a004c037009d0016003800b00120012005c171030600ac6cd8007017216ac005800d015e01240d586b30d721aec235858f18a217f433685f9001e02f408085ab17f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21091 : (runProg 6 (evenMask 217) (s21091,get4 s21091 0) p21091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s21091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4809 u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1038 u88 88),(R (R Z5634 u106 106) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2156,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2156,Z2156⟩,Z3452⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z5133 u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5862 u126 126) u127 127),Z1341,Z1341⟩,(R u45 Z2395 45),Z3762⟩,⟨⟨(R u12 Z475 12),(R (R Z5306 u112 112) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6472 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113),(R Z4188 u127 127)⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z5447 u106 106),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1936,Z6949,Z1936,Z1936⟩,(R u113 Z2928 113),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4848 u72 72) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),(R (R Z5688 u106 106) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z2243 44),(R (R Z7644 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3501⟩,⟨⟨Z282,(R (R Z5186 u112 112) u127 127),Z282,Z282⟩,⟨Z1374,Z6012,Z1374,Z1374⟩,(R u113 Z2513 113),Z3829⟩,⟨⟨Z550,(R Z5335 u112 112),Z550,Z550⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,(R u124 Z2668 124),Z4268⟩,⟨⟨Z922,(R Z5498 u127 127),Z922,Z922⟩,⟨Z1973,(R (R Z7112 u24 24) u88 88),Z1973,Z1973⟩,(R Z3023 u60 60),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4889 u72 72) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R (R Z5770 u106 106) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2312 45),Z7733,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3589⟩,⟨⟨(R Z322 u39 39),(R Z5218 u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u12 Z1427 12),Z6224,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u49 Z2529 49),Z3880⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5380 u126 126),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u44 Z1823 44),(R (R Z6752 u24 24) u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2747,Z4320⟩,⟨⟨Z967,Z5553,Z967,Z967⟩,⟨(R u103 Z2021 103),(R Z7240 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4696 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R Z5816 u126 126) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2330 45),Z3672⟩,⟨⟨Z366,(R Z5278 u106 106),Z366,Z366⟩,⟨(R u29 Z1508 29),Z6366,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2576 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R Z694 u16 16),(R (R Z5411 u112 112) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R Z6831 u92 92),Z1863,Z1863⟩,Z2794,(R Z4408 u120 120)⟩,⟨⟨Z993,(R (R Z5586 u126 126) u127 127),Z993,Z993⟩,⟨Z2048,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2048,Z2048⟩,Z3325,(R (R Z4767 u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4819 u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R Z5639 u120 120),Z1042,Z1042⟩,⟨(R u44 Z2198 44),(R (R Z7573 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3458⟩,⟨⟨(R u65 Z227 65),(R Z5161 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5871 u120 120) u126 126) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u109 (R u103 Z2423 103) 109),Z3771⟩,⟨⟨(R Z506 u76 76),Z5315,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1730,(R (R Z6484 u24 24) u88 88),Z1730,Z1730⟩,Z2628,Z4216⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1946,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1946,Z1946⟩,Z2942,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4863 u72 72) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R Z5693 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z7656 u24 24) u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3527⟩,⟨⟨Z292,Z5198,Z292,Z292⟩,⟨Z1381,(R (R Z6056 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2517 113),Z3855⟩,⟨⟨Z556,Z5346,Z556,Z556⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,(R Z2677 u120 120),(R Z4288 u106 106)⟩,⟨⟨Z927,(R (R Z5504 u120 120) u126 126),Z927,Z927⟩,⟨(R u103 Z2004 103),Z7180,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 Z3034 124),(R (R Z4659 u106 106) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4899 u72 72) u120 120) u126 126),Z88,Z88⟩,⟨(R Z1173 u24 24),(R (R Z5781 u112 112) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2316 109),Z7743,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3620⟩,⟨⟨(R Z326 u39 39),(R Z5228 u106 106),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u29 Z1471 29),(R (R Z6248 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2548,Z3884⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5386 u120 120),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u44 Z1829 44),Z6771,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2754,(R Z4344 u106 106)⟩,⟨⟨Z971,(R Z5558 u127 127),Z971,Z971⟩,⟨(R u103 Z2025 103),Z7318,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3181 u64 64),(R (R Z4704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5098 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z5842 u106 106) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2334 45),Z3691⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5283 u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),Z6392,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2586 49),Z4124⟩,⟨⟨(R u80 Z710 80),Z5422,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1868 u108 108),Z6846,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2835 u120 120) u127 127),(R Z4443 u106 106)⟩,⟨⟨Z1003,(R Z5594 u120 120),Z1003,Z1003⟩,⟨(R Z2052 u39 39),(R (R Z7506 u24 24) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3337,(R Z4775 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4825 u72 72) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z5646 u112 112) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2231,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2231,Z2231⟩,Z3464⟩,⟨⟨Z247,(R (R Z5174 u106 106) u120 120),Z247,Z247⟩,⟨(R (R Z1359 u92 92) u94 94),Z5976,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u49 Z2505 49),Z3794⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5321,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1736,(R Z6504 u92 92),Z1736,Z1736⟩,(R Z2650 u60 60),Z4232⟩,⟨⟨Z883,(R Z5480 u127 127),Z883,Z883⟩,⟨Z1951,(R (R Z7041 u24 24) u88 88),Z1951,Z1951⟩,Z2966,(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4872 u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5700 u112 112) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z7663 u24 24) u88 88),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3536⟩,⟨⟨(R Z296 u72 72),Z5208,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,Z6180,Z1402,Z1402⟩,(R u113 Z2521 113),Z3868⟩,⟨⟨(R Z560 u76 76),(R Z5351 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1799,Z6664,Z1799,Z1799⟩,(R u113 Z2714 113),(R Z4298 u120 120)⟩,⟨⟨Z932,Z5515,Z932,Z932⟩,⟨(R u103 Z2009 103),Z7209,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3051 u127 127),(R (R Z4671 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5068 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R Z5800 u106 106) u126 126),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R u109 Z2321 109),Z3639⟩,⟨⟨Z343,Z5237,Z343,Z343⟩,⟨(R u93 Z1495 93),Z6276,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),(R Z3984 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5398 u106 106) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u44 Z1835 44),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2781 u120 120) u126 126),(R Z4352 u112 112)⟩,⟨⟨Z983,(R Z5572 u112 112),Z983,Z983⟩,⟨(R u103 Z2029 103),(R (R Z7337 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3233 u64 64),(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5111 u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1316,(R (R (R Z5848 u106 106) u120 120) u126 126),Z1316,Z1316⟩,(R u45 Z2338 45),Z3729⟩,⟨⟨(R u65 Z440 65),(R (R Z5296 u106 106) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1569 29),Z6412,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2591 49),Z4140⟩,⟨⟨Z724,(R Z5427 u120 120),Z724,Z724⟩,⟨(R u45 Z1880 45),Z6857,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2852,(R Z4454 u120 120)⟩,⟨⟨(R Z1010 u24 24),(R Z5613 u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2107,(R (R Z7510 u24 24) u88 88),Z2107,Z2107⟩,Z3384,(R (R Z4782 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4837 u72 72) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R Z5665 u106 106),Z1091,Z1091⟩,⟨(R Z2238 u108 108),(R (R (R Z7638 u24 24) u88 88) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3493⟩,⟨⟨Z263,(R Z5179 u120 120),Z263,Z263⟩,⟨Z1367,Z5992,Z1367,Z1367⟩,(R u113 Z2509 113),Z3811⟩,⟨⟨(R u12 Z518 12),Z5327,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1760 u106 106),(R Z6528 u92 92),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2654 u60 60),(R Z4252 u127 127)⟩,⟨⟨Z906,(R (R Z5492 u106 106) u126 126),Z906,Z906⟩,⟨Z1966,Z7085,Z1966,Z1966⟩,Z2999,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5754 u106 106),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3566⟩,⟨⟨Z302,Z5213,Z302,Z302⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z6192 u92 92),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R u49 Z2525 49),Z3876⟩,⟨⟨(R u12 Z567 12),(R Z5375 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,Z2736,(R Z4310 u127 127)⟩,⟨⟨Z941,(R Z5527 u112 112),Z941,Z941⟩,⟨(R u103 Z2013 103),(R (R Z7229 u24 24) u88 88),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u128 (R u124 Z3089 124) 128),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5081 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5809 u112 112) u126 126),Z1254,Z1254⟩,(R u109 Z2325 109),Z3645⟩,⟨⟨(R Z347 u72 72),Z5249,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R Z6354 u24 24) u88 88),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,(R u113 Z2556 113),(R Z4016 u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5404 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1851,(R (R Z6823 u24 24) u88 88),Z1851,Z1851⟩,(R (R Z2786 u120 120) u126 126),(R Z4396 u106 106)⟩,⟨⟨Z988,(R (R Z5577 u112 112) u120 120),Z988,Z988⟩,⟨Z2044,(R Z7345 u92 92),Z2044,Z2044⟩,Z3317,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5121,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1323,(R (R Z5855 u112 112) u126 126),Z1323,Z1323⟩,Z2382,Z3756⟩,⟨⟨Z455,(R Z5301 u126 126),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113),(R Z4170 u112 112)⟩,⟨⟨(R Z748 u16 16),(R Z5436 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6920 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u49 Z2895 49),(R Z4468 u127 127)⟩,⟨⟨Z1025,(R Z5620 u112 112),Z1025,Z1025⟩,⟨Z2144,Z7525,Z2144,Z2144⟩,Z3395,(R Z4799 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4811 u72 72) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),(R (R Z5636 u106 106) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2161,(R (R Z7568 u24 24) u88 88),Z2161,Z2161⟩,Z3454⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z5152 u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1342,(R (R (R Z5864 u112 112) u120 120) u126 126),Z1342,Z1342⟩,(R u45 Z2398 45),Z3763⟩,⟨⟨Z478,(R (R Z5308 u120 120) u126 126),Z478,Z478⟩,⟨Z1712,(R (R Z6473 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2616 113),Z4190⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z5448,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1937,Z6950,Z1937,Z1937⟩,(R u113 Z2933 113),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4859 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(R (R Z5689 u106 106) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2244 44),(R (R Z7647 u24 24) u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3505⟩,⟨⟨Z283,(R (R Z5188 u120 120) u126 126),Z283,Z283⟩,⟨Z1375,Z6016,Z1375,Z1375⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨Z551,Z5340,Z551,Z551⟩,⟨(R Z1786 u39 39),Z6564,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u124 Z2669 124),Z4277⟩,⟨⟨Z923,(R (R Z5499 u112 112) u120 120),Z923,Z923⟩,⟨Z1974,(R (R Z7113 u24 24) u88 88),Z1974,Z1974⟩,(R u124 Z3028 124),(R (R Z4653 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4894 u72 72) u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),(R (R Z5772 u106 106) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2313 109),Z7735,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3591⟩,⟨⟨(R Z323 u39 39),(R Z5220 u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1435 u32 32) u60 60),Z6228,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z5381 u127 127),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1824,Z6756,Z1824,Z1824⟩,Z2748,Z4329⟩,⟨⟨Z968,(R Z5554 u112 112),Z968,Z968⟩,⟨(R u103 Z2022 103),(R (R Z7308 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4701 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5090,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R (R Z5838 u106 106) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5279,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),Z6368,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2577 49),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R Z695 u16 16),(R (R Z5413 u120 120) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1865 u108 108),Z6839,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2796,(R Z4416 u126 126)⟩,⟨⟨Z997,Z5588,Z997,Z997⟩,⟨Z2049,(R (R Z7502 u24 24) u88 88),Z2049,Z2049⟩,Z3327,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4821 u72 72) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z5642 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2199 44),(R (R Z7575 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3460⟩,⟨⟨(R u65 Z232 65),(R Z5163 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5956,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3773⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5317,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1733,(R (R Z6488 u24 24) u88 88),Z1733,Z1733⟩,Z2641,Z4220⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1947,(R (R Z6974 u24 24) u88 88),Z1947,Z1947⟩,Z2946,(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4864 u72 72) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5694 u120 120),Z1127,Z1127⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z7658 u24 24) u88 88),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3528⟩,⟨⟨Z293,(R Z5201 u106 106),Z293,Z293⟩,⟨Z1383,(R Z6060 u92 92),Z1383,Z1383⟩,(R u113 Z2518 113),Z3857⟩,⟨⟨Z557,(R Z5347 u112 112),Z557,Z557⟩,⟨(R Z1791 u39 39),Z6608,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2682 49),Z4292⟩,⟨⟨Z928,(R (R Z5505 u120 120) u127 127),Z928,Z928⟩,⟨(R u103 Z2006 103),(R (R Z7203 u24 24) u88 88),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u124 Z3035 124),(R (R Z4660 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4900 u72 72) u120 120) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R (R Z5782 u112 112) u127 127),Z1186,Z1186⟩,⟨(R u109 Z2318 109),Z7770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3632⟩,⟨⟨Z340,Z5229,Z340,Z340⟩,⟨(R u29 Z1474 29),(R Z6252 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2549 113),Z3885⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5388 u126 126),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1830,(R (R Z6794 u24 24) u88 88),Z1830,Z1830⟩,Z2757,(R Z4349 u112 112)⟩,⟨⟨Z979,(R (R Z5567 u106 106) u112 112),Z979,Z979⟩,⟨(R u103 Z2026 103),(R (R Z7320 u24 24) u88 88),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3182 u64 64),(R (R Z4708 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5101 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R (R (R Z5843 u106 106) u112 112) u120 120),Z1304,Z1304⟩,(R u45 Z2335 45),Z3699⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5284 u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1566 29),Z6396,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2587 49),Z4126⟩,⟨⟨(R u80 Z712 80),(R Z5424 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1869 u108 108),Z6848,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2841,(R Z4444 u106 106)⟩,⟨⟨Z1004,(R Z5610 u106 106),Z1004,Z1004⟩,⟨(R u103 Z2057 103),(R (R Z7507 u24 24) u88 88),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3341,(R (R Z4777 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4831 u72 72) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z5649 u120 120) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2235,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2235,Z2235⟩,Z3465⟩,⟨⟨Z259,(R (R Z5176 u106 106) u126 126),Z259,Z259⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,(R u113 Z2506 113),Z3795⟩,⟨⟨Z512,(R Z5322 u112 112),Z512,Z512⟩,⟨Z1751,(R Z6512 u92 92),Z1751,Z1751⟩,Z2651,(R Z4236 u112 112)⟩,⟨⟨Z894,(R Z5488 u106 106),Z894,Z894⟩,⟨Z1962,(R (R Z7056 u24 24) u88 88),Z1962,Z1962⟩,(R u124 Z2976 124),Z4600⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4874 u72 72) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5701 u112 112) u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z7673 u24 24) u88 88),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3538⟩,⟨⟨(R Z297 u72 72),Z5209,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1406,Z6184,Z1406,Z1406⟩,Z2522,Z3873⟩,⟨⟨(R Z561 u76 76),Z5353,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u103 Z1808 103),Z6668,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2719 113),(R Z4300 u120 120)⟩,⟨⟨Z933,(R Z5516 u112 112),Z933,Z933⟩,⟨(R u103 Z2010 103),Z7213,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u128 (R u124 Z3079 124) 128),(R (R Z4672 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5073,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z5801 u106 106) u127 127),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R u109 Z2322 109),Z3641⟩,⟨⟨(R u103 Z344 103),Z5241,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1496 93),Z6284,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),(R Z3986 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5399 u106 106) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u44 Z1836 44),(R (R Z6819 u24 24) u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2782 u120 120) u126 126),(R Z4356 u120 120)⟩,⟨⟨Z984,(R Z5573 u120 120),Z984,Z984⟩,⟨Z2030,(R (R Z7338 u24 24) u88 88),Z2030,Z2030⟩,(R Z3234 u64 64),(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5113 u126 126),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1318,(R (R (R Z5849 u106 106) u120 120) u127 127),Z1318,Z1318⟩,(R u45 Z2339 45),Z3733⟩,⟨⟨(R u65 Z441 65),(R (R Z5297 u106 106) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6428,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113),Z4152⟩,⟨⟨(R Z745 u16 16),(R Z5429 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6889 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2862 u24 24) u64 64),(R Z4456 u120 120)⟩,⟨⟨(R Z1015 u24 24),(R Z5615 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z2121 109),(R Z7512 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3385,(R (R Z4783 u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4844 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5667 u112 112),Z1095,Z1095⟩,⟨(R Z2239 u108 108),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3495⟩,⟨⟨Z267,(R Z5182 u127 127),Z267,Z267⟩,⟨Z1368,Z5996,Z1368,Z1368⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R u12 Z519 12),Z5330,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1761,Z6536,Z1761,Z1761⟩,(R u124 Z2662 124),Z4254⟩,⟨⟨Z907,(R (R Z5493 u106 106) u127 127),Z907,Z907⟩,⟨Z1969,Z7089,Z1969,Z1969⟩,Z3012,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4885 u72 72) u106 106) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5757 u120 120),Z1148,Z1148⟩,⟨(R u45 Z2303 45),(R (R Z7680 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3574⟩,⟨⟨Z303,(R Z5215 u106 106),Z303,Z303⟩,⟨(R (R Z1411 u92 92) u95 95),Z6196,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u49 Z2526 49),Z3877⟩,⟨⟨(R u12 Z568 12),Z5376,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1819,(R (R Z6719 u24 24) u88 88),Z1819,Z1819⟩,Z2743,(R Z4312 u127 127)⟩,⟨⟨Z959,(R Z5546 u112 112),Z959,Z959⟩,⟨(R u103 Z2015 103),(R (R Z7232 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z4693 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5083 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z5810 u112 112) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2326 109),Z3647⟩,⟨⟨Z354,(R Z5253 u112 112),Z354,Z354⟩,⟨(R u29 Z1505 29),(R (R Z6356 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z671,(R Z5407 u127 127),Z671,Z671⟩,⟨Z1854,(R (R Z6824 u24 24) u88 88),Z1854,Z1854⟩,Z2787,Z4400⟩,⟨⟨Z989,(R (R Z5579 u112 112) u126 126),Z989,Z989⟩,⟨Z2045,(R (R Z7489 u24 24) u88 88),Z2045,Z2045⟩,Z3318,(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5122 u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,(R (R Z5856 u112 112) u127 127),Z1327,Z1327⟩,(R u45 Z2385 45),Z3758⟩,⟨⟨Z459,(R Z5302 u127 127),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6456 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113),(R Z4172 u112 112)⟩,⟨⟨(R u80 Z755 80),(R Z5438 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6946,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2907 49),(R Z4487 u106 106)⟩,⟨⟨Z1031,(R Z5621 u120 120),Z1031,Z1031⟩,⟨(R u44 Z2150 44),Z7529,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3432,(R Z4804 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4812 u72 72) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5637 u106 106) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2189,(R (R Z7570 u24 24) u88 88),Z2189,Z2189⟩,Z3455⟩,⟨⟨(R u1 Z195 1),(R Z5158 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R (R (R Z5865 u112 112) u120 120) u127 127),Z1343,Z1343⟩,(R u109 (R u103 Z2419 103) 109),Z3765⟩,⟨⟨Z491,(R (R Z5312 u126 126) u127 127),Z491,Z491⟩,⟨Z1723,(R (R Z6476 u24 24) u88 88),Z1723,Z1723⟩,(R u113 Z2617 113),Z4196⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5449 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z6953,Z1943,Z1943⟩,(R u113 Z2934 113),(R Z4563 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z4861 u72 72) u106 106),Z35,Z35⟩,⟨(R Z1118 u24 24),(R (R Z5691 u106 106) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z7648 u24 24) u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3506⟩,⟨⟨Z290,(R (R Z5192 u126 126) u127 127),Z290,Z290⟩,⟨Z1376,Z6020,Z1376,Z1376⟩,(R u113 Z2515 113),Z3852⟩,⟨⟨Z554,Z5342,Z554,Z554⟩,⟨(R Z1787 u39 39),Z6572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2670,Z4278⟩,⟨⟨Z924,(R (R Z5501 u112 112) u126 126),Z924,Z924⟩,⟨Z1975,(R (R Z7116 u24 24) u88 88),Z1975,Z1975⟩,(R u124 Z3029 124),(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),(R (R Z5773 u106 106) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2314 109),Z7738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3596⟩,⟨⟨(R Z324 u39 39),(R Z5221 u127 127),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u29 Z1468 29),Z6240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2531 49),Z3882⟩,⟨⟨(R u12 Z579 12),(R Z5383 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u44 Z1826 44),(R (R Z6767 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2749,Z4332⟩,⟨⟨Z969,(R Z5555 u120 120),Z969,Z969⟩,⟨(R u103 Z2023 103),Z7310,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z3179 u64 64),(R (R Z4702 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5095 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R (R Z5839 u106 106) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2332 45),Z3677⟩,⟨⟨(R Z375 u16 16),(R Z5280 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1510 29),Z6378,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2578 49),(R (R Z4044 u72 72) u126 126)⟩,⟨⟨Z696,(R (R Z5414 u120 120) u127 127),Z696,Z696⟩,⟨(R Z1866 u108 108),Z6840,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u103 Z2829 103),(R Z4420 u127 127)⟩,⟨⟨Z998,Z5592,Z998,Z998⟩,⟨Z2050,(R (R Z7503 u24 24) u88 88),Z2050,Z2050⟩,Z3328,(R Z4770 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4822 u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),(R (R Z5643 u112 112) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2209,(R (R Z7576 u24 24) u88 88),Z2209,Z2209⟩,Z3462⟩,⟨⟨(R u65 Z233 65),(R Z5164 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5964,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u49 Z2490 49),Z3782⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5318,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1734,(R Z6496 u92 92),Z1734,Z1734⟩,Z2647,(R Z4227 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1948,(R (R Z6976 u24 24) u88 88),Z1948,Z1948⟩,Z2963,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4869 u72 72) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5697 u127 127),Z1128,Z1128⟩,⟨(R u44 Z2253 44),(R (R Z7661 u24 24) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3531⟩,⟨⟨(R Z294 u72 72),(R Z5203 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1400,Z6116,Z1400,Z1400⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨Z558,(R Z5348 u120 120),Z558,Z558⟩,⟨(R u103 Z1796 103),Z6620,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113),(R Z4294 u112 112)⟩,⟨⟨Z929,(R (R Z5508 u126 126) u127 127),Z929,Z929⟩,⟨(R u103 Z2007 103),Z7205,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3041,(R (R Z4667 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4903 u72 72) u126 126) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,(R (R Z5797 u106 106) u112 112),Z1187,Z1187⟩,(R u109 Z2319 109),Z3633⟩,⟨⟨(R u103 Z341 103),(R Z5230 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1483 29),Z6256,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z3886⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5389 u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u44 Z1832 44),(R (R Z6806 u24 24) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2770,(R Z4350 u112 112)⟩,⟨⟨Z980,(R (R Z5568 u106 106) u120 120),Z980,Z980⟩,⟨(R u103 Z2027 103),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3183,(R (R Z4716 u120 120) u126 126)⟩⟩,⟨⟨⟨Z141,Z5109,Z141,Z141⟩,⟨Z1307,(R (R (R Z5845 u106 106) u112 112) u126 126),Z1307,Z1307⟩,(R u45 Z2336 45),Z3710⟩,⟨⟨Z406,(R (R Z5293 u106 106) u112 112),Z406,Z406⟩,⟨(R u29 Z1567 29),(R (R Z6404 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2589 49),Z4132⟩,⟨⟨Z715,Z5425,Z715,Z715⟩,⟨(R Z1870 u108 108),Z6850,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2843,(R Z4451 u112 112)⟩,⟨⟨Z1005,Z5611,Z1005,Z1005⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z7508 u24 24) u88 88),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3375,(R (R Z4779 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4832 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z5652 u126 126) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2236 u108 108),(R (R (R Z7635 u24 24) u88 88) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3488⟩,⟨⟨Z261,(R (R Z5177 u106 106) u127 127),Z261,Z261⟩,⟨Z1362,(R (R Z5984 u24 24) u88 88),Z1362,Z1362⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨(R u12 Z513 12),(R Z5325 u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1754,(R Z6516 u92 92),Z1754,Z1754⟩,(R Z2652 u60 60),(R Z4240 u120 120)⟩,⟨⟨Z903,(R (R Z5489 u106 106) u112 112),Z903,Z903⟩,⟨Z1963,Z7082,Z1963,Z1963⟩,(R u124 Z2987 124),(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4875 u72 72) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5703 u120 120) u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z7674 u24 24) u88 88),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3540⟩,⟨⟨(R Z299 u72 72),Z5210,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z6187 u24 24) u88 88),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u49 Z2523 49),Z3874⟩,⟨⟨(R Z562 u76 76),(R Z5358 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u103 Z1809 103),Z6680,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2731,(R Z4306 u126 126)⟩,⟨⟨Z934,(R Z5525 u106 106),Z934,Z934⟩,⟨(R u103 Z2011 103),(R (R Z7215 u24 24) u88 88),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 Z3080 124),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5075,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5806 u127 127),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R u109 Z2323 109),Z3642⟩,⟨⟨(R u103 Z345 103),(R Z5242 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1497 93),Z6288,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),(R Z3996 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5401 u106 106) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u44 Z1838 44),(R (R Z6820 u24 24) u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2783 u120 120),(R Z4364 u126 126)⟩,⟨⟨Z985,(R Z5575 u126 126),Z985,Z985⟩,⟨Z2041,(R (R Z7339 u24 24) u88 88),Z2041,Z2041⟩,(R Z3235 u64 64),(R Z4755 u72 72)⟩⟩,⟨⟨⟨Z177,(R Z5114 u127 127),Z177,Z177⟩,⟨Z1321,(R (R (R Z5852 u106 106) u126 126) u127 127),Z1321,Z1321⟩,(R u109 Z2364 109),Z3735⟩,⟨⟨(R u65 Z446 65),(R Z5298 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6440,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113),Z4156⟩,⟨⟨(R Z746 u16 16),(R Z5430 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1905 109),Z6903,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2864 u24 24) u64 64),(R Z4462 u126 126)⟩,⟨⟨Z1018,(R Z5616 u127 127),Z1018,Z1018⟩,⟨(R u109 Z2122 109),(R Z7516 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3390,(R (R Z4792 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4845 u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5670 u126 126),Z1101,Z1101⟩,⟨(R Z2240 u108 108),(R (R (R Z7640 u24 24) u88 88) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3496⟩,⟨⟨Z269,(R (R Z5183 u112 112) u120 120),Z269,Z269⟩,⟨Z1369,Z6000,Z1369,Z1369⟩,(R u113 Z2511 113),Z3826⟩,⟨⟨(R u12 Z522 12),(R Z5333 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1762 u106 106),Z6540,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u124 Z2663 124),Z4256⟩,⟨⟨Z920,(R Z5494 u112 112),Z920,Z920⟩,⟨Z1971,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1971,Z1971⟩,Z3017,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4887 u72 72) u106 106) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,(R Z5768 u106 106),Z1160,Z1160⟩,⟨(R u45 Z2304 45),(R (R Z7683 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3575⟩,⟨⟨Z306,Z5216,Z306,Z306⟩,⟨(R u12 Z1416 12),Z6200,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u49 Z2527 49),Z3878⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5377 u112 112),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u44 Z1820 44),Z6732,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2745,Z4313⟩,⟨⟨Z960,(R Z5549 u126 126),Z960,Z960⟩,⟨(R u103 Z2016 103),(R (R Z7233 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4694 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5084 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),(R (R Z5812 u120 120) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2328 109),Z3649⟩,⟨⟨Z357,(R Z5256 u126 126),Z357,Z357⟩,⟨(R u29 Z1506 29),(R Z6360 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2558 113),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R Z692 u16 16),(R (R Z5408 u112 112) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1857,(R (R Z6825 u24 24) u88 88),Z1857,Z1857⟩,Z2789,(R Z4402 u112 112)⟩,⟨⟨Z991,(R (R Z5580 u112 112) u127 127),Z991,Z991⟩,⟨Z2046,Z7491,Z2046,Z2046⟩,Z3319,(R (R Z4764 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5126 u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1328,(R (R Z5858 u120 120) u126 126),Z1328,Z1328⟩,(R u45 Z2386 45),Z3759⟩,⟨⟨(R u12 Z471 12),(R (R Z5303 u112 112) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6460 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113),(R Z4176 u120 120)⟩,⟨⟨(R u80 Z757 80),(R Z5441 u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u109 Z1917 109),(R (R Z6947 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2921 113),Z4492⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5624 u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u44 Z2151 44),Z7533,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3434,(R (R Z4806 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4817 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5638 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u44 Z2197 44),(R (R Z7572 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3456⟩,⟨⟨(R u65 Z221 65),(R Z5160 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1353,Z1353⟩,(R u109 Z2421 109),Z3767⟩,⟨⟨Z502,Z5314,Z502,Z502⟩,⟨Z1729,(R (R Z6480 u24 24) u88 88),Z1729,Z1729⟩,Z2626,Z4208⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1945,Z6957,Z1945,Z1945⟩,(R u113 Z2939 113),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4862 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R (R Z5692 u106 106) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2247 44),(R (R Z7652 u24 24) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3512⟩,⟨⟨Z291,Z5193,Z291,Z291⟩,⟨Z1380,Z6024,Z1380,Z1380⟩,(R u113 Z2516 113),Z3854⟩,⟨⟨Z555,(R Z5345 u106 106),Z555,Z555⟩,⟨(R Z1788 u39 39),Z6584,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z2674 124),Z4280⟩,⟨⟨Z926,(R (R Z5502 u112 112) u127 127),Z926,Z926⟩,⟨Z1976,(R (R Z7176 u24 24) u88 88),Z1976,Z1976⟩,(R u124 Z3033 124),(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4897 u72 72) u112 112) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),(R Z5777 u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2315 109),Z7739,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨(R Z325 u39 39),Z5226,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1470 29),Z6244,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2532 49),Z3883⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5385 u112 112),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u44 Z1827 44),(R Z6768 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2750,Z4336⟩,⟨⟨Z970,(R Z5557 u126 126),Z970,Z970⟩,⟨(R u103 Z2024 103),Z7311,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3180 u64 64),(R (R Z4703 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5097 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R (R Z5841 u106 106) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2333 45),Z3689⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5281 u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),Z6380,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2579 49),(R (R Z4048 u72 72) u127 127)⟩,⟨⟨(R u80 Z708 80),(R (R Z5417 u126 126) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1867,Z6842,Z1867,Z1867⟩,(R u103 Z2832 103),Z4436⟩,⟨⟨Z999,(R Z5593 u112 112),Z999,Z999⟩,⟨(R Z2051 u39 39),(R (R Z7504 u24 24) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3335,(R Z4771 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4824 u72 72) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z5645 u112 112) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2230,Z7588,Z2230,Z2230⟩,Z3463⟩,⟨⟨Z244,(R (R Z5173 u106 106) u112 112),Z244,Z244⟩,⟨(R Z1358 u94 94),Z5968,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2492 49),Z3793⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5320 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1735,(R Z6500 u92 92),Z1735,Z1735⟩,(R Z2649 u60 60),(R Z4228 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5477 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1950,(R (R Z6977 u24 24) u88 88),Z1950,Z1950⟩,Z2965,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4871 u72 72) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5698 u112 112) u120 120),Z1140,Z1140⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z7662 u24 24) u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3533⟩,⟨⟨(R Z295 u72 72),(R Z5207 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1401,Z6172,Z1401,Z1401⟩,(R u113 Z2520 113),Z3866⟩,⟨⟨(R Z559 u76 76),(R Z5350 u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u103 Z1797 103),Z6660,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2713 113),(R Z4296 u112 112)⟩,⟨⟨Z930,(R Z5514 u106 106),Z930,Z930⟩,⟨(R u103 Z2008 103),Z7206,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3045,(R (R Z4668 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5058,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5798 u106 106) u120 120),Z1193,Z1193⟩,(R u109 Z2320 109),Z3635⟩,⟨⟨(R u103 Z342 103),Z5235,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),(R Z3980 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5397 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u44 Z1833 44),(R Z6807 u92 92),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2779,(R Z4351 u112 112)⟩,⟨⟨Z981,(R (R Z5570 u106 106) u126 126),Z981,Z981⟩,⟨(R u103 Z2028 103),(R (R Z7334 u24 24) u88 88),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z3232 u64 64),(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z5110 u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1309,(R (R (R Z5846 u106 106) u112 112) u127 127),Z1309,Z1309⟩,(R u45 Z2337 45),Z3726⟩,⟨⟨(R u65 Z434 65),(R (R Z5294 u106 106) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1568 29),(R Z6408 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2590 49),Z4136⟩,⟨⟨(R Z722 u94 94),(R Z5426 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,Z2846,(R Z4452 u112 112)⟩,⟨⟨Z1009,(R Z5612 u112 112),Z1009,Z1009⟩,⟨Z2083,(R (R Z7509 u24 24) u88 88),Z2083,Z2083⟩,Z3382,(R (R Z4780 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4833 u72 72) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5663,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2237 u108 108),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨Z262,(R Z5178 u112 112),Z262,Z262⟩,⟨Z1364,(R Z5988 u92 92),Z1364,Z1364⟩,(R u113 Z2508 113),Z3800⟩,⟨⟨(R u12 Z517 12),(R Z5326 u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1759 u106 106),(R Z6524 u92 92),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2653 u60 60),(R Z4248 u126 126)⟩,⟨⟨Z905,(R (R Z5490 u106 106) u120 120),Z905,Z905⟩,⟨Z1965,(R (R Z7083 u24 24) u88 88),Z1965,Z1965⟩,(R (R Z2997 u106 106) u126 126),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4883 u72 72) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1146 u94 94),(R (R Z5707 u126 126) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z2297 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3542⟩,⟨⟨Z300,Z5212,Z300,Z300⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z6188 u24 24) u88 88),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u49 Z2524 49),Z3875⟩,⟨⟨(R Z563 u76 76),Z5373,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1815,Z6696,Z1815,Z1815⟩,Z2734,(R Z4308 u126 126)⟩,⟨⟨Z936,Z5526,Z936,Z936⟩,⟨(R u103 Z2012 103),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u128 (R u124 Z3083 124) 128),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z5807 u112 112) u120 120),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u109 Z2324 109),Z3644⟩,⟨⟨(R u103 Z346 103),(R Z5243 u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1498 93),Z6352,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2555 113),(R Z4012 u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5403 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1848,(R (R Z6821 u24 24) u88 88),Z1848,Z1848⟩,(R (R Z2784 u120 120) u126 126),Z4372⟩,⟨⟨Z986,(R Z5576 u127 127),Z986,Z986⟩,⟨Z2043,(R (R Z7341 u24 24) u88 88),Z2043,Z2043⟩,Z3237,(R Z4759 u72 72)⟩⟩,⟨⟨⟨Z183,(R Z5120 u106 106),Z183,Z183⟩,⟨Z1322,(R (R Z5853 u112 112) u120 120),Z1322,Z1322⟩,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3741⟩,⟨⟨(R u65 Z447 65),(R Z5299 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6444,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113),(R Z4163 u106 106)⟩,⟨⟨(R Z747 u16 16),Z5433,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1906 109),Z6918,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2866 u24 24) u64 64),(R Z4464 u126 126)⟩,⟨⟨Z1019,(R Z5618 u106 106),Z1019,Z1019⟩,⟨(R Z2133 u106 106),Z7522,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3393,(R (R Z4794 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4847 u72 72) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5676 u120 120),Z1114,Z1114⟩,⟨Z2241,(R (R (R Z7641 u24 24) u88 88) u92 92),Z2241,Z2241⟩,Z3498⟩,⟨⟨Z281,(R (R Z5185 u112 112) u126 126),Z281,Z281⟩,⟨Z1370,Z6008,Z1370,Z1370⟩,(R u113 Z2512 113),Z3827⟩,⟨⟨Z531,Z5334,Z531,Z531⟩,⟨(R Z1763 u106 106),Z6548,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2664,Z4258⟩,⟨⟨Z921,(R Z5495 u120 120),Z921,Z921⟩,⟨Z1972,(R (R Z7110 u24 24) u88 88),Z1972,Z1972⟩,Z3018,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4888 u72 72) u106 106) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5769 u106 106) u112 112),Z1167,Z1167⟩,⟨(R u45 Z2305 45),(R Z7688 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3585⟩,⟨⟨Z308,(R Z5217 u112 112),Z308,Z308⟩,⟨(R u12 Z1421 12),Z6212,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u49 Z2528 49),Z3879⟩,⟨⟨(R u12 Z573 12),(R Z5378 u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1821,(R (R Z6736 u24 24) u88 88),Z1821,Z1821⟩,Z2746,Z4318⟩,⟨⟨Z962,(R Z5552 u106 106),Z962,Z962⟩,⟨(R u103 Z2020 103),(R (R Z7235 u24 24) u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4695 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5087 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R (R Z5813 u120 120) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2329,Z3651⟩,⟨⟨Z360,(R Z5272 u112 112),Z360,Z360⟩,⟨(R u29 Z1507 29),Z6364,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2575,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R Z693 u16 16),(R (R Z5410 u112 112) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1860,(R (R Z6826 u24 24) u88 88),Z1860,Z1860⟩,Z2792,(R Z4404 u112 112)⟩,⟨⟨Z992,(R (R Z5582 u120 120) u126 126),Z992,Z992⟩,⟨Z2047,Z7495,Z2047,Z2047⟩,Z3320,(R (R Z4766 u72 72) u126 126)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5128,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1330,(R (R Z5859 u120 120) u127 127),Z1330,Z1330⟩,(R u45 Z2394 45),Z3761⟩,⟨⟨(R u12 Z472 12),(R (R Z5305 u112 112) u126 126),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6464 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113),(R Z4184 u126 126)⟩,⟨⟨(R Z776 u95 95),Z5444,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1924,(R Z6948 u92 92),Z1924,Z1924⟩,(R u113 Z2927 113),(R Z4494 u112 112)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5633 u106 106) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u44 Z2152 44),Z7562,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3451,(R (R Z4808 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21091 ok21091)
