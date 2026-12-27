import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s36112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 8559928836122088685576) (lf 57349)) (node (lf 3825606695) (lf 864790095440904244) (lf 8781695128555888640080) (lf 3825606695)) (node (lf 17114325151) (lf 7895981169550786134046) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 891797947497889800) (lf 1990887) (lf 1990887))) (node (node (lf 1140924423) (lf 3506497) (lf 7305649320498383061004) (lf 1140924423)) (node (lf 61026184060943) (lf 963886879429279828) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 7822239236948668891180) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 747682760227078164) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3449251) (lf 7674737325460087685134) (lf 10134659219)) (node (lf 101716973740197) (lf 963864884028997648) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933397) (lf 9371954891426951331886) (lf 5704933397) (lf 5704933397)) (node (lf 66528306044981) (lf 1098968479434702884) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 33537050976269) (lf 138548934631452) (lf 7674728330355460833316) (lf 33537050976269)) (node (lf 1116998273120780468) (lf 8264852999531353325596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 1130531062973005892) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1335435) (lf 3440925) (lf 9002749773083725561864) (lf 1335435)) (node (lf 10920724719606016802824) (lf 864791188510081078) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1630403) (lf 1135006072747491358) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 639588121155059724) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 9076626823570268815372) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 1117010363385823299) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 9371846803936382615596) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 1130534358286712852) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312389) (lf 94568939094032) (lf 9002803822876323872788) (lf 10537312389)) (node (lf 34638441930775) (lf 900818886352863248) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 9371846808334429126708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 1130531060959739942) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572064459407374) (lf 954849988058832926) (lf 7674638259462424887334) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 7895990175650529263644) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1135024767264014408) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 1130533262130511942) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 7231952413996934955016) (lf 11074084997)) (node (lf 26941055131685) (lf 900827140743299136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7896161313535881281566) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130537656284774412) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3539291) (lf 6125057700878335901710) (lf 25840603766799)) (node (lf 4362477613) (lf 138555109081155) (lf 4362477613) (lf 4362477613)) (node (lf 1062970471896088716) (lf 7084360467899201519662) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17114718439) (lf 1044920335768289302) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044239291965446) (lf 123151745310736) (lf 8560117995003019984918) (lf 10256777044239291965446)) (node (lf 135801968418967) (lf 954868679756480528) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 8265006136212335362102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113039213253971786519593046) (lf 936845489918836784) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 417827) (lf 864785697394393132) (lf 8560118009296671146032) (lf 417827)) (node (lf 4094009373) (lf 8264961085922410414108) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 9372062998708729348180) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 1130534363923857512) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 9076734907762302648328) (lf 4764852231)) (node (lf 130304007577765) (lf 1144021520621748288) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 7084333445201925619756) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 882790748645785614) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3211631) (lf 8707610878401625505806) (lf 26939175854093)) (node (lf 16308936883) (lf 1144000075715018768) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 9150449847353957941294) (lf 6510223433) (lf 6510223433)) (node (lf 130857723298000) (lf 828752501791981604) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1237129) (lf 878297595318222876) (lf 6789194542823244169252) (lf 1237129)) (node (lf 8120639543) (lf 1008923970718318608) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248956272712) (lf 9150593966940080570422) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204310421687) (lf 936849887965347896) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3691372583) (lf 819750794189783086) (lf 9002947957855609290808) (lf 3691372583)) (node (lf 8523358271) (lf 1135023664799580188) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 698136016694919176) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 5239505895649074839560) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 7674512142180183867400) (lf 548883)) (node (lf 7046897703) (lf 954870335466537012) (lf 9076870070726705397868) (lf 7046897703)) (node (lf 11806208975238779568176) (lf 6715398556030482104350) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1044920334828765192) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 6494001588452941152268) (lf 9740205138888510980100)) (node (lf 91277957943850287122169894) (lf 1008922871206674499) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 9371765739143089799212) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 828747553519894548) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9002947934765865107470) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1144008871808172048) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 8264961099116549947444) (lf 7852433429) (lf 7852433429)) (node (lf 112434528969722038816768052) (lf 1130500274633703462) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 774706001822973982) (lf 8707755005684329529380) (lf 10478164998020038606860)) (node (lf 516139) (lf 6641602571436743295004) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 9150593972437638709312) (lf 1728667) (lf 1728667)) (node (lf 991349) (lf 1130534361507938372) (lf 991349) (lf 991349)))) (node (node (node (lf 1089541) (lf 3359007) (lf 7305658325498614562824) (lf 1089541)) (node (lf 1400875) (lf 963870381587324982) (lf 1400875) (lf 1400875)) (node (lf 11953940565910847266882) (lf 8264961087021922041886) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652990688889487364) (lf 3375445) (lf 9076861010750892507148) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 1144031961552699427) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13624713357) (lf 1135023665873322028) (lf 13624713357) (lf 13624713357)) (node (lf 2072813) (lf 738675561106538518) (lf 2072813) (lf 2072813))) (node (node (lf 14295408773) (lf 98960543219728) (lf 6125057705276382412822) (lf 14295408773)) (node (lf 65424633159703) (lf 1116991671687872528) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 9371900851529957670964) (lf 7986667591) (lf 7986667591)) (node (lf 134705544077493) (lf 1130534359494672422) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302685) (lf 1008895937332641822) (lf 9076590809066900946982) (lf 1302685)) (node (lf 1466523) (lf 9371729701549977747484) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 9371954905720602493000) (lf 16980353181) (lf 16980353181)) (node (lf 136905574121656) (lf 1130538759688732742) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8707691939896383438856) (lf 13221601413)) (node (lf 59926672416781) (lf 963875879145463872) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 9371900839435329765406) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 738668406630473742) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080497675) (lf 3195235) (lf 7305649321597894688782) (lf 2080497675)) (node (lf 11215908654132681342992) (lf 139654889193507) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436399631) (lf 9150395804158429397038) (lf 5436399631) (lf 5436399631)) (node (lf 140203773452463) (lf 1071941933532561430) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 16912769040) (lf 9076734915458884042774) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 138551350525968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167561) (lf 7896107283534492270646) (lf 5839167561) (lf 5839167561)) (node (lf 113039213253971785714155574) (lf 1062946279485440048) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1466531) (lf 954857684640227372) (lf 9076626843361478115376) (lf 1466531)) (node (lf 16980123837) (lf 7822284264148849655836) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 9371954913417183887446) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678910) (lf 1130538761970434152) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 6124958620587021942796) (lf 9597689991)) (node (lf 130304812884133) (lf 963880277192015907) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 1135002775152082988) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 936833944174329870) (lf 8121032807) (lf 8121032807))) (node (node (lf 44533509398543) (lf 3342703) (lf 7674638246268285353998) (lf 44533509398543)) (node (lf 1482805) (lf 864777994168942608) (lf 1482805) (lf 1482805)) (node (lf 1513262256791027728) (lf 8265042160611307880494) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 130857454665904) (lf 891802890870751259) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1515669) (lf 864776894858919964) (lf 8560081973902582349860) (lf 1515669)) (node (lf 8120705081) (lf 1117015860944044048) (lf 8120705081) (lf 8120705081)) (node (lf 1007709) (lf 1144052856032051254) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363734) (lf 1062950677531951160) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100617059360903) (lf 954858784151855150) (lf 9002902928456405270596) (lf 100617059360903)) (node (lf 4228243487) (lf 1135024764311224348) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 698140414741495816) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7305541231908302716936) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 6125057697579801018376) (lf 1204357)) (node (lf 7046832165) (lf 1008913530995081268) (lf 7046832165) (lf 7046832165)) (node (lf 12953559217) (lf 8264925058224903012382) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1071941932593037320) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3342661) (lf 7674638245168773726220) (lf 1006739467)) (node (lf 97318524510375) (lf 1117009268907638868) (lf 97318524510375) (lf 97318524510375)) (node (lf 936859236700815496) (lf 8265006130714777223212) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639370194860933164) (lf 891797948303196180) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46732801187861) (lf 3473791) (lf 6125057704176870785044) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 954858784151683088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 8265006135112823734324) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320629) (lf 882796796832153638) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 103914386137229) (lf 878297595452440606) (lf 8707800041680603316260) (lf 103914386137229)) (node (lf 1007659) (lf 8264916049926136627228) (lf 1007659) (lf 1007659)) (node (lf 1810525) (lf 9372062987713613070400) (lf 1810525) (lf 1810525)) (node (lf 991337) (lf 1130538759554515012) (lf 991337) (lf 991337)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 9002758780282980319240) (lf 4630585349)) (node (lf 11745468587) (lf 1116992774085738550) (lf 11745468587) (lf 11745468587)) (node (lf 14295834821) (lf 7896071241543333707806) (lf 14295834821) (lf 14295834821)) (node (lf 15906676933) (lf 882790748511567884) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988683) (lf 3178841) (lf 6051207674188580175886) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 1117015860944044099) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906513037) (lf 1135024765384966188) (lf 15906513037) (lf 15906513037)) (node (lf 139104127590573) (lf 1130500273559961622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 107215269134352) (lf 7674584207470803320854) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 900819985864507408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 9150593965840568942644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150688575524852891828) (lf 828759098861748272) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1843359) (lf 138549068849182) (lf 8707691956389057855526) (lf 1843359)) (node (lf 2056347) (lf 7896017197248293535772) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 8265105231896812109908) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 1071971070926241872) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3440943) (lf 7674728314962298044424) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 1116998271643877440) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 9371909846634584522782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3178857) (lf 9002749776382260445198) (lf 96217938911367)) (node (lf 12953460909) (lf 774704900767711248) (lf 12953460909) (lf 12953460909)) (node (lf 7449698319) (lf 7896026214343152943150) (lf 7449698319) (lf 7449698319)) (node (lf 16040960177) (lf 1107970730551590934) (lf 16040960177) (lf 16040960177))) (node (node (lf 118209782145171) (lf 139646432993296) (lf 6789149506826970382372) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1117002666804314128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885321) (lf 9371846809433940754486) (lf 8120885321) (lf 8120885321)) (node (lf 136905775538359) (lf 1098975076504469552) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 8560226095687728234544) (lf 99517413499013)) (node (lf 12684992669) (lf 1135012669683138588) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 1135043460572577888) (lf 794719) (lf 794719)) (node (lf 8523817057) (lf 1130537662727225452) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8559928838321111941132) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 1008916280780783688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 7822230229749414133804) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1062934733740933134) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398537) (lf 3309941) (lf 9076590795872761413646) (lf 44533509398537)) (node (lf 64325255864357) (lf 1116979577059786768) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 1135023666007539758) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 936838892849070116) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 954848888547205148) (lf 9076590807967389319204) (lf 1269787)) (node (lf 136901614297269) (lf 1144050653250650128) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 9150485886046581620800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957162926262) (lf 1130537659237564472) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1035927981531652258) (lf 1116988376039227438) (lf 9076861041537218084932) (lf 1035927981531652258)) (node (lf 12953575599) (lf 9371954881531346681884) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 747682759421771784) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 5534662808028219293704) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 7305649318299359805448) (lf 1204359)) (node (lf 3825606665) (lf 138551552802868) (lf 3825606665) (lf 3825606665)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1107970729612066824) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3293511) (lf 7305739392490930634764) (lf 9597722763)) (node (lf 131403519221903) (lf 1144030862041055299) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249731208) (lf 7822320301741961707564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941739) (lf 1130531059751780372) (lf 1941739) (lf 1941739))) (node (node (lf 10537312403) (lf 89620666875920) (lf 7674584206371291693076) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 138550142418960) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 7822320306140008218676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 1130512369261789222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551816850382935736334) (lf 878301993499017246) (lf 9076843009546522525732) (lf 10551816850382935736334)) (node (lf 1548459) (lf 6715398554930970476572) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554745) (lf 1044943975603830854) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 7674638242969750470664) (lf 4630683653)) (node (lf 15772016811) (lf 1144014371850010678) (lf 15772016811) (lf 15772016811)) (node (lf 125907571875973) (lf 8265042151815214858270) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611119757) (lf 3359067) (lf 7305586271203111387150) (lf 11611119757)) (node (lf 26941189365777) (lf 138553499082848) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472298791108) (lf 9371954890327439704108) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8523735087) (lf 1130511268676403222) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 116553870237712) (lf 6789194535126662774806) (lf 47832447049751)) (node (lf 135802102669479) (lf 1116992771199516688) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 9372062981116543303732) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 891809487940616219) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 123158188507292) (lf 783720904101576748) (lf 8560226090190170095654) (lf 123158188507292)) (node (lf 4362575917) (lf 9371756723147742019612) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 9150593983432754987092) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054703804) (lf 1130538760359821392) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8781541966586139164680) (lf 2617319431)) (node (lf 95119232770189) (lf 138551350550592) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 1135043456143392798) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 792711607997562894) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115988618) (lf 3244397) (lf 7231871352502177021966) (lf 95668115988618)) (node (lf 7717953587) (lf 963856087935844368) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879407054862) (lf 7379562416274619760686) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906709713) (lf 1130494776941264932) (lf 15906709713) (lf 15906709713))) (node (node (lf 7896026205551422750854) (lf 878288799225069596) (lf 8560036937906308562980) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 1008922871206674448) (lf 3825655861) (lf 3825655861)) (node (lf 12691900407449786155080) (lf 8265105215404137693238) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440087) (lf 882806692436803640) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1026915284114751620) (lf 1144008874291871788) (lf 7674737348549831868472) (lf 1026915284114751620)) (node (lf 1564735) (lf 8265042150715703230492) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 108862054031430) (lf 15101321425) (lf 15101321425)) (node (lf 211114689232960) (lf 1130537662861443182) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 7674521151578461880332) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 138551888470088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 1135006073687015468) (lf 7047028745) (lf 7047028745)) (node (lf 16712016073) (lf 1130537656418992142) (lf 16712016073) (lf 16712016073))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 8560117990604973473806) (lf 10035389090457605750792)) (node (lf 93091568025198314593337380) (lf 810742494416699408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1135024765519183918) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 1062939682415673380) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 1008892084880957468) (lf 8560118002699601379364) (lf 1302683)) (node (lf 12953526453) (lf 7084261378811794538524) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 8265096213702441074752) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 1130512371275055172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3288653861) (lf 138551552753710) (lf 9076734941847163109446) (lf 3288653861)) (node (lf 12819292319) (lf 6420241643651337650206) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 828747552714588168) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6789041405042750504968) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8707502788712033533960) (lf 155653)) (node (lf 3288653833) (lf 864790088998453300) (lf 9003056057440805912656) (lf 3288653833)) (node (lf 9371810785588483047582) (lf 8264916051025648255006) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892547) (lf 1130512367248523272) (lf 1892547) (lf 1892547))) (node (node (lf 1140924421) (lf 3522881) (lf 7674584201973245181964) (lf 1140924421)) (node (lf 61026049810471) (lf 963886874261880899) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 7896026213243641315372) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1130494775867523092) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3187075) (lf 8560181040999756775438) (lf 12013707411)) (node (lf 134702322573477) (lf 1008900880973791248) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1135043457217134638) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 1107975678689460260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478020865789331144716) (lf 1144003926019784732) (lf 8560172045895129923620) (lf 10478020865789331144716)) (node (lf 499763) (lf 9150296715071022415900) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 9150548936441364922432) (lf 1826971) (lf 1826971)) (node (lf 8121147497) (lf 1062957274601717828) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597579) (lf 3473693) (lf 6494001586253917896712) (lf 1597579)) (node (lf 10920940896786848202788) (lf 878307492667850806) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1663171) (lf 9371756724247253647390) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 698139315498287116) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3490127) (lf 7674728317161321299980) (lf 1155085)) (node (lf 131403384938639) (lf 138552827732054) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415749) (lf 7896161321232462676012) (lf 14027415749) (lf 14027415749)) (node (lf 16980484325) (lf 1098963531162615828) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147990677) (lf 95668450738192) (lf 7674728321559367811092) (lf 12147990677)) (node (lf 31339772698647) (lf 954862082686615568) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 8265096207105371308084) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 1062940781927301158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 963857187447529502) (lf 8560081975002093977638) (lf 10671546511)) (node (lf 1564827) (lf 8264925057125391384604) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 9371909869724328706120) (lf 14832803997) (lf 14832803997)) (node (lf 136905708437688) (lf 1130534361642156102) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 7305739390291907379208) (lf 13221568645)) (node (lf 24741897609229) (lf 954868685058244672) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839069255) (lf 8265096195010743402526) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1107970729880502284) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080514063) (lf 3318163) (lf 6493992582353198022670) (lf 2080514063)) (node (lf 3288702993) (lf 138555109695608) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472298741900) (lf 7822230230848925761582) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040911023) (lf 1130531059885998102) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 123158389325840) (lf 9076626829067826954262) (lf 14429642899)) (node (lf 105015642742935) (lf 963875879145439248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 9150449851752004452406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113039213253971786519593014) (lf 1130517867491098672) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1351843) (lf 878307491996762156) (lf 8707691961886615994416) (lf 1351843)) (node (lf 12953559221) (lf 1135007172124917788) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1144052858045317204) (lf 17114603743) (lf 17114603743)) (node (lf 8523800687) (lf 1099005862830047336) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 9076842994153359736840) (lf 2617434119)) (node (lf 103915728511117) (lf 954873077803057187) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 7895990184446622285868) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3244399) (lf 9076545759876487626766) (lf 44531361898509)) (node (lf 12282388627) (lf 774706000279355408) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 1135012670891098158) (lf 5436416017) (lf 5436416017)) (node (lf 130857723297968) (lf 828752499644497956) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1515671) (lf 810737553593761820) (lf 7231916400593078714404) (lf 1515671)) (node (lf 4362543157) (lf 1117010363385823248) (lf 4362543157) (lf 4362543157)) (node (lf 1549304248956256328) (lf 1135030263614275638) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204310323415) (lf 1130517868027969592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6912663591) (lf 864786796906020910) (lf 9076861034940148318264) (lf 6912663591)) (node (lf 4228309039) (lf 9371900838335818137628) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 1130481580922486792) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 6124949611188743929864) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 7674521149379438624776) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 963869282075697204) (lf 9076897092324469669996) (lf 7046750217)) (node (lf 12953575609) (lf 7084333437505344225310) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3227973) (lf 7674593209172499939340) (lf 13490004103)) (node (lf 91277957880799342247591950) (lf 1008922877850550356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 7379562415175108132908) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1130504671472320532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3383707) (lf 9076734911060837531662) (lf 1220629)) (node (lf 134702591025301) (lf 819750793317302288) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 1135007173735530548) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087123332661300) (lf 828753601303609382) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 85837127663780156267462668) (lf 878296495940796446) (lf 8781541981979301953572) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 7084324429206577840156) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1135030264285364288) (lf 2056395) (lf 2056395)) (node (lf 8121131065) (lf 1098986071620747332) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 872488965) (lf 3408159) (lf 7674593206973476683784) (lf 872488965)) (node (lf 3154485291) (lf 963877534855512118) (lf 3154485291) (lf 3154485291)) (node (lf 11953868501719538221060) (lf 1135007172259135518) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241477) (lf 1130494775330652172) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652997286160605188) (lf 3424597) (lf 6051198666989325418510) (lf 9887652997286160605188)) (node (lf 8781442908838841073806) (lf 1144031961552699459) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906513093) (lf 9371900847131911159852) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 747682760361295894) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295670933) (lf 100066497314832) (lf 6493992586751244533782) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 138550545121296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839052823) (lf 8265105214304626065460) (lf 5839052823) (lf 5839052823)) (node (lf 9298276040563618513108) (lf 1098969578946330662) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12953313437) (lf 1008893184392585246) (lf 7305739406784581795878) (lf 12953313437)) (node (lf 2056371) (lf 7084360458003596869660) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1135043458961965128) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 1044949473161969744) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 9002839845076273135624) (lf 11074183301)) (node (lf 59926403915789) (lf 963877535526600768) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 8265105202209998159902) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 738675560569667598) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 3228003) (lf 7674584203072756809742) (lf 3154370575)) (node (lf 106114751783085) (lf 139654889496702) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005647) (lf 1135006073821233198) (lf 6376005647) (lf 6376005647)) (node (lf 1144045712696983726) (lf 1130534358420930582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429905047) (lf 16911982608) (lf 9076861016248450646038) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1144019866924613648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 8265042165009354391606) (lf 8120885333) (lf 8120885333)) (node (lf 113039213249465437307715638) (lf 1130533260654116912) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1351717) (lf 963864884028997667) (lf 7305793455477668479024) (lf 1351717)) (node (lf 12685058221) (lf 7896071240443822080028) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1135043459901489238) (lf 17114587295) (lf 17114587295)) (node (lf 1148555360443547838) (lf 1071986464089030764) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 6493893502061884063756) (lf 10134560903)) (node (lf 130303739076749) (lf 963880277192015939) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 9371729710346070769708) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 1130517865209397262) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175837705) (lf 3482023) (lf 8560081961807954444302) (lf 26939175837705)) (node (lf 31339638579237) (lf 954849988058529808) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206729) (lf 1135017068937674798) (lf 15101206729) (lf 15101206729)) (node (lf 129757943038128) (lf 891802896575283236) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12416360585) (lf 878307490923020316) (lf 8707655926492527198244) (lf 12416360585)) (node (lf 11511308769138242404404) (lf 138553498271760) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778267) (lf 7822320312737077985344) (lf 778267) (lf 778267)) (node (lf 9372063017957968363702) (lf 1130533261190987832) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875364007) (lf 954870335063883822) (lf 9076689904751377694788) (lf 127005875364007)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1130485978969063432) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 7674476113383164837896) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 6493992579054663139336) (lf 1335429)) (node (lf 3825508361) (lf 1116991671687995444) (lf 3825508361) (lf 3825508361)) (node (lf 12953526449) (lf 9150368773764572102686) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 1130534357481406472) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3162439) (lf 9002803818478277361676) (lf 2885787659)) (node (lf 105015240155303) (lf 138552693514324) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 9150449846254446313516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639370194860933164) (lf 1130512368053829652) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 6493992585651732906004) (lf 10182836931262867980292)) (node (lf 9002857885867424759972) (lf 963865983540641808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 9150449850652492824628) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1130511269750145062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414155484147122316) (lf 810737553727979550) (lf 8781587017975575740452) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 9150359765465805717532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1144052856703139904) (lf 6510321749) (lf 6510321749)) (node (lf 991289) (lf 936857584546742342) (lf 991289) (lf 991289)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 6789194527430081380360) (lf 1409392645)) (node (lf 11611234443) (lf 138550680248374) (lf 11611234443) (lf 11611234443)) (node (lf 15369576645) (lf 8265006123018195828766) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 891797947766325260) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3211609) (lf 6124994650483552600078) (lf 95118293049477)) (node (lf 1450033) (lf 138553498271779) (lf 1450033) (lf 1450033)) (node (lf 15906611397) (lf 9371909854331165917228) (lf 15906611397) (lf 15906611397)) (node (lf 16980484269) (lf 828747553654112278) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230220957683957892) (lf 109962102112272) (lf 8560027923010472411158) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 954863182198259728) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1135030263480057908) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 1130504673351368752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1581213) (lf 1144003926154002462) (lf 8781478932684030279718) (lf 1581213)) (node (lf 9224227824150015983770) (lf 8264952078723155656732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 9150548947436481200212) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 1130534362313244752) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8560172030501967134728) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1116998268757762112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 9150593953745941037086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 747675611723776014) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3211625) (lf 9076536752677232869390) (lf 783713206178758790)) (node (lf 105564995961004) (lf 864776894657298448) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449665551) (lf 8264961095818015064110) (lf 7449665551) (lf 7449665551)) (node (lf 16040927441) (lf 1130538756467507222) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985488007) (lf 139651063988240) (lf 7231871364596804927524) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 138551887462416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 8265096208204882935862) (lf 6510256201) (lf 6510256201)) (node (lf 140204444672231) (lf 1130537658700693552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125906229502117) (lf 1116987276527599660) (lf 9076861030542101807152) (lf 125906229502117)) (node (lf 16980091053) (lf 9371810766343270563868) (lf 16980091053) (lf 16980091053)) (node (lf 6510321745) (lf 9372063005305799114848) (lf 6510321745) (lf 6510321745)) (node (lf 8523817025) (lf 1108015261108060268) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 6051198665889813790732) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1117002666804314179) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 7896017206044386557996) (lf 7047094345) (lf 7047094345)) (node (lf 16712016101) (lf 1071941932995690510) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035244958226898321416) (lf 3162487) (lf 7231952417295469838350) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 138549068546064) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9371900848231422787630) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1130517866685792292) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 963856087935901724) (lf 7231952429390097743908) (lf 237595)) (node (lf 12953526455) (lf 139654889193488) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1135017070145634368) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 1130538758749208632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035923583015338118) (lf 1116988373153112110) (lf 8560226107782356140102) (lf 1035923583015338118)) (node (lf 12953575583) (lf 1135043456009175068) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 6051171642093026263048) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 7674584199774221926408) (lf 1335431)) (node (lf 7046897713) (lf 1144013272338382900) (lf 7046897713) (lf 7046897713)) (node (lf 614467) (lf 7822230222052832739358) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130538755527983112) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3342663) (lf 7674674273965792755724) (lf 13624254603)) (node (lf 96218744414351) (lf 1008923975214694486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 8265042159511796252716) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1062934734143586324) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147925139) (lf 85766403489808) (lf 8560027921910960783380) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 1144009971319816208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 8265042163909842763828) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028021) (lf 936839992360697894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 9076861023945032040484) (lf 10551960965571011592206)) (node (lf 1548443) (lf 7084333436405832597532) (lf 1548443) (lf 1548443)) (node (lf 1843421) (lf 1135023667752370248) (lf 1843421) (lf 1843421)) (node (lf 136905775456441) (lf 1044943973456347206) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 8560081958509419560968) (lf 4630814725)) (node (lf 15771984011) (lf 1144014369366499382) (lf 15771984011) (lf 15771984011)) (node (lf 15369674949) (lf 9150485867354883948574) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041038983332) (lf 1062934733606715404) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907278172292) (lf 3391835) (lf 7674521152677973508110) (lf 774704907278172292)) (node (lf 4362477615) (lf 1144037461594194016) (lf 4362477615) (lf 4362477615)) (node (lf 990906280788394124) (lf 1135043457082916908) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13503584176538450182190) (lf 891797948437413910) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10256632915856606773254) (lf 117653516083216) (lf 7305703369191469744150) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 138550679355408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 1144052855897833524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511223) (lf 891809493645049904) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 303139) (lf 878297596391964716) (lf 9076861025044543668262) (lf 303139)) (node (lf 4362575901) (lf 7084369465202851627036) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 1135030265627541588) (lf 1040479) (lf 1040479)) (node (lf 1139548161054572732) (lf 1062977065811017832) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 9076689871766028861448) (lf 4764803079)) (node (lf 130303739125925) (lf 138551552901184) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 9372062969021915398174) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1130500273023090702) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988614) (lf 3260781) (lf 7305658328797149446158) (lf 95668115988614)) (node (lf 92487031301390908245950482) (lf 1008892084880637968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879407022094) (lf 7822284274044454305838) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906709681) (lf 792723704772952100) (lf 15906709681) (lf 15906709681))) (node (node (lf 1237141) (lf 774708756574732316) (lf 8707610890496253411364) (lf 1237141)) (node (lf 66524279136309) (lf 1117009263874179088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549291054145634376) (lf 9150548930943806783542) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775440055) (lf 1130511270958104632) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026919682161262724) (lf 1144008871808360492) (lf 8560181064089500958776) (lf 1026919682161262724)) (node (lf 4362592311) (lf 9150485866255372320796) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 130852286586990) (lf 15101305041) (lf 15101305041)) (node (lf 211114286383168) (lf 1108016360619688046) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 6125057699778824273932) (lf 13356032135)) (node (lf 1433647) (lf 1144024264971190339) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 9371756731943835041836) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 698140415546802196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389090457605734408) (lf 3277175) (lf 9002839848374808018958) (lf 10035389090457605734408)) (node (lf 93091568025198314593337364) (lf 819749693805658128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9371909855430677545006) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1130533259848810532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1116982328255512604) (lf 8707691955289546227748) (lf 1269907)) (node (lf 136902151184565) (lf 7379409283991684235292) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 9150539929242110165056) (lf 1810587) (lf 1810587)) (node (lf 8121147509) (lf 936856485035114564) (lf 8121147509) (lf 8121147509))) (node (node (lf 3825524773) (lf 1144009973803499566) (lf 8781695123058330501190) (lf 3825524773)) (node (lf 17114325175) (lf 7084324430306089467934) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130504670667014152) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 7231763262812585050120) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 9002650693891923230728) (lf 155655)) (node (lf 7046832167) (lf 900827139937992756) (lf 9076861048134287851600) (lf 7046832167)) (node (lf 1581121) (lf 1135001674700914718) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 936833943771676680) (lf 1892515) (lf 1892515))) (node (node (lf 40133315338245) (lf 3547567) (lf 9002749775282748817420) (lf 40133315338245)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 792718756500865044) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3219847) (lf 9076689875064563744782) (lf 12013723795)) (node (lf 103916265447589) (lf 1116987273641295888) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 9372062977818008420398) (lf 7852433477) (lf 7852433477)) (node (lf 13724918087124272316500) (lf 1130538757407031332) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10478164980977407000588) (lf 1144000075715338268) (lf 7674737337554715590692) (lf 10478164980977407000588)) (node (lf 499755) (lf 1134993977985187868) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1135024766727143488) (lf 1728715) (lf 1728715)) (node (lf 8121147449) (lf 1130533261996294212) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1335443) (lf 3490077) (lf 6789149491433807593480) (lf 1335443)) (node (lf 10920940896786848202760) (lf 954863182198366262) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1728707) (lf 7084369466302363254814) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130484879725854732) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3539279) (lf 7674737324360576057356) (lf 15944059559947)) (node (lf 131404458745999) (lf 138552827101251) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415693) (lf 8265096202707324796972) (lf 14027415693) (lf 14027415693)) (node (lf 1941733) (lf 1130537656821645332) (lf 1941733) (lf 1941733))) (node (node (lf 14295474325) (lf 107214061027344) (lf 9002947938064399990804) (lf 14295474325)) (node (lf 65424767508519) (lf 963869282075574288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 9150539922645040398388) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1130533259983028262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579343) (lf 963857187447791646) (lf 8707655927592038826022) (lf 14966579343)) (node (lf 2056383) (lf 9150368772665060474908) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 9150593976835685220424) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933496) (lf 1098987171132375110) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7674674271766769500168) (lf 10000375941)) (node (lf 26941055082509) (lf 954868679756505152) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9150539910550412492830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 698139315632504846) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3514795) (lf 6789140487533087719438) (lf 3154255887)) (node (lf 35737416605713) (lf 1144050653250650179) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436432399) (lf 7896017207143898185774) (lf 5436432399) (lf 5436432399)) (node (lf 17114718383) (lf 1062934734277804054) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 136350381572112) (lf 7674737329858134196246) (lf 12282224791)) (node (lf 135802505322663) (lf 1008911876090232848) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1135012671427969078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213253971786519461942) (lf 1044931880975925296) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1368227) (lf 900814494413422636) (lf 8781478938181588418608) (lf 1368227)) (node (lf 12953559213) (lf 9371765730346996776988) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 9150593984532266614870) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 1130537662458789992) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 9076861008551869251592) (lf 4764917767)) (node (lf 130304007577741) (lf 954873077803057219) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3285391) (lf 6789194530728616263694) (lf 26939175854089)) (node (lf 16308953267) (lf 783713199668314128) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 9371810776238875213870) (lf 6510223377) (lf 6510223377)) (node (lf 1071986469257216176) (lf 1130504672546062372) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12416376969) (lf 819744752848519196) (lf 7305703376888051138596) (lf 12416376969)) (node (lf 66524816023605) (lf 138552827101200) (lf 66524816023605) (lf 66524816023605)) (node (lf 778333) (lf 9371954895824997842998) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1044936279022436408) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628540203047) (lf 878307492130979886) (lf 7674737355146901635140) (lf 56628540203047)) (node (lf 4228309023) (lf 8265105201110486532124) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 698139315229851656) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 8559964864919107715080) (lf 1106053)) (node (lf 3825606693) (lf 1008905283517022260) (lf 3825606693) (lf 3825606693)) (node (lf 12953575601) (lf 7379481342685233922078) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 1062934733338279944) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3260741) (lf 8560036924712169029644) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 1117009266760155220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 7822284272944942678060) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 882790749048438804) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 3408255) (lf 9076842997451894620174) (lf 29139004465171)) (node (lf 134702859460757) (lf 864786790262095888) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 7379562419573154644020) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 828753599156125734) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312397) (lf 783715955963707422) (lf 9076689887159191650340) (lf 10537312397)) (node (lf 417835) (lf 7822194192156302082076) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 9371954901322555981888) (lf 1663131) (lf 1663131)) (node (lf 8121131113) (lf 1130537660042870852) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 8560036922513145774088) (lf 1409359877)) (node (lf 3154468875) (lf 1008906383028650038) (lf 3154468875) (lf 3154468875)) (node (lf 11953940559313576148996) (lf 7379562407478526738462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 792718755963994124) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3539285) (lf 6124985643284297842702) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 1144031966183538774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027366541) (lf 8265105209906579554348) (lf 14027366541) (lf 14027366541)) (node (lf 1941677) (lf 1130494776001740822) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626117) (lf 105564055535632) (lf 6789140491931134230550) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 1144013269854748688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667543) (lf 1135024765921837108) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040563618513076) (lf 1130537658029604902) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15100797085) (lf 1116979577060089886) (lf 7674674288259443916838) (lf 15100797085)) (node (lf 1400987) (lf 7379508363183486566428) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 9372062992111659581512) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 1130531063778312272) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 9076626821371245559816) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 1008911880586788928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 9150548917749667250206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 738668412469018638) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 8560027918612425900046) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 139654889193539) (lf 11879702701) (lf 11879702701)) (node (lf 7449747471) (lf 9371756733043346669614) (lf 7449747471) (lf 7449747471)) (node (lf 16040960233) (lf 1098963531296833558) (lf 16040960233) (lf 16040960233))) (node (node (lf 100615985488019) (lf 16913031184) (lf 9076897045045469675542) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 963880277192015888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 9150485880549023481910) (lf 6510272585) (lf 6510272585)) (node (lf 140204444672243) (lf 1071953478740197424) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3557138469) (lf 963864884029186092) (lf 7674737344151785357360) (lf 3557138469)) (node (lf 12685058205) (lf 8265006121918684200988) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 9372062999808240975958) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 1130534364192292972) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 7231763265011608305676) (lf 11208302727)) (node (lf 130304812884109) (lf 963880284506996808) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047028805) (lf 7084360466799689891884) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 1044920335231418382) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361882121) (lf 3195253) (lf 8707655914397899292686) (lf 44531361882121)) (node (lf 29140480991253) (lf 963857187447488528) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712329) (lf 9371846805035894243374) (lf 1712329) (lf 1712329)) (node (lf 1990771) (lf 891802894427799588) (lf 1990771) (lf 1990771))) (node (node (lf 1515657) (lf 900809546141335580) (lf 8781442902787499622436) (lf 1515657)) (node (lf 106115288719541) (lf 1144037459110920208) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 7896107289032050409536) (lf 680011) (lf 680011)) (node (lf 9372063017957968232630) (lf 1071957876786708536) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005338427527) (lf 1008901984982138926) (lf 8560226106682844512324) (lf 127005338427527)) (node (lf 8523341855) (lf 9150593952646429409308) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 738675560167014408) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 8559919828922833928200) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 6789140484234552836104) (lf 1597573)) (node (lf 7046897701) (lf 138550546030644) (lf 7046897701) (lf 7046897701)) (node (lf 869299194305118384) (lf 1135002774212558878) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 1098963530357309448) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3211591) (lf 9076590794773249785868) (lf 5033271307)) (node (lf 97318524477583) (lf 138552692867139) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 1135012670756880428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 200118431989804) (lf 1130517865612050452) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 10182981046450943836164) (lf 3178881) (lf 6789140490831622602772) (lf 10182981046450943836164)) (node (lf 9002857885867424759956) (lf 1008901980485435408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1135012671293751348) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 891803996086911014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302559) (lf 819744752982736926) (lf 9002947946860493013028) (lf 1302559)) (node (lf 1564861) (lf 1135001674566696988) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 7896161336625625464904) (lf 6510321693) (lf 6510321693)) (node (lf 8121032761) (lf 936857582399258694) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7231916385199915925512) (lf 2483134469)) (node (lf 15772000427) (lf 138550679461942) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 9150449838557864919070) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1130512367516958732) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246853) (lf 3277145) (lf 6493929531958414721038) (lf 10537246853)) (node (lf 3288719405) (lf 138553498820704) (lf 3288719405) (lf 3288719405)) (node (lf 14832672909) (lf 9150593961442522431532) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 1130504671606538262) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 109964249595920) (lf 6494001593950499291158) (lf 1237015)) (node (lf 105015777091751) (lf 963870381587218448) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 9371954894725486215220) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 882802294390292528) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1843357) (lf 1144001175226966046) (lf 9076626837863919976486) (lf 1843357)) (node (lf 1548349) (lf 9150395794262824747036) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1135024768069320788) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 1130537660848177232) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 7674737322161552801800) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 1116999922857476160) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 1135030262003662878) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130494775464869902) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 3309929) (lf 6494001589552452780046) (lf 86871016292486)) (node (lf 1466419) (lf 900805692213133328) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 1135007173332877358) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040927409) (lf 747687708499165220) (lf 16040927409) (lf 16040927409))) (node (node (lf 118208171532423) (lf 734173611149213724) (lf 7305658340891777351716) (lf 118208171532423)) (node (lf 1515577) (lf 1144024264971190288) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 9150539923744552026166) (lf 8120967253) (lf 8120967253)) (node (lf 140204444672215) (lf 1107982275759226928) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 810742502000967812) (lf 138550009159724) (lf 7305793459875714990136) (lf 810742502000967812)) (node (lf 16980091037) (lf 7822320292945868685340) (lf 16980091037) (lf 16980091037)) (node (lf 794717) (lf 1144052858850623584) (lf 794717) (lf 794717)) (node (lf 8523620417) (lf 1130538762238869612) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 6493920523659648335884) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 1117002671837872200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 8264952087519248678956) (lf 5436416009) (lf 5436416009)) (node (lf 15638241481) (lf 1130534357884059662) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389073414974177288) (lf 3211639) (lf 7305739393590442262542) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 1144001175226662928) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 8265105211006091182126) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1044925283906158628) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 963856087936163868) (lf 7305739405685070168100) (lf 253979)) (node (lf 136902151184567) (lf 6346391615862070296604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 9371846814931498893376) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 891820488761327684) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981061849222) (lf 138550143377454) (lf 8781587036667273412678) (lf 1035927981061849222)) (node (lf 17114341567) (lf 9372062967922403770396) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 792718755695558664) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 6124958618387998687240) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 8560027915313891016712) (lf 1597575)) (node (lf 7046832137) (lf 1144013269854871604) (lf 7046832137) (lf 7046832137)) (node (lf 680003) (lf 7896017198347805163550) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 639588114712608780) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3359055) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 131403384971431) (lf 1008923970718318659) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 9150485875051465343020) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 1130533258775068692) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295408787) (lf 89620801110032) (lf 6494001592850987663380) (lf 14295408787)) (node (lf 1499191) (lf 819754091852234768) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 9150485879449511854132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 1130517866820010022) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 6789194543922755797030) (lf 10551960982613777399830)) (node (lf 2056381) (lf 7379481341585722294300) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 8265105225299742343240) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 1130531063107223622) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 8707655911099364409352) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 900825489529700416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295801989) (lf 1135017067863932958) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1071941932861472780) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3473755) (lf 8559964868217642598414) (lf 1171471)) (node (lf 3288719377) (lf 1144037459110920259) (lf 3288719377) (lf 3288719377)) (node (lf 1062963874826322060) (lf 9372062976718496792620) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114718443) (lf 1130512368188047382) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777031044682629126) (lf 117660831105040) (lf 9076590800270807924758) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 1144014369366392848) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 7379562420672666271798) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440148023) (lf 891809491497566256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 319523) (lf 810742501865848876) (lf 7305739412282139934768) (lf 319523)) (node (lf 4094074925) (lf 7379517370382741323804) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 9371954912317672259668) (lf 778271) (lf 778271)) (node (lf 1139548160517701820) (lf 1130533264412213352) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 8560226073697495678984) (lf 1543626759)) (node (lf 103915728511141) (lf 1144019869408149568) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 1144052854421438494) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 828747553117241358) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3309933) (lf 7674593210272011567118) (lf 783713206178758790)) (node (lf 12282405043) (lf 1116978477548142608) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879004368910) (lf 7896071250339426730030) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906513073) (lf 1130500274499485732) (lf 15906513073) (lf 15906513073))) (node (node (lf 10134659209) (lf 783715955829489692) (lf 9002758795676143108132) (lf 10134659209)) (node (lf 4362543159) (lf 138552692867088) (lf 4362543159) (lf 4362543159)) (node (lf 1549304248956272724) (lf 1135024766056054838) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775308983) (lf 891813891691561016) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 9076689898154307928120) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 1135017067729715228) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 698134917183275016) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162371) (lf 1130538762373087342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 6493992581253686394892) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1144024269602144328) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 7084369473998944649260) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1130485979774369812) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3309943) (lf 9076626824669780443150) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 864785690750451728) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 9150593962542034059310) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1071946881670430756) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1116978477548462108) (lf 9076626836764408348708) (lf 1269899)) (node (lf 16711622837) (lf 7822131141761518780444) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 1135023667215499328) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 1130517868833275972) (lf 8121147497) (lf 8121147497))) (node (node (lf 2617548809) (lf 1144009971319988270) (lf 9076861042636729712710) (lf 2617548809)) (node (lf 12819226783) (lf 7379472335485979164702) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 882790748243132424) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 7305550239107557474312) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286739) (lf 3375377) (lf 6493920521460625080328) (lf 286739)) (node (lf 3825524745) (lf 954862082686738484) (lf 9076861061328427384936) (lf 3825524745)) (node (lf 4362543153) (lf 9371720695450234617886) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1130517864806744072) (lf 1990891) (lf 1990891))) (node (node (lf 4899086345) (lf 3178821) (lf 9076536751577721241612) (lf 4899086345)) (node (lf 91276186993368266130636814) (lf 1008922875703066708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 1135007173198659628) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1130500273425743892) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3416479) (lf 8560226076996030562318) (lf 14161436819)) (node (lf 101716973625493) (lf 138550008184848) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 1144052855495180334) (lf 5704818709) (lf 5704818709)) (node (lf 13724918087124272185396) (lf 792724804284579878) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10478164998020038606868) (lf 774708756708950046) (lf 8560181053094384680996) (lf 10478164998020038606868)) (node (lf 516147) (lf 6420241642551826022428) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9371909865326282195008) (lf 2056403) (lf 2056403)) (node (lf 8121131113) (lf 1071964473856475204) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 7231871349203642138632) (lf 7158066364012550996100)) (node (lf 10920940896786848186376) (lf 963870386754863158) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1613893) (lf 7896026205547059920926) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3244369) (lf 8560226075896518934540) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 138552827994198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906463941) (lf 9150539918246993887276) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 1107970730417373204) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 98966985670672) (lf 9076861015148939018260) (lf 12147925125)) (node (lf 65424767508503) (lf 1008905279020367888) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151127) (lf 1135023666410192948) (lf 5839151127) (lf 5839151127)) (node (lf 139104664330421) (lf 1071947981182058534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 963877533244899358) (lf 9002803832771928522790) (lf 8191210140077751713934)) (node (lf 1466539) (lf 1135002774078341148) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 1135030264822235208) (lf 1810589) (lf 1810589)) (node (lf 136905708339384) (lf 1130537660177088582) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 8560117987306438590472) (lf 11074117765)) (node (lf 59926672416805) (lf 963875884313002048) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 1135023664933797918) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130485979371716622) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3162467) (lf 7231862345302922264590) (lf 25840603750411)) (node (lf 4362477585) (lf 1144050657881211000) (lf 4362477585) (lf 4362477585)) (node (lf 7449747527) (lf 8264952088618760306734) (lf 7449747527) (lf 7449747527)) (node (lf 140203773485231) (lf 1130533258909286422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 136347495456784) (lf 9002902903167637831702) (lf 14429708439)) (node (lf 135801968320663) (lf 1116998268757737488) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 9371810780636921724982) (lf 6510272597) (lf 6510272597)) (node (lf 113038991888536552793096246) (lf 1130531061630828592) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400995) (lf 954857689941966892) (lf 9002839867066505691184) (lf 1400995)) (node (lf 12953559197) (lf 7379562406379015110684) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 1135030265761759318) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678942) (lf 1108013062084804712) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 6051171644292049518604) (lf 4765048839)) (node (lf 103915460010125) (lf 954873085252239432) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416069) (lf 9150368781461153497132) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1130512367651176462) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3309935) (lf 7305703364793423233038) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 810734797835190288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7896107279136445759534) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723101360) (lf 882795697320525860) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1220745) (lf 864780749122306076) (lf 7674638258362913259556) (lf 1220745)) (node (lf 8120639541) (lf 1144031961552699408) (lf 8120639541) (lf 8120639541)) (node (lf 761939) (lf 1135043457754005558) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 1130531062167699512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952352403462) (lf 954858789453594670) (lf 8560181070686570725444) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 9150548916650155622428) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 1130484879457419272) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 7231754255613330292744) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 9076473698983914684424) (lf 1138821)) (node (lf 3288637449) (lf 1008905279020490804) (lf 3288637449) (lf 3288637449)) (node (lf 12953559225) (lf 7895990176750040891422) (lf 12953559225) (lf 12953559225)) (node (lf 8929278100447367282850) (lf 1130533257969762312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3293509) (lf 6789194529629104635916) (lf 109960357789828)) (node (lf 91277957943850287122137102) (lf 1117009263874179139) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 7896071249239915102252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 200118431989860) (lf 1130511268542185492) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 29139004465157) (lf 3441023) (lf 9076861011850404134926) (lf 29139004465157)) (node (lf 134702322458773) (lf 900815587817930768) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 7822284277342989189172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320661) (lf 1130504672680280102) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12684861581) (lf 783713201077731358) (lf 8560226089090658467876) (lf 12684861581)) (node (lf 1007667) (lf 7895981168451274506268) (lf 1007667) (lf 1007667)) (node (lf 9224371956932425629850) (lf 1135043458425094208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121131065) (lf 1107993270875504708) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 8707610875103090622472) (lf 2483101701)) (node (lf 7181033515) (lf 1008906378532118582) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 7822284265248361283614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 828747552983023628) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246859) (lf 3424599) (lf 6789068429939049660430) (lf 10537246859)) (node (lf 8781505959783715618958) (lf 1117015863829921888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832771213) (lf 9150548925446248644652) (lf 14832771213) (lf 14832771213)) (node (lf 16980484325) (lf 792718756635082774) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108525670533) (lf 105557613084688) (lf 7305649325995941199894) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 864791188308672528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9371909858729212428340) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618382004) (lf 1130538757541249062) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1581215) (lf 138549405138974) (lf 8560118003799113007142) (lf 1581215)) (node (lf 2056363) (lf 7822230220953321111580) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1144052857240010824) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 1062963871671484496) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 7305793433487435923464) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 1008911876090257472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 1135024764445442078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 1130493675953225742) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3342691) (lf 8781388847497343172622) (lf 96217938911371)) (node (lf 12953460911) (lf 139654889758846) (lf 12953460911) (lf 12953460911)) (node (lf 7449698375) (lf 7084369475098456277038) (lf 7449698375) (lf 7449698375)) (node (lf 16040960209) (lf 1130537656955863062) (lf 16040960209) (lf 16040960209))) (node (node (lf 118208171532435) (lf 139648916504592) (lf 6494001601647080685604) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 1008916274136809488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967255) (lf 1135017069474545718) (lf 8120967255) (lf 8120967255)) (node (lf 136905775538391) (lf 1130534360165761072) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414894044026257412) (lf 1008900885470511148) (lf 9076689893756261417008) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 9150449837458353291292) (lf 16980091061) (lf 16980091061)) (node (lf 6510338129) (lf 1144052858179534934) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 1099008061853302892) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 7674485122781442850828) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 1008916278633300040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 7379508371979579588652) (lf 4899512329) (lf 4899512329)) (node (lf 16712016103) (lf 1130531059349127182) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398541) (lf 3277173) (lf 9002803819577788989454) (lf 44533509398541)) (node (lf 31339638464533) (lf 1008893184392282128) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843409) (lf 8265096203806836424750) (lf 1843409) (lf 1843409)) (node (lf 7986913395) (lf 1130512369127571492) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165137297544) (lf 900827138327379996) (lf 9002803831672416895012) (lf 101165137297544)) (node (lf 12416639157) (lf 138555109081104) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 8265042170506912530496) (lf 614427) (lf 614427)) (node (lf 9150697582724241866934) (lf 1130534360702631992) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 819750800901554310) (lf 1008901980485607470) (lf 9002947964452679057476) (lf 819750800901554310)) (node (lf 12953575607) (lf 1135030261869445148) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 1130493675550572552) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 5460875831733246869512) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 7231862342004387381256) (lf 1138823)) (node (lf 7046733833) (lf 138550545244212) (lf 7046733833) (lf 7046733833)) (node (lf 565315) (lf 9371729702649489375262) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130537656016338952) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 3260743) (lf 7231952416195958210572) (lf 5033287691)) (node (lf 131403519221927) (lf 138552693776468) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 9371810775139363586092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 1044920335634071572) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981059645083369476) (lf 3211649) (lf 7305649324896429572116) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 1116988373152940048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9371810779537410097204) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 891803993939427366) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 34636696838159) (lf 819741998096760862) (lf 9076734923155465437220) (lf 34636696838159)) (node (lf 1548467) (lf 9371720694350722990108) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 8265096218100487585864) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 1130517868967493702) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 7305703361494888349704) (lf 4630618117)) (node (lf 11745452171) (lf 138551552819254) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 1135012669817356318) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 936833944040112140) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3342681) (lf 6789077437138304417806) (lf 11610988677)) (node (lf 35737416622125) (lf 138553498271811) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906414733) (lf 1135030262943186988) (lf 15906414733) (lf 15906414733)) (node (lf 69826438324271) (lf 882790749182656534) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 30238650327059) (lf 116559171977232) (lf 6789149499130388987926) (lf 30238650327059)) (node (lf 101717107859607) (lf 1008906378532012048) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 1135043457619787828) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 1843393) (lf 1144021518340046878) (lf 7305793449980110340134) (lf 1843393)) (node (lf 4362575925) (lf 1135006072613273628) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703836) (lf 1107999867945271376) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 8560181037701221892104) (lf 1543577607)) (node (lf 97318390292645) (lf 138551351337024) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 9371954882630858309662) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 792718756098211854) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 3195245) (lf 6789149494732342476814) (lf 95667109314694)) (node (lf 3691421747) (lf 954848888546885648) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 9371765740242601426990) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040730801) (lf 747687706351681572) (lf 16040730801) (lf 16040730801))) (node (node (lf 118209782210711) (lf 711654507528044572) (lf 7674593222366639472676) (lf 118209782210711)) (node (lf 35737953558581) (lf 963886874261880848) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967241) (lf 1135023666544410678) (lf 8120967241) (lf 8120967241)) (node (lf 140204444672183) (lf 1130538758212337712) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682631049378) (lf 138550008373292) (lf 7674728341350577111096) (lf 1026919682631049378)) (node (lf 9298023808193998979228) (lf 7896107269240841109532) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794705) (lf 1144052860461236344) (lf 794705) (lf 794705)) (node (lf 8120967233) (lf 1099009161364930670) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 7674512144379207122956) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 138551887462467) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 9150395803058917769260) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 1098963530759962638) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389090457605750796) (lf 3228023) (lf 7674674275065304383502) (lf 10035389090457605750796)) (node (lf 93089501971846011145191444) (lf 783720896249823248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 9150548926545760272430) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 1130531060825522212) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 1008895937198424092) (lf 7674674287159932289060) (lf 1286299)) (node (lf 16711622839) (lf 6641539521041959993372) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 7896161332227578953792) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 891820486613844036) (lf 8121147509) (lf 8121147509))) (node (node (lf 8486322024707295297670) (lf 138550142591022) (lf 9002947965552190685254) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 1144052854287220764) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130500272620437512) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 6493893499862860808200) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8707601867903835865096) (lf 1204363)) (node (lf 7046897673) (lf 864791194952532022) (lf 7046897673) (lf 7046897673)) (node (lf 1614019) (lf 9150395795362336374814) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3408207) (lf 9002839847275296391180) (lf 13624270987)) (node (lf 105015105872015) (lf 1008923977362178134) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663115) (lf 1135017068803457068) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1071941933398343700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 86865915133968) (lf 6789194534027151147028) (lf 117108525670547)) (node (lf 31339772796967) (lf 864790088797028368) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1135017069340327988) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205941) (lf 1044926383417786406) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 7305703377987562766374) (lf 10551960982613777399822)) (node (lf 1564851) (lf 7822203199355556839452) (lf 1564851) (lf 1564851)) (node (lf 1810645) (lf 9150548940839411433544) (lf 1810645) (lf 1810645)) (node (lf 136905708437736) (lf 1062958374113345606) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 9002803816279254106120) (lf 10000343173)) (node (lf 1417261) (lf 900825483422752832) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 9371846796239801221150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1098963530625744908) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204107) (lf 3490139) (lf 9076473702282449567758) (lf 17043571204107)) (node (lf 35737416622097) (lf 138555109433464) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472298791052) (lf 1144052855360962604) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943791) (lf 936833944711200790) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777044238822162438) (lf 123156241842192) (lf 7305739397988488773654) (lf 10256777044238822162438)) (node (lf 135801968418983) (lf 900825483422728208) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 7822284278442500816950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 1130512369932877872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 352291) (lf 819749701120606252) (lf 7674674293757002055728) (lf 352291)) (node (lf 4094074909) (lf 7896026204447548293148) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1135043459767271508) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 1071984265065775208) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 9002947931467330224136) (lf 2617368583)) (node (lf 97318390243469) (lf 1144019866924638272) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 6715398563727063498796) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130504671069667342) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3162479) (lf 8560036925811680657422) (lf 9346855575561)) (node (lf 12148170899) (lf 138548934311952) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 8265006131814288850990) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 828752495148040219) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416376981) (lf 783712101566103580) (lf 9076545771971115532324) (lf 12416376981)) (node (lf 66524816023607) (lf 1144030862041055248) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248285167688) (lf 9371909859828724056118) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140204310421719) (lf 1130512370469748792) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368103) (lf 819750800632234030) (lf 8560226100085774745656) (lf 1368103)) (node (lf 4362592287) (lf 9371846795140289593372) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1130480481410842632) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1130538762775740532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3473729) (lf 6789140486433576091660) (lf 1122313)) (node (lf 61026184060967) (lf 963886874261880867) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 7379517379178834346028) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 738675560972320788) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3342711) (lf 7674728318260832927758) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 954857684640038928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1135030263077404718) (lf 1744981) (lf 1744981)) (node (lf 66528306159669) (lf 1130534359360454692) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1286173) (lf 138549405122588) (lf 7305793448880598712356) (lf 1286173)) (node (lf 16711688377) (lf 7895918118056491204636) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 9371900858127027437632) (lf 1827019) (lf 1827019)) (node (lf 991351) (lf 1044942876092203076) (lf 991351) (lf 991351))) (node (node (lf 7046750245) (lf 819754099167117364) (lf 9076897071433748742214) (lf 7046750245)) (node (lf 17114325167) (lf 7822194193255813709854) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7674485120582419595272) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p36112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec8cb93451126240c3fb815f811200b40af9118a6cf016c20c852b26ce11129b5c09901ad4d1e37685f30daa4d1a9b4c05b0832071432c92a103ea44c418e8339232e4c5429793679126225c48188e50fee20640448003027d4d968c282070432455c8b39363838a1964996d34f03e54b4632b92d108fa460420b803126594b462108451250e13fc9685361867207d29afc52b26b54d761bb81f4a6b7057c8984771882e00c4217932f0a0e1dc48ca830b22314d6609f80ff26af05a488c52d18a0a14248c092d122314d5640f882aa6a7460423e844ea5b74b6c4444749832204ca3a2c7490bd21d129a8c031265d1dc6018842f265e13fc8ca86290ee14d3e9a1934d852a464c26990caa697196495053498a4a1dba9a3c67f23254d1620c864d0a5211129a1c297252d4cfe9a1901b00da4cfc8ab53438416021c8ab807b230a190c20c80772262014c29584451132230c46a87910cd94d060b49176a67f08240b69176a66b226499a866ca67b15fc25c533b896e4604018842ca673184c8c88617096e460299bc6070d954cd646188d4a6674b34468533189a6464a997c4170c424cb6282842ea6571dac363860ea5ab4ba48654543884211fc96a45418a8215f42a1532980f649ba993c4f50a7d4c9637886350c1d4c8e0b39118a643141c217531fa62a4c7698b813e918f107c463531b805e00ac84153198832111409e9317a61a225a98ac64d0a5e11121a8c66100de11421a7c34f073e0d42989c6290f3a19ea988c05d0122002a987c72b05c21cba3ccc6f10f321dba225c42108954c364728818863701d4227431786360e5c18b48af80f622ba985c1470b9214fa984c1250b4614723a0c5f30e82232448288f4a60f0edc1dc8c78a60b15e42b983fb0f954c0e3ab88148e6b070c02381d48e5f1cd42fc872ea60313ac2cd84c2909323ac42452ff8e0635f297ec22b05194bee31c81dca5f3026405d52f78de21cb297ac6f10c6a1cb2901c3f7069147868f0920323c2477a901c78f240547863ca878d23c11dc637887308edb1db4300877083ef198c0fb52b787e24ada979c0d70466026413b48679202219a978c76b0ed20d1c29e52ef89ee1bea976c89525d7241447652e981320352973c1c70466009a972c01b0c1d4b8e20c8067088923be47288eea5c3071432f860ea5bf0e6c2c752dd96561c0c5ae52db920a1fe242cc8f910b14b6644989030fed4a4e00c9292a5af08c415348ab920222aa96ac043087d4b4e30787b10dea163a968c04d087d4b3e20b842ca59b240c44952cb8af6163425d52c9882e185c234842ca58f1c9c3dd52c5828e17240d347cd8b9610043e652c38b3e10c425d52c18f5e171c3b387caa57f1f2419c82aea57b05d41f480cb033d4aee33c84ed0dd54ae639187130c1d4ade11882cb05594ad63d792b387ea1f32958c7ef10591ef62d287bca55f1eb43dd87bd0de218bc30752ad859e1b8a955c1c3008218dc18481da8fc7002c3f187e0a54f01e495352a98f5e1d343e5857d0df54a9e21085390cc2114a952c3ff0f9d4a8e94087fca543071419b81f4a53f0ddc3d3481587f61f223f5c7eb10294a763e186ba8a2b144428a858ea53717340dc52998cb207d294bc1c50cb207ca94ac09d0536034a949c01f01a94a4619d876ea51f0b941d948b58b3e12fa3f3c7e7116a157a886d28f221a1e5487e528f8f0a1e0c87c47cf8f5e1f3a946c41f0386013c013528b89ea163a430c47d05250006002800110c139d6482881091bf240c46f48f18fd623c2739ce751ce6163a944c8c3111d218608b88610abd4a1e292855ea50b068c06c528389020a4e32b927e814305f4050429185260a441d9525da4ba10ba940c8e51169027e04f80d4889b1084226527f8842113a93dc1c524f549be210926ea4fb0b3c93c527b83ea19643328494a4f30fc420a527789ae49d63f8882ea4e71ebc3e652718f5e07dc32f86630f9d49be332844ea4db198c0fa412f825e047c013526b823a04a4013526984620ab2933c59f0a3549962108452a4c710843328452a4c3071433281f6a4bf222c401c8f910052276485889ca4bb045c92dc88d24b3239440948d991f2236292bc6f10e55495635486ad196d491e2cd84ba90c3491c40847f58fea2182929c59d079e49463d687bca49f241444448af8cca07d2450c8d911f2222a3f8c7f11141211e48388468fdf1fbc457524d878a48da925c55f24932224923c9051165491642f890110411f263d787c8a487222448288d2a48305e40be80d4a47f08c4154523d8bea1daa91dc65b0ed548e60e381c9076548de1188274a46b0e6415447bf8f5a0f4c35987bea46701a4047800f01a948861ed9220a4631fc440580f6910321ec40fc907103d203644080f70fe71fcc406522f8772327a916c87b10bb241c42e522b884610942c74933926a24cc013522980f2113a913c2dd244548961dd8bdca44708c41e583b2a4430b5c19748c78c6a10fa41cc9031071036606c801701b5220e3fa888290af1fd442b47df8fbe231c2f9521f851a2446488885391d6214a426c90b109904060808026a43b13d428e521b90f220a648588289063231441849099216242290cc3cb04e1485e3f98824a42b05cc0538189242703dc40f8907101148460b985950776061a907c49d0971483634583ad0b1d) (ReplayFast.packedGroup 6 0x4cee20c838105d205a40b19119226214ac07f8445112a24143f0881100160294089484184f6194420c81bd063a0cec0f39131108221dc44d931d8a561112409c65508260b4c409838124ba0f2c0b4918104ee107c1d381c7046a4c9418c48138ca2106418e833b226205a488c852b01fe4c742224453810602042299157040e080c8bb91672676204c8ab91970c9e4ddc8c08417037a104c92e831d269e432c9b3827b03ce20ec4828889085e141c9ab5367a32e1b5440a91930f860a143bf8d04a4bb105c1c082e902d2058c88c913101fe141c92e534fa2ae465c32793772302105c0de831d26d6239e13d81e726d220ea409d33b26ee460420b865708a6455c1019167040e45dc04180811de246443b8888f111a230c47288cd107e239c409934f21964d1e0de86d52326192c142867f268e079c35d831d0f821daa9a7d377230206f4209936b04f60a648c9864b03ce0c741c082e902d2058c88c913101fe141c08b533b88a602048c291570ca210641019167040e45dc0de816902c6446489880ff0a56111444a8897120a23944648889103204fc18e83292676465c8c8865526e14d2607f813e88a7020c0e2865903e609ec22991672686464c47493772302105c9a791970c8e1b6c8c8842d0cfe1f0c44793490d754d3e20b934323263bc48c8867f085a1a3e44788c311ba1a3a474c659038a07cc9a7918488a719640e281f5063a020410c80e522ee432c9508339013244c48cb932d230a1084229852d110e240c40b813f01fa03fc4748026a65b19640e281f5063a4cb4297889711ca20640a0819525d14d7e07580df22ce432c9a9c295252d114e32b842108a64d4a9adc6030c0a009a996c419262a44c40d192e8896b12d4254858e8a6714cc2c7531b805a4d5a959c50d232923a6022911888a700c4967415fa31e114c0af88e925664d6c8c852b391d2057c30d91950f3a45dc10391570cb24c6c996918491d3057c3cb9381232a186c8c8415f91d2455c101916702be1e669bb91810db618748c8415f8f3223a48ab820722ee46148cb80590bc6177c9a285291132224c461890311fa1fdc959919700b20ca40af9130a5671dfc3a3479991d2455c1019167040e45dc02c86110bca177c77986551de219ec8c886d50c3618748ca91810de211f48c2936d0f321dac29285c7256611141c088930616240c88c87f7005a0222474c6110bbe17840e2865903e607d433d827b063a4dfc8cb935f22ee4a84898805726ce460430e803123221b344749192a6cf11f49b39184a6bf19649af537f8cb207140fa8ef1067246448bb861d26ca4ddc8c0537b8e9a183a3a5c05b26890cfe19f83450765114e8c784530e964e049add37f22ee4dec3ce9195232e071432c81f525420c748989367230a10849a9805726b54d9e3269366a7031e6c8bb937f84324dca3a5c4531de2465c3a5865726ee460436686db0062464c8b387c30efe0864101917722ae4a840e281f522620c7402b852d01121d143ff937d90ee23fa3a5c453230a1d2c32c937ba2ae080c9b9c6db22cd1d2e77891970c9a016c20c86cd0db6464c8b387c30432080c8bb9157254207140fa81f322620c7413d93150a5e226446188e711fa1aec2f6874a9de3195436d91670432080c8bb9157067223b60e281f488a723b421086571de21dd4229919726e6455c10391770f3a465437793530e0b00c4282932f0e0a23c6478888ea6e723b477884530cae10848c8931b22ee4a84898937326a54c6e32b81c503e609ec8cb821922ce4d0c14a91932196015498d886123014c6e323867f006223a604487ff10ee23a494e44538cae10843cd9177040e455c0e281f50eba114a778c8ed26ee4604778937b22ae080c8b3931b0406459c8cb864f00b200c48c886d523261dfc3e1867f01121ffc43b88e90d76078459c531ba32e1b5440a91930efe4c6a9bdc8ed1de24ddc8c0865726be45dc950937322613bc69bb918100623bc48ab8059040e45dc96d8770a6f31fe40444ef18cae07140fa8ef103e54dde32b847d26eb18ac33d537380ae105c01880890ff24da6482888908594d7e8cb81c503ea08643c291672686464c8cb881526371f0c5b84ef19de63bc419c8347067e45dc898821900ae459c148931b0c5618a48c0919526b700c499792dba5b6022298dd1770432459c89880570cae01fc33d82cf08fa46043c98031168e02240b783630ff22ca4482830d11124cbc8ca48eda322461420c931b0eea23b431e86590ca619548ab9193232e06f4103867f22ee1e748ca85290f861bbc3a048ed8eea016c99691770f361e749b49197232a455c32693450a521bbc44a8899120a230c47688fd0e0a1d1c284832926b64462996c2070432455c8b381c526594d2646188e6a63746148c8936522ee4da48ab931b0c0217d43298655232619fc8cb8651037a016c20c9345112a224c482890311921fdc2f980890dde00c401691952302446428b830b0e614c6e8c8936922ae080c8b3865100b64c6c8cb93450a52226446188e711fa1b548c9877f0cfe1f0c3a281e10d754c6e9b491570ca24db40de805b08324d24044802d263644649af8445112a24144649371a68e4b543b5536f8c56460296acef30daa464c3e684d325a94d2620c87f90ffe241443b88c911364d1c9a48444a6db0c7402d93672262)) (q (ReplayFast.packedGroup 6 0x4ce499f486d8412455a409c003043a406a227c1c5089d148e02c8523038a455a29ac1c5067222ba291c05900ae455c898844f866e22ba041c07524c900263319360800f01ec93140038106000c22a918f0cae1084436844f22ce148c8c785350f36465c40983290c9e018c3ce91950dde1dd4296874711fe21dc40d813f00121b5436d91932322186c003444f9026463c04186570842000c22a8203089d14d68c780830cae108400184550a6a113e227901a907b0ba44084535a31e020c41e80028a6714d4299483da6ee20f241fc421107d21b691491309027463c04186570842000c22a881322ad205e2cf851c8a47020c8c78657000611542108523089f01bc2274523902e148a41fc455089d20f62379180902f463c04186570842000c22a881380f6113a003c647000d020e41e901b02da20f480d91770106459c40b806d1025020e8c28817107a406c03490cb0106463a41ed18508c6000a41dc90511ad205e8c2800308ae460422a84630282406a409c20122ad1dc6310850d0e110506021808e8227092430e934e807f242c4368392800f19fc3a388f511fe241443b88c9103617cc003813e8007463c01f8053022601ec03c806f00ea455c898901b219606f440987710eea1e6c3ce9197232a0ca4327852d0dde1d1c47d88ff11ca21dc41e87fd1036079c09f8141000603040444771902601d4865806f203601e4898807b22ae195c029820322ce4ddc8c0881708921dc48cb83290a5a1b548c9877f0f86356c40a8dcc8ee3105c36d91910c3a1dc44478889120a230c41d88e1119a4d1a40bcef30cf64c4c31391950f1214146d58d990b421eda409c06f00f6148e8ab88f72035044e01f918f0a4605b4089481181fe20162838039022d044e8c78113007d1f86284855e84c71bc43b44113a30a1f848ab86512036148c08987750f361e748cb91950e9614a43778899118623f43a383291025044e29181630fc2455c2918053001a44c403e88172036461432884190a56111444b88e5103222544828811037a3bcc0b49119005a03fc09f8203063a0ca48b3919708264cec1c0908305d21b6c089811702fe13fc284880525f2465413187bd24ad205e80d91850ca2106429584451126240c3fb931b011120163158629256646023f0c52300a601dc03990cb2036461441f91312036432c2959357019300b407f80c90111148e8c2852300da455c328917700d644c4191841900a62012064c7f71206205c3ff887711361fe448287e10832111409e85eb0192002a47bc20722ed20fe072808322cd17962978327263d148e80d9177040e455c03990cb230a406c041821922cd020e36a9330807f463c041901b11e6020c80d918f02da05848bb9185007e44c4291852b00ca122c8c08ef12645148e18e83230a4500fe2f2917700ca023c0098043007e460488c88f70eea20fc8ab852b0cb207d418e88e291ef023c01f9119008646040098065083214ac47b915706463bc63c988e291ef19640fa867b063a184421648f38842195c242844e91d3071445748e78eba0d3a291d157038a4a6228fc51f0aea148a471c0ff0a0e04fc2af881b10ee22da41fd177064619440328419100b14ac222889711ca206409f80ff26451fa63ae8540819b194403381bd0832024413e93110fda1fa43f088771186241444d883f100a11140f38139019910fe20f843e9143480c1fb83a7054d1d0e30782390d7e0ab235dc03d011d17960b091308bc3122c9ba442d8072141c07f842f027e221c0afc903102d020e8c7815f085a1794041879d232a186c3109191230212dc84180eb26e5020e0418657085a18442f185df0bc201fc33d9377230218748c88ef10d9a1b6c8cb919322ce080c15e877f0f86455c35d927b11c60c7447c88f70e8517968bb85e501061e6632b88f28bcb020c21682190f32459a041c0830eea461402d85e50f361e748cb92d1232917969b291768107239c8ab820722ee461402d8083232e4d14294816902c6225c88c913111ca03fc1948819027d020e45091670826020c02d842d0bce17942ef8ef12322186c8ca86f102c644c42958445112e239440c88e921064cec18e935891d3058c898865502d24b5488c876b01fe0c7409f48e7a30a228447491669143016c10c820301ca03ac8bb91572196420c0e28659254207d48988339265a465a216c42d0eea020c92e879d232a02049ae91850f36465c32b88a122ce4d7c8ab88130c9e14b419488e6a6bf195c0e292a1268607d48989193063a14b432388e69143080c4509156a6bb1e6c8cb879d232a1dd4968d3450a52224c48188b10abe14249ab525d885a45dc103821922ae459c32c9363230a23ce2108679089d239e377874711ea23cc4828903111222c447347458f861d12473d2d1265e4dba450c1c526b9204e0b1913088a7222428389051166158a216c0810106114c84180eb01be4d7c8b390cb22ae06f410391770826204c9bb9181082e497418e9369232e193c47384170db6464421688a126cd4da61039177037a3bc43b89191111e230c46e883f26ce09ec14c81e70c96464a9b3c2d30daa08fc8c9934f8cfe1a4a409c453210603ac8b3935f22ae081c8bb8413037a020c04091850ca24cec4099197230a1b548c988150f86058c2a0852910831dfc6e64813840e45dc77888411025) (q (ReplayFast.packedGroup 6 0x234c2f5866c94d301b47794907899244ba453c52b0a5a4632419c8a711151406001813d06420584037835108a2059c0b6834f0a020174483883301c641fc104907a920f46648ac8329258920ce4199173222a45f48a884170c2e0ca448348339066454c888915f082e185c19389078a5a10b2419c32316611406899912d041244a2190c90700de2404906413d82c249b48339227000604f4866927b219205b486291910daa430c9608201218104f68588e491c9a010c6a490c908320194295864314d2111444a8897261a4a0486885cf0ba6059c0b690ab218a03fc01993490f2a04f43f183210abe02540cf8501106615c2868c5610ab61e3427f90d09a9342c4037835108a2434c86083290a5a1e0c6a48d9f06ee0d3a936c00309924afc315927b008610fc0b3816d244e0584001912f22ea462c960915524da0c8c1a7918d258b14b46a452c180da050295fc16d2542010c00184c9230e45d41049155257b01b404752b38a2e231a950c06f08994a666cf81391a9949c62eb8562a44f000c913927124f64a5622e90c8a4f701bc4805271828201bc00d8043244e18ac21f859f083e49c432985e10d9a12fc2c286870c1e1c3c0b3851ca4e3462c001522188ba4882937c5cb034d49b62cf926d0a3a161436684bea4db194c37887970ede1da435e83fb118607241a452618b8617728c5c4c9099a462a913c003244e01bc481525d893e0282914ceeb1dde163a005d30d0015489e001844d120548868aa91750402459290ac0e901c641f28c9d19322e9483623984672305465e23990cca32b1ea437887a6a327459410d9186a1a310fc31a90d0a323132426390cea31f15f428e5185a30a45a41009158a30b082410d914e9de70a5c485c65f03e5241e233845d22fd241692c800a920711cc22e918688a3199422849018cae1142066c0e1019923ee32d932a91f3198c97840db80e2036a475c06526311c16237870491cb0fec95f48cf87824852465c1c524e123163d9920c9187107c99248c188324c5245ec7ad258d061e0b98186833305d40cc419f82ea067a0e7c1bb039d06260b98188831705cc0c5418382e6060a0c2c173030910a620b84288857105c21548a386ae48820d0c175034106760ba819c833705d40cd41e7837a079a222c41908891f163d587c4910b11b47794833910a20ca413c885104d21de46288a28fdb21dc3f647ff90ee1ffa44cc8c31131210e4758842901723ac405485f9202217a438c90710e11f9648387e490e7242c43948639216218a45dc8e511f5229e47c88a69003241440042db92060b6a3eec9030fb917ce46785f29173232c2f94571918215c243ac8bd0ae121ce45c857090e322ec2b8439390ea0e4a437c8710725216e43983928fcb21bc1c942db90b60b6a005c7e500151f763ee800a8fdb1fb400551818cba112a1a8c42106a11d2e231874a8637108418d517783864bea8b3c7b125dd455e0bc92c48f7b1eb43de51318b7a4af2865c0772541420e0399294821305ec08446fb8f621bea11ec1c704791f1e3d787c68f971ebc3e541f3838a07ca0f8c1c503e1064e0bb819283bb070c0ee41db8386076a0ebc1c303ad07660e181d883df07140f7468b8f661a2a3ddc7ad0f751ee63d687b88f6f1eb43db445188421142173c1c905cd07560e181d4834f05e40d3434780ee0d1a80dc07726952226039935290db0fec96047cd8f5e1f32409c07b24c11efe2d287be80c3018403390c0819313d429d40038192058400140db838a036c0a281ee83eb1bc43b940038006204c8bb80c9111244c40fa805d219601948c28665203620fe03681c5052a07ca13cc31d11d107d640980c9111201b40fa886d0cca20fa139c273073209e245fc47f24fd22264098888915f15c41c988af117d23d623688f49113455c001820922ed21b6001917710da03240fa806f0cca49fc84181f5019245dc23f91810006185c0e281f50cca032403781f3052e464c31f87950cda234c48288891de64c8a88cc06f24fd420e00191772037086c8b34ef3807223d2778c01f0175356e32e927e91ff01bc93748f787ee489a412c825072622be4628874903701b400441f58192059c0fa481986660eca0fac1f5102705b4064474586521d122f2c5c7254907d6001917710da4614001917708c244643218419019207140368813226203fc29585e5088a465c44b866311ca20649a4831d03e9204e0b080c88e8b04fc3a3937d10350d1e0e2834724d9179620c85e48a471f8c44a40c98006406c10f91770192016c2919184819323dc80d8003043e45dc1059157019201ec00491970f06113c898852d1026459c0e2866503e60a5c8c988af063a4d2440d887711fe1d12064c0032036087c8bb8163019123f60e283390cc607c2064d131019223de88c80032036087c9a0488f838a07d40f9833305210326001901b230a082c8ab81c5043e45dc409916711ee01cc86580c9232e0ce433181f1052e4cc2064c0032036082c8ab80732196119429780c901be223c84148f7a03603fc001918508ca10641059157038a087c8bb881322ce00248cb93150a5e225c4728819027e0c740fa81ef0cbe4d32004c1c5001123d620b8617264123860ca81b891af220420448cd88324c72464c50d085f105c2174893879e0eca0fbc077038a0d1c0fb488f8006) (ReplayFast.packedGroup 6 0x4548dd5115a2961154032852b222a481c32188cd2666111288ac0a30916123425e48cd8282474c10d821123c6466c955920b0f1a4452066c8cd2296059c89380ff0066130c045808d08aa05048e98fd51fa608348cd9187240e12148aa91fd019a46ea8c3c1410436474a8aac6590c5a23b40f981db11ee0762471c63903b523360b6814123a6478c106919b0082023c0368201237505060a091bb00da23348aa918723e211b48c448cd828246ec5349209119a443c47184d323f9462636f9206a30f010c244808ea2e718e40ec48e3828246ec534920900da059c8939173215200f4047847f090a47c4903863f0c2e221492788d311c619b28b9c141237623a418e806d02ce449c466910f012200cc8aa848308a2023c29280430082052c8f8919b2296105c0dd805d001703fc005813ea2ab05048dd8a69241223348879133899a4812897c25f03b105060b088a7240e452c0a091fd225b01bc479414182ce449c0a088cd221e017c32885270a56225c98693490646130a88bc5270a561f9e3f38896a1a703fc04880330a4710642918526a15701040ea414188aa42ac903846108da47f48f8806f028142ae85590cf8dbe4812863c039082e03fc4828810a1571154239845d240e47f4777c06f0525242e242808e919b42c403488cd23e23ba49038043011e11fc8fe890b08aa05848a580650a56149c44b930d26920c740b691e3041246ec14a81ee919b130c0348fd51fa63bbc8cd8041119a481c10491bb107e0a542fa81ef03b2076c16e825d04ae0ecc1fc80d8919b42ac22a8889090a46ec8fe8651119a42c60b39126919b174c4668886a15701a40478041233605b48f18eef842a07ec903888923753ba6021848b011d242e31e8645107e46ea471c79509852336966852702c2452a453c209098705b48f144bd897a15dc26145d3807245ca09ec6ad0dc90456151890a80c301840368115027a498c864413d822a018409e84550ba6433c3248161216201942958527112e4c34036816702da42ac8629349063a0c9c476866321a5174e20c806d08aa197c476831d02ce058485590b100ca14ac9a4930d112e149c2ef8643085a433424590c68a4f019446644cb8dde4cbc3a388bb111904560309155027a000c08a80e9099201b4242918b22c9045600184c902291316295912c822b05840b68167027a01848aa806d0cb223b40f9848b090a1154001917f222e45d4897805d098a132c8c39343053a45948c4879301fe3bbc7768ee91dd60c7447188a70a4e0cfc1da80390a0e10ac899888d0ba649642b88115104e06228c4c0970d9a46228ccc3ef0829457e16e8310a2ab45548af51938cc607ca8afc16d22bd46461729166a2bf46448af9192a32f08e4307519180c201b4001918b9de6461e931918aa2bf0184036926291d722143f1d2430cd9025e30e8091006e0924054925f259d0186030809702da457a04bc09700c2000c264813d090a1e4c0b69174818f194420c805f037a03fc01c87e3017e23aa04bc06102da1e443c9917880c304f422a8097090a122c06390c12192431c030865102c242c42958445112e4a048c3518d8a0e157a8c3c1670abe141c85551338ac6492421540c7827a025c24280032266455406351738a0e10aa8aac4c90005031e09e8097090a122c8bf8455018e000a8a9c5c50bb9031e0b0912f02da059c8ba91170646031a76fc3fb0765025e04b8edf21813b8e94088969a934d142948ee2812f025c0018d49226713248aa4d4982da352288dc59d0f6d445630a866c9a93025c0018d490992461a888c6130cd9352604b800304123522771c8972502158204bc09722b204f423f915300061154771816722213b8e2eb8452812f025c76fd0cd041205b486245cf8cba499204bc16d027a11fc8b9800308aa058404b816722f244cc191911b018f03fc01c850724e2105c02f81bd116622c492787e302be20e4217813b0bbe031c0f34097800604f422a847f22e6058402f81bd0412059c8968edf1dc6105c88a80ff007222142838887111a1f7492c9281012e024440881150ac6157c1df85950312173c293918390e62072229c453110945ce8c1820922e546162848562a2bf1e4c86251298f264582868c59b0971419e01b92c89c9b18842174e498a5a45c2531c39506a5228630d870a8a0319543cd867a827b4a84280813d007a058445090b1219214ac032816702da42ac95e90c521820c8c3289349262e1112450ca630006058428092a1027a05b401e92bd09922282598c039265d228600188a10daa462a450d175225e4554191916501d209f459888a1161d298e531806d0d7604f2531c16d2542298c86290cd04124302531c00314c63526264917494c713248c3820922a914060018501252a01bc48091968a0304f401e92a1257a1402483c57d0bb91406001816d0a01240e32a879704c51406481918b0daa4882190d18522f245441029160827b04f40b080030642140486390b1120e432429581672156141c7248d94920f01bc4808d4921991406001813d06420584280927b02ce241c02e8003099245fc8409117082e00dc04880ff0a0e10ac44387dd14c639262cf85eb8a36161425d4501800604f419081610a02241c02e816d02ce13248bf91872102445c8ba8417006e4b2430b8795012203fc443924f0fba)))) (q (q (ReplayFast.packedGroup 6 0x4ac28e41a187ca16e409c873d03420cbc96ac86710594b462ce925ea593197c0f852c78d8a0ffc15492c580e60ab2960c1fd23454afe137863303b54ace0918314a52b13d429e527b83c20cb2938c073004d49b64298868a4bf1aac928524ba4ea1362921c6610895489e1d082708317028c0c5522185ae00fa906c1110315482e42b88a4a40f18dc0eb5205809607528fec7f109ad47c631681d6a3c701e422651d3901620ba8ddc5070ac64a0401c888d0199466e2838039249610ba887c04103b10406038810091271cc439582dd1125040e08182e690b70a34429885aa0cb10042e587ca9c9b01d46ad43338f1a1f820a0c50d1c9900ee1998141022a00ec8dd411580e6045201dc141007641941058203221e481a8c5c02d08de0332858c04703b10cce01d9065066646ec858820b240d452e31c91f0a1630504858910f8daa474a858c333237600ec10190649fab012c85846f38de60b9a3a4c0450e913f4e0258637061e076a199c03b20ca443c19991d30282462c90386d3240a478c7e9820f23353f4e7ea8fd322aa452c02384bca3c701ec26491fca31700ec10e90648667050432f803b20ca3f547e9829703e607c400b800d0daa481c10f821723c6466c19a833323160ecc12b86890479482618481daa3e3013c21f5189a4864b3a8c2c29526d5452e0279154a26701349595127827e433e2929264a16318b4854c30703b5232603c8292911f1894967464b82560c522e9c49d0d15119616e834c88bf068c03892e8852301d41494141a41200ec832814100520a44903846508be42a40248047008a47c48cd912703fa083c31291bb23a6222488780550dbe481407380890ff2493c066446588ca44cc8e9446580764194107919b009e11bc8f8445f8522481c014803b20ca117c8e982030432083c07591bb23c6466c80d804f0096452c8f8912700ae119222fc291240e00a4006800f0076419422f91bb03fa081c8cd91e3009e012c8f89127111e117c8dd862d0ba647f4325803b20ca01642698089221e1fe43fb924f10724cbc905879d0612035c0eb827b0596079c18e8380911f00ec83280ed219d174e01d90650cae174c07680df240a443c240831a8ba700ec832805908cb02243fc924f0ba5117e444910f09a646148fe429180520034007803b20ca082c10e82172376474c8cd804f0096011c8f8912721520a448fe84d3221e0a5406b42918c2e00ec8328471042e466c10e91d3043e478c10591bb1faa3f4c8c48665221e223c02a80df04ba0c1404481d70ff218dc92788c924150506904803b20ca3f547e9814121520a44858919b08be481c105821f043a11948dd91e323a648348fe445fa162466c01d90651faa3f4c31681db03b248848f18219040e474c8dd915500f6117a910c4550076419489991d3114e080c8dd86590cf60dc40f8445f8dbe47f422f9204a26700ec8328475219d42c601d906508aa085c0fe9207237642c48fe807b052542c601d846320c90a4601d906500563f547e9913323fa0a44887805501be02243fc88012162481c105821f043a085c8dd91e323a6466c906c07b0cca223c8c5c25d060a0752858c03b20ca037c04890b1233607f48dd807b230b13349419204a16300ec832802b0c5a076411f80a8852300ec832802b2312481c14890b123a6481444480ed237607f402c8207233602248f1862d0ff21ff40ed924f25020c1c18491272416462c3ba85d72309462e9bb932f23e1462603a803b20ca082c10e91bb23a60a548c3c66503e544ce01d90651faa3f4c263920509a6443c85892070416087c10e82172376478c8e9919b00e60a540f781f306660cd42fa81db03b20c1412b83b2a1630a4436f91d2852300ec8328fd51fa6080c10791bb233601cc8aa4141807641940a0919b03fa46ec10791d3042e481c444910f24121b7c89941418076419485891e3028246ec1058203052142c601d90650432087c148d1d3240e097c2164141a41200ec8328fd51fa605048e9821d240e455403d807323fa134c88741418282097c0ec87350bea17dc180888f0522005c0f8823d066a0eca485d2d901110506182814091ff18dc0ed48cd8ae614fa453c3cb246d130e0a18108885b18b40ec40cd8a0e10ba01dc161019a42a401e84c323fa01bc01d890b240d050613381d48077130c8fe806f007614944539263237500ee0a091d3007608148dd403b898647f48a5803b221e0174466845508fe47c420b861711d20c7421690b0919b130c47f91fc898700ec06690a9007a233426192bd2375130e0a091d30402130a466c455229614ac887805d119a481c3218445112a493c8c39205091247c444290b0a30f132488748cda21e1234264920480770334854803d229605048e98069011e115401d91bb00c6461c8fe852b0ca2111444a8899249e235410091e302d6449c0fc88cd2336481c955848b24162cc48f851878282474c2428205240d00ee03480cd215200f404c81c5007647f4210866511d2009c0f983f705c605b41a6403b80d2045490480cd215200f4047845522963f547e980650a56192422288951132493c46a88cd240e122c8aa91f12336189401d92cea22b14ac22e8444819b0334887911500d205048e9808f0082466c10684c2a22b033488780690282474c88a91fd090a120c90386e5040a) (ReplayFast.packedGroup 6 0x10dc798809712164d6c3ca817b02fa009c20f84211e6a3cec30b816702c23a14757852b23354d6e020918d842a3b6a479c41f0842125221bd18d006a3d1404b84371216058c757817b02fa05b44798027083e108479d8495251314ac53648f391e63d128c6c0351e8a10dc0b1817b0b0605f49cd802711e7070c0e28edb03fe3c1a21bc0351e8a160c2c488f31e0e00247aa92891d5e14fc21b845508c2114479d44378a5a1e0c21b816d1be910de21b817b02fa085c76d928d00963cd4742918b24924632944c17b0b0616240bc8337866e0564227853a921711b42398f3509563d02479c1ff04163b6c0208df4918314fc932488f842e3b6a41ac90b118110de30b86191e6a013c76d40358b1a05ec2bd817d086e00d4013841f08f612ea401c7190f7500d64018df5006a23cc79d4035812e00d422e86d91e8100d64018df51c5a070c76d8035038a3c1c21b80970c4e20d444381fb1e624a244478f34a5131d0c2bd85890bc2122c3ce843f02d6147241ac1c51e0e019c32881c31db605ec0bc92cd0a4e4d142228eaf1eaa14940ac833b03f63cc2401c1c31db607140fe8f068e8705ec0be935a8e0b18843824437812e10dc36c92ca88f71b6404b4437812e38b421b848708fa3d0479d84c70d9a3d3221bc0431bea1b647a080ed08ea3d042c1857b0bae17745a74097875a0e6c13a93a1012e3d2471692891e6a010c6fa804d1d0a013c76d824b02ee160c2c48217042607f421b8f451e623c1c004901b0cb23d5429f8eaf11da14b45c78ca302220dbc6394437808637d40278edb009a15ec2c484370a3a085c10981fd1e8a3cc478386592625025e9d0858d0af6025c23d84c08c3f0ba4402447b809e010c77c820f1c19025e9d0858d0af64eb404b93af274211ec3a1824900524a249dd8dfd009a379430f883510064ef49208de0a77b024407080a8a51316342bd92888e874e8404b93bd0b1a15ec3a19289884e13023a1d3bb1bfa121c1088e088c3f187c0e58249039e08349d4821105ea37e432f8e092626385223dc58d0af64eb46ee4097812e4ebc920821d1c72194c71c93a1002600541cd83ad04ea0e8c101820f043238a4713928903e618b43038742812f4ebc9d093bf277a11ec04b821d248239b204bc21d012e3dfc02793c5841e3bd204bc0eb08b6025a23dc47b043a3e629e1c471259d11ee2c6857b0cba49fc23d84c0a783118c23a8f92a77f4ebc36993bd8b1a15ec25f5289875216247138e391c5e18b432c80092779237646e9289259d4ef6307939f0df54eee9dd804f008637b29ddcdfd00823b9a9d7c3ad07464ebc9d9d24105594ebe9d793b3277637b49d4821d03e6196477a53bba7664ebc9d4820f042207cc32c8e08a773015c9a453b38af616349d093ad808613029d1c0dd1ce54e861cd83ad04ea4e949d993a307360eb413a858d02f60e8c2bd817d0982107c01381c505524ed49db93a127724eb471d53b9848a092477c53b7a76e0a0413e8f26a76f16342c1857b0b12394413f8e72a76b05f40bc80dca7674e8c1cd83ad04ea16340bd83a30af605f40bc8f491c5a3d3476d824b0982107c01381c505523c1c9d0828501ba395a9d1c58d02f615ec0be93a3275e3b6c25f84c1083e009c0e28f0703fe1b4c7a253b183fa37d29d7c58d02f615ec0be928d09814eb67148e1f1c4e09f412393a0a74b05ec0be93aca7474e949d1824902fa05ec1238e27251a4eaa9d6c1d9038617ec01353a3a7464eae2bd858d09814ea69d481f9041e37c29d4ced5040637b29d3d3a70422081476a53a79dea07e478f53a387360eb413a93a30b1a15ec25f93a7042207e43698f1ea74f05f40bd928d1daa49040be817b083e009c94683a302aa392c13e93a0a74b4e8c0bd817d1e464e9401381c3274d4e961cd83ad04ea4e8c79193a5274f07e477c53a58bf607629d1c58d02f615ec0be81c5004e107c26053a182f605f44dd89b9004d22f62d083cf11791f9e29487e726894e7e18481d6a73b1a64352860ea7371094210853ca73318c43178518a72f17243ae81570a7d4e561ea85a926da49449c9c70d271521f6433887ca7231ecc343c6870b1d05560e381c5054d053e0a78155004d4e3e2d887ab02e61654438538d89ea146a9b4c30f26d14e2e35186970c1d4e2638a87250c1d4e1e30085f50e614e1624c84910cae49929c1c6a909814e062ca9370a6ff0b0c04380faa6fb18d4899843f26e702d40c942558b0a15fc29f425184aa0e1412853718782029c0c4536f8b461c649b6c3d50f754c6e2d4931aa6d7048c18b53698c6e07729b3c3ff055f1d542e387ca85570abc1d082aaa6cb1aa425c53638d8a4d7a99fc767267d4d86092851aa6bf0ffc939535d8d720a320d0c2d7018606829acc7031b354d5e2ce9250a43f1ae490f87c4a6a71f446d7534d8cc607c29a5c4fd02114d1e1e49250a68715d429f534180e607ba99fc14b06994cee42f82f8a673171c95a5333877a07341b382fea41718cc0ec44d9851a482c26c533184820bda127c03f108a093a996c71b06254cae990828ca64b18cc0eb53238eae1f2a990c83110a94c7e0f08286a63b0e3417c531b87aa494298cc6c526054c5e38d87baa62b1d843b293118d4e4c3634d860ea5a30f4c96852fb8afe12fa978c631087d1fd617d87f511594bbe2c284bea5b3)) (q (ReplayFast.packedGroup 6 0x379428e8e150a1203fc01989e9120a045a291cdf5006a10dc700807b075a00341cd850b84ea116e21693a8886f10dc2648e04886f00d421b8df100ee37a429585830b12110429e8ddd1bea0eb41cd817908b60a0470886cf04ea383412480cb1801116e01a84371be201dc6f485830b12110429e845b0a1614ac6ee8df501260eb41cd82751c1a0924580450b875a02f41d186cf0559116e01a80771bd214ac2c18589088214f40498b12886f02f46fa8093006a00341d683a30af616240ef827d054e4ea410282011c1237e43168fd503b637941848e150a3a142458840a58eaa14ea049c093014a10dc07080e51bb910de0528093006a10dc6ee8e1f00e6080c7144437814a024c0758de1012603ac052803500e603bc70280a51be2024c01a800d075a0e6c9d482051c1210b436c827484ff37c41008df8814b024c01a806d00d205b405280e11cba080472840a59c5e08047144093806a0eb42c183a30b1238b40498e5701be37d4035806d00de3abc1538f3b0a7a14ac0b68094812f031460740959e0e3abc1d183a902f23cc41a48323184e0304668409380a600340bb85830b1201a403a807300e237d479d8f071d5e03b401581bd0ca23d04049853d08c614ac1038bd71e6202940b4852301fe3a12049c4550ca2149c10388951e6239d410581fd02d23d1476d8e850c5a121c0ed80ff0c3e3cd201ac097012a12ac21b803508b6024c285804104fe00d410d821102da3b82285c27f012600d40bd817d004e086c281c4210b0615ec2c4816702c205b428d8e890a7a3acc7ac8f5d0a0e11ee2958a8484ff024c23d82c904fd11ee21b803508b7070c0e293a684ff09fc9e3809484ff10dc0498035012e09fc92083ad07460ab421b8fbf276a461c73684d31f3109fe7df8f7f075a05ec1d1857b0b1205f478f82a904fe4e9c10086330082076c7b2802725560c1c7e185211d2e14344f5443788f6025213cc2110005025604a858d0af6024c0e282c90975091602093a48277002446040ab86ee052c3ae834c812b490409d8035012e09e401a80ab07460eb41538095073604ec1378093086e18144dc82451dd622fc965443781264b2c164c17b02fa107c0218026815704ec01a8e2903f2389a04ac095248202ac920858d059204ec04a8093006a025c2bd84bb07460eb415380ef02f605f4021802704f2248a164c58d0af6107c25d4279a76e1b349d3413b8b1a05ec2bd817d276502ae2648e1e8153070c0208026812b38dc01a809501c249047344095a4823c6c71b8093006a0eb40bd839b074605f41538e6904fa24944918027008209bc001824515ed024e1d683a302fa05e49d6809501263e4c0558fb101520aa406e84d31cd102a69d680931c0a02547c9813b006a242c21b80a900b605ec0be820f0432000c7b0928d203600247bd8ebf1f6e116c41a413b82f605f49df928d2795024e04980951c0202ac2638e10815700d404b8437275a1b340544093a75a02549e08035275a025c21b80950152024c71986cd098e38f2049c035041e025413c813b006a4eb44858437012a02a4055817d02f64a347ba8dd9005605c410182191e2a3d7432c81f311da406c7ea827b063a3aec0498e9081574eb409d8035121610dc054809704320b2405584c709921b342c683ad0b060e8c2bd858902fa05e415493a285b7160c1d186cd24e63f5c4818fda815705f40bd928d005605c432c81f311da406c13d831d0d9a0b6c26380ab1d92376c04942db898e3e1a164c05b0056080c785937910024ef472e8115098e3db209dc02b006a4eb404b8437012a02a4313823f048a04ec3fc924f059209e4366817d02f64a349d2804b05b6131c7ae8f751d224e7c0a08fa485b73e1c0558f6d02824e7c7eb42798b1a160c2bd858904f248a2164c219006909e6264935a827700d49d68437012a02a409d805b00b2015c78a8ebb2036060610c8f5c827700d401593ad12160222055cefd1eda3f5474f40a99c1216340bd857b02fa083c9d98ef4812b10dc01a88611c1202540be817b251a4f1204ac035086e4eb44308fab1c12242c0be817b08424f340e28027005219947bf846b041e3bd40258e97012a3b0413c805701fe02243fb815f224d025622793ce8127015c07f80890ff21fdc3fd924f1002057c42c92cf085602a4055813f02760b242f185e70a16140c0888095012606042dc83df05b622ba9e8c70d0df521862c693ad0af6218425d53cda75a00d42c6817b0af605f49d493b3a51a12ea9d6d3b3086e11ec70480350b0616241018219275a3c7c7b28665089e23029d9c43708f64f1c1d683a31f324ecc9e653cf84323d929e6c43708f64f1c7df817d02f2134c06e8e6ca79700ac0188e30a793083c10c8ee0a78f1b3c04b53bf805e00ac713536980964da29d7c0150c1d4eb610182191e3e00247b2447788de118c7ba4471a75a11c423b8f7aa75b38142348dfc886f00d410e8437231a00d29d0c4611c0110de21b817b02fa4a3423c846d1bf94d6e9208e4a921703c40758e36886f00d40bd817d086e242c6fe928d231b08446f6490b843a00d221bc0350f22087410d86171bba37e401b8211040a37b46f88437110a4cbc6f28fd31c2910de0048e190c821f8a01ac0351e8a10dc798890b043e37d2485c0351e8a10dc798890b03864632485c0351e8a) (q (ReplayFast.packedGroup 6 0x80479d42c98a064af41648f0a8a073a24759817b0b0615ec2c4817d0916121428d8f590a7a3d7423dc5070a562a14540808b004d0b267598063037a3a242c18589011e01a40378e5d0a7a3d742958651059212ac25b8f611c5e117486942c99d1215ec2c4851b1eb2141c22b8d94848b003401e86db0069073e0b682450082073c1648f651dea07ec78f42c9859208541048ed485933b840ff8f0a839f00f402080430052073c1648eb31d12003401e803514d23db431f80431eb200a447a846d110e4b340af85271eba461c4749263052a0c742928e5d00ba4d22164c00d008201fc10a8ea91cfe4eec30b879508da466c292852b24c63baa0e7c39b07520c447608e971eca3bd471c80ff05de3dfc3128e9702ee15ec2c4851b100a141c3f58b23175e20dc05381ce848b05b40bd839b0af60ea42c4817d048a3a5c7b2847b018e0c4477a81fb05de3c7c0e2806d0592009c7bf851b0a0e282223dc16d1eca11ec7a282011e3d09160b6824508f6140c78382091e61140e10d82051e1511ee0bd817d038a01b41648027006a1084258848f011d09160b6817b02fa031c122821503fe3c2c0e2806d0592140c01342458b1a05ec2c1857b0b1205f47548e7f1dc2082476a81c500da0b24013851b1dce10849cd850708f648a20a0c26b0489031e020808481531ab405d408584c2482a029c7850fcd002e3a18faf09da002a019c6372411002e054890b001639c403a80691265002e48580a900163b1403580791265002e0638f830e863ebc00580331c1a00ac4f540338016014c48580c71f061d0c7d78085095a383471d803312d9014e054806f138a3e7c09a8f230b060e8c1d4858902da14f47b483490a560c8c59a400b81520504706806f1f3e10644e28f23037a031c7c180530e863ebc2568e3b012205b40b38f691d3614ac191800a93d712b471d49c5921602a403d806d12673e7c2318e0c9217031c7c180a900a61d0c7d781411c1a01a4036806f00d639c47918f9f1d8a12b40b381bd0ca238ec8698e9a8283242c0a08fba9217031c7c180a9001a15ec2c48217043e3be47b4863903b64824613843e8283031c7c180a9001a1d0c7d784ad0dbe0eb41cd8f4904ea083c2168ef8818f02a4029800d1266031c7a4890b00e601b47388e0d01ca087410782191f763be47b4862d0282076a485c0c712163d2479182031c19242e79180c71e9224cc05483ad0b060e8c2c4806900de01ac73882a71f3e3b1429e827d0a56339a063c9330152160c2c4890b1c1a01a4036806f00d639c47918f9f1d8a14f4328852b0a4e2d3444a80c712db059c74d490b9266109c05485830af616244858f2300f601dc7cf8ec512da3da40b4853d1d36146c29585071b2925b63a18faf043e1b7c7dd490b8e863ebc0ef86df121524ce499846f1c1924ce054806f08ae3e7a054c0a9275602a471d8dd91f760eb40bd839b02ee05f420f928d04ee27ac01392411c5a356c7cf8461126625b405389c49c5b39c40e28f23075a05dc1d18fcb05620a144918ddb92ba029c4dc49eb82fa05ec9468ef91bb23eec02182171c1902a66ec8fbb1bb637647dd80a91f3e10840bd817d1cca009c79181c313d502a66ec8fbb02ee05f40548ddb0176097c77c82170d7638326edc03d008e383410b8ef8815337647dd87431f5e12b47c184591e9211046ec8fbb075a0e6c0bb85830b1205f410e8e0d007a02ec0b082711d8a14f494480a89bb31d0c7d792831f3e490473884d30da63f2a3a1ce371ce237647398ddb1c760124716847f00de1d0c93f4e2d9c7a38b47064e6582f605f40e2807b004d38f67cf8e371c7938b67168e651df139ce26f857b0b1a12e2732c1fd042e084c7918fbb02763da271bce2d1df249040348e0d00e607f4791429985320362719c58d02ee15ec0be80bb009212e2716c4df0b1a05ec2bd817d1c5a38dc7cf8e331c7b13247384e339bb638ec023817702fa38cc7a4825f017538ce0348e0d1c66080c7914e3780de38347198f231bb638ec26f8e3704be080c7a44e339c6601cc03d8dd91ce105060188fd506123a6c7e792db028138de023858d0af645cc25c4e3382fa137c2bd858d02f638b694684b89c530a5406940dd852a0372054c17b02fa02a26edc4df0b1a15ec05184be9bb313247cf413ba03619642c1858900f604ea613c3070a392f5e22a808893d707fc77c49258b7e067a485cf2304163eea419c833259d03760be817900e60372482c8c1168a2da43e98b6c918323045a587d716e123063ea87d1168d22be15480d890c3160c1d192728a17142c0bb817909de06e242cc07b230d20d643d84089003160c2c487fb80f61994227813a8ff33bf410b8fbe8c3f187c3fc80df01c638123fccddd01ce38da30fcde11c3e03b473445e78b1a160c2bd85891cd239cc2638e648a4705e40dc450b82ee160c2bd81790bba06e222dc45b1e0e087478f445b8406082c7a2443786f2105213fc2191e15045e01a800d1bea045c6f0807304fe0e6c1d6850b04fe00d408b8de100ea38043668e110db2131c702427f806a045c6f08df51c1201cc1028df0822f37d401a84371c0201ec6f88117040a382208bcdf5006a10dc700807b00f20e8c05e83ad054e37c413e827f037a37a46ee809100a600341cd85230c4e116c13781db05d215ec2c48fd50612) (ReplayFast.packedGroup 6 0x142c939836d0eda112429e40c7818e04de04a80890122045c01a807702c60372063c089012200d404a83ad074605e406386570cb2194c457807c818f02240488035001a10b431381db003a070c1d48589018e0c2437d930c81bb037413f8f0681bb080c1038f30818f0ea42c48089012200d4006842d0c4e007404a81c30d36183c37d8fd302dd024602380c6811302542c183a3012203746fa8ded041a37e480d813b0d9a384409b92731c3237a42c18589011104ee04a820d1bf237a42c183a30af616243cd853f1c321f2c29686d90d9a38142ee8e110bae1f0c6e440dd812a02442c1858901ba3b6c9e4901b1d5204ec3cd853f1e0614b42c1857b0db219e400185dd08ea175c6ce413ba0363aa42c183a30b121b3409b8efd24e6022478140dd8426083c79886cd01ba04de1d683a311fa4b1400440dd8746160c36692731e9a406c75781bb0cb2071431383a90b123d5409d80dd0c8e1f0c79d85451ea21bec20c852f0dde188c3bb8741155a19f430740dd9eaa406c75785830b121e743668f4d011314fc296808881234ea478393b11db500a600586db005102263e1884080bb04cc0b7404d826a05ba017c04f010900a6005809502f605e4132802f039618cc042826100964e7c0068029009e075c174804d00ba4eec7048de51c2a185c23680cd0a0e1e344469259250223bc40887711bd21bbc70c833b250e056202ec05d0112058c76040898416058c755405d80ba3a5c7e18f7f0c4204da02ec20b08f23a0479580911e210136005802f0c6609840eb82e904ca4e7c042804f0096147c014800d008e072c15980950b060e8c2c4833701ba002477987cf0a7e0134044805d1cda391473b8e6108f20246048935081133b0475b8e7b1da20224766405d80ba14b47e38f8f1d4e185c09bd18b0123496c408405d82e205dc0bc805d037e07044e5897313462aa41e081970f56093a02ec0911d4e0174721409180aa147c0bc81411d2e3a8c7468e2308f219043c193510a0a132c20b80911122310409b87ec8283017471c8e3f1c62022623c878326a21bbc3a1405d80aa037c04890c71efe3e2c23c833325460222026c5830b1214fc01493bb1bca37746f48de11c32105c408850701fe024402e852d101e29fc3ee402f84ca025416d802f1bda38240dd86190282025419b8de901ba378402e804d012a0cdc6f48583074616240048ef30f9e386429f8e110a5a1f0c5b34141812a050406e8de08283025419b8de9039e002470c878308f605040228049096237946fe8e0508e2175c8dd447b817a1b7430f41cf80ba0136006807b028238049d08ddd0c86434c0b48de4805f099404a82db066e11ec026802f00f63e64039862509a61b443fc402f84ca025416d833708f6013477a802f00ae160c2c480091f8e14fc0e785030fee022422a846308a23e62281d2cd0e96498c7cc41cf84ca025416d833708f601340e7862501be039c71c84b11f550cde0bd85830b1205e403b8347066d013610b809505b60994026800d1de61fe428188011dd5140e26981cf1c95013602b8217012a0b6c1328503009a39fc016841f08f207142c6817b0b0615ec2c4817d1cca009c91480730c861894293889b0ffe022406f81411c4d013620f8479038a16340bd85830af616240be804d1cca009c91480770c863aa42958527112e4a0428b92f10956125a28bc4ff0a2e157c3c68f008a07085c16d8ee70a0605a473f4503842e16342c1857b0b1222142838887111a4b3494085031e06002447e807b00e60a5c914862509a61fe2281c4790e961e0c775855f089e14b47544265812a140c122c265048a179a132cdf904ca3822281c095010a1b74164800d1de6037428142c9859238246f882091bf1140e28188370fd63d8410f8faa906f3db410f8fbe8fd71334736821f1cb9140e7028de1099a38420a0c17702fa050216dc50305b638223a1c8f10ee1189673682171c9511ee76082171d510b26164847a8bcf3d9410b8ee0848b087c12245038a063c7c0fe8ef48a07082c10b8ed488f73d941058f0a85b737c40ff8dec8593087c1038f1e84cb085410f8dec848b38241098ef4839f05f40bc8e288283099405d40c78c6609ac0ec409582c2059c0e7824502da05ec2c1858902fa0b2404a848d0916121429e82db038a01b4013847b0a0601b42c4857b0a3605b473d8eb70a0e031c7578035041a050475440c787360ea4063447b80da16242bd851b02da0e6c1d48e911eea141c2f380c7818e11ec18882ef1411179e2c685830af6162479d8035041a0504914450382fa05ec03681c5004e05e4295893d134e140c53488890186179a281c17702fa02a401a447b818e222403042db8b06162429e816d07460ea41a4862505b6080419181fb0a0614ac045847a8a0716342c1857b0b123cec063922888f705ec0be8a271456009a16dc5890af6146c0bd817d1d023c5423d8f10812b05b412282c90b060e8c1d48589257a023c1a4806900de14f431280951ca23c5429582db0daa134c79342db9ca2189c1d6839b07460ea41538f07041a3b540ed81d9062a09ac37e8093166a2c4c193828105b5025631285830b1214f40b683a907460d241d68201064607ec3a182a70a06395c295809516691d0e06386d51dd6392c2698efc8c4b3aac10081fb1d5e031c75445039e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x38e47c98fa51f6d3eee25881b89f6f0f6c6ea8dd1196e12c41af8fb18a2e3e0c62a4f9387963acc7c94faf858e10227d5cdf518a938e61638e391dab3e946b14e399daa38ec71c89331f4a3752499c1b90f9a1ad44998fa5879e29fa7cfc4090a2e0eec5c84a7f8d521ef2499ccb714fe24cc28b4e3987963e4c0dc87af079638ec0bc84010f9a419491c86bd0d821cdc7cf86ab0f721c543928e389f3f2fbc67f83bb018a102476888789f331ab41384a7f99fe32dc1158a7e9f2709946ea4f8f83c233fa7c5c3df1be93e1e0a484490a813c5664d8c03010e030c78a4f8390f220a46fa4333873e0e9c1994f7f89c64dfa7bdc5750b0a13027bac24d1edb072c18b4f6982c207040dc4e8583923a127a4c3cb1e913ace16682311d653d667a68f5903713ace1ff86c51d66093a7b2cf3303720ff47808e9b22ad3d862b992fa9ebb0d3c42c87e89eb305e41fc8145069a25cc7a8c7b3046a0eca7a6c3cb03a61c7c1894e2d8b7e38b27a4c1231ced3d16034808e9cef02e473b4f0381463c0a7a0c855106244c279dc73720c93cd638883149e63078486b4f2b8e3e19cc3d44f2783a61c7c18b4f23833e138c78fd231105d15b678f84430ada14c278fc4e30886135a78dc0871e2b138c2534f11814639da768c863109a07841ae8ed09e1713d49844227810e19ac1134f0787d2067a781c3cd024639da780c17b05be488a77ec287071a0cc274dc0d11d353be60e88127062d04b609693729deb43949a0919c9d6f0b740bb83cd0246204418886371cda076495280471d6d3bce06083e91bb13bae03980d69dcf21244114ee189da1ab43704ed586d20d746b04ed1a4f60e341434ecd89da04f271cc76f1c72455a764c43127191d0e37787790e8509661e583fb05ba1ebc0bb812310220ecc18881d304b2064c2d1872b0c021d841a5834d1d8b01dc0f94ec180e607ca75fc72b06293aee1ae84089d6f15cc0c94eb3a47e3abe3318e709d57167c6fc4ea9886212f2753c3170ee2147a465c3dd07be30420fbc1f7119601cc0e04ea38866384274fc3a707320eb47324e9b819e009a74bc2e10df51d0e3a18b309d230c4c18a804b03b13a3638f87a89d130b8438892a88bcb1d542f24e8585be009a73fc5cb1cfd3a061e5922324720b843074e7f82b6069a73dd13107d24caa73bc5a7032539ce05181929bd31d946f44e71855238fc1564e338af6163471984be9cdb0ffc3d787650ec2399691c91970765398606184a69caf0f7c1ed8c289c8b0afc1628c649c87011c2164e3b87ba38ea112c1df044938fe03988ec9c7b19e43744e3b87b6334a71cc0890c1e008c06b4e3787fe49a2718c2e1076538be20f8421091d38b6060819e833304e40cc4e298bf217d43b74e27876648e411a860e9c4703140618c1098a733f48988c529c33486c20446f58dea183a70ac0690381384624c848f00de4992706d03d234a382603681ee9bf310c425c409d813a08f26fac0c30b7a067a180c301076537c62e584010f9d04c609881929bdb4a94364860e9bd31d843074de589ee14626eec2350ba537662dc819e99cf169c6734d9d87a202e413a4d958d8e174a673c3d1017205a40c94b4d90f21022556c6c5059a1b8a554c2350d152a06023912e94ff03141464a2b827216e40ce4a27879604c405c8192941304ac28f49eb8862147a4e5c60f12e627160f5834a93470e9c13b46858d0a0eca4b9c7510eb6183a4b6c28d1267213443c490b8cf21e9a47ec4ed0dc123d6062828691e30f2c16681d3115f08c4138489b8d7e1b0c30746238b4a188a23dc3f108f505c623c81709123123495e445388da114a447c63f222122261fd933e908313d49b048378b4a4e0a408c3cd256520060329114819b00e40664337879e0cda3fcc0732309050603781408fef18dc9cf47eb88de4d423eec62d03b5065e31981968ee3013c8b946b387924d5a33ec5a926d9114603d84508c4b013c8bb46238f5a12ac25192df24a1187e98e824c8c331d443ad939c8bcf166c27785dc8a2f0ee416284088a17169c9be45038b2e4dc2259c7210a390cce16f833289631b143e644a7833e474c07c447b859e48d420a44718ae615f422dc72125b10cee0a283f906910cde38d87b886670aa4156809924e10c7e356827485b71d543d1427f8b464d82132c6b30f7909860928192849f0ffc36287c883bb1d4c9bd41cf8802172c3e687cb0d824dea0e0c40124dd06fe1ed82b7045610241c981bb863e0a1a0cbc04704d607720c0c4a70966163a0b8c61726a21e343f1414189061aea09dc13b0282087410590d4828343ac10190de82773fd47fb8205200104de7fa81f91fe5045e86190d503fa3fda014c17b02fa00a206ec17901b2187a063c07102b1025603992e88113007497240298386011c013400b801600a4044809508b6031c048803500f6022404a80c7012200d422d807301ba08747368f9909a613247df86cf1f550376044809508b6031c048803500e63cec72b84d309923d343678f40818f031c4478f44818f08749e240958112025408b8df51c1202448c640898d9a02240488095022e031c06e8f4d04323db206ec0950112024408b80c7006a037403d813b00e6134c09b413b83023cea09bce5d0432395a063c0c7026e189c0448091006a00340ed858307461624366879b0a02) (ReplayFast.packedGroup 6 0x42d419190d4922f168c51349118cc63b023edc3eb0d7216ec46289110f891b1e36a87cc8d6f0b743ab834a8d2b1ad493943319cfe362c1bc8e7f1b160f2c19883ef070b0b4420a43319eca315473f8d8b079608fc6b183e51f1e10541fa83f11baa33fc2f28e2d01820af4415882f105a3bd440f885310ce0d843ed86b7051e0a1c48b87c3070a0e340d9883b06622fbc09a8e390d2a1b1c3568e0c9f1f39fc1688d8a9eff4b249a687c89ecb39fc0d78d8a9eb30ab4153865f1df301b44764ea7a5aa0cc273fc405013939ce3ab906491e31a9c4784df187fa1b146f88e70918b1ae44624e658eba055c1a641318b4604c235bc22f0d6e0a226cad34d102607bc03b8540918b0314147452385ba3d3447b87b10a4520467168c548667042c19945e59f1e358a2c6cf83081102767d2809c8adb0f3c38d83370d463a42199c0a303050c361e78264813b02741f08ab515720c340bb83cd02460ccc65b83b9058a3c4412c837d0ada0b7440883110e3e1c440e5858d19fe0fdc4e587b30bfe39922c6c22b1b2a2114126456d9ac602741868333196e0f841ae8fab0a2d148e16e88f707ee1ecc4e543339e920c3673f852317de0ccc65b80a70ada0eec2f28e391046202c1fb82dd06fa2ae455a8e73061a1c7c388889b13961ecc11c83b30b1215ec2c1858d00161a344624e73996e0df43d486791efe369a2f2c5231cfe0ccc65b82c50ada0df45f783bb013a0f843d58e731046202c42485e507320fdc16e8bef196e029c1be8ab9156a3a9c38f87111136272c75bc6990ba53a9e65b837d062e072c3b882510d1a1ea433c842d1b4e011c9bf84df097917961fb82dd014e2ae455a85e5062a0c44114871f0e22072c44d89cb04a21ecc34690d30b1a1a2a739ccb706fa39ca73fc3330ada02746b18bef07c239fc5f78cb7058a0eec71c881f10f60d747cf4e7f996e0df41ae851710f6207c739c5031b761c84753452397de0ccc65b80a7058a15b41be83bb013a0f8467f822b0a460b746ca881d108a3b54281824d1d6e36ea6cac829109a38b462a833b03be1ae41444523813a15b41998cb7058a0df429149338e4204ac18b45e5814e05cc2f2824d03960c4418b82d50e4200fc6dd881d0a0517960b98845109600fc90b82d50a060c543908dba8a47358c7c782d306ba46749a692c923921f0c8e243338ada0df455c8ab5079624cc16385e5059a15b41be809d0d5a358c11883cb15722ad43e08271246e07441ae85231e663d940dc8dc707fa1cfc91191c905c20ccc4d1c65b0ee517961e5856d06fa2ae455a85e512670b747ac45e599fe0afc5f7809d07c217946b183bb1ce517966b18cff057e2fbc1dd809d07c23aec2b68bef013a0eec43d881f10fe210c6b18cff057e0df435689330312165c6dd872113d617940438da6926721fc4218879109a358c67f82bf07c2028c7c7835d1266072c11080df051e1f0c76849338796268c18846c780fe05ba2f2c31703963e3c1ae82208adb027412cc7d31ba1027604e8fd7126602741be8dd507fe15b416e82590eae0d340a281b88adb3754499809d1ac60f6c36383cd0246365465b82c51e221b14258824f0bca4d7c62a87371b8e16ac2388df5018604e46dd882f105a13cc40587f10fde14c407b80f30ada110426f807f1b4e37b633c84969b2b375475989328d8f358c1ed89331baa02745f783bb0d8e32dc1628d95105637d42588c549b2b32dc0538ab9156a0df440f88471daa140c9b88dbb0b221c84238851f0a3a0c5c31c84f703960944126868d045236540ee8dec8d8f24cc6ea8ab9156a02747c981b907fe3c041be86c70e3e3c9c77c8e7e8d8f0ffc0bc87cd0d921b1c7404933813a0df449982dd1fae4452893c757260a1eea88acdd519fe0fec4448757057e0f746e3834d069605140ef8c5501823bcc4178853051e3f3e35a9302926702744998fcf22231c6c33e4fcf9f9e24ca858c87906ba145a7e7ccff057e06a462a80c11ac638ec1ae8fce926724cc04e8fd78e363ede1e78f6d8b4a1eea736c6ab066d24ce71d809d1baa358c7368cff057e37541ae89329d6f1c847b64e6d9ac638ec67f82bf17de0eec7368e739c72207c43d8eba9cdb0df47938ab9156a06e40e7c7cd0d7a073a71cc10b0256061c2cb8dba813b3e4c71c8177079a048c7db82dd06de20441888637013a23dc12c85a92162064a12cc2dd02ee0f347c983f7076623dc091836f0622204431b8dd5157239b41a5829d1d6d02767db82dd1c720dbc09183cd062202742d4819301224c6a04ec36f05ba048c1e681771f26375467f83fb04b20afc1d98cb704520ee404e8c551c4644c473d882b0d6a211c93990d30ae639ca7dbce391f6e3f5a869c3110766072c114824ca07b030c78f4fb7879a29fc6ea8d631d663eda7d5c879105206a47d54fd79c720f3453f8fd6a0373e0c28b4fdb8d564c6a7ebcdd11c76358c1af8cff057e06a462a80c11f9f33fc7c78fbf10f210241c28f419e820a1a7e5c1a918a93f1e91592ae9f874d546fa4e7f9d3639fa6f8c3ff0d920aa43318df09dab042c09581870306165c0538ca483ef10042e592c903ee37c271cce3906de3b527dfc82922613e4e3d787ad1ba93b567d28ed4813b0fec0bc81450f9a0ecc0e086bd01393b5671c8dd503720b740a2833b0f9a04540e04e399daa)) (q (ReplayFast.packedGroup 6 0x2ea943c5bf07da0672941d3550a0524961f689249fef167c26085850a41027604e8ff6a4f30f6c20450d98c5a18a418b409da1b20b3c04e50d99fee0de486c52718c0e17fc3b7526f89ea49a62189266a4c74d7c3e485c70cc61dba92dc1c7038a0aa2920d1c322c2092c8475235a5aa0caa04ac2ad012a0aa20aac0d502a9487e18890ad03b1464e03492e8a1b343647fb50ed87ce16ec39f87c4a1c70b7438f87111395054e27a859f086214620a6c153029a009a870cf1500ee0a9a86cc09d21230f0c93c4fab87ca37d2718c7b11c613d960228047062d3c5615682a71ccb197c47648f5879e4c5a34ac59f2515037691c80dc861b3d947d580df01ce424206ec5a902ee4c6c7e386830f99027634a830d21b2388c06e809d03520dbc78a46959cca43641868e2301ba027466f836f1a8207841f1830d192208ac5e683cf0d2a213447a50d986f20372096c5a7079a04b27a0cdd504b309646c54f1599be32446198d41045603041f481e11e81399606e83791fed394e1fc8e6481bb0374729809d1e2942ce1fd9322a15b0c4431b83149e2b394c6c540dd81ba0f3453f4e45872638b2711ce451c46337a1c9c83107253a4618986331d213b9e2dd921e9dab244c3e24e7fa1da092c86148fd8cf223f2729c1b301b9388e15f82b91921094e773825281bb3e945f78e7f01b9314e115824c9807012497c48118b92069a06ec0dd1b1509163ab834c81bb0f0c06e881107ea07bc15981af01b2388c6018cff216608ac1228ed505ba20a46b18f7f18a5300e711817301ba0c3485682d505ba33fc6b18f7f07c607847298f7518060f04115803f1da9300e60185bd1e293dd633c87a890230f0c67f81af10213b5605383c1061a20744228ed51ee9204606e90d921660ae4115824505aa375411583c102e61eac3f2882b1021091605383c1061a0c4c18a81cb048a3b52859c30d196d42b61898315024e10b43d440dd9f4a03747fbc09d1b153efe16986e692230fac062935c82af17240ab81a6859319843b540dd8592037234ac8450782029c12986858d1a1ef2187c3e9105221340cf828d0b561a52181cfbf10390b261e18a7e848b3b9c12641bb905620bc3f28853037508f610a91a283df0fd420a40dd835e0b241e181ef05ba0fbc188823d01ba056c16e912f12220d3211ec2c9078607bc16e831102560fbc18687af02ce056c897834d0eca1d843ab81f30e56005c2fb8629047a09141d940dd861a0c0c0f783ef19fe43641878e2305920f0c16e8311025648d40b3815b225e0d340e288590cc61bc40f9801d1fee42b406e90e1226642cc834872b12e61e5c3d986850dc1438624b86290cf21caa856c4df09da42b27fbcff721ca084c86150d987d20fac62b41ef81b207ba859c6d1097942b607b80f9010e326c0538bd8a0d318bc31486e086d740948088215205907be18182c9061a48d47118cff1ac60dac0f881ef0cb24d3403b8e090bea05bc300812b144f1e9c395436b83c20dac86a90d7218241a47fa8361042a058486f90b30db60c9c87090e304961e5c65a4303835e0c3416483c30606289c16e8311024e02ec00b815b225e464c1a64a278606028c164830d246a388c5138f7f01b233fc6b190ad22623152856c82f10160dac0794c5398a607841b090d69d831b043e44eb78d7a3ada614c3e51f85289e1648e23061a028c91a8cff1ac60f8c18780f31852003c00680d3144d30a6051830d246a33fc6b183e3061e03cc97c80bb002e289e0f7836b83c2435c10990c0861f201c41488111ba90c0e18682c9246a0f0c1cf83ef0622049c97c80bb002e07bc71183ef1ac610340ad8a26859306bc1868637061e0764007800d0082011c760801506061dc40e180d318520b24711836b215a07cc32f87650f9142b61a587611bd21cac35e92b510d715f42c4c5730a350b266148637061a0764007800d01a60c3c02080471d820c0c3b883c319fe496c1b582c903e618042ff872b047a1d6c1d985890af6146a3adc5870af2146a164c30d225e0d2c0a586f10ed2240c2ff823d05921d6c72f83b28eb70b2486c8e5507650dae202836b03e64a5c3ad87a686d71dd418e82e906961e5c1b590f9215e114c879436b86d621ac92790ad21b308241039000a15b42b486c888521bd30a631b830d03b2003c00680d30082011c0f78c2919fe496c6b181e121ae490436f81e121be087c7fa525b81823152920d06921ba03b47fa4ec187de0fcc0f780d3081a30a691a8ec118522e8c63280a7211e081c7f24c29a46a3b040f08c289c1b029c8354c29985203047065235857a0b0c63252318b9648aa914c0c501ed46ee8dd9169258240ea8ddd1bb0416085c8a7508b83fa422a911c3e5094d3f1e3d690650f9a172c32d8fc6a417037c8195209858e0af466f51c5a44e10528ddd01303fe408a1c2c3f105961052198c3f507090c361868330a32f086410e8203235d463615e81e1018a43528c5c66f0f4d461e27d874f0e223a5a18fc0a3063d46160b08540a2ef358439c8d58a2e716242c1853ca25f0b741a44e1580d6385288ac2bd03c2408a869c6d309213eae7fb906b01da43a27cfcf931bf6086c7054f939bee3ccc10f8f469f1f1cf48e44f659fee3f9407190389d83408c86a80df211138e67998f09040e37da706d0d51fee081c8724a27a1ca) (q (ReplayFast.packedGroup 6 0x46c16f51a1a07207f48d04f0781823c1aa2dc30d01ca03840748fea9fc303c40778fe0a8b3005c00680baa8af1994307545599e2151c67c54539afa151c6c25451989e151c623544f842e07f48dc423b84761a2aa26c2b9192d512e15f82c518d551266ba85531afd511e0fc820f205550ee0e1943aa88b248415a8922a88746ec1808f471bee3e7e1058f089f273e7c7c954418b2a2b7a098c3cd0261411e2ca88ce9f3f3e7c10c821d1ecd40ee823903aa87f012421f543d87760622a1dc1c704e150ce6b887d11ae9508ea1182c728650b7e27e82dea87340e410391a0a86f18ac21f543596122c6c15b8b4aa32f465c2a785551881465e62285471899411e8cb9047040a086c8125047a32e40b41009046a53335b42ab8d82a21f15342a79298898718cc88742df85be130aa19cae30582508aa18c39f22cd50bea1782c7057a3362a17cb3f05762c3a713c3cb1c4d50b62ca859317c150ae1fd8761276d45e6037901d8082023a182c0411e890c0618283009dbf1ebc16e8ede86d74074a15917903fe085c1b5542ba03a087c104836aa2f340541059150a03b40748bc81fb04260daa8bcd1af03fa411a80ed17922b2081c80e5429834605ba8d1c3a707320c6281dd03b233a468c10f9022a07750a481d8209206550a6105820723815076a0e8d830aaa35daa13c2df02360422a0dc07100e644baa0cc2b919b94dae9b5941918c20b0c586536b858e506a987d30f26d55096038806902dd2ba662c8555188d2b9657282c728492b9657282bb15d1509615e8c0aa8472fec1618ae8a83f507c6bd85531ae150861ed832ca83f155c2aa8d6aa4f70f8c93d541d8a9e151c6bd50ad862a1bc475fd0ad1d7d506e15d82c115ed182e30586030edd506615e82b515f9505e97893551455505600c800d02654b0638792c0a827182c2fd8730a6e716849b9541187c20f7c62b47ed82e604443f692f085130ad4144410582f204140d3428984560a22a07c771264a1cd425e540d8b424ae43dd540b82224b5497854098e064f02a03c2d7279d4efe31b872ca1074efc69948418b46210219fd083067d4bd63c9878921f5448697a91210c1d041608283b2a17b437c19190bca7674ecc69954058b46146a1a0c22b10b5037620081770f5e0f5406e410586820412986c3db26193bc60078ef0a80705b48dd5401801e003406a53ff83b600642fc82e68deb48ac37a858ea75f0d8c1b38d88a243022401180d28d6300cc31b93ae85e31ac438b87b885df0bc41779120a7fb481c99287b6a7f71e448b4432f87ca0d6416b832ea7f30dcc20a4105820a4fde37b82e6a7eb0b5c9f9c3e5065d48361df859724194fc62d08518a7df18bc39953ed8e42192a73bc3d11ced4fae37e87b6a7d30fc416593bca7cf05b424a53e583fe41729f1c0c1094d38b61f58e2ca7c31bf49e053df8b924c9a7fbd207264a1cd431292051fed4f761e4837587de0dd29edc2d727814f661e48802a7af0edc1dc8c74a7a71d3c9e953d58e9e1d6498853d38eb24e72969c66125a54f3e11583bd0fc936763568d9ca79b14ac8de53cb86ae38620aac021003605529e4c3d307654f1e0b081c0a61b0d5c986463b8e3a18ea9e0c3bf27814f1605e93a0a7834b1497852f58042006c069469f88021ebc0bc92390d3e494200fc01f0032035a7e3c755264d1a7e34f8fc68ad74bd428e44d9851a1364427856b0fc94efe3818dbaa4430f8c91053bd86fe10529ddc3d327531aac95987b8a74f4e9c68893a91a114e9e9dd93a9274d4eee6c4835b1a814ede172834aa76b0b5c17c41f58f4e07d43d4522d85ae0d5c91653b386ae358a132c3d304c9220644092f0a7631d743d3437586ea1052401c5a110054b1608892c4a75b035c0d353ab8d521eda451c73f11454ea61ab835f1a614e9e1b28d60a6db0f6c1f08d64a67720a49b6486fa67621ba944cd310fa634d241bc41f08464a2441b53a58042004c05d46af8b4a1aba9d1c39901294e860a281c0a73f1bc43b5539b87921eea357c6af27271c5c3db53838b4a1ef49c987baa6fb1bfc38085f285f7044438182faa6f7195c307537997e21f4c5f653738e321eda778c00d01ad055e1fc81568e930114778874885db1bc49c3876a849b0bb4126536d90f2145a9b0c6b50dc54b6637b92d8a6bf08ac1ee82870fca077c16a833aa6bb0f7428b533187b6145a3f6c81d104200fc42f93308483090401f42eb871a0bac126410f80fe03d2086c10d021e1fb29adc633051d4d5e0f482a6a6a308c491b82712693011c3ee52e585ca1c3c8b34389814e4b92147c04103b50a2e147838905153d763ae814b1eb94d0696d82729d5313b4754533f89da4cae9348585258518ee21d863aa61b4c344515323839609ca98ed27b261b21f420453098e3a1ea2978c3bf0b2e04440c352e5839a423c39a916094570f9451552df903e061a96dc04f11c54b56410885f05ed0cbe09c85b9065e4b540ce52d980220b9a916c409245a0be2965d2cb1a120d8c6a052cb86b20d7468852c5a48a0bea960c71d0c1d4ace13a827122ef011c47f470b808e011418847078e0e45dc6b247078e0e374c39e8dc88e0f1cec39f8dc48bc71c2c2f18706a54b426c82280df21ed482e847920b21c902767d2809ca5471c6c7ba528d8f224272945c31500960c4a944c023002a) (ReplayFast.packedGroup 6 0xcc7c68f710a5e3f542838ea48a5f520436c8304880f161c2bc85190b02110439b853b1e6e101c7a944b38a0a36ca1a9c1130cf21b7c044835308821ec42c087af0b0e3cdc7c888f904063c4a1a9c5870af218b414085190dbe022422087b30f6216043d687af03860d4c32a88f90c1e12cc79682031ea512ce2828a9686a7044c2c385790c5a0a0428c81c31fbe141433887b30f62183c3c48a90860b161c2bc85190b02110429d8fd11f0a101c01d42818f621eb47e9875b0e55044e04482810dbe01fc08986590caa19bc1828e391eae12cc9df8f52860b195432c820304323cbc78784b3277e3cb2089c62d00661ecc3d887ad0386044a140c62d0da6022401987b30f621eb40e186df1e9e080c7948659022729e430740898db202240898e0e811318b422087b3075e1ec42c083a50756161c020848d0da60c14047806b29160ac404486df0caa19bc2a2835302da0a047848f5729363cca203c5050ef614a46d941139bfe187431680330f661ec42bc87ad0f5e070c36f86d31bee384c0898ddf2692101c70d86550c1e14bc7e989030f2e4e34395452f8f5a385c53c86790f122b0a203cdff006615e43d687af0b0e1f0c2038fd5061214846f38e170a1a370a203cdf7073a0e943d78dfb082a1e042038d750cf23642259c7c30f5a1ebc3bb866f1bad00ce297803308aa12cc8a594988cd7162c2bc84bb012212e2259c4b30cd6012c09587dc896719ac3168455096619ec3298b0b0122390c12f8c09095a1b9a604c52f00665262585c58b0af22c2c3b884bb0db21302259c52f006612cc96d9498896715e42c384b296170ebc2c5839d0af21ab425f86df04e919ae335852f0066382c2318f9c8cd714bc019847908c2380a297c033008214bc3ee92db0cd652547ce466b806614bc96d80410fba115ca4a8f808a5f00cc2978b0b11b619aa585c0330a5e19ac7be806d0a5e2c2c66880691812309a668c45d1e39309e22e8e6a98132c2c7be852f291e01b426484d31f66194c61391b0961700cc7be852f291e01a47cb8e6719a23e7432984cd1f4514be1d28f7d00d2160403581a700da007401987b3075e1ec41d581c30a5e399c78c8ebd19a23e7431686df0c1e0a9c79f865504fa0d4c7d483291616030c6044cd19efa00cc0368f19184f0824613452f88c214ba613c03308aa15e42c39495292e452c9558c268a5f3df4034852f0dbe1b5c73784d31f8114be7be83a500d21604035806d00660ebc2c382a7203a46c432a86530a8a05b41408f4f09a6396a140c3a507560d4c1408ead04023ad2140c2811caa080472f4281a5a63c3c7978f290a5e0c9c1408cd0a5a7134c1008f6ea3633d1c0b68f2104023d9a80ecf7d003a1ecc3d881c3291e183c31684571f013df622a901c8cd719ac23384571f2d19ae7bc845d1ef900ce22a866b22f200ca477d37b038618e4a2b8f2104063d1a46dc58b0af200bc8d884be8cd711e49bd949f1f02070c31c94571e4211548a592db0cd6236c7e2466b861219aa46dc5870dfa205c183866b840e3d9a2f8c6dd1e6d00cea4f937b1c1637fc3b880330c261ab47074033a6f6382ca4e80330be2527c6ff81c30c72515c6f98455229613fc96d82e926f6382c9a788db11de19ac10487091bf60c2470b40338386527c6ff863928ae37cc0de948f0cba384c2c084210af21ecc2c583b125a6386c31e804f26f6382c2398e0709564d3c70788d90cfe22e43778e17006608246fd534fa91e19747098771047e12ac9a78e0ea93f11b4a4f54a19be608146fb549fa6f611bc705845522f14dee0e1862d26f54f0e36b93c2a8af1ecc3d8842128ad0b263d887af05914efe3d887ad277d52762398e068ef33e9c3bc8fa8a77f0c249df53c38f660ebc1d287af0cba393415386caa6f71ecc3d8842126f500ae01586132785526e19287ad0f02359aa4cd4991bfe118c7bc549988ae11bc701549788c23d7aa4ac46108da3de2a49c1611d85524678e80671f2d523e3d987b10386107c31c860e8853186c2828428a91b190c3228f189067185c30a8f8c89d3187441984e89fc708147f1548b80da4072a44d3350a4d521e1bd927c8e8f14a43268746a5ef1e5c97b5485860e1cd276ac5bf07d644c435c88311da9520e35686e6a62f0f3c2ce9316a90300c430e842ea2ef0c248bb43a987520e8c1a452e3893a12fa8d8c25f0ee1237632892e2822700dc46e8112a2f719243ef515b836230f2440c881081141260fd902aa083410422b9042a04f40a422b9026a02f405c22b9018a05f16142bb85188d77516435d501fa2b6407c82481fb205d456e8bd8213040e456a8bdd17b03fa46c2a3fc59f0a3151f6228875d11d147161e291c4a8f7166c99e85dca8f30f243dc529d8c8e4a72a3bc37f1ee951d616e836f0c9551ce3549372a8e30f2453f546f87fe1f22a20c1cd00052b5e32b844a8b231654a20859315ae1aa49b98add0b224d1c3eb8ad2a8db08c416693ba8d3b1a742e9524b8196492aa35c5cd11c151a61df81868d6f0dc435b545f8776517a178c3d305e106661f28198a8cf0eb4005868d073609d20dfc855037d187e1de861e89971dec26554658eba14eaa31c3e107ba0f6c66b5461878206223f4c14b0fd1517e1e08c94a8bb51746d085471b3551762a685531b6924ce1be8932950b15342a98a8485bf)))) (q (q (ReplayFast.packedGroup 6 0x82c10f8f0f28ae18dc3c68f708113044c30980331bf6022446987950cd902266ff81130c2600cc92792eb0112377c12f8a810e6a18dc1748e170f2a14142f14353860e149c31f81130c2600cc1a988d3249e17c418284d30d2637fc70b80891662377c3198de68d270c1492781130c2600cc1058f131e5a02245988e2b1d0618ce12f9484860b1ec43d683048be337dc2698f9e86a7044c30980330cda1dd49df83530f0e385c7ef820b0fc23cb21a9c775277e199c1a943078a4e18fc0898613005600cc7bc8f3f1c0614bc183924f11a6082c3368f190eea1f849df8778860f00cc0448e3504be45dc39a8fa7060e2cc4749452f843e3d7a293c1130c2600ac01980db1ef23cfc2938f5f0f2a223c469924f25d602244428e351d26097c7e987351f4e0ba428288a08a4f044c0158033255605ac7d3924f0f1a234c447404180821ad401983af0b020e94a458f45011e3c6473382b100d60a1458781a701863032269c5810b0e1fea265c66b0226199c34682b326c105ae0158f7900664aac7d38b3102d63a4a089c02b0066044c7bc8fa10c661b7479f86d91f3a132c701804103b60ba410d82051ebe3c6440d92ab060e3ea47d387431d25132e36c8f9d0dba12ce10e8f3e8227070c9bd81131f7a18cc36e94571e8e3c84101840781b6382a089c4210f661ec40e184070cba183c31986d702264ca49e14407880e1b747c28fcd0c7e1b7406d8e0f006200cc3d987b1038614bc1058f250cca23a486586b1063a0ce47638fd1007614b426544078386101ca2b86332652044e2418112880f0a04784820b01b61dda140c205043a37cc06dc48322f100ae015866a819b1ebc7de89030075022601b92ce80a719e4717402b811200cc3d887ad00a600ac7c08e0b00b6033406d86371fa61d6c74c87330a0e0c240b787e71ece3f2410383471e41036e044802b1f02014c2208495006615e43d685870a320a547e240cd811200ac7c0844100a6125401985790f5a161c3ba80cd0a323f149ac878f0a0a1dec68c8f671f920c1c3c08e988057014c22087b10b021ebc2c3802b0eea1e343c180cd1c2e3f7c10588f91e59033631b82808057190c0298033005637fc105821d1e263cdc36b86dd1f123e1444788d1259a1d2c2938f91068e3ae2015c0cd0c86022402987b10f5a036c01583058c6e3f4c184875b0e6500ae04480530c86033406d8617006600ac31986dd0a8a0c1470b8de70fc62cc2182c21d02e23d4a015c5870af21464044805308821254019802b060a385c10e8f528227383c10e8f4a8057190c029802b1fa205c4707402b8b0e15e428c808900a6110424a802b080e044c70b440780660c163d682948057161c2bc85190112110424a80330f5a1b5c0158e17052b14146cd402b80660a547ec888f11a6493c01584d31c821fe473c42958c8605c206dcf931bf61b7406d81711ee1036e2c5857901b50336321808900a600cc2c5857906aa087c10487951f2637cc36e80cd01b718dc54084c0819b37fc1aa8441092a15e42c385191c2e141488b8d991bd60d1c3d24053811200cc02080cd0c6e3f4c14092ab03b21dd402980db0c2e0c14745820904363a0c74386dd14d2097c74e8ea11c4a223c01b918881b700cc04480cd1fa618dc14092ab00a6190c3ba8f5b0be2082410d8f131e6e29a47c4888f11a24b3429384d31d72398c14a80da860b00cc04480cd1fa618dc14080530c861dd430b88ea80a71dd47c08e990a0e0584761852b222e177c8cd40018a52000402940cd811200cc2bc85870a3203347c08fc5060a524c7b3878f0c4214ac8cd81671d310c1628284410b021eb42c381650a7a3b0c2958db4819b00cc3218833060a3e3406685271d9e059418280330c8620cc7c680cd0a4e3b3c7b8820904361e547968f53068e1b745348fd10d263f62066c033112a226492788d5019a3a940b58f710412086c3ca8f2d1ea61b745348fd1111e3f62182c8330c8600cc3c69489060a1e34419840702c23ab41048eb4880f190c019840702ca05ac4758e7c880f059475c43058f1a20cc32185870af214640448033107e0c1429388971176101c28285091f223a3c3778747063a0c9c77c8f5b0bea1512203c52b0b0211042c3853b0f3e36ca182c5810882161c419883f0a761e34044830502ca3b4c294879f0f5a372a182c5870af21464419883f0f1a02243d284b304360c1420344b38b0211042c3853b1ee612cc7ad4407880e3d5a182c0890f4a160422085870a761e342bc85190dba29a418286931fba3e24259c52909651a4e419804100660e741d5888f09a619fc469883b11ba057418a81d5047e1a4a46ec3a507560d3472382951c1120fe32180331036198c1a388dd0a4e3ad410d8eb114d220fc76584d31c8d23763c6864300664cd22f8cf5b1f0a086c2f847819f021f8479080670ca215e43d687af0b0e042c2868b310a42221c41c92cd0f02237432d85251f821db418e81e70d72370a3f0c7b10f5e198c19c876a8f031ec43d787690ed6149419c88dd1e411dde70786dd1bed151602590a88a5f3dac10f8e0e86a71df43bb8fc48227082c796408982261b7c1a980890cf218b41408407006614a43a58895112e493c94082190a5e1dec3f587e11eb63f54747452f81120d4c08987370dbe19e43168281080e08643a58895249e) (ReplayFast.packedGroup 6 0x29d42ce931709a617745028a670b8a267c2a281b512dd1516978881d105237d449a45438b3a4982297c7330f5114362e0853c88ef0fc496b44078b3a17042ee4307860e115400e8015011d0c1e203846f08c6107c21084b308ee0c1ca4c801d002a1b7c8e58203041e46dc8aa917e8967118c23c846f23cd101e22a86030bf6101c33d84b28997171c2c744078a1a108420f83070bf6005425986d90dbe101c19b81db0f3a405c82084cb08ae083481a44cb841a40da259c421083e132c234c45708c2414a203c4070a1a134c25983070c0617ec210801d002a107c21286d9066e1edc0ed8573202e14ec234879b11da41040fd902689a71c64269450d880e2ae42868557158514362978a5b0faa2b3c2a6850c8a5f180c210801d083e153455387e906fe23b451b9041204e0d640f08a19067227e2293c3c303dd14360528aa689a7107c21293f089672a1454f8549151502962e380a4880f107c2109499060e12cc22b84631bfa101a265d04f08da415a259c307083e1084a4c84b31c02101a259c307083e1084a4c8477080f108c212840688d310842129464880f176c2ec858e860f0c1c210841f0756413c22e90508757119c22b9054860f11bc1834353859a229a19cc3c3290d0cd60618924814b108421280a48613250c04e8a10860f108420f847508c6479214ac421083e13b4248416b89da38ba089c5c30bcd036e83384690fc5033619a88188113434c33d404189ea162494a40338e4e51d2017c59d273500ae33088c2800300ac000802f00663d8c46d8f430082086c7d64041805e000401588db1e8600cc7b1948f0cb2080478e403380820004017802b25b60ba4a4786390ee200cc18485451f6a3a5428488db01123eb430a813d0cba197c32d8f97292203347dc408980564b6c18486390a8a15e42c3851d229619c4a474041800200bc015948f25b602247b183091f6a1e343bd804081131e143ca80419f7219547d6402f80564b6c0178309011212b45858040811313b4017802b25b600cc3d6914b0e4236aa020c7930f223d9a017c02b0c7215e42c3802f0a8a1474020402f805600bc020c4ed229500be01592db073a0eac32540018056000426f802f11b6199c26f86e8805f022400080410056523c32f816b01b600bc14a40db9e4a08247b540898226022406d802a860b11fc95041138002199c26f802b0ee218e420f87b30f62452c46d811325c23b32089c4df0056236c8a580010cce1dc4766802b0c7202242a1948f0cb6000433380410c7a1dc401987b10f5a044c9558a26852b3ccc1048f0882d7081410d8f0e8227044c3568fd0822718543c6866d0d5a23447d08f2500764b340339344819b1bbc9a292ed0e110006044804100561dc4000848b06a5000604483070082137c015948f25b61dc4019914b11b6044c00086ad1f41000609584ff05d20e742c083ab0b0e0c540b586550a761ab40668f6b00023a720b5cf671e8e3a641008f210cc63f24000c7850001044e015914b0112036e31c85872556036a044c041005605ac14a808902264dec477802f1f79044e015948f1f423e7401786590225022614a802b02d601040448fa1005e12ca044c4df0056236c0e1802b0c72515c3338089052b00ac0b580410c72070c7078e03005e4deca2b94a11c1505ae0b584df0f6600ac20f87b10c720a54970948f0cb21ba214ac02b291e0c1414a8f470ca6131c7a742958056523c182829500821dc419c865306a71ab47de43398406131c79442959c16194c14a408981124b6a182c66700564b6c04494a080831a340b5830500810c1e015847f22f10c16015868d02d6137ca4786530dcd0a562638e1285031c843d441718a7a1db20b5c02b09be236a089cf3f04063c6206dc545102d022603f83af07620e947c9821d2885010626f86ea805700ac335808901b601042038f9c80834dec701848d0da601047d140db811219ac089802b00661ecc3d885790f5a161c0e180db1ef23e7420b861d0c5a05ac7ea83051d2614847d38b310a1a221c0b88a970c1d05c631e86530caa19647d18fa91e3219fc37781bd0fbd05ae0158f5f0dbe086479f40db81124dec7c080db1ece081c790937b0386515c31b8fc500f619947b380330fd614143c7888d2502433c2af40db8cd6044c9bd808901b63f0433f8f810c3a0c147e2868f0fd5036e044937b1f0200c433581130c3a108401987b30f6215e43d685870386197436b860f1e8e18dc7e285190a0a4cbc3c4870516ba222c2f682c311b21a42044c66b005602240b58f791f12036c36b8dff043a3cda0b5c0890cd605c4333802b02d60a047d18f5f04360ce2140c0db1c261b5c7c9416b82d6036c70986d71bee134c140416b860a044c309802b0066380c7d3816b249e234c3c6866d0c82523440d8fa882e3199c015803300fe05c4183830505290ce636b8f3e852b3e9c2bc87ad0b0e125428c8294860f00ac2974171811219ac183830506a63f6419c8f290c8a05c219cc8e906723f74320817086a71b5c269821d1f3d0c1e044866b060e1b5c10f8f6e860f01fc3338f92811319ac33384cb0a4e0d4c7c9866b09960d4c18385270c7e044c04485e3249e17c410f8f5b1ee222147e98e8a8be319ac08984cb060e0d4c31f85270112178c927821f0fd63d6a2f1c63f0c2600cc0e188d30cda)) (q (ReplayFast.packedGroup 6 0x25ce1ab93da92df0d8c20447cf8d8a1f3a4b5c65701050c36186945b1fc23ffc075906e92c302745a743ab89660eac234904e92b30ab492d889892a716d4271844309b508e611c869c929b44c415b8e18928737d4272903c927b0afc91446c98ea61b24a3749358c52495a498c8dd0f9523ee3b1875f0c1d23e62d98f0684a7029c129938091ef171c3e34269a49644c212dc25b04d20eca479c327064646a2192d13d064a44d2477c08d0116009a475c7bb0ae615ec3e5923903b9002604c80450011238e2ff837105ba18042fa883a91bb196c92886830eed236e03a844c8f93200c9b98397072a4aa43e486c10ff523563ab929e82031dbc76f87688013002408048d38012389a468c0091d0922fe004940c91770024960414d80120532457c00927a5229e00493d4914300249c1489b8012438a44cc0091d3522560048e80911f002474f41cf8012073a291c0090a45222e0048de8910b002498a41dd8012077230cc0090c3120fe0049310907700244e548378012226a419c00912e5053e004814e90330024935480980124e523fdc00927151fe6004939c8fcf00249c4412f801204ba3f0c00911f51e3e00492e68f03002495c477780124aba307c0090c1d009e00480268eb710648bd45878b8e1d543e3458180de22fa164c00105921d6c77242c9800208541048ed882e316043d78587059205c23adc21503fe3c3a385cf4500c11ac632c8ef88c2f016c2318d488bf7000410882051db112ee10881f91e41108e57b80c317f10db60008def048e383a190c1f9041e37ca183c0011e123b740fe8df684a319543b442458bea1da20b5c1930952146a054c00907ee08c416e88f71e0205f4a33870b004e506c9ab404f809e1dc445388e280a707341284029801200a401a4009815205ac00480a902d6108c3ea8307064202a40b584bb08460db44db83df048a29f4029875b12a6137c03f82c71cc10db60d481b106da185c0b544238d6217ec19080090ef2108a358c3210d62298400485fa8d631f042fd861786421ddc211436d86da1f322afc5c30f8d036e30b80da8977002425d441f87e20b2c91f432183661ddc20f423d864208f4106821103f246ba11ec55f03f608f220fc41f060e13b453c466b82ea1eac1f68e448c170fd43e4441f8c16014c0db816b001251c420f461381864422305c30728e229e214ac3af0529180e001944723410db61b685fb815205aa2f6c20f03f2084481645e3a2a2458410190148abf46740ff91c08a4f0f0c33544bb897629843e88a5489771f543eb8ac688ef0dfc93e44258586073483e436d86da13b4367842526361dda1b6c0090abe0db456180530abe10961838a7888472b3c3ea8a5a883f2b0c1b6c7d1159d0a560008270848b16c42d989b6814b3c7c0cf4089859611da011c3c30f1d00761bb82448013002404480a5003a16bc14a893d134e139406183df060e29b41b6875a803b022400484050b9a007401184b101ae06a47b4875b060e1ddc53c436d80fe0b1c2534295801210142e681b9084a1de42a38a96811302243bc84bb001107ce1ff86b08113002420285cd037241943f38147028a182a00ac401055d002629386030bf6007400a80230c261e0406a82950112107c00481f313220af406290e921aa07844cc836d03b6430c08b81ff011e1234875441f85660b44167898b1322031482385ec811316bc011801d01aa180c2fd801501120b4416781d903e60b3c16882b30186107c07c84a710120fa440f89bb2702178a20fc07f083e437420984218dbe0daa20fc1fd0416000c36f90cc8113007401180d501860074044800987ea1b1412786b1055600241d6c39903dd022630185fb0842007420f81f3075a07bc1bf816d06e61f84044813a875b180c00e81f30bf600541e2840f03b20eb486190e503f643521d6c2c3057a26ea14ac7810b5e008c00e80d50c26267429387f913ca1b1406187af08460eb415982cd13860a5440388091052207c7d59381144625ac981817714aa48ac2e387fa852b0c1c52080f900fe0a521d6c4230d8a0ffc3d78603003a0ab415583ad11da48ac98185c714aa1fee2a78a4a8ff3030c15e83e9094e01fc043829514811e060bc8781035e108a3f3c01d00461f8e2e5840109624eb23f0c3f5256a1f242e3860a8c2724c4a38894c8a4f149ca3886128fbf167c290478f86f61052293c4e512610db61b685268f1b0fa49f1478790523c1a3c0c7af2461109609284248ef31aa498d463387a6497a184c3dd081105ae55c877902d60c24174867d28260494319477995721dde13288368abf16942af416b860e05ac538475b8cf223ca3a3c87b0a2d1d0e1158727819639ea382d35525e11b762d086b78d564d1a358c6c505591a4e35588ae8d1f0fd41574425883e1094a02466d87aa064a335c36d2331091616e83fb0489192e16b835b0e7a4fca322c73b06c207848da4641a2de457410190208c7b0edc1b182c70b1918ce20f84250b42146a30ac6790dd5184e272894c8be31b5c3e645ed836625622f1c1b312c1176e3908a0889a70fec35b44bb8fae2b0a0b5c67902d5108e2d28a5a815306d426984f1002a108c20f80230b3612e405484ba8abf108c20f936489a713bc18384d30abd1626165924c8abf06dc52045458b8214ea269c307022629f41f087d314f2) (q (ReplayFast.packedGroup 6 0xeec0b981c903860c440858187103a20a44848873033e13443e245fb86ba28ca25dc40f12fe06c453c8a8107762a8c56589af0b6e12ec09a85fb027228ca2fdc1c312662a4c2cb837d038a07248979203072a27d4188810b030e20743c3894889770674414887908120b1c4a444378b6e07140e481c30e6e1cfc519834f069604d41ca819d062220ac08592de848705cc43c887b007e207c1219460881f2b2c3e98abe88170adc204431382f20c4a1f9c7d315750dee3ea898286db1f544a743298b4a4eaa154c6c505510c863ea8aca86271ebc2009238860f267c55a42498b82179a069c5a90cd900d6069803507e20fcc4dd944481a700d40698249072a07240e1837b06260c440ad8307038a0c943cb823c84930c1c069803507e20fbc1fa83950c0a18340e481c30ed60c844ec89fb04920ca41bc815b06210ca60e2837906490c8606983790c1a00d41fa83ef0c0a1dac18380d307e20e540e481c306220c841b6432588160ca4192913886530ca4479919c88174724479913c86db07140e1836d13e207848a791a9233a0c9c109913502ba408a1b6c73b06c24722190c0350c1a0fd41f786050ed60c1c1f881c506420ad432289d2864307140e189f10e760d848da81f922f90c1e069803507de26fc1f782e9072a0c1c3ba837b140a28ca183c3ef07e2277c15a830707de18341fa86050ed628e40e191711462070c1b6877d0f8628cc35991690d9a45b2183c3ef146218341fa86050ed60fc44ef82b5038a0c1c3bf91a8860f0fbc1f889df056a0e540e481c303fa07ec205831102ce40ca124c2b9129d034e01a83f301a60fc44c68987132608ac1de83ef132a0f6416b83f513661eac48e81b7036626a44aa8173104a4e02069c03507e20fbc1fa80d31436276451c89fb048307140e182b503c207348a740d3806a0fc400d802107e6034c0ba83ef07b2090418381b70366103c1b682491c5a25143e8893e84930b5c3d5882b279e0922183c175048200d41f8801b00420fcc06983ef002606cc05d840f060e26fc495832112c9103e0098021017626f4493896306430ae40608e0c860f1eac0ba803507b20b5c183882b1c5a252449093d9064224da183c03507de0f6420793cf27b20c1a120c03507e200843d583ef07b2004c01281c3137227d44ee89df12460ef416b843727b206cc4f3813312ba02ec28180a70222090221bc3f113e21f440db89ec881f28cc4ea940714290db651887d11459090640e9073048241d2190c2d702ea0ef43d5822b279e00fc415881d1c5a4bc448c4307806a0fc41fa83f313b226f44c389b9138e256c978881d105238b4490424993a61f444e742478b820602071c4ed1bf100d601a80e3036e1eb43d78acb157e1f4455a40e3806a1eb44ea8035081e07140e180e30d1a05b4183832106da080c76c40e3806a092420780e30f36091c3d687af03862b2c50a87c3039a3bec3668efe881f00d41ce8414849300d41ce8436848f07140e18f571e0a07e479740e3838a070c0718f471dba07fc78440e3838a070c2fd84bb1ded00d60e381c9006a0f241d98685001500d607181c700360724207803481c727544f28a9f01c607140e1823d078e0f0c9d282470cf2004c00d808e806b0ecc0bb93a50069091e2fe860d03861cb455c82491586091c3c5907e95871a340e1878b248109260e1824b049245843c5c78b157d2ae655c824b049245ba55cd085048e424a4f2c0e3153e103c4ea83c7002600844f280bb157127960e281c3049609244f24ab9838a070c55382470bc6080483d4aa7838a070c8448fe503fa41f254fc1c703922a7c1d94a97957e28543818a9281c7002c91c80e3154d19063208a97234e07f481f4aa7878607140e1840f047a249c55380130036070c490808f039a06dc24680030bae24fa553c3c3081e249c0e181c5047a071c80f86cd0552248449181cd056a279680985e3136f081c8a742ef8bc6055681981fd2339038e005923901c606bc4dd40e38026006c55380e30db213b404781c5038646ea071c3c70026008405d81c50386038c207815520fa42240fd908e82ab07140e1860301da40cc80981fb2045038e20780130036023c1e3802101760f0c2fe860d02ce06bc995873328ee004c01080bb0036070c06a8155136e2794071800305de46fa071d21501c60bbc84749b78026008405d906b25ea26da553c1c5038645ac8d2840f03f6470a54fc013003600840bb80bb00692a5e10781f920612a461e282d10d5a50ea540c1b71502298452b8949036226bc545c3df0c792a1639f93f29503298450a4a7d89e238f253cc3df07c226ca53ac01b004212c406b4a718b321772530c1b514c129b627885dc94d3004c0108a6784ca02ea530c01300424b4405d8a5494b70f7c7c14a558b3a179c27786a925f5292e09a92869483207451bc8290669287e1ac8363143d289e1ca8a7e94473f0c97848e78296239a50cc719243928463f288349413171c7e34a058392070c518932d13fd1a4e166869293f305dc3d683d5247127964c980c113b9272e2e1936293870e541a449bb85860b1c15e89c113720fc40aa49b792f6029c4e949a794ae267e3eb8abe933b1d4c3a687fb26e526661ab93f493231a5c4c892730ae615fc92883990d1526461ca83a124a215dc3454815911620524c5c76311ed) (ReplayFast.packedGroup 6 0x70c11e856d062d018e03181c3038a00843be4063804207140e18063222644740fe81fb200e05b488f40638042070c208912b05e6018c8b7879d0ad9018e07f86050bfa14243c480630f361342031c1c3004207148a780631c9245c432786ef0e890bce0e1802122c20c9418b916f05e62852208c411064a15ee0e183170af20bd450a4325804207142b68797069e0c94519456d8c0a17f4306856c8af300840e291a703f6471a208c0210c0a17f40e2860d038605b420886410f3a15b6183836d13ba1caa208c6050bfa0bd4284878908221346183836d13ba2a32208c37d1429103e2e09264854f0fec15343c7879e1cc21b6c40f14ad0c86342834886270df42b642a78eae134206bc3b70c45008606b82a7038e071436283ff0562006c01084b101a90a9e06b836d059e0a9a13bce730371035e18980d7038a070c20085cb0f9a29d40d386d5278e058c1b540d781ae0b4413b836d0692035c168836d14ad09de13b81b88627035c168836d054d0b260438443203109de05c86ad04ed0a9e142832114ae06d42db428586422ad206bc6090c0a17f40e2860d0d260b4c209840d0822035c0bb81ab247244841538e55136607ec72f40d78026008405d82d308221034349836d0c1218142fe860d01ae48e40bc91211291035e1698013004202ec2068411078e0db4209831313ea182430281c50036162c06b86cb050a1b6c36f84be850b0b242f18f21050a39ba1e3c5790af648e2189c2d308221a4c30486050bfa004c3068021078e1fcc18980bb22421c9c6ed897e8e4f0b4c20887f30b064ad430685fd0c1218141899121002600841e380bb08261a4c15981c503861c9c4c380c11ca2392c0fd8e5c8e4f1ad411589a70e4e25524d3c0a712ff0a9c70f494993ea27544bf89af014e030470f4349836a0d22349c36d12910f1e0bb83c70fe5178e4dd8f6f03f63ca213bc1c703860f4413b436d94fe063c009802108220f4c1ea892d05a602ec52a893f037212c41b64307934e0c1c52643218642295a0aac1c50386178c3498154941b1f545b94a058f4e1b543e34a01a5924d343e349ff8dd21a0c37548d183a223424fdc2e3269527e60348ee893e31d44172834c866715fc2be92c3066649a24f6c5dd02d2463a38cc5a10e324dcc35186970f761e7c1cb866f22ce183a4f3c673261112d60bb85c709ea12d442049e5859a48da4efc6290c4e1eda4eec5c30b3229b433d499d81fe0c9c09f4983a6060ddc3ab86bd0d8222ec3d147c9933a1c643e44749876e260a0c8c1910e91226e1b8889a92ef0f8c4bb469385661a4a4cac4e51329038e2cf80e284b7000412d446988c611a2214c4670851239e1bb88e6938f168450c4385878a0e123e7c3ff0f9d00ce1e78032875f18a497b439d87420eba147c62d051d0a561ce82948d431a846ee49bb80023bfa4d9c0011c9d26a60008edc933f0adc9af47ed87821fb20ddc3e30375264e1f18efc90770fdc41d498d8a4a443a4c1c3db245925ee1ff926291370fdc44d497785763b424b3c3b726190bae1c182ea918b0fac462452386e2148a4b2c3eb1dcd0c06000830092c70df49f6488f86ee4ec234fc3d30d3d0ebe1d7888e92bb171c47d87ca9263171c1e483f51261256e17286fa926324c495a493d8462367248ec2b90cd924660928e7689a307240e284d088b30f4c22c47f3838e07243d783f507651f8e3d693c88f0f0ffc1d94693838a070c0fcc5e303f2083c812462387be4f2c51545118dfa25ca22cc6ab28750aa60e281c705510fce33c808e86f70f4c34942a7818a030c4c6418f831e0f4c0e381c30d5609dc98d8a68837f0afc336418f802600840df80bb031e29fa0dfd4710f161e1c4b185a514c2181400d81bf013a273c5068a7f0d520f543db8977014e0a9ca398aaf06ca3aa4537927f09c60dec288845902c60fcc3119295214a110c54d43f38b960fca22cd08f21361b7c946437b897a3dec19d908f2132425c36f845921390cee0b4851a854f1bf450685fd0c1a2a1c3988973067628b20dfd4710f1613943c381bf12c61de44ad83bb003600843ea89d9062641941e78737137a1f8c09a8145261a26fa0dfc78712c60a9c0df83fd13f20dec2588962837f0a9c3c382c528e2006c0e1802101ae06fc53f86a907aa257406282d31cfd06fe3bc801b0042035c1dc82c512ba24f4062880b0fe638748358e2120de21fc3eb87d5037e1b5c4bd898326062592153c787058a258ca389381014e208c40582a705a603ec03f8aa6854f0b1405393811046202c07d807f208e02f40e281c707fa0ac415386d712311e1e4b18a6128e2004c0128a4d13821de44b38787132629fc35483cf140226544f184b114ba1f4452893730266290c48e811109da41da4cac2b9018a411a4c9ca6109ca29324b1ca6128e224de3bc81b8923b290c2a98a3c923307140e18feb2116000a479ca1f14020d744ff478b858e0b0c4e04787814e09944e0477da80608f2342d317150119b647c80c11e3d19161bb8f5c8b6f0d2455a42a987fe0aa2268c37706950cee0e281c906ee0cea25dd3430bb90d261248348886f056c2a04349822612ec207897f03862a044998355077607140e48aa315962a4c2db83e10b2e13cc0d889af086e17ec268839507960d244ea8135033a20ac40f9371129113461f087ab1502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238e55288dd8eaa171c2758ab70832106c9b1858720ca27dc41986b5136216bc06584dd24ea067a461c419083616bc26a48bf8d82161a45dca27055d22be200915689af106420d85af09ad22161bf890a90eb0f7c2728884906f06a44d847e18faa2b323c0c2f7039a276a275c1b710ea24bc0d8899b09d61e042cb8173106e0e2a275c1b709d621d45298a4510ea51cc52c44eb8fc206dc43a84eb0aa228fa3f0c24910ea1f8241bc87509d6138c51f478b87d217621c5c41d0832106c41b80c30b7a0e2c3c5488b893a00d243ac88b10ea13ac08987d314f521d60d88874914f5164226487590ea222c3e98113136921d643a888b02261f4c4a848a18d521abc88d86e711371c3415348998092231a445c4eb111629cc4a381b11131222e275859b09de179c2bf85c511361aa4a3986af1116295244dc94b09d626c453b83df09c6221243ac4e310e922662718888911750fc25c488990ea26b240cc44b24862062442c837136121d61ef88369077198418d4837818620ea419c3dd07be263a40cc6c10abd1766065883a89d713c427588190bb213ac40c8837136206b44c0481989d6107420d817302fe06c448f89b10b3a150c4da87ab0bba09942be857f0b5617044c488191066268241fc59d0bb920de2ce9152902b0b7472947f985ba0dbc44445d9836a255a275c4f10bb2205427585430ff113ae2ec883709d6150a41dc419083616f493b819e906f0f7c40a8951106e20542ec8df51056207c2f38a7f0d5229542bf83d5079e3aac0518985143a483454c4837902a106420d84df0b7a254406192771be9205627588149067165c8c18502902b176440a8833036a16fc1f687ab02ea106420d80c31bea20ac41785eb0fe2165c26e87810d6a1aa43e986e10cf225f2419c5d904ca20542ce85dd0b8215fc2be85bf07da106420d81b5036e206452280c31bea20bc3f884dd0d521ad43e986e10cf22a3a40cc43124d24b0c0b39459270920562ec859d0bba15fc2df87ab02ea107420d8a7f0d520f541e78eab123624a449c92f10b2e460a404c5bf0f891fee2e187e68ff306dc52f45d982ea107420d85bd0fce170c56687ab07da06d40db85d91296260452c8df5077620ac40f88710b2e0ccc54a47f38ece15023f3c59b14d91f860db8a488f93127c120478ba3fa21d23c0c1b5036e25a23bbc5c925291d161e7871b224d160633085808e573d0439587d70faa375a395cf411b1e1f446c9472796920c8615e8ce2834f0c840d34719813a2d1237ac09d16d51b2e1f087ab04560ee450842e384620e5c171827113ca011c0134693859a4aca2f5c41b083a21c213fc4310b3e049413f80210bd613e427b81c5015e15e4342c6710931193e33c84ed0931190603a89008c4731ac3ea8c608c33420c6e8460f8b42172a306c2a301323baa304c6ad0b1118162968529227d17f64b08d1a8097012c3ee45fba27e14a48a1401380261c622f1c0130f91172e00989308b6f004c4ae458b8026260a004c013001115ee00988148af3004c477456d802623ea291c01311b9134600988e28153004c054402b802600aa22cc0130de910de00988be8823004c45d414d802605321f9c013115d0db600988a68693004c45043258026226a190c0131131073e00981ce8627004c29143118026222a183c0131109077600981dc85eb004c30c42f3802620fa154c01310750a9e0098836850b004c419414f8026053a120c013103107260098808838f004c3fd41c580261fe20e1c0130fcd04be009812e831f004c3f041658026230a0aac0130f0103fe0098776806b004c30740278026009a012c12b0043038c2c29268802700940c7802108b200d4009892c80371ae43a1401382aa00940c780130fa62512009c155004a063c4a280ff004a063c3eb894f031e24fc009801b0a8613c404741558036004c07f8021038a070c0aa83f3047905560b680ff8042009422c8035038a07240e180ff2376071c0b289c1139e1f543eb89d913a60aa41538313137226fc47989bd03c205548a7879d0c820bd40b4911c838f008422c8035031e18142fe86850cf6251449684f10fa6150c4a741658042009422c8035031e0724496893f0faa1f5c4a7894505520a9c18989231256090449340ff804a008422c818f004200d449682c11241009607f8024826f04dc101820f218103fe0108a910069018e100820d202100960128063069200840e381c3125a1e2c54086ad2431018e0128063057603fc4fa4063804a018c07fc02105520a12031c9e3057a24b2012c06301fe00941248284804b0bcc07f80250036181401081c5038608f433c927f0eaa10da07fc0630c0a006c9328021038a070c11e80ff02ca0bcc1888285054e19e42fd8306862319e41908307947a110c52342f3860e044c1b64165804a00840b3815481ff00840e281c322ca467c0fd91bc80c705a4012c021038a006c01281c300c603fc1798285054e0c441ca82af02b2419419281650f3646ea192c021038a070c11e8797062e23cc8b0857b223d0c461538021062223cc0b1816102a90c460e481c306fa0c42179c0ff15020df407f8a8100c600840e2801b004a07240e1823d06220c5c1ca87970696179c2e285c102b103fe03180210c0a17f40e281c3060e0db40b1823d01fe15b44ee8a970af245ba07fc021038a) (ReplayFast.packedGroup 6 0x2d40198595083610740b98873103a105c05a80330b2a22f44e38a03021651a220bca4525e21a7c5014157806616bc0ab80130a4a22ec47741578eea004c3e08157063a105c3ec891511be00cc2f58593133626c49ec89008bd702d452485eb154a20ac9ec86fb103e1a0a2c9c0330bde28ac2c985d7105e1e2c3f8929d118517ae4d28fab1275105e00a90650962073c3a981f70ce6183c20b80b502e600cc2ca85eb113e1f3435a85d71185105e20b84191eee3e6c31c8f1703fe3bb2307d265254e01d40e04593806616b420e84190b2517661bb875726060fec12786c10d7a183c2ec80348d072a0c9788a0a8c1f19cc3d345d993e23b149db450f8f4219cc4ad8034871710443d0867325ca00d20abc0130066055c5108a350d1e4f6451485471449055e20c841b0eae42cc7399303260a16ac35a815709ba093c4fb913101960e2a26ec757216615f41c7930526061b0435e81c7272600d21c7c2e527a1055e4cd89b1268e1b449ee401380661f5400983df07b6055c3f089b11ce628d20abc3db07ba0f7c0ab83db07ba0f7c1c78997096227821c7ce730eae093c4194157936a27f451d815728e61a0a0abc15701a2223c3cc87e8802700cc3ea80b5077616540b9841d08361764009860f09ba1a7c50e92f1022217442a9881d104229ec439885f115619e41c7850f111e1bf451d87bf06ae1e0234fd187066e1c6c1be81c70eb21e8a26ec4dd0bb1183e01988dd0fc11766019860f0bb22a542a38aa48bb3183c01987d5016a1654341869f0bae1d142ec8a83139a4bc43df88210dfa22ac28745d9806615342a38a65139219e435582f1155a073c4f485d912011a7e34f87448df71eb447a8337079e1c6c2ba85730d461a5c47581dd073e1bec3e386c1038d1d1601987451506281c2a6837d0e363dd453247458066151c2a98a0b14d60df4951469f816a00cc2ca869f15064bc441088ab0a1e1bf4194469f816a0eec019854d0a8e299433c88d5144a0d5c34f881d103e20a443d8a2b0812240415b84b113d11a7e01980b5270224e2341c0331532151c555460f80661f5430794731599183e2f180b507762a942c58a3506ba13ac50b82d70c1e1cdc4cc89b1096227dc15d931c8c1f00cc832824f136227dc2eb878a89d70df42ed89330e4218e43d181dd0d7a1a843b8401380261376157839514fe2372009ca99159a4dcc00986a30d2e0d6e3ac874f006900ce2758033157a2adc30784dd15621eac05a8173083a106ca3985a50d522a2447a87b70b2e283c37e887306b5137627584dd149e00cc3e98abc8c1f13ac01985bb15790d6e454850e806713ac34f84eb00662a241ad8a9d0c1e152c558460f89d61a0c4d583df06b62a742dc803315122adc05a8763145e1d1450792f1103a20a40ce91310c1e27ba3b1c76309d62adc1ad8a9d0d0626ac0198a89016a505c507871b0f9d1d8e275835b153a1a0c4d585b9083a106439b87570b2628ba341c4eb156e1d8c5588e73145e1f348328033151202d42d286af11ea0774507868327d625ca3b1c4eb00662a241ad854b153900ce2758ab70066178c558403389d600cc34fca4f09bb13aca388ab6806713ac3ba8ab706b62a7401984dd145e1cf445e8a0f05ae4fcc4d590650f9a49c432d85b582aa0ca226ec4eb156e00cc2d084eb06b62a742da841908361a7c414889d0ec626ac0a287cd03821ad405e84dc8ec713ac1ef8df512811a7e43c84eb156e1a7c4d583df0c66274428b89408d3f13ac55b84b10d3e27bc4e8935d128100ce275836506be283c0198a2e8a47143c456882725e10d6e1ad85c70f9623dc1ca87630d7a148a3b1c4eb1eda2ada291c4eb0a462a2405a835b0b8e1f2c1fa8a4f10da28bc47b8ab70dfa25cc50786c10385148e275835b0b8e1f2c1d1839511ee2adc27a85a127221b0421b435b89d61d9c517875515622adc43a8a890ec60d6c50783cf0b4a148a1adc0b50b2e0efc16b870306b604443fa850e92370b5c1ad94088ec713ac43a8a8909d6171c55b92b5149e1d9c517875f0ec602d49398395038e26443dc856d0dfa1c944b98a0e90eb1d7c3b184eb156e16840e387b702aa20de35e89908c1f0ffc27582af153a04e498c8a2e8a1f02d420b841d0222143a05ac0b509d6183c55b47cf86fa1e8a307c0b509d61de44bc438ba4ea137205ac5d5016a0e2c4be87d10aaa153c3eb8985130225c44ba860f12d10e2e05a838b12ea151c4b8883713010e2e05a85d7071625a43ea89850eaa0abc2e387cf20ca0f644af85d912ad0e2e05a85d7035e255c0ba838b123520de05a93d912d21f542f189848b2704e451592b10a61135e33c87a707e64aea069c4310c9d02d606980b510ea1de454a85930b621eac27289270bd6227c26b80c3106d249e0ba883690eb21d40d9892e90eb1f5405ac0d30ef221d2057c0af016a009a490c9211341238e5298555148921d65668a950aaa151c4718ac081a7034c9b781b314b2252c0d488751361034e06989270fa2034a493c1b30faa294a069c0d30ef2248e552854f1581034e49189270aae2b040698ac4924f29dc0698a7a924704942d18ec8924315544d6491f923e2a842aa8a82923f153c2a38a8e84ff13b413f4901934a151c4d048fb9492151c52248f38d82262a069c7ad096a049406948e391c623be552868f14b1)) (q (ReplayFast.packedGroup 6 0x148e63182bf191d079629181b70a460794658841d1b0a16fc627860f1b9e06d45f480a70fa6372c19a80c3105620bc3f0881f1016138c28180f31b4236d403f80d28c1f044c29145bf8362148e0f28cb1083a371c29185bf17d24e0440e88290c1e373c0d78335189d183e5f485951962183c27284b1119e030c62745bf8366148e6e38d850d0610740f28cb10a4616fc5f49381103a20a42588f8b189d16fe0d48c4f07be1f5c1278dcb0eae35746fa88292161148e0f2841d0c1e07946588cf904560f7420e81a9189e030447c87d7105e20a46e5885310f20a3428b86b526060d746ae41e583ca06dc0f2841d1b0a148c6e783e10d0e33e416681b1189e16fc27786ad0fa61bac6e5867901863c6c6d046879b9e0f840d88c4f018238b441788291016214c43c81b517d20eec20484ef0d5a179c7b080a3118a081c0794523822607966e381e5078a148c288c477035e0cfc2888dce8cdb0efc0c4452383ca0b441e28dc7083a33e40d78c4f0a46373c288837f082a0e8435680cd04ea368405184e70cd9148e20e8cf91b8e07940d78c4f11f220b443383e905a20f140f7835506fe0de41b98dcb1a5a35740f0877f05ae0cb20f2cdc71b0a1a0c6e38d8503ca08c43eb86ad1d6e093c6e58aad0ce607720f2cdc7083a361467c83dd03ca313c34388f9105620a440f887911aa2fa41dd92110812042c3eb8dcb0a4634b497883571b6a162c6ae45238f5e148c1ae8d5d07f642cc16e93031d12160c36088d291ab10746e38d8519f20794627868711f220a443c83dd1e92246469683b70fae10246e5835728ba357433c88d483cb371c3418dc703ca1f5c6e541e583522fa41dd8dc719f20f7420e87750f9a39cc35a90651aba16bc27280c50e6e230c696835712ce102443c887b10fe213444e881f10160a2c26d92f101f2079423191169187073c339837d1d191f6e0f087da917713bc7b048b981463d82456cbb106ca2f9a455c0c3189922a61658379212115be2b7885a9143078414589930d6a1cdc30540978186025a444cf0704bb4d549c0425784ae09741d9487586aa1e9a439cc4d07be37d4626441f883e3002112c667044921863d8928e906737d45bf482787c20f7c628474191b21d023fac31120c9004e009937c821b004c0864741802622e22f9c0130be5189e00987408bd70f7c1ee8c0e883f0cd465940cd85a217aa005c68d0016189c1e2838504624adc20f869b0cb238fc01a87b10199106e1e2841a8c2b13c430a435387fa05e435683cb04620b3447883531c620a5405b82a71e02256207ad1d301e91f8678f89248fb30ae400d47cf891e198470847a1859a24f23ccc2bf07ba08ac4b685168f170b5c93d41019c6204023c0c995195d1d8e67d8beb132a32ca3a2c2d100451bde16294188d0f3614341c7d51b9d183e5f48cf9132a32c22fbcb7f181e265460045eb8d5a4aea288c7d11b950b8e17982e2883b14440898b650a224b445b38b65160217ac5a187d307c22d8c2fb8ad90c1e2c4c3418511262e2c941dc82b306c6102443d9473103e1072341c51109de2282307cb43056e183c00d8aec8c1f06c428845f78ef22d922f7c2b7003514465b08b650bde2d9c2fb8ad90c1e17ac5a187d716c6178c37d84dd0f7e2d5c5928511166918e616893bc8c1f17dc56c85ef16ce2d945b08b01078217ac5a187d716c6178c37d84dd16ae2c9459a92f107b60d5c40f887b08120adc7dd8b128bef2d942fb8fdb160117de5b2931b0cfa18bc2f78b6701ba2bb45b081b316860f7c3eb83b916c6444426e8697164a2cd40ee8357049e253458945ef96c21f545a185eba8e22d922dac3f50d8a0b3c1279303277a1d4c2b8c3991ce1148e1be8f2689ab08c41ff86c5059a093c91f80950dee198c17989e4867f1b1443083ff059a48fc71b824f0f5e0f1419f8eb2883b4bc45ab411f823e49a220dc2d106e9105e1bf81ee873708c46f843918cc2183a0abc4fb006902d62e38395073649cc9c885b68067171c27a85a10f5a1edc9288723072a0e6c2db868724e5004e20b839102ae02d435e92b50b8e004c4918032816b02d41c8c01300662b043e88acc816b00cc05a815700260fd42db8922816b055c00980330bea17dc2eb80b50fa20e4420d8acd1246171c0d7936313621e2c4fb441b879210da1c8c033016a15543e885d702ae004c48f8a99035e171c9b189210f1627a205ac5f70bea055c009841b079210dc5478391016a00cc2ca86fd0386148c509441b80262b0220cc6750dd5105ea38815687231a8ca3c4157802600cc0ab839114a61f4452f841724e6171c2a78a48882f0e44009803314a61f4452f8a590d821af42da80130066238c1c8c157002600cc05a859502e6107420c841b0fae1f545608ac50b5e175c20b86b50d8a13544f9889f114a0f743c5887110ae26b41c8857122ae251c05e82bf0519164e2d081550f6d15c683286bd0d8200cc2eb80130832247c30785a102aa3e5436787b6882f00cc2eb80130fae1f5456287cd1112251a0abc01300660e540ab87d714fe2b020abc39514fe2962009c157082e2b3420b8033002602d420e841b271e15c4415882706fe252c9c089d7035e0e144d888f913ed15c605a80330b2a05cc20e841b0f5616c42b84417a8e2004e0ab80130066297c3d585b114b2105ca3988fa882f) (q (ReplayFast.packedGroup 6 0x173446f81b91246160446a881506a60a4c39b872691ab173446a85811a2a1ab46be88df17a2154c9788d73103a19e495d8ee1109a223c15982cd0d6a351467181e11293031414548df8b02248c05c85a71cee1e8467181a9186e237467381210232056c76a885b0e6e3e1c46f4917922e176a46ac91911aa06e2491c9490b02364a456c47908da41422c0c2650b9a25340dc87d51292253449185810faa25244a6892306a6341c06282bf102a518c6b48bf707760a4c39b835d115a2d32491cbf7077616543568d3b124613d446a8c5d07be3e2c4158829103e217443c8189030e028c0858ea9102e1fa437e8d6906ae0b5c20482f905664c8a46ac59f09ea05e42e488d5028e234a491cd3b17ee0eec3568dc31246207c43d85531b5e19e495d888f05660b34a31896e929b1f544a4894d1e9234ea4a6c7d512921e8468383b7035231744a5c36312830f7c4a049498b9a171c00a8755055e0e844a381b88a77104429d49479cee36740b48a04928b19cc38f879e92830afc70c88f8927f0d4c35681d3283d24f645f8235006924ee06180c5181524e62e3936292671ab435086e3126319bc01a492f8dd21b9c33782f2925b1efc41b88f303850a4e98584fb028e150446686ad06fa1e8c3d3871f0cf219bc1498035001a1a8421f86d3241d08d611a8eb683a713b41e581d3086619d49798e1509311dde3308655092d176e2cf84f5037205e42e488d509ea04ac0a3930b24ce205c01587768a771d543cf86790a75160627a812b0bb60df40a3930b0eee16040b7492b817a455a494c4f5272d14ee27a85c70eaa282429d88f6924f14fc29dc53b0292356a469d3df0eb2234a491cd3b1b864bc45fb4921a82a05ba48fcd6b178e4bc4686483b828e1724985883b0a79245696e8b6e92030eec5fb44398872125242dc85b0162009a3c3c7af04621e1a47ec3d1004e02b4090819291f70d8c1ae8b1c919f41148d68203237d184e397941f119e23bc276861291eb0e7c85648f18186305206fd09f21f6037c82548ef9b1e4bfc68a48eb85ce180447648e79672155459947e98fd24ca4473481586e22052466c5751199238e575855515e1237e12a87a322661ab4260485b90b6009a46ec7a101b104be24f812e91b31f7496d8494834f0ff40d34519a5b623fc28c48d5a7221a82469c4f508220d6c21d947e90b71e3c92e45118292216a056c0ad0a2109be11882cd04dd233e6178555186922b668389771ad122ae1b0927a90e713d42cf845a90b7050c013483596e61f445b7483398ba1f4462c4827941a2d22393cce31a8a1c9c3ed478185a20fbe1f793f88ec709940f245f78366006a2dfc737049d148e188824e883f0774360860a8037079400d841d25a21aa4277877914fe0ed41e785bf0f02148c52a811328f6028c2188835104e20cc20f82c5104e20cc3b185f7066a20ac40f85030fa636ca2fbc5f71899107e20f8c73194620ac40f920c906b323c5e58c311aee361c94183348bef30742f58c408a47079400d859d0d521edc27792d1083a2954a3d80490c6a10fc38985f70566148c401c2a70dcd17de0f2801b14aa179c2d580a3022616fc3c0841d1006209c41a85f710b61f4c6cf485b89c603dc3e988aa8bef17dc4034833971e22b499d8832906b31446d180c31e45200e6188d871ada030c1f68f228f03167435487b709de4b4435794730e1a2954a3d8049087e4aec33c86e1054e0b4a3b1ccb317d6373469785eb1b6d17de41487d310e517ae1b285032812207c1c388348b7f06c400d409787a6200a00dc0971b02079420e809d1a5616fc62583df1bea20ac414881f10f2006c67a85eb1b921f4c6e2877928e62f949788db08bd7027469588c504ca371465683650a2d006e1ef8df5105221e404e8d2b076e0afc1328409195a0d941ab801b1b8a356426e8dc88b7f027469585eb19ea12c46e4877917ca16fc35485a50d5e51cc53f87b71b620e5c37e870d12e60a9c6ac823911b117ae04e8d2b076e0afc1ee80c50ef22f940b98265195a08ac05385eb1b921eac35c891110b61e64427884705d517ae04e8d2b065241943e686f10d6a1b0435e80350f321abc1b28dc48b7f1f4c6e2409783ca10741328a7f0ef20ed41e78763012e16fc3eb87d50bd623145f58cb3104e314405382c5128517ae4398caf04ba2f9a2dfcbcb191e30c42ca84e5018616fc46740978bee148c04b88d307be16cc0cf87d70faa20ac41487810bd6207c43c938108122fac5d8835709ba2efa3b1c5a50d521edc37e8a7f079e0e5c3bc8763096223543eb87d51b9a2fac69786af28e61c346db82a712e608e46af88d986ee0aa246ac7630962169435487b71b0e1f446c186af28e61c346bb82a70aa623f46b647638ef2099446987d70faa1e0435781cf0ec5234e5e58c8f132a3372462c6c513224d8c2b9824f0ea61d3434381c727251e065f3878119ed17ae2f58cb318c6300463984dd22620edc9e58c828eaf3aa4071802128b21f2237bc7bf06f60f4c35489e5008e0d4c47f468783ba51ba341c2b30dc5093642383b707ba08ac12693ce8a2302cc013411f89f2047a0f2c41d03ca14441618cb08a231a0c0db8683083a079434383c50a22371a19fc4b1067d1a1e15e8cf88d07079420e82c71b0916fe16385be8c1f198c3b945238dee148a2dfc2c3191d) (ReplayFast.packedGroup 6 0xf8458d41c3906e0f3c25081c30aea1ee435181c70ada3a5a250c3cf03861eea0e9c75d03a510561e787250f710b7e3e88bce85971f5c65e423ba89a3392044d1870e3e00d2020c4a10475007e00f83c500820b2c1f88415035e22a41bf82df011100a61188028829f4ffc78a4041803e17440a786dd09ea0b4402083c5106a171c95a81ef03d205a414745d1803e053c0d786dd05a201041e2837f08364ef41cf896301b20b8c2e88b1916562cec1ac8f308ba32c640658af285db2c6c0658af4829f099402085d1106a007c0a78379035e01041768b1915e60dd65ae8ed50e6e242c2a98b5285db007c0a78379078a0b441f782e3035e03642e8804116362bd459e81e10196435486b85d7043643741ba90de829f174400f83c505a20fbc0a786b70f7e18dc17685ed082a058c4664637878a0b449de85ed87424ea20a7c01f035e053a0c2c1851635174600f82d100821a3c2e392b510da07a40d7860301b2184c2e887bf0c6e18a43be813b11c6239c2f6885b0aaa1e4458881e122b1216e0658b168ba3007c16883c503de06bc1bc814f836601040a742e38c8a36520c2d13115e905c6056818d2695010600f81850082182404481af25d201d40b842df82e201d4a0092e9102905c61c28163078a0b2c1f788a907e208c42a0817125260b7a044c38507e20b2c11883c5256e022432f90cb052a22a41f78f1511d2150400c82dfa7ee45cc1d941e98d7a0b8a020c8eb008105069a98daa808324b40c2801f078a01040f486ad09da1bac3738485091612f405b80b10f02180c288814083d30104496801f078a1ab4276830d0dd602dc05886710f0207c428883a310b613f416f87dd238a09c40b485d0808324b40c2801f03d2180c35683c507de01040b086eb0dce3bbc0a04603878a05b40f741e9925a061400f81af0d5a0f141f7894104ca07a40f7893283d3099435683c507de25040f4837902d2180c27a859f0a3612b49a046038c061b4c99c89328c0704ec30185570aaa366a301c0c3119d0a3e2cf843b0a3507a637586e70ca619ec3168602828307a42a040418d5a05041e283ef04ca05b40b08167082a07bc8e28541073e0e840f482750dc612b41478041215925060f892c90cb21b8a49fd2a5040e437249ec16102ce4d2c42d493392661f442ab8dae926736ac0438d03222a359a1ecc3d90a8123fe06280c3182523ae00f81af01b1180e2728602919f30ec2a98c4485c70fd42db41e9a476196c99b405182b605840288510805307a4171802907650b9600888ea85c70b940f582e28fe71c0c623461390b236540a587f289971ebc26545d58ae64cf22e8c3a702121e3a257c5f9247905060a0917904e5129687b91bf01ca4112234d1d120ba039488343d989f61daa1d2c06b00de4a521d1c44900f90546056818d02a227ea0c2c01f078a4fa400f83c5125a061449e8415074239b49d4430397be154c5f14185925a007c49e818506060dd633983c5082a0e8436c86d3238a09d4499918726910c0e00f892d078a24f41ba81851b2a10541d0839f07460db43cb91c504ea4d2418a816706050e8e0c286790c26007c49683c5127a0dd46ca830389ca163a0c2c01f019a007c49683c5060624f40d787a706da471406c86eb0dc610541d08275094a028c35a80470e6e0f641d283a3073e0dd434784ad016212bc28885330ba213d44b1851b252a042c0b385ab0baa233c23484b30f8a243440f8185170a3b545d344b38186031460b4469896611a47fe48cf99d6233c76a8c3c919f34844678bdf187e067c9aa94688ba31e9c1b686e30d6a1bac26f87371b2a174415e8ceb0aa633c2467c0c519d9201e3d4903b047a023447f45d1a07601fc07d88070ba224243e28c5d0f1a341a2c7c8cf287208642c7493d86fe007a14ac7b105e60a52496c2d1003d248e1ad84110f4514ee3d3853b0f51245e0018917208a07f48d649178426412246fc8df0a0a141c0b3912491bf47bc0b385092245235600188d5042a07ec8dc48d5a3be07fc8d64815859608c41e292bf0b1110ce219848e8c27058477785408a5f465429745db9fc63fb22c7c201205514ee31b835a860706cc00f4205a07240ac102905c8143009c05680a083a70d6c9fb8f50803f173400f81d3120a21b415786ab0f7e3f6c01986fd125a0c0c5a38ad3165e2d0448d8b1e86071f5c5ad8b3915ba25cc59442af96920a4e3eb8b6e83a7007c0e991871cda209c3aa89451279074e00f8265104e171c9b188bf002a1d541578235074214ec4a3814f96562c645ae8af315be0c0c978401f8b9a163c7a481b90b9a0a4c132872b0b1e074c2e39363046a4194457856d003e3bc40a7893e8b1f17342ed81b90bb60a4c13281d31a2a1734395886d0b8e4d8c457801f1de2053c477858f1a8a2f4448d8d7c8b1f350c5e78d7b05ae0d649e0414f915e05e42e387af09ea167c2c7849f004e053c03a92948bb70a4c13285cd0e56171c9b181d309ca06a406c89190c25074e2e688d503721f5c132829311aa173439585c726c6340c4368d67102a34dc11a9065115e15b42ed8dbf0d5a154c0e98daa91ab173414982650e56171c9b187d71a0621b46b388151e9234da40ac3dd057e0edc1ab89410812316443c90650e6e03144bb4727906e15b401a86c111ed16061df8bd0852709942e688d5122e)))) (q (q (ReplayFast.packedGroup 6 0x1eec1c1c1ef066206cc1598c69018613941c149aba8e230524d3cfa5134126961198ce29343338c3eb8d028df3139458640158df200544d081af198126860d78fa519c5230e5d2938118cd1be646180150df206bc1328d148df3230c00a86f9035e2c7a4cfcc7b0fa231da4cdcbb50fa22ee237cc8c3002a06a40d7899a85cf1be417349818a9e26024cdcc6d132a2eaa4cbcd170fa2344a4c3c23d215640ea461c1af002a261c4cb899b1186267c4c786ad0049267e46189972839266e0d7801503521ca67d28728932f06a40d7801f03861ca64cb8b488adb19d4751441989da106225ec7af0d2a1d7c2b6849f097a1ca47b280ba932f2f444ca8c94931f4a642a7854d1ae1261e00a898f035e261a4c8c73d1679261e46085cd130e0f2c53f872a930f261c4ca82ca931f06bc00a8987131e006c4c883cb1cda1c842a38d7c932326447d28826932326547d28c94931f007c34f898b928a26264ca8826930f06bc4c381a905bd261e0d48fd717a116162a3854d1ad5148639c873f1671062e2cf80e308623aa42c2818b0a41094e15c8252930b139c9bf4983888215024c0c5471a4925fe5d8854d175925f65d88547175d25e61e5872084671f5468341018466497200ac101002a25e43eb8cc892f3040400a87d71f4a340a080c015020225e43ea87d71a722ca406e8bb5132a099463b49798202005443bc7d71a6d04067d281008527329c2a98c9c8203005414981a9057e0f7400a840502f2173439587d70ee61f3483284010d6a1b04062899519761adc00f83cb0d5a0404114828d10aa21dc4a985471b5600946df485199764e045f947738fae2fca145c7d51659005600a82650515178e3ea8b1a802b00541458fd70faa2574596401585161dcc7eb828b080a1f5466680150bc6006c2a38cc28ee70a2c7eb87d50ee625740d48bb88ee70a2c7eb87d5080a214400d87730bc626542a38c7090a300543b9c99518f5094e11582528e8f2fdc65f938116e50a2e1458ccb06fa1f544be8d068707411c5d3428b8ee60a2c59542f98ea24b92145c2bf12c61f3473986b520ca1cdc68580c506ba07843a3828b07060be442849638faa34ea3b9c9790faa0f2c35b801f11861c842a38dc28e430df4390896328ea1e8c3d482e10cde1dca4bcc979165625e41be840512fa209a4bcc97918f226540d48bb692f3230c4bc497d9e56073a4bcc7d5035210144a2899517ed25de05e904692eb1ad43cc447b8d8a11ea2edc4b10e5508762ed8203043a42324b8c3df11ad15a639a856892df0d9c86248b5841643020ccc139246a0662456c2d703c228ac09c923491170ddc0b744bd897a22d421d888a82b30e5c5314011802200340ac47e392de22b43f1496f88ce11cc23a905292db417423090548ad732b42a48ca4867705a42b5833a92d3194c33d49618cb600d24afd3791799105612786c5082a198c155495d8b4a1aa43db870d14fe0e54357883703ba3b0401a47238b421edc37387230e260a9a32ec65d24fd25661cb89c292af1f9443288aa92ab41a42bd49519ec212f40b287ca8b2720dc83287cd0cb6164a16cc83709a60b62479cd0103c235923b2c1391d4e28aa393c70302224bc492293328be71dfc8b845698c4a4c94260424d903e51840c18569049916de99092fc894310149d783691a61105641b824f26c615cc07f42f990ce49ea019c83700661c9c2db856d0e2650c216cc8370b2605543518951038d070e47981c2821b20dc25093050eca1052009c10d0be6004c16c82f891af0eec46b42fb877e0bea093c3bf241a1c0c962411b8236049c013403389ea00ca4a8c3112321062e085818a929f04e48a447538d8a093c3a98e70929b0b1c75d47878f0e28aa3a3c97710f21d1a353c6730d4e1baa3a3c3dd05763aea38ac715038d014e0298363108e1d1a32fc65f0895251e16b8a8491af4bc41b188d691cb1cfc4cc48db8dfa187a365c2b706ae0b5c36547e3a3da11bc82e465f91b6197632e932905550a269368288894320dc25084d38bea134a20ac7610622071c20a44d38d8215ea1d6c2cf0d8a0eb219bce6d066d102e1dc83dd0815007698184d30cbe0072198c3c506611f762218d3c879f0ad462943ad83e623941d64337879e1c6c19b837105ba3a4216fc2df17a51e1e418891321d9148e69d87d11a6d135641b85230d464942232c6c526063aca1d8c4d50f0d053616e83f902f21f8c11983cb1ea205321a6c3a707320c520a6c3710e363d349458285029a11921a5c7dd04e50c4e3d3834d069619bc76240a986260ec405440338b424e640194945997e1f5464a44fb89f64f4249ac2c300a50b2e49a82cb192d24d63ea87d1192524ce65f87d1197524b63ea8ad291d72bf43ea8b088c071b0c30148e783da0aaa471c3e118b500a60008028919f30dc3ea8c5c81530dc405448a997a61f5c5fa482597ee1f445f9428987c6078414447bb9a061f44683478f82e620949b84763970a30144ca8af28e4b0fac3d594068cbf197c76246038ce21ba2176c4b305d912d6168860281431e3c05042e5801a0b920b5c7af096904de2c2816a822f04dc08b441f8bfe107a2c0c3b70b011b76736946c8d6f007c3b1438f8ea20e3a31bc797126913461fb84d08bdb0ee44cf42438782090a0b5c57702d5094e1e0825281530f2c05445d187ba) (ReplayFast.packedGroup 6 0x19cc37084ed248626fc1978b3b18fa1f7469e80c3039a021c8649233203126fe2a68c2c929306a422381e51a8a338c0cc8c36888f0794223824f0d8a4d8c36487370e9a15fc0e2835b0ce61b8c37082b309da0edc1b188ad07be2664204921b137d22b62a68c3c888f111c5728c1518560d8c20f83dd03c20b5c43c88630d0e14b41954181839e19cc59f8181168110d60e7867319b2336c0c0c181086a4f9a394c68703c20af4434885312911a1e1ac878a888f0ba42238b19167623ec4564447888e0b1c06b4309876e0d8c1844447876e252c66a441f876e49e21adc6c90d161a1a147c28f102e1c3c39443498d5e0d6c2a08447069200d41cb841e93ef32342a98c8a93eb4b54a3449f39006235c38f486f85ae08ac0e681e106b23b5c43749ef839a0b5c1ac874e93db2edc5e18b85174e06660658198915b0fa445649e9886a38424b1cd7f0fa235ea4aac9631a2921de43b8d1487f70fec41b927312aa15ec2b986a30f6d279e1c8906493c72e540e68bb693c335cc3eb8daa8a1f15f42874415882a2e5a493c7d318b11f1e35492ba8ee71d5449385868333078416b8359033107ce46281f2844f0734113419987ca06623a7c3bf281513ee3b98bd084d316f4134423ba89608ea20cc59913d90b961f187c684af1a9420c40018002095a0e8c1d105c9002e366800a852f0f7c14b42ed8a4a0bb2269c5ff09a5107e3a784fa874f17d420f42e78466331a098c2e90261041e08382e6820302c4080414f874e053a2f5c3bb0bd5276e21894690cda042c051872d13d618bc0d3472d93d649a427b872c93b31fa40f249d796fe151c5be45c98b9234b24e9c367039a0b0c30f48d38a7a3092408c7ab169514f61de81cd0a791ee647491ba8b93151c693422785860d9c113453d86b24ed228ec39527450a5e1f683e919c907ce36283ff14fe0ca416c81f307321c4c14b82b087270b5c1c98a2a882b07345dc41f383e60e6420a44f986fe060224ecbad16424e0463741a79ef6499a0c0c9e7039d04a62cf851d0a3e13e421e81a6823b056c094811d034d05e63548592819f13d42e481470a7a0ff48ab883b00ea033c4e9415389ea17240a3853d264e19840bc87ad0d2a12740aa815328fe20ec0c08811072a1ee2299c59f02f217240a384f50a7a4c9c46987b3093a14ca4eacae115a61f4c56e49d3848249a24e8d1490a5647e24e7d2f1165a140c63d49cd839a2e1a345c39d0d1527260248f60938f0d847c7425d84ba3bca4e1cc8d0a8e323a4d3caff134e2bf42a3868f0839155e1e1837924f915562ca8b9485270a4c2aa85569383151c2a78ca6937f3e2c59d49bd858603da4ddc8e911da196424b48e791d2239c47649b9a43e0764987411b8a9e153408d485190a22dba08dc5471b31034606780d1023650a21b8cc7f014e2ef2154c2a705ba0dc426882a9038a26d61ce85d28e3f1c7c6be42818cf20a024c5cfa51b7d25ee5f48a2b1785239e3318540852f0a5c4bd48899ae61f546d74729854e1ca2401cbf70faa2f4238fc7d51b850c96268871f0e220c941ce81c5054e174a25cc59f28fe40bc25c84f703891fe62ba92ee897b13b430181c50832200a1ecc6c311cd061e1e08595030d0dd61ec853c82630bb4098947103c90bb625e8131046600543fc801f06f20fa42d981b328e22224439898b05da032c0cf882b103e0dd49c08ca91daa154c39b890b193d0bb60d9801f28e20fa42d982ed033e26ce415881f0e8d262e00f947111120fa42d98adf1e0e03044178853131626c63ec8b9493172f8c5cb855305724bf45ef86b5131319e4276898b121522262d988251266222441a47f9803e0de41e185c70ff24ad40f781c31402036435a86d7056626241f485b3018213944a1878d014624fe03f893e8aaf155c64c49af9ad21f446b349ad9b861f446df44e189c22d4a4c5c3f30dc1262658382b50e8523d615c92fc897b04c4119801509791b062e98034897b12f400f81b31fae1d8a25ec01f06f20f0c0d9947110664ce41fa85c703de1af436086d70f961b4471984bd15d11ca637386e90e3719bc0e2413180361c6c119813111ea1f543948fa505b61adc5fb8989197d23d60988fa50e520b6c35b898b17a11ca67d286b70e521f5c3b98cbb1f4a265415747c784560ad498f413182621adc2d383cd1f4a0b6c4a285d7024626b44134131879a3e942e6872b0b8e1adc0989131105221e44d787d719760adc205874306aa1ad4091927311ea1f1a4d7c5a71f4a32541e685d702460abc4d6c193014624724d3caff0aaa2c120b5c099004d04c60b581308e3700547d28c4f1f4a0e0c16d88ce870730dc3eb8c58846708cc1c18cc128e2332a34fc0c309ca172e161904687070e0c11987d51996257466643838466332c1198cc90fae33042a78cc50b4a172c3e88ccc8467269c00a823307860e0c34f8e6d003e1c84a2a469f935e1a7c2ca8fd718d2341c58c8a4126e11a7e0d98ba722221c6c34f89ad28ee2e842a48b9c935f3f5c60a43838466269c00a83830df630524d6cba727b22e7a1c1c3c306fa1bec1c18b1885b70df445f82db0b0e1af40444233934e00542e682330372444427589a4846700542e682330371178e2f18b0c8467269c1be911119c608cc678855328aa33ac4d5c7551215269e00a89a7135651c41bc83c31632)) (q (ReplayFast.packedGroup 6 0x8ac910437393222dc20c2c185002217343bc947114fe1aa41948265072624142f183b526e61bf4475838b0a8e08ac00d84170c8a0dca20bd2f1103a05cc4b988112441104e1bb8401850a1e9a1c9c92d15c10e2e5a087d516bd0dce59e87d5165d0cee34c82f523160e2a0c2c33b03090dc633c84310f9e242a19dc011035e209a0c2c185002206cc413418580220614415881f15be4bc45ae85910cda028ca34810b06e60dc419d86b686e7137c99584e086e300440c2882b103e2b7c2c8866d014651a408583bf105a219c58c8af307d205d40088b19106a209c174837f067607943228b3b06e21e8c3d386fd23e20b8c43783590d0e078458487c323661b4c8d6437196762c6439b868686770044413883506fe0ba4292854d16a619e4a3b84ed038246549958732830b2bcc0c28293124909862d18260865f23e406083e90b6d0c1e909866c809715cc2be92db0096146a146c22b0f1d0a268858529220103760ba8392812b0a243434011802206bc06e401181ba51c406e82e9060e00441d6809504d350041d682cf036609a2008c011065e2bcc18385af1632036414983e9033e20bc429882b01ba0dcc0d980dd06622c1c40f822b056a073414686b5256a15cc2bf82e910a215a44b7432f8bb20c1e00880dd16762bcc183824f12721cdc0f293f503d20d540ef847a860f00445798b3b0b5e2c641f18293033e20bc429830705ca2c1a183caf303321ada149c0cb16310596167841707321d4a08dc3c50c71004606e811b02ca060400882cf075a5004134c3ef25f20e640c441f7814e10920c4d3630afe15cc12787610d8a134c0e28eb7255a1304315857a8023037408d801102ca06040d3886d03ca0ba41b981f709ca030c0c485cb18d107de0c081a701b216bc2698ba7172a13940618f0707d20ae4115891d105e1d0c3c680a310a61ad403f8287256a182c0ef85730afe1d840e28f61098218942108e7e834f2e1460a8995180906061e2878082cb059408d80dd0302093c49c833f0e6e069c0f241e985ae0f943b241a7834e1394061832f0b96321a0d3c32f178506262ca85b31e0e20ac40f82e904ba27042a6854f03ed060606e80d902ca16cc008811b07ea1ebc7bf81a70302079499c85c70d6a07a419d8f0707d20304183882b105e207c42988f50aaa2e542728269077e062424d80a30526030415986d7127e1e3219dccd5174e3eac415881f270231a2183c6b50b663c1c1f480c1105620bc40f885311ea1554272826909362e541df81890146104c149c25701261a54149418185d227b40c08cd51456192c415881f1185060612e818083ef276c64e41a781ba0fd47bf80d902ca004408d82e90d6e0b4419884b513da0d540b48163034e335409c93f50e6e1394061860b02761b4c85d41a7877e16542d98f07018220ac40f92f10312028c186854f05d2066408b813b1aaa4b6c36c81a682cb037408d8b8507ea05941988c05132a305412786c5059e49f423d83991d5d059600880dd02362e141748165049e4d8c49c857d0ae60cec8cb416598560fd406c8f7f182a26548c682d1180900462ec80dd074e0fd400886c5059e15c420b401181ba0dfc0b280dd0662036434781e502360fd47bf81f7060e139406180110b962e62008c2e9027228ac415881f270227341ac90c5216e00440ea430781b207942118c5f02720d6419784e521ee42dc29484ed23c643d20fbc2bd0b5e0cc406083e909ca250c3c680a30a9a066449f84ed06e106060cc8c8682cb046c06e83310ec6305208dc1b301bb0c1c0c080dd106e1fd40fb82d910da279c00d834b023503760c0830701ba136400d87cd20ca196c3af81c7115e1adc2588ef125f220dc200832912a205942768f7b1075136618387cd20ca196c0c081f70a4a1dbc3788328886716fc4cc43078302173449b41f792ba06020ddc0c504560ae42b784d8830306040dd84b10f9a268435e83070866279c4c781f706961fd2219c2af003e06a464a899509f507de0c081bb060e351425881f7055e268406284e505d20e0415e81e106b23bd42f891ac860f060415781bb096226843e686bd0d6a419439b87d7060e359c43687f503ca279c1a583ff8a9a27821a5c67509da10ca183c2bf07ba0edc06285af09ca0d5c4b384090f3221e465d889d0d6e14ac26d41bb83020abc1c181bb151624e40f2854f1b1d0256362824f07fe0b341188e37060e0254a00834b0dc5111e166923e886b20a443c81cf876e0d8c7d741bb83020abc1c185b313423c1c414887901b2030c0ba81cf037610d44c741bb93420ba400f886d192a0b4c9b58d4507020ef411590e51cb206ea21ac5cd037209fca0e41cf857e0c220c5c7550f4d06060c0801f26ce1d54309815726d60b4c174818a82af161c35e88bf0b8e19e433981570ee5062e3cf92070ef906062ec87dd03164a6c0e781c103ca06042a68d3c838317d4276856c83031f3435a90650e6e279c258854d0a8e10d439481808317111c0e786a509621f742c081e503822f0c59d8cd50b2a0b1c1ee830911ae21ec6ab881f0a9a1c740c58d4e83831f3435a90650e6e073c35284b103ca16b42eb854d03820acc95d942e83830d8c4b3841f026a14ac43c81c1113a02f426d47dd83ca0ba42d381a9088e2524232824f0d8a4d8c36487370e9a15fc0e2856906b6) (q (ReplayFast.packedGroup 6 0x3d648708920869350b456f8b5d1676044416b835913ea07345834257830a0374167837f019e0ba4183867904ae14ba183c52528b90b7e2a38b5c830b004416f86b7036606bc0c242df819e00442a389ac828f35143ea8d68819f033c06e87a100220b7c067814703ca209c0d488cf018613942d78945058609fc2e6872b104e22243f48087104e129c91182f587be35120a3c01105be033c2e6872b023e051a16fc1b3019f037400880cf05be1adc16685cd080a0bd439542df819e1f540088405104e25141628747103e21ec1418d690b9a1cac16f88890a9a276216fc0cf0faa00442028827128a1d1c41188491006029c16f40cf819e05042e680110e56037416686b705eb1ab495d8146828303741e282cd0d6e00440d7847707de20cc41289af0b2a28ac415881f0cda028c30440cf828200442e6872b01ba0bd40f28803104e25149c088231092207441480a7019e0b7c46787e91f56351217ac0110282200c41389452702208c42480a70a9a222416fc7570d1a24d20a0c14103ca037400881af05be06160c2882485bf0b3c1f8847706fe135c1cc87e905be19cc33789230d7e39c216fc7a90f4e465438e83f3054e4ab20c2c93310661a7c41a414185be00440a0882506fe1494097854d17b9050606e82cf030a05041bf81af0a4a04bc17a938108450bd640e88290a9a0cd461e414181ba004417489330a9a0504276843104ae180c25c872d26d213b4272944085bf004416f882506fe2094292812f0a9a2f7a16fc18505be0dfc0d78525002204bc272854d187e328406185ca85bf06142ca80dd059e00444999371014e208c410884910be15340a084ed0862180c25c86fd13a6375a0c2c011106a0dfc00888350a4a04bc2a68b52825f13b41b840dd8022037409786b7030a0b7c4d2809705ea1f542a38cf285eb151c66d4185825e099409786b701ba00440c289190377151c38f4185830a0bd415f83dd01ba004440189f30b2a0374008812f0d6e061435684e5018a06ea17ac12f04ca0374097801f28a604bc35685cd01ba004439586b70a9a222406980e30042022c3e441bb860e028c75481478a9a2222097c0dd002204bc4d281470faa06ec3bc8ba885070d5c20f41bb828e1f5400880dd025e2694141832928e61bf467989730a8e105c66b41478022037409789a50ef203740978b9b030a004406e812f0c4616549b888231016207441480a7134a0a0c35487bd28e60e5466d85470aa6006c66c86450f8e333c15986f91f5603dc4958c0a825f051c00880dd03761de44a2411f8cf213b40698431023e123c03780af258604bc99541bb828e1de40a380dd00220bd40dd8185077a252a0ddc1470ef2051c06e801103760bd60d488ce837706ec3ec8184837703740088d92828f037417a87d503762e2c00889450506061435487bd0b4a51cc1ca8c8d25e2151c40e801b105223e42a98bfb1916051c8ab84ed06923bc497c92e283770374008839310060ef417a83eb0faa1eac141818528e62f2427286b90a8e06ec00d82d70c8a2eea17ac01105ea10545cb80dd0022325c141832928e61bf465589730a8e322420bc645003510561c9801101ba2f4c17a828328e62f8c19486fd030a08ec1748547003619145e284150e910e4e4ca818486770ca43868a7f07321abca3986a911f20cbc41586b5103e1a749c0803517c619bc2a986e109da2f7a17ac185002203744a2899510050a0e06e801105060b7e16f87d10faa338216fcce50fae3412141c01101ba17343958779030a004406e82cb132a094e16f87d5115103760d980dc83d31cd4902819281bb06bc20b9471030a004406e81e50d6e07a460a8ba704a619146358cd718524e020f4c645030a00440f48b85178605d447c882b17ee1c945ca41e98c8a06140b98595077e07a414187ab051a207441488f918560e4c602428da6e24bc465442838b2a0044141881d105223e462e4283a6e24bc465541e9877e1654322818503d21eac1f582831856301416b828c850716c427a859f077e1654322818511f20304415882f103e1fc49b8866d28d2321c051810b05ae49bc28d866b193e10f411484e701b2497476a86b90a221cdc4c184da83d3004462e8185002226cc47c40dda8e203745d3947101ba0a0c0f4854719e10a0e20b9471019a153467541e9a8e2004406e8c15082e0dfc0c281e904a731a4520938083d331ac9c0881d105228ac2a68cd719d60cec3ab40dd882e51c40c280dd03d22e14779882b0a9a094c0668bdc84a705d4a38801117ee2e545ee82b9065e1c94442867909da1ad45e182f50dc107a6a38942d03d21494a28825d1de61c1465440dd882e51c406e8b8504a6106c0cc8bc284a70614a38801101ba2e144d88bf681bb105ca3881850b2a03740f4c3c505a2046c06686ad074209d4051866d103a20a447c88ac81bb0efca38818508421eac1f58253180a3bcc4188913084a321c87680dd0e7e0a0c0f44425a8e2105c1bf833b0eae108e2a68c9e84a70974129868d0eae22b2210c595030a00442108c071de620ac40f866d0146108c0cc8c888847004420b837f06763aa42a68ca088430974129868d0eae153461f4417a8e2061400888250f76105c0d78832882f165400888f91056207c9b892f1126626b435b859500220ba447c882b103e276c2a681408727) (ReplayFast.packedGroup 6 0x8cc12786c526c61b243a685730afe07141ad86730ad218ec2e440af8022151c69380250a9a03040118011015e0afc63c8d1f208e047c5db40af804a008c00e801118da343412e811f1755009601180250df6007427582db05be006a012c023002225745954023804609940118fa5004a139400e80cb1272006c00889810196008c3548779015e00949b1857f127200440f980e3017a172c4bf40cb80463e940088233004a23e4415881f0046007405793810ef22eac3eb8bb4815f00740088c6d0fae31da055c2b9065d00960118fa5003a004458f87d71651008e01186b70022007443b854d0a8e153c4f086ad004a262a011c02312720074157801110ee139406180ab26c615cc1e681230326028c00d857d049e1cdc2d9812d019603341aa836f02c638a4a13925703b202bc8d18319258e0b5415993f305ea0292066c3cd024642b416e8e291371032e00e80ab003609fc1ff40ab803a51aa011c01d055e139400e8011046621dc01184fb02460f34788801d055e24740df8c94804700741578011046621dc098825d0a9e32ea00fc011133d0076a38801d0022007c1e180230156155c09882ed002a08cc1bc883301961d1420d82d1074230ac18f854d187a221433c9477269a1c4411e89a3057a0784371826b2111032e008801f0aae005405581b3180a004400f85570466008c00a80ab132a2e12055c0ab003e032c00883c306f249f409882ed003a1c8406683068157004400f83c306f249f409882ed003a032c39080ab0a8e32a2065c0ab0046004400f83c306f249f411988f9105a219c417885301820bb4098801d12660b44293876d135e04e415e81e1138e264c39f8dd68157008c008801f07860de493e823305da04c400e825d03662094390854717c1008e00f801d106a0ce409883c300220bb439082de803f007c0d780111841007e00e80110a460dfc00f8c7908360b4435b83850a9a347c4428679269a201a00fc011003e06cc5db401f803a00440559381103a20a419a8d3a803b06cca38801f019e0fd400880cb0d1e0e9c08d81e501ba0ce401184eb1d1208cc00e82b3025e05042a38bfe828323e4060882f105a214c4338547190204e4450412f802208cc0f2801f019e04bc4ca89d6825f0fa412e832f0d6a4ad42a685730afe250c051854717aa071427684be81bb032c34781e507ea046c1bf801101ba151c2a68c71025e31ba06ec011019616d4119801f019e03744ca8b7681bb004406585b504661a3c0f2801f01ba09744be40dd81961a3c0f2801f07ea00442c580dd02ca08ca06ec25d176d032e00f80cf0022032c1e183790aae07bc19881310466069c06c82b311f203041f4882f101613944a180f9014603742a6854f13823274095933e81bb028c47c882f10a60fa406082b304560a1c0ef8207041624fc36f90f88197007c06783f500222edc61080cb01ba0cc40c084b5067e0b440b48163046603647bf80c1057a045c09d90b50c5a1adc4c0872d131903760088c78819700440678c21014e4e0440e88231052202c47c8233127207945158d0b075a02f427289bc803f51c400f80cf07ea046c202801101962be427589a6819f004425880148197007c34781e5019e032c2a38aea8197004406e882f10a6151c2ec8b2316660ce411980cb05c903760088a2b02822c7419c80dc8283004498c80dda26208ca067c37f06621a3c008858b09d613e458e8ae7145620ac40f812f0a9a127200fc01115be02ac1e183790aae07bc0d78331026208cc1598af30b5e2c1c11583e90526007c0cf881d1062061c42a810b05ca0a1c0678b3b03be0b74a158ebe819f02ac0958557035e2bcc149801104660fa41bc8331160e0f0c0f782b305ca4bf459d86b522be4ad43b8886a81570044595401f95e608fc1fa882914562cec00f82690759007e0088233052608ac15a830e802300440a080dd0156007c36e80cf0d520ca4a3986af0e1a0a9c11c80350cde1b8427689f70faa32ac2a98ca0828302ac3bc80dd0156007c06780110d521ef419494730d5e0e5c1ca83990dfa1c341538239006a19bc37186e10566137c2768141030a066c3ea8585003607545e38553179107569c09047103a208405e882910be0ac48ab81ed11ce292c469419b860651240539381039a208c3a4880b26fe35420c2c377050a27120a0c0110716154c59f87d516a9007e06780ab00220504165801f0d6e18cc2d0941d0a8e1f543eb8dc0828f3eac7c58d468283033c00888c101561de412993811042217c41188491016029c19486fd0d520ef411f81cd0586187c1b182eb05fa04444b18757130a50ca067d4710157173400880ab0e56050433c80cf0e3e061440181a9119e066c35b81471289066e0558011019e06ea0a3c1cd077a004441385cd0e56151c0f2888f028e0b5c1ac8fab1056217429e850905ed061600885cd0e56151c0f286b7111e25144f78146828302ac00880cf0e3e154c44440f5818603d47d540ab830a037416783f1019e0ba40d9847706fe05041cb83b5073206bc12b81e501560d241b89293280204cca12819b110a19e43ac88ed130d066ea0092f905d207540cd8b8503ee2ffc2a98bfc833716cc05e942d05d24a4ca00813303aa3d140b78135033620ac416881f10ce0a344f18bc305ae0d641f29161202a080c19543719e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e69d3886d0e5502b60088da50fa636a2050d36b05a6471a028c011094236241b38d108053129407480f11ff1008e0088b4516060adc58a400183660002007c0112412337c6a087db1b1900060d488dd0f4200440da8fdb0232047c2fb80df00021d740d3873703520712000c0291fb6047c2fb80df07a202e40d38001059a003c0b18161028602b4011826f061a1a6c36c853a801f19742a04001802206d47ed8119023e17dc06f802901721fa40d381a907a2100c090816302c2056c0a180ad032615dc050800f2596482490587a307a209840a181770de6142c00080508243047c2fb8121017300a408f85f701be00340a48255119a0f4467380b912321ab4260850b087e18ac3d24119823e17dc06f815719ce062a059c011276500a606f83d1023e17dc014823102321d740a882cd06da27940118271016606340a781432695053e166839f029d0546118800d0892022c46c82cd06da09c208cc0df037e047c2fb8f87005208c41e88255119a04640c9815102e20e7c1668f14834f00440da8b6a805306a408f85f701be0f440bb8029034e06ec0a5816102b6050c20180ad032615dc05081c90a72074c3398438839306ec06f81bf82c6242a0ddc011023e17dc06f81a91fb600a40da81bb0e6e1d740df81c5a59648240e2819b18a907160088cdf18663b546c641bf80222c545b68ed515dd06ee08f85f701be069c090c2551cee046609081190141069e0a4808b05c60e8a014c11f0bee037c2e387551f0e00a40b189aa805314fc12a88cd09fa00a20cfcaa90069037e0da80de825f00445b540df8022047c2fb81a9025e3f6c67380b9123239dc46e86190e5e059c395886d274e037a0cdc0111a66358c52d841e830f004467f412f80223f6c5b5411f825e04a4888811e825f04a40da8140823f04a40da809d05d2047c09741658ea2256a094c1b5025206cc0b241818cf207042974165802206040b2877916d600441f081a90c7a31520b2c1a90022060461981651a820044965894682cb00446c581650cfa4c6c0e487170d2e19bc20941818022059406581810ef237547e58011263210cc6b141818022362c4628d8c82cb05943bc801104b105960d480110302061c0b28dd31b1a315c65c83652822406a0b2c01102ca1de40cd41658022059462a8d8b1ba232dc1ef83652035061e00880cb07a208c40c38dd50cfa1aac349419b9ac631543258dd0830f0f440658177076106060088aef16d62da45b681650c962cda0b2c3d50b521354065c1b50195050600886f4827b0274482413180224a2204ec011013904be0088b6b117a2d62096c0110e31032e065812900221de437a412980221de4699411f823e048e008809d0a962da208fc0110a9634c2065c1a90195043e290837281c7004438340dd8fde133c29840cb836a0044065877919fd03461628052819706d406540cf857e0f7470c8ef28197004406583dd0ef22dac62a84351de503361158964819706cc0088779036a362a057c1c5006a19cc37240ab8dfa04a2015c431059a034c33c84ed011604f42e7848e805323f400780a0804b08c41fb8861054e0b3411883f710c2111c0f5802905e609c2011c3d1015a48da00fcaf3018a305200ec0c30525005606288f0802300ac7d28023003e06a401180dd004a008c008801d019a00ac00f80150dba032c05582c50faa0ff4a398d2909ca151c823892b003502ae0088023003a0334015801f002a1b7406583fd004a1de4a3980dd1a1e13942a3801b058625dc8ab401f803e00740088c230faa3062012c02b004600742e6802480570074008802312aa1734395837d003e233c00a83fd104e0d4c0d4894510064e0405384e51046202c05781e522ae02f408780d0804700ac7d280230022007c06787d70056257460f402b819e007c00e801118420e0c27582db28a1008e067801f003a004460c8fa5019e007c00e8c36803f007c272802a803f02ac7d280230022007406680ab003e1b74065802b0ef21aa419486af01ba1c341538239018600d4823866f0d05032e00e80110195037600e801117561f545dc401f8022007c11940cd932e1f543eb8d38803f02ac011801d0022099400f80cb98f61f54636401f804600ac47c882b103e02ac3bc8265003e007400882b927020cec3ea8baa803f004400f9381133502ae011802b0156007400889550b9a1cac1be80cb03ca461c439871f1e560a9c2a989891111032e00e8011004625542e6872b06fa02be00e801112aa1734395854d0a8e2224140871e8157007400889550b9a1cac09882ed015625144bc81ba815700740088955026208cc12e891d1e06200a015c023003a17344138025920a3f5c00e801105162c7a011c02526c615fc011824f0e9a1b2436280af06fa0714795835a804b009427280af00460df401582351e5607743d187a70e2224c2015c011046600740578023004a0b6c00d837d09d61bec2d980cb057e1e3403f854728ba32a433c84ed1eea125c24c80ab0f4e00ac35a86991f7d032e01288f9105e214c060801d015e008c16d801b09d6151c4e185d905ca34fa057c02312ba00940118011015e079435b93670b0e08cc35a80ab18f102be01284e50a4a00442e480250022008c057846504661ab406581bf01463aa42a68d1e819700740088d14815f14940118011015e) (ReplayFast.packedGroup 6 0x17e42578f550766041c08187de844708c4096408184620202009c26f034200041c283bf02e6014c198838b012a075439d83e708f60b5c1d6818707a20af4455895710ca21a4114822d045e217442180130103072c0964013877e0b5c1b093b505ee088c11087010cd2020400941a186620e2c137809503aa1cec1f3847b05ae014c0a883bd039a06840c3822b056a255c0538175070a06ac0f441a184de02540ea805307160cc416781a103660e120d0c26f02a20734161873b05ae0d84053812705da3fdc9fd91710f120ebc8b7409586620b5c029838b06c2089c0a883bd039a025416d811f0e7a0e1405382b5030e12c40d081e8856b22ac1e7884910d102561fa85c712724ce43e581870d6a1cdc04a422787ea0cc416881af067e03640c38f7f2319014e198838b06c202e4163805302a2050413780b30e5606e41cd8331030e3cec0ff405387160cc40a0823f01720b1c1ed836104de02cc1c28727014e4cc41768053044e21fa0e1c6a7054e24ba091c12f28e212e4019c0330166047c20e81c3120900ce0f98051074e048c18f88bd05160b5c482803300361cf49f981790569048e0fb8383074e0ca437e890512e6048c14544b987060e9c1ae84c1097207da260d111016512e67eb828b05ae51cc19493e1063d12d606281ec82330b1c08c427582a2028c1d88274826304c4140424f849e273c1754123917a070c18f81230035129e04e84a0849b05cc1db80a704990e6e166839a894302cc0dc42458bf20912015c09d016606e404e80b3070a09bc05c81450bb612c41bb81d507c20b1c1b181cf11ae21ec17688471252006c01581511fee029c0e6893520fe05dc34694590eae1132015c2cd005644e432f93cc844f1a344218757044e077224ec09d0165126e0b88d7287d7126c0f683eb03b1126e1f083dd0389123e337867302ad11ee3d581d488ef0b9c0f792f105f90f561dd81c504d60bac15f83dd11010e8e184838303ee174418f88d705150d4e140825306760c0c48d829286130f541c182bb07450c1e20b823d11ae0cba10bc35b06a6235c18341ff8f1621f418441fd83fe400486f81fd219907fe10b8ff503fe3fca10bc217116911ae001944f27ca40aa232c46508ea11cc22e905688cb25b423c846323e5114e30291dc86af4ddc03c938485070f6c4a6424386ae0b5c3a785970fda090c141442183622b8a12ac42116ea06c412a442188422e2c5ca846517261f4c5cb8453171222f40e18b8d0a962e3a232cb9504aa4c5c5c4845388422e2c1ef863d15a110860db825484e3095c0e6827087cb0b3ca388186826f04dc62c413d8eda3a5a096c3c505a23e62028c12d027a014404e810d821a04ba1afc2bf077605cc053824d04dd04b61f2812d07ca0d7c1f2809d03e50d7e1af809d074d04f6229813d0841114e1c1809d00a1112631586310dd50b86170837d1e6910f62458043087d10e63ca83c2880711ac201443391ee112a008c01111951096008856a884700444af44218022128220fc01111e5106e0088618882f00442fe44158022185a201c01109d10ffe00892ca87e700449b643e580224e9a1eac01124110f4600885e4879b004471d43c38022114a1d8c01124a90eb60088ab2874f004459b43a380222c521d0c01118c90e4e0088c10871700446e8438580222fba1c1c01116890de6008855a86e700442ae4371802215821b7c0110ab10db6008856286cf0044669435b80222f021a9c0111a110d260088d4a867700446a0433980223582198c0111ac50cbe0088d96863f00445ac43198022310a183c0111aa50c0e0088d7885fb004467742f5802236e2176c0111b750bae0088dbc85bf00445f242dd8022360216dc0111b8d0b560088c38859700445c042b580222bba157c0111add0a4e0088d88851b004463a428b80222c9a143c0111a450a060088d1084e30044698426f802234ca135c0111a6909a60088b0284c30044642425d8022324212cc0111949095e0088cb484ab00445c8425380222f32127c01117e108f60088bd8846700445d9420b80222fb20fbc01115b507ce0088b6883df00445d141ed8022337a0f5c01119f907a60088c5483bb00446d341d9802236320eac0111ba9074e0088dd2839300445b641c5802234020dfc011197106ee0088da8835300446d241a780222d3a0c9c01119d106360088c9a831705dc0c581ff228214ac8ed418ba35614ac89b4177898a45d20b8cdab0fa636ba0abc7b10f6600d2092c6a90652175444c8f60816700440da877916d606d40598779017102ce0088779035206d40508001023e17dc059812524de1fa40b840b38ef2169c0d481b5023e17dc05080010166171c3aa936702ae1f2c3d38023072a05b40f482e305a646ea059c01118aa0044a08930702a205dc1628673031602cc2c6418b8eba0ddc0a5864507ee1e8c4f8873282e3395c0b8417780225044447817181663ec40a8c011196d04de3f98c20814306d43bc872b0142047c2fb886d070102e60088d8a816b00446c48d110e0635e2050c0110ef2047c2fb80b90ef21cac0088001023e17dc49c80b51e16186405040b58b8e1ebc0bb872f0b46049427a88410a2a18d405a8136829f039c8724149802232440e68d108047008c0a1c0111c45048600893d68233004464882c31689037e00880ad1add)) (q (ReplayFast.packedGroup 6 0x1c8407c40a9815a037c20287c1023a0b3424d81271a3e02a4050812507760a0c51b8878824f02b408e915b024a0cd409283e10869049608e8b52824306d4056411d80461f4c08240ad834e027420280b3082e069c055811d058a02b40ee80230002041416c85eb065d02b60ee8023015904760ee82650319046e3e081050fa6126c9688c8a820b04746d6811b020a35c208ec1130351046e0db81a8820b1f041f0811b18762d4431e8104823706c40d441078f82105c050810509a23cac15485e7064a181c3a8850e820b101408d8d1c820706ec0d881051aea30fc1ef810702062d5208dcfa50935040e08180ab077636b40dd836902e20b1c96883291f4a102465086fd1a4221ec05381cd108e217430f4107804636ba082c1b70375040e0da81ba81f310fc4e485e681c715d448340cd8b8212ea011c02301c60004a3984ef024a179a011c0e3000213c401186a9019a1b82071c6a906ee008c07182f101f218cc2bb8aa9006a19bc20040e381f2038c01194710d5e29fc1cb83950732174c01a818505a503e6386838f0aea1eda071c0230dc60336337867300460ca453f870d07321b02011c02301f200041948a7f0f3a038c3cb8397072a0c4a011c0f90002008c35186970825008e08180f900020cdc26e80230f5a1bac98d82b3111e0ddc3d487a70e2e038c39b9243050a03343448465020e02541e986330ae606e41fc81051de23d12083c02301f2000437583770f52038ca3882d2819b00cc13280cc820751c413287c70652038c16940f98d52446c07186b301f2008c37592d105a503e6011859d0bba19e4a3981248047008c2778000804713bc26e86d727ba0ca407186cf26364dcc36986b504ca1f1c1bb802300661e9c39b875d2486006c06680f9018a152417e40f98066006c011844312a63cf479c90e7113e2294212854901b2215c17e85ed060503360c9818d0376031406640e38e2e226a06fc1b5015502f64148879050502ae06f8b7b047a06dc5e383df15aa02f45ed8bdd262e2eb421a80aa81bf06c411e40bd847a06dc5e381130fa62f7a055cf8b15a902860508d3d036e0d22050cd4f015602846a840ab815625746a640ab86921f4c6a884ef0692150c6a740a18692166c05087d31a9a353ca3981250bb902862778348812f0f241f74095878a0b441f78000806702040dc8095035e025c019812e812f02540f9809710da1074097854b05b20c7a04bc1af120a02560918095025e39cc050814d01561b7404b83a2815706bc04a40a1812a02847398122814302540fb81c9035e0e0c09180a1066e04ba050c26905820f8414588d7063e51cc097409583720206a38812e80a73f5c097403f80ea173a01dc03b1a6e23bc1ef8dbf0142288c5f9403b836e106a009c01305020eec1194013876e0efc129400f836602ca000c001024651c424e81230002003ca3881b8801f1aa4a38809d01660ffc007801300a6099453f86af12ba0ca408c8081072a0e640eb83f30e1a102443d881f049e1eac01f82a7047200d433786e109be13b40598081081221fc421880b10f2218c10b8307010e03e407d80bd22ae0ac400d81df0cc61cfc110803b065a092c16b828c807f0ffc01f82d3042e07844a0877d0f3a4672029d471013a02cc2d28095096218cc0294095813a51c4009800f016609941f983ff02320204204887b103e093c09884230fa6235c17a4013a8e202741ff80b30d5251cc2c981530702038c3b6803b04ca1d5c7fb917d0026037c12590a10d76021c826400fa8e202741ff80b30d520cec05594730b260e0414981d90e76054c3b680950dee003a055d47105020cec16b825307fe0c0c3a78265029102560a48ff722f902060908253077e0a02029d47100a2050c04e805302f21f348328a7f06520d4c9c386b50de20ed437e83cd08121dbc43d88af103e02f423b879904c20a3412a897304b1014e04e814300a20fac098842302e60efc029840910f602040e2824d037d02063e9833904ae1b2c0f5405387d6050c19d81d903da12d412e82d70d721eac1a0403f86ce07bc17383a104860bf2009c25d037e1f4c12b400b828209ba000c331024600040a0826f06b2002c00981b306fe0fc4167838502360544161838880270cc400981e9028209bc1ac80b9058e066a009c14104de0d6416b84b107fa075423d83e7035e02e405982c7076e0a0c1c2887910f605cc46b890910c600fc42e82ed045214cc16d873f21da228ca1086b5026a077c22382b102a2069429e811d0155002e0918001030e0f440058013008f06bc0f44013830e0f44005837f057a0cc41f1814104de0d6416b81750332030416d8ef505c60b447868151279e213c172400b857a0cc41f1814104de0d6416b80b901660edc1c288d7050607fc176887910c60cac09a800b033607a2005c73727be0b6c39f906503a900060a0812300a606840098231025a048c029826f012a0cc41c581d50e7606840008013047e0e1416883c5046209d416b8361024e0bb4040810307e20efc0b983e708f60eb40058197008e076c30885f5095e39c401d86b50b761f14486890f10ba1f9443393b50d020cb437f869103c61d02005c3f105a2519c2c4881504b6002c9ad81d10439040e11883f1078a0b444d482230206519c2c48815212a4b6412d4103a5b6065c02392b303b6) (q (ReplayFast.packedGroup 6 0x444c10481ff091a45a40b691610f2a12248b1848322ca190c21c911302ba44ac0f98065053d09ee94081f2841314ac0ae912a83ff05b41049165037645a40d980030352458c0218891229e065c2cf84a3095626a476d9161057e45c40ff814f04f61a541918537225509ee1049165037645a40d980030352458c02184ab032e167c3158891229e13bc369916d22c20afc8b886550f26194403384ff09463b6c0a784f509960dcc458883903ce09ec35c867b0c8a107a15fc7370a5246140a7424f8b821a520ffc1ff049d082688c86570cca45a48a7820904d305b48b041ff8a4a07fa0ccd3fb038a0664242824b22c906660cc91711c921e14164912a83330714134901300b6459423e819922c509a60e291690f0609a48b8427f8a6a46ea134d3fb04d244ac295916522d209fc23f916307860a160b3911284ff44ac29591650a4a001c8dd426982c20a14809424b8a56093a0ccc0a10902000c32a85250106430c073819922d61b34125405b837e09fc02d852b050a44aa02dc05b055e09fc1348285868e453c10382c884d309a48b18487050a11040db82bf00350b260b19160857f038c28642b582b6444a145c16322550a16134916300b60a2c8b082af0f26121c0f9828500050a2e13f826922c6016c15784870f36000c14584ff050a07da157d16927f6190c0f9829f9dc6076a145c003089209848b7878903e60a1645892cd03b6045608a84c9218509fe12d917084eb14143f5924903b909a6220807f084e1244278844100fe109c24a8269110e19e4220807f084e1254966874b22e21954248805b0da61b648b6916b0c92187433f81db0a4a14ac8958347229e06f4103875b22c21bb49484269888201fc21384950fd645bc13487750f2e10548b84269888201fc21384950fd645bc314849100621b648b5861d03c613fc12d917104c31bc4029873084b71dfc20a424f82c244aa08ac6490ca245b408a914e849713348b642218bf614ac229402f844200ba121c4f1080d07360e6823d836e00ca0e6c1b70015011e3b890d10122491a005d47100160b44a388151077a07341f282e904760f3c4259217108a20a411e838528c215947838046847b0ba4007423b814e003c1c24239893e02ea0bec7a90f4e05f437441858d7e0612117cc47045e30bc575831900464b446228bff1f4a13bc60d940f039a000c3e981d10ff63122117c1b7063108b618092da845308a401985c3020a08b45a080330b8210742778b470afe1aa475581c4845b2d1c01985c10a961072114c023169105f6378896082f705f40bd8578844f429429590788447088c0d981a923dd088e8f4817923ed088629585292299087666d82bd1681085e015818683ff14ac724835122c907de22a837883e711541b841e388aa10ba0f0c4550855077e22a836e83bb11541b641db88aa1112050c46f0141075e23680a0810f021c05041d189c602820e4c475014107162a880a08387152405041bf88c602820ddc461014106ce22e80a08353115c05041a788f202820d2c4730141051e19a814683430b340e1419b847650d20ccc0310805046e2d0811a82530ba409440cb84f6032a0cbc62b0879064e13f8756831b0b142f5415782ae11620c2c157112905fe9508ad7021d007e00d93d903c9007600e801e82f3119c0504173a4a20f1c3db417181420124256843f0c5611920a7c01b268e07920a6c52b0a5244f2017d1ff228e1504296801b005e07920a1d13b0a5a473a0a0c953014104d614f8343102504be332807b081d00a601484a5029e40ca096c0e91fe1049e72686e8824b401c80480e91fdd048e0019045041e46fa090c8ff10b62bc208dc7131bc9043e3f184990141043622180a0820f043c20e410596e62dbc3e98b48820706c4000404f809e09ca06fc49708ca0282056c05300361ce411f803302fe152c18180ad28b21aa43ab80a10d76113439a8149059102b600d8053047e05243548ea91fee0284843844324864202040c49307560282029c09d0067014c040890502460434019405380a600ca055c1cd04dd00ce00780328143028405680ab1aea044c15740ab814202b40558d0d020a1bf415781070bce15f40958816815702b405082af0156171405080ad0bce0aba055c0ad01422cfc06f80ab1ae6041437e81070f7e322c05383bf055e040c415881f0306042c40b857d0bcd041608d80a1015a041c6b98023020a2cfc06f80ab04ca22f46458d0d014e040c415884710ba274a08ec4ef0d521c8a083c0ad01420abc08381b11859046e05080ad03620aba083c0ad01422cfc0ca81071056040a083c0ad014235ac06f80ab167e165c157881f26e2046c06f80a1015a207c48f82af262e35ca06ec6ad09de51ea060c787105620b406e8870815b02b40db81dd012e0002056c1b7015a105c0e681a70586037c05580a7078206bc16a83e5081a0f3c11580c1108a20a41878e2d0375037e0d980de8207028419a8c2c81bf02840da82ae815b02540c640a18142044c05640a1820604743e080a102e102a68ca82a681430474056915b023a2d4c3ba80a1193e48bc1f08f8b0bde20a467588790a2e073c1418355020e347a050c0ad023a456c093811d1a3e0f2c20287c1093604941f080ad015233ac15f8e2d105221e4090922508120d5435684ef050602843228f2b28f6) (ReplayFast.packedGroup 6 0x324a009436818f0a44186409381d602840df90a326ee4292004c06b01fa0acc03c80db024e0c34049848f001203ac05081bf214603b4852400981b619cc03c806b01fa0acc093830d00121b3472690550352414407c88bb14e1002606d848f00f201ac07e82b3024e0c34049809f007e1b9c0a5905503524144004801b0a564a4c063900a82970acc337831b0619049e159830d012603c40778ddf036605e47f48fe701db190472680090dcd036e07e806b0566036c186812701bd036e07e806b007e052c037808f0086036c91980ed01de43fc0eb9106829703f4035803f029648cc09a414b81d2038485281bb214d036e07480e101b503f6277807880d701ac01f940100f213bc0358079036a4be41599483056601e403581b525f200fc974807501fa037c0a580d900e61b34a3d81a1286e1c3c20c81d10b1d052e35680dd0dce18ac4b440fd807a3d12035c079013e06d401f82b301fa05b401e86bb011e13bc0358129139608c41ec86ad1eb20e5416382490036071408a81a103ea059c1709350822b030c61a406b80de04d4035806d027e42ec88081a90a5643fc00d8115032d04fe0d990db040243d209ac135220e06cc8814135834a06ec88040fd81fa03a40728079013e06d401f82b3025204d4a2c83d9052a04fc124844a827f13bc70280df20aa06a482881710c5612a4127867b0036179c295857d2016056c1474135825203a407282b30cba13bc7028e0720aa06a482881710952093c086801a82530b1c49d40fd80f203f407884ef023f06fc0d39101220e092456b40fd80f2378c6f084ef1ffe06cc0bc81a51ffa3fec8008049095250dc1278ad681db41b40eb907081b7428c0eb90a6813f06dc03cc00100b60acc04b809500f101ee149854b060501e6161815080cf047c2fb40618e2a3eda02bc057058e0b0c03080650e064b446364065a5a2324a030c2c3058e4b44646405b807e129a02cc9cb26d5015e16388ee80ab08dc11880ba808b0b1c10e403f836200fc0d78308807f06c401f81af00a60acc08c823109624eec395403f858e06bc01bc023017100c61638d3e8013038c1234005800a40e40df91cc800b06cc0e49036800700dc80980030eea00140d381bf014245a48b2937722c5001600185f3000644a401b901300b600148b48003033200dc809847d22c600248b787eb0a0a223494081f6801300148b4848108fa000c3ba8009005a18dc2a18243120500b6314865513ba1664481938d04860c2c1d74009800a45a432a86f10c5200d401b901308fa458c018800303321dd413084ff03ee22cc92781e30c3a45ac0298697075d0016001866727f5000e01b901300124584001821f22d1000e0049161006e404c002912b00ae00b48b88e49082a0c9c8b2803f03e611f424088b1116e458c001815f0ffe00c4103899d027e2f5c8a7911301fa03b4073807b20fa430c022816a807f00dc809802d22e210548b2800922c24ca44db402d8012458401b9013040e453c01681bf014245948b1947d26ed00b601b901300124584103914f0caa26a476d802d007e11f4474885922c60d14018827522de18a4378839d112613fc06d403f806e016c809402d806e404c3cb916f04ea019c8b14009806e404c00481a7014245a48b1862b0a0200148958e4922e200dc8098009034e45a40509163007e459432b81c900061b4c9bb86d9262645b48b5916f0866008c323867f0c361bbc3e18ac90c4d00260b49113006e404c016803f22ca002423e91630a0e036a004c037007e4594002912b001209fc7244009806e404c0b49113007e4594002912b03e622c40af93b9063a1ee2002c0372026016c01b901300ca458c050806122d2120400180790062001483e80ed001205745eb4009806e404c02a90c300c245a4032916301421204001800520fa03b40d180790066027c9234005806e404c0329163014201848b48481000600c40ef81e103ba22cc9278e750fd6078c8b7861d22d6076c32b8079006e404c01880a113523b6c5eb800500aa0164861914f026a002471f92972226052c19e829b100a00cc20e83b305d204a40db87b504da0f5a0efc037202601948b180a10ffa4a040f081dc83b7039c0ef415d8ffa4a040f98525270901960309169006e404c0328037202601848b4806788fa016e02d916480cb06fc464916480c300dc80986672376087c1a3916122e2113c20a9164807f00dc02d9012806f07fc01b847f22ca122c8b48643007e0184895806522c21e540f988b1259a019a032c28b00c307fc01b847f22ca122c01f8065055d00de0ff803700c212149fd4061806e4594030864d0ca245c48a7881b225101860ff815d22ca458c01f800302c244ac400889725020182033c03f02ba000c0ff81db0992131c03390c322da453c151928483c3141c15a406180c20a1208ac5c10749018628381f6806f458c01f81ff006e41f40309165022a078413d889683c305740018801225613240efc45f218504560ae916300c2459408a800280c307fc242916902ce05b4889843922c100de8b181ff007e00dc03085070509018603081de81b70774030d24903c100fe134815d0a4a018400181ff04964594242847f007e45a48b1916d0f2a10e431f80db222641f4004912b0f9e39220aec1ff091a120c244916922ca458c0b691610872)))) (q (q (ReplayFast.packedGroup 6 0xcc02d805d009e029c12680f7278a0e4a02fcfbb03724e84778805f00d21b1c2f890651e8a1d9c1c880de80d300cc02d90650ece0e4400d8f45021a021c81b405f846a41943b3831107220d2a02ec86d05ba09dc03d82d90171013e027825504ca0e12027c04f00a608ca027c06903de017c1ad804f10da0b7c02e82530066031403582cb1ce61f34028897480d700cc15b83b9019e01447e7874280d3017c1ad804f00ba094c98c84b104160b2c1b283df203600ca027c05d009d017e18e800080bb00041c281cd012d016635a948280af029c052404f870a008c211404585e6067a01cc6bd0fe900c616382c3006204649b582b3192a04746464031807e508c08c80590586325c64a81b504aa0cd4415881f25e23e94636402f821a074482a402d804e03a4014c9d10a5a14a48a24027805e14b429490b8801301e400487fb005201e401f80090566017c0168029004e01e4004876d0b8200c401f803880631db4034807100ea1ddc1ba402d80f213c4004402980f20024278802900f24dac96882c7064100a60048029011a022c0bd816d009e009c03c81b5056601544e5802d1e2a1db4257839f0b8200c4155865b0d7e166c022823902ad0116046808b127900c61a388e6804f00c4013803f00e200e6974804e8063002403c84f1004e0584014402780f200fc004806b09e2009c06c812901b600a40b6910d0ce2178403c80dd26d500be882852b217d009e03c800909e201ac02781b50566180c07180cd003600c4014816d01160234022816724ca01540178f15073e0e540848027020249a453f921f0e5d00c603c800909e2033400d82b30c0601ac02781b5007e0264a0092e92526020c05d87e70382015403480310072015c02e406b80f20024278867900d61e9c0b6802880d7002403c803f0566017e02792e900d203b2018c009092210c425b8079007e0acc1c0921922ee00bc070805f01e2152c3bd8031129e08ba02fc03f0a961dec018822f0272403a01cc5830072520a02bc431092201d404c810301a900e61528184805b008c4e58a7d0cf23dd430186150d7e07d48ca808908224fba014c05705660c34051806b01d201e401f800900ee024c004806b010219c403c8077007e03a415980570f2600a40b1809b005a415429581290036272c2e08374805b01ac03c800900ee0acc02b80e901021e4c014838105d205a40928163013600fc474847d013e41440de827d00be02444078e7524b2141c01c90c7107222cc44681f703c602fc2ef81e70e7a18841179061005a417a048c06b00f2002403b82b300ae058c0b48381013620f4092408181d20acc02b80df11d2081203bc2b30cf2185415980e908d20c34048827880d70acc0358079036a01dc01480c900ae0acc0b1809b001201e47ff830d0ce2020408b9177200a1e24063408191d223b47fe94590a564b4412481e480ef01e4004805704023fd447480771ffa03ac04d406b80ae0acc18680810052086c800867900d5020602b8fff05660c3404086e90cf21b9c0bc84b71ff5020602b8de10566039409d900111d24b241088081053a0a841168ff281cb3ffc33c81d0813f3fd4074902a813704b4805407782c201dc4dd405780f20acc03f830d01ca03c408f80ed00ae027c04d4057856601fc186800901da039402b40ed8c9e12dc30a40578566272c078800901da180c02b9109273e442c12d910111d2080c86e40ed856603c400487890c0644243bf939f2215026e03f80f126d6036c96887890efe1e44884910b220e18a43bb925713ba4e7a02bc04f0146027c01f805701360394074809280af027c02286fd009e002403c803f25d201c403a84910862015c070c0db0566272c07184bd0a1a04f204dc0450566026c064c0df11d204ea04dc045013e036c02780a3001201e401f80c9012639a413a90ff00924ddc31591010b361054885877713961db43b585c10c0e0dd40ab809b0a21032604f80db00f206d407880c9001a01540708ff1018e23a47fe80eb8a56092400d40e18dfa002403c809f0566056c0b190e113d60e7c1ca831500ad0326078800913763fd40638ff102c608047fc40c781e20acc04f80db05561b34801861b1fea0024100802902d20e047f782e90a12077445988b1249e4bac96684290e123fec2f486ed0dde4ddc3158801031e4412022c6fd009e002403c809f007e0acc0b6808b25d2011407480c702c2059c064848b0a3e015c1a683171c86099c18a839f1eb2036e16382bd19c10326074816d0012032487c90b7215e14241e181dd21e622c423f92cd21ea190c40040c98012022c04f82b3058e083410d8d43219a42f40488e650dc9031e01f804f0012022c974816d0dfa4bd2022c03f009e002404592e902da01fc37e80a300f2027c159816701264784245851f00ae0d3418b8e4304ce0c541cf8f5911be0112049c2c71a8603d461a404f85860b1c03c809f001213c41598a5501263254356804f2601024e03c803f05664dac06c86ad061a040498082730ff2022c0b081670af24b6c46881088013024c07480db00121ac40b6803f246644b409f409381b6002407e806b00f2027c01f80e302c244b4286801b044e038491991010a5642ea004c0db01fa01ac04f8079007e0acc18681270012024c063905503524144315867b0caa4184294801b0b82) (q (ReplayFast.packedGroup 6 0x5a400480b302ee048c10781b3208500be055806f000a008c0f28075005e0334114402f810e0b1c017404581be19cc33780810afe018c04e94830d420114166841102ca03640f8881702b601f412040dd8156019c45386ad0156460456b86e0816723ec5978359163d01e603c836906ba2ce203ccb4706c22cba030c061000101be03a804302da01bc0cb88c70f5101be0b6816700de02ac00d80810afe02740218161087611c440b870f1e8a023c96d870b00da01e4110834f0f4e19bc38d80c900ee002447d822880f305b40b3809d102e1c3c04080ab003601e43cb81350046007415380b3021a13348f9821523b101be03780ab0899036e27b86f1102d00be0178b4881ab074408240cf8e7e355a066c2bb1631032e02989de81931b5401a804505a5005e00680172636299a063c1a50392418a062c03b01430204057857f0142017e03586ba807700ec02f409780ea006a009c655039a1b7c04e80130036025c062802923f206fc0b09060818b025c0e686550dbe0274009801b0cde1b6c0e28179036607248f5905b13f205840408f61004e01ac03186bb059a048204bc1cd0caa1b7c04e80130ca6025c3378659018a006c0b68161069e00a40e88106818b073432a86df013a004c00d8653012e19bc0e28529018a415482c87c303a22dc2062c1c923ea1f0c0438b70806b00d4153868a817f010c037847f011d02e605f81a5017102fe05f81b302f2479a05fd1ed035247ca05cc1bb03ae479205ac6550cf500ae3d4862f0055013e05a81b3009d02d68eb81a923b102ce05981a5037647d2059d1fb03664802000d2530001011e023800080cb019400040af81ba0002056c12f000102ae12480008143491c000409f8fce000204ec0e30001026e41f8000812f157c000409590320002049d11b0001024620c8000811b044c000408b94aa0002044c5430001020ea3d80008103179c000407b8b32000203cc5c5000101d60db800080c706c4000405789de0002029c59d000101462cd8000809f05e48ea40338002166428c40138a8a0002008c06f0b9d000e009800300220bba009c1f90432018a008c1fb0426408a005c6730cde1c6c15389b5015d00060198013009e0044000801300f2014c028809d0016503c00180ab02a1013e000831d009e014e041801280a30254009c0010026129a027c1e900260cc201fcc77194e483412a403b839206cc0bc904e806f245401d8136805727fc0be400f960e08f400f841d160a00cc2ce8afd0b8206c42ee8ae30fa6003c584401f803e08f457e401f960e007c57c8b05117a152c57f401f960a00cc1b2801f15f61cf416b93f30841007e58287d30a962c1c58482d915fd004600784df006651c4029809500f207540a880c304761f82007c01f1396000400f89cb0d8a0654029800f00220b3c1f783990a3a062200fc4ef0066027400788e1012a00cc061808109be000416c886d02a2061c16d85bd05720fa40658057009d004e03d81af0026014401980370e5622f42d081310c66007c03a803f009e00ac3e9825d014e054c056402b809e0a4c12b827107c2029c28b887b0652211c42e88da803f004c395803703a6168431986a902a6064c0e2801a802706bc0158089006e014c4948033003e008c1f580130146075413780b9030e1ab475486b9018a05044528883039d004e1f58089006e014c49480670026013c0198079028a008c13780b90d5a022c43d887f103e202c0c1810b1116008403f81d101f5022e0e78032811300ac01b892900ce013c019807900a6008c0ea81510172061c115835f109e2442015c033004600aa041c00b012d00de0d7800100a600cc059804f00f2020401b808900a204c4041830303b207b405a92f1278220741c6884d1221020e0408053006601e40598013006e0224098805107d6013c20483d510f6207c041408980a6008c176826f010200dc02980b3009e008c1f5803300f2235c05c403780a600cc059804f00f2020401b808904d60bac97888d706c620841c3885f05f6074c01181d4811300dc0448053006602cc009804f00f20f84015802300a2102443d881f0dee022c041d2f10105022e1438503051900de02980b3009e0a0418192f11042217c01b804f0606014c14081110026014405a82ff039605241bd80b88113014c25040838fa60bd2040c0010bb2020c000808101120bb40f2854b0715022601983fb01121aa4375931b00160042044c6d50d9a4c6c04b801081070004276808328e21de4008408381020bb40e181e4810321b4000407b835e004403ac1ad00a601d203bc14d028501d60d580b280d706d4029800e80d30e54913405f80be41440df91e480bf02840d4905480bb249c62e405b8bea19dc4f4403987760ee412a40118066016c13b8051009e01741dd8fbb00be01a40e8806b10f61024008886d0f9a279c1a5803880d7013c02e803300a609dc0288fbb00be01a426f806b03a2207c978807504b20ec40c94075903e00cc02d805300ba013c126847705b2085a035c28d05ce0314205879910f61ad41fd835e80d3013c02e803300a609dc028805b00d20a3417380a7018a203420540698066016c13b8051009e01741dd806908120f740f583a1030e063416c82fc80d3013c02e803310f221ec43f8829103e202c7c592f100d2096416c815080d3) (ReplayFast.packedGroup 6 0x30c00e400d80c6000c03a800b001201ac2768b790782140c61b8c2f0666026a003c06300ea001c5fd8265186d001e03a8007192e09946c9400780161ce4003800b000601d413286a90326152c6464007801616e4004800309da01d464a8df51daa20c46718913059a01643e240058002018c03a8c351b220fb46c7800300ea002c004806b179e018c61a84ed0136019408a83c11bb220ac40f83330a0635ea000c063000601d4005800900d613b4055800f04ca00e400282c7002600041aa816d02d2058c204887f10860064a2c92e90d520ca453f8fa500424e1c131838124ca009c0ac80df0052039c1124001802e000c007800d02c2000403180050016002402980ab0032464c35483291f4a07040b986f10442009c06180068033022c0074017800600340b384ed013a49a2006c001000613b42488431001e000c00084ed01be19c40308063000a004c005800904ca0b1c04d85ab00d6022c53f80a303220134006401387be238a006c00d033a2e0c60f801191ae08ba006c039105620a440f8879007e10241b18d250a062ed2003c363183d00060078001000613b404d80ab015a001c9bb830506d5001e00184ed001e026c2bf826500ea002c004806b0156001c0878685270a19d44b5835700c200640069459061a05bc36d82d30266046c01a4007800613b400780ab090a0044009400184ca014c00184ed27fa1dc4000806109861a12002c00f04ca018c035800528024be404540058006003c132801b09da001400386c300271aa437040078006003c276800b01560da419482630d521b8404580170b9e037c0b6816104410016001800b0012003c13282c7003613b404d857f00a602ac33a8671000a181c00380130eda240c07f83f701260e6436686db0559004e00184ed013615fc33a8671000a004c303815522ce0e5c21b401380c6002c004854b018608ba003c053001602ac00986db0daa024c9288903072a0e641588007003b009c0b1877f0f2643f2009c7890efe004c877401b8fa6018c005800900ea02ac0cd84b301b20b4c3c487910efe43bc8758013920643c2007c00f0fa6003c00580090026000c03584ed003a2fcc04f83351056207c1998dbf0a06165c65d801b287900761dd8bf2801f01ac480800f1bad006e35688b8801f004c00783df001600241b4858c8027018c02e400f80160b1c004400b8156025a004c00b0006018c0468009015613b403a8af316e62d243e98b6f0cf202041be8f2b0afe1e9c8ca87371daa2c640d082a9008e07d459d860f0eee19841ae81610315002e0018063011a002405584ed00ea002c2188af316e62d2459583630fa6251c5b78b3b0cf2016c20985ff1c21002e0018063011a00240558075020a06041aa837715e62cec5b98947165500260558067000613b403a802304ca026c0448063001e08a43548fa50326275416080090fa6152c5af400995e22d6c4b88b28800b071c01a400380ae0024001806f0141000e004802300ea000c055800b15ae02047b086db0d5a0014018822905822c1a005c009015601d400d80df08a2490c8c091e30f3e1e9c37086ad0fee11ac0e480c7034a14b4806400980ea02ac001800902da002c2288ad7021e02548c086e101161ab43b880d508d5002e046800902da037c05580750036000c0458081020a3d8436d816d000a002c06f803b00c60c340779401003e50da004c0750011002e00590a5037e3faa005c1c903663fa2004c0030116023406a800900164ddc05f80ab08a2113422591e3001a17d40b7843f0256144c01988d480170024055801b00164dd432a8659002600a40b0858e801702ac00d8009011a037c021816102ce023c014806d048a10fc06d87690cb61ba4370808511a9002603180ab003605fc05c803b009e05840b380290caa19ec31480cb21b2147c111803706d223ba001c00901ba00f400180b9096e02ac033808f28b2002c16686ea8017002400180dd0156019c01e80632326023ca2c8265003a04d2001c009007a037400194370189000e004800301560234016802502ce002a016c0dd096e0312012c00902c20374001802d00ea02ac03d814f004a01da016c01326ea020a012c0ab00f6053c06e800900c6464c01e92bd000605b41a78221003600b403c4009801202ac06e803b00a212dc0a7808d0092037ca1b80630c5612a4001801f004a00bc005828900820114300867a808b0a9c01a865900260aaa020c1c5024100be315815b016a00a2012c08d00c618ac05580670132300c974807100521db403983a912b2009406c401f82d2058c014800b81b60942004c0ab01ba00ec02884b7029e023402480df286e12a40018067010201d406a82650652300c05d80090ca6004c373400981aa1c4c132803b01be18ac0aa803500821b54002819b001208a400f87d3056e2c5a004c0f101d206cc7fe400381ba02ac03380750102000c2bf945900be00ec06f84b7009219bca1b842d00160be4387800911da02440d981c9208640a40fd90188017037c339866f019200d49b5800480130be438788ed0122245a001c063013a037404080af0d5a02c405b806f01be50dc238804b008a1b5403480090c1a036414781690005002606e806f0102037ca1b802f01560374002808108e2037c025802303ca027403a80670016015414782f921c2))) (q (ReplayFast.packedGroup 4 0x1ac0064007800602ac00081c1010215fc04680050cf2008c03a800b001201ac27680a31ec24b0c34c86ad0826001c006cbd112f62f0c01c80bc800f16e40ba80a7197e32a464387ab066a13cc2cb81390e7e0302002c0010046018c001800b001201ac2768b850102001405180a71ec21ab460240058002008c031800300ea30dc0468c5d07c202ac0e08051001600240358b85077613b404e8679000a1b84770868d0d3230142098c2b0506034443d8c21103e116c2818c46800b00040118063000601d461b808d18ba0f84005800900d62e1433c84ed0d6a001435686d1180a00ac162816d06fa034c0088c20800b00040118063000601d461b808d18ba0f8404085ab0afe01ac5c283bb0cf213b495d8eab0566311c2cb943d103a207c484887b0f8a102439b8874800302340028001000601d40058007001a0fb46c982650d52064c2a58d7e801b018c03a8c37000601d400580630019001e002800100c6000c03a800b000e30dc006c2650d52064c2a58c2e800f001c40e8829001637d40044007800a00040018075001601ac003823f001a2f4435481930a962f22006c001001a08fc0058009000613b403a83c10a06003c6be83330101003e00280030016002403584ed0156026c04586a906523e94041833328b24e1c1318c0324ca) (q (ReplayFast.packedGroup 3 0x13b40558051011a02042bf81c1000e003495d84bf0dc20acc14c800f059a097c00a82971bb220bc40580f300fe37b405681fc801f000c000867900ea01ac27680ab28b2173c6f6816d01520b4a006c007000602ac00081c101020234028800509da027433c80230016002403a86990d5a104c006945f001e32fc64a8c871f1623944158c79103e116ca1e85971951003e028800f1b2635a41628f8b01ae20ac69d881f08b6140c6e1400f87da16e40618147105620b4418881f0fde244c9b883330a06159c6be80cf1aae0b144048139014a131c298400d8002000c33c80ab03821a6420986ad000a008c03a800b0012) (ReplayFast.packedGroup 0 0xa000c00086790046018c03a800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36112 : (runProg 6 (evenMask 217) (s36112,get4 s36112 0) p36112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h62 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z6742,(R u1 Z3 1)⟩,⟨(R u20 Z994 20),Z4426,Z7804,(R u20 Z994 20)⟩,⟨(R u93 Z1595 93),Z5216,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3618,Z6950,(R u20 Z147 20)⟩,⟨Z1158,Z4650,Z1158,Z1158⟩,⟨Z1850,Z5447,Z1850,Z1850⟩,⟨(R u49 Z2688 49),Z6182,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7137,(R u65 Z434 65)⟩,⟨Z1335,(R Z4807 u72 72),Z1335,Z1335⟩,⟨(R u44 Z2140 44),Z5580,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2961,Z6390,Z2961,Z2961⟩⟩,⟨⟨Z688,(R Z4183 u62 62),Z7523,Z688⟩,⟨(R Z1461 u84 84),Z5068,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3059 64),Z6548,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z6803,(R u65 Z29 65)⟩,⟨(R u20 Z1010 20),Z4471,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5245 u62 62),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6031,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3684,Z6990,Z244⟩,⟨Z1192,Z4683,Z1192,Z1192⟩,⟨(R u109 Z1917 109),Z5472,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u102 Z2770 102),Z6220,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u76 Z496 76),(R Z3990 u72 72),Z7235,(R u76 Z496 76)⟩,⟨Z1366,(R Z4828 u72 72),Z1366,Z1366⟩,⟨Z2187,Z5616,Z2187,Z2187⟩,⟨Z2988,Z6428,Z2988,Z2988⟩⟩,⟨⟨Z750,Z4227,Z7570,Z750⟩,⟨(R u93 Z1490 93),Z5109,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z5777 u62 62),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u128 128),Z6584,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z6829,(R u65 Z64 65)⟩,⟨Z1096,Z4516,Z1096,Z1096⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6092,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3741,Z7082,Z308⟩,⟨(R u20 Z1212 20),(R Z4723 u62 62),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u102 Z1975 102),Z5510,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2818 120),Z6270,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4031 u72 72),Z7347,(R Z537 u12 12)⟩,⟨Z1402,(R Z4852 u72 72),Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z5658,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3020,Z6462,Z3020,Z3020⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,Z7637,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),Z5133,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z5851,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,Z6861,(R u1 Z101 1)⟩,⟨Z1134,Z4552,Z1134,Z1134⟩,⟨(R u44 Z1826 44),Z5420,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2615 113),Z6130,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z3820,Z7102,Z356⟩,⟨(R u93 Z1287 93),(R Z4767 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2035 39),Z5539,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6358,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4136,Z7501,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u20 Z1422 20),(R Z4889 u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5699,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3038,Z6502,Z3038,Z3038⟩⟩,⟨⟨(R u20 Z941 20),Z4375,Z7709,(R u20 Z941 20)⟩,⟨(R u29 Z1557 29),(R Z5176 u62 62),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),Z5958,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,Z6756,(R u1 Z16 1)⟩,⟨(R u20 Z998 20),Z4444,Z7844,(R u20 Z998 20)⟩,⟨(R Z1627 u16 16),Z5223,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z6006,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3633,Z6959,(R Z163 u12 12)⟩,⟨Z1170,Z4655,Z1170,Z1170⟩,⟨Z1857,Z5453,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6190,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3880,Z7149,Z455⟩,⟨Z1348,(R Z4812 u72 72),Z1348,Z1348⟩,⟨(R u44 Z2152 44),Z5593,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2970,Z6404,Z2970,Z2970⟩⟩,⟨⟨(R Z695 u16 16),Z4195,Z7534,(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5089,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z5744,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6556,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z6809,Z35⟩,⟨Z1042,Z4491,Z1042,Z1042⟩,⟨(R Z1733 u38 38),Z5253,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3707,Z7029,(R Z270 u38 38)⟩,⟨Z1196,Z4689,Z1196,Z1196⟩,⟨(R u102 Z1957 102),(R Z5492 u62 62),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6238,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨(R u76 Z500 76),(R Z3999 u72 72),Z7307,(R u76 Z500 76)⟩,⟨Z1380,(R Z4835 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2197 44),Z5637,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2992,Z6436,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4234,Z7576,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1494 93),Z5114,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z5782,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6596,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z6834,(R u65 Z68 65)⟩,⟨Z1111,Z4531,Z1111,Z1111⟩,⟨Z1800,Z5297,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6113,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3767,Z7086,(R u39 Z315 39)⟩,⟨(R Z1225 u56 56),(R Z4729 u62 62),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1984 39),Z5518,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2831,Z6278,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4042 u62 62) u72 72),Z7375,(R u76 Z547 76)⟩,⟨Z1407,(R (R Z4857 u62 62) u72 72),Z1407,Z1407⟩,⟨(R u44 Z2244 44),Z5666,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3024,Z6474,Z3024,Z3024⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4343,Z7641,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5141,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z5856,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3259 u128 128),Z6668,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,Z6888,(R u65 Z115 65)⟩,⟨Z1139,Z4565,Z1139,Z1139⟩,⟨Z1830,(R Z5429 u62 62),Z1830,Z1830⟩,⟨(R u20 Z2637 20),Z6138,(R u20 Z2637 20),(R u20 Z2637 20)⟩⟩,⟨⟨Z363,Z3825,Z7110,Z363⟩,⟨Z1307,(R Z4773 u72 72),Z1307,Z1307⟩,⟨(R (R Z2056 u38 38) u56 56),Z5546,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6365,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4147,Z7506,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u20 Z1431 20),(R Z4895 u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2300 45),(R Z5707 u62 62),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3046,Z6514,Z3046,Z3046⟩⟩,⟨⟨Z979,Z4395,Z7738,Z979⟩,⟨(R u29 Z1567 29),(R Z5181 u62 62),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),Z5966,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,Z6722,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z6793,(R u65 Z21 65)⟩,⟨(R u20 Z1002 20),Z4452,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u80 Z1646 80),Z5230,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2522,Z6014,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z6974,(R u1 Z195 1)⟩,⟨Z1175,Z4664,Z1175,Z1175⟩,⟨(R Z1866 u108 108),Z5459,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6198,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z478,Z3884,Z7202,Z478⟩,⟨Z1354,(R Z4819 u72 72),Z1354,Z1354⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨Z2976,Z6410,Z2976,Z2976⟩⟩,⟨⟨Z714,Z4200,Z7541,Z714⟩,⟨(R u29 Z1481 29),Z5097,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2329,Z5751,Z2329,Z2329⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6564,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z6815,(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z4502,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1749 102),Z5262,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2554 113),Z6062,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3725,Z7054,(R u102 Z283 102)⟩,⟨Z1200,Z4699,Z1200,Z1200⟩,⟨(R u102 Z1966 102),(R Z5497 u62 62),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2778,Z6248,Z2778,Z2778⟩⟩,⟨⟨Z504,(R Z4008 u72 72),Z7312,Z504⟩,⟨Z1386,(R Z4839 u72 72),Z1386,Z1386⟩,⟨Z2215,Z5644,Z2215,Z2215⟩,⟨Z2996,Z6450,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4247 u62 62),Z7583,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1498 93),Z5121,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z5838,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6614,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3539,Z6840,Z87⟩,⟨Z1118,Z4542,Z1118,Z1118⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3793,Z7092,Z343⟩,⟨(R u120 Z1242 120),(R Z4753 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u39 Z1993 39),Z5526,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2870 120),Z6286,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z554,(R Z4047 u72 72),Z7490,Z554⟩,⟨Z1411,(R Z4865 u72 72),Z1411,Z1411⟩,⟨(R u44 Z2250 44),Z5671,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3029,Z6482,Z3029,Z3029⟩⟩,⟨⟨Z926,Z4351,Z7661,Z926⟩,⟨(R u93 Z1534 93),(R Z5146 u62 62),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R Z5866 u62 62),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u64 Z3270 64),Z6680,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z6895,(R u65 Z125 65)⟩,⟨Z1143,Z4572,Z1143,Z1143⟩,⟨Z1834,Z5436,Z1834,Z1834⟩,⟨(R u120 Z2660 120),Z6150,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z372,Z3848,Z7116,Z372⟩,⟨Z1322,(R Z4781 u72 72),Z1322,Z1322⟩,⟨(R u120 Z2073 120),(R Z5570 u62 62),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),Z6370,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4163,Z7510,Z618⟩,⟨Z1443,(R Z4902 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2312 45),Z5714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3050,Z6524,Z3050,Z3050⟩⟩,⟨⟨(R Z984 u84 84),Z4410,Z7761,(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z5186,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z5978,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,Z6732,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z6797,(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),(R Z4464 u62 62),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z6983,(R u65 Z221 65)⟩,⟨Z1184,Z4671,Z1184,Z1184⟩,⟨(R Z1870 u108 108),Z5466,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6212,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z3978 u72 72),Z7207,(R u76 Z486 76)⟩,⟨Z1358,(R (R Z4824 u62 62) u72 72),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z5610,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2984,Z6416,Z2984,Z2984⟩⟩,⟨⟨(R Z745 u16 16),Z4208,Z7555,(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),Z5103,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z5771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3082,Z6578,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z6821,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4510,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1754,Z5272,Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3733,Z7059,(R u102 Z293 102)⟩,⟨Z1204,(R Z4704 u62 62),Z1204,Z1204⟩,⟨(R u102 Z1971 102),Z5502,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u39 Z2807 39),Z6256,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z531,(R Z4023 u72 72),Z7332,Z531⟩,⟨Z1395,(R Z4846 u72 72),Z1395,Z1395⟩,⟨Z2235,Z5651,Z2235,Z2235⟩,⟨Z3005,Z6457,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4314,Z7606,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1502 29),Z5126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z5844,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3206 u128 128),Z6624,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z6852,(R u1 Z91 1)⟩,⟨Z1127,(R Z4547 u62 62),Z1127,Z1127⟩,⟨Z1821,(R Z5310 u62 62),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6123,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3813,Z7097,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),(R Z4762 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2001 39),Z5532,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2878 120),Z6352,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z564,Z4124,Z7495,Z564⟩,⟨(R u20 Z1415 20),(R Z4884 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2263 44),Z5693,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3033,Z6494,Z3033,Z3033⟩⟩,⟨⟨(R Z932 u84 84),Z4366,Z7697,(R Z932 u84 84)⟩,⟨Z1553,Z5152,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z5919,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z6692,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z6924,(R u65 Z129 65)⟩,⟨Z1147,(R Z4584 u62 62),Z1147,Z1147⟩,⟨(R u44 Z1838 44),(R Z5441 u62 62),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2671 120),Z6160,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z378 u16 16),Z3854,Z7122,(R Z378 u16 16)⟩,⟨Z1329,(R Z4800 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R Z5575 u62 62),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z6382,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4171,Z7516,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1451 76),Z5062,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2316 109),Z5733,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,Z6536,Z3054,Z3054⟩⟩,⟨⟨(R u20 Z990 20),(R Z4416 u62 62),Z7774,(R u20 Z990 20)⟩,⟨(R u93 Z1591 93),Z5208,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z5986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z6743,(R u1 Z5 1)⟩,⟨(R u20 Z995 20),Z4427,Z7805,(R u20 Z995 20)⟩,⟨Z1604,Z5217,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3619,Z6951,(R u20 Z153 20)⟩,⟨Z1161,Z4651,Z1161,Z1161⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6184,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7139,(R u65 Z440 65)⟩,⟨Z1342,(R Z4808 u72 72),Z1342,Z1342⟩,⟨Z2145,(R Z5584 u62 62),Z2145,Z2145⟩,⟨Z2962,Z6394,Z2962,Z2962⟩⟩,⟨⟨(R Z692 u16 16),Z4186,Z7525,(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5070,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z5740,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3060 44),Z6550,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z6806,(R u65 Z30 65)⟩,⟨(R u20 Z1011 20),Z4472,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6034,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3686,Z6993,Z247⟩,⟨Z1193,(R Z4686 u62 62),Z1193,Z1193⟩,⟨(R u102 Z1951 102),Z5488,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 Z2771 120),Z6222,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z497 76),(R Z3994 u72 72),Z7249,(R u76 Z497 76)⟩,⟨Z1368,(R Z4831 u72 72),Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z5633,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,Z6430,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),Z4229,Z7572,(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),Z5110,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z5778,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6588,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z6830,(R u65 Z65 65)⟩,⟨Z1101,Z4526,Z1101,Z1101⟩,⟨(R u39 Z1770 39),Z5293,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),Z6094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3756,Z7083,(R u39 Z309 39)⟩,⟨(R u20 Z1213 20),(R Z4724 u62 62),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u102 Z1976 102),Z5514,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2820 120),Z6272,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4032 u72 72),Z7351,(R u76 Z542 76)⟩,⟨Z1403,(R Z4853 u72 72),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z5660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3021,Z6464,Z3021,Z3021⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4328,Z7638,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5136 u62 62),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z5852 u62 62),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3216 64),Z6662,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,Z6872,(R u1 Z102 1)⟩,⟨Z1135,Z4561,Z1135,Z1135⟩,⟨(R u44 Z1827 44),Z5425,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3821,Z7105,Z357⟩,⟨(R u93 Z1292 93),(R Z4769 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2037 39),(R Z5540 u62 62),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6359,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4138,Z7502,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u20 Z1424 20),(R Z4891 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5700 u62 62),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3042,Z6504,Z3042,Z3042⟩⟩,⟨⟨(R u20 Z945 20),Z4378,Z7725,(R u20 Z945 20)⟩,⟨(R u29 Z1564 29),Z5177,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z5960,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z6718,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6771,(R u1 Z18 1)⟩,⟨(R u20 Z999 20),Z4447,Z7846,(R u20 Z999 20)⟩,⟨(R u80 Z1638 80),Z5224,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3635,Z6963,(R u76 Z176 76)⟩,⟨Z1171,Z4656,Z1171,Z1171⟩,⟨Z1860,Z5454,Z1860,Z1860⟩,⟨Z2731,Z6192,Z2731,Z2731⟩⟩,⟨⟨Z459,Z3881,Z7150,Z459⟩,⟨Z1349,(R Z4814 u72 72),Z1349,Z1349⟩,⟨Z2154,(R Z5596 u62 62),Z2154,Z2154⟩,⟨(R Z2972 u62 62),Z6406,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z696,Z4196,Z7535,Z696⟩,⟨(R u29 Z1476 29),Z5091,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),(R Z5745 u62 62),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3065 64),Z6558,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z6810,(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4492,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1734 u38 38),(R Z5256 u62 62),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2551 113),Z6052,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3710,Z7039,(R Z273 u38 38)⟩,⟨Z1197,Z4691,Z1197,Z1197⟩,⟨(R u102 Z1962 102),Z5493,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u120 Z2775 120),Z6242,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4002 u72 72),Z7308,(R u76 Z501 76)⟩,⟨Z1381,(R (R Z4836 u62 62) u72 72),Z1381,Z1381⟩,⟨(R u44 Z2198 44),Z5638,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2993,Z6438,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z806 80),Z4235,Z7579,(R u80 Z806 80)⟩,⟨(R u93 Z1495 93),Z5116,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z5786 u62 62),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z6836,(R u65 Z69 65)⟩,⟨Z1114,Z4532,Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z5298,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6114,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3769,Z7087,(R u39 Z320 39)⟩,⟨Z1229,(R Z4730 u62 62),Z1229,Z1229⟩,⟨(R u39 Z1986 39),(R Z5519 u62 62),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R Z2839 u103 103),Z6280,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4043 u62 62) u72 72),Z7390,(R u76 Z548 76)⟩,⟨Z1408,(R Z4858 u72 72),Z1408,Z1408⟩,⟨(R u44 Z2245 44),Z5667,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3025,Z6476,Z3025,Z3025⟩⟩,⟨⟨Z883,Z4345,Z7643,Z883⟩,⟨(R u93 Z1531 93),Z5142,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R Z5860 u62 62),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3260 u128 128),Z6674,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,Z6889,(R u65 Z116 65)⟩,⟨Z1140,Z4567,Z1140,Z1140⟩,⟨Z1831,Z5430,Z1831,Z1831⟩,⟨(R u20 Z2648 20),Z6140,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z365,Z3830,Z7112,Z365⟩,⟨Z1309,(R Z4777 u72 72),Z1309,Z1309⟩,⟨(R u102 Z2067 102),(R Z5549 u62 62),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6366,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z605 76),Z4148,Z7507,(R u76 Z605 76)⟩,⟨(R Z1436 u12 12),(R (R Z4896 u62 62) u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2305 45),Z5710,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3047,Z6516,Z3047,Z3047⟩⟩,⟨⟨Z980,Z4396,Z7739,Z980⟩,⟨(R u29 Z1568 29),Z5182,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z5968,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3326,Z6723,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z6794,(R u65 Z22 65)⟩,⟨(R u20 Z1003 20),Z4459,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u80 Z1649 80),Z5232,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2523 49),Z6016,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z6979,(R u1 Z200 1)⟩,⟨Z1179,(R Z4666 u62 62),Z1179,Z1179⟩,⟨Z1867,Z5461,Z1867,Z1867⟩,⟨(R (R Z2757 u38 38) u56 56),Z6200,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z480 u12 12),Z3885,Z7203,(R Z480 u12 12)⟩,⟨Z1355,(R Z4820 u72 72),Z1355,Z1355⟩,⟨Z2171,Z5605,Z2171,Z2171⟩,⟨Z2978,Z6412,Z2978,Z2978⟩⟩,⟨⟨Z722,Z4202,Z7542,Z722⟩,⟨(R u29 Z1483 29),Z5099,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z5752 u62 62),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6570,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z6818,(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z4506 u62 62),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1750 102),Z5263,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2555 113),Z6066,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3726,Z7055,Z290⟩,⟨Z1201,(R Z4701 u62 62),Z1201,Z1201⟩,⟨(R u102 Z1967 102),Z5498,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2780 102),Z6250,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z510,(R Z4010 u72 72),Z7314,Z510⟩,⟨Z1388,(R Z4842 u72 72),Z1388,Z1388⟩,⟨Z2229,(R Z5645 u62 62),Z2229,Z2229⟩,⟨Z2997,Z6452,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4250,Z7584,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1499 93),Z5122,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z5840,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6616,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z6842,Z88⟩,⟨Z1119,Z4543,Z1119,Z1119⟩,⟨(R Z1817 u103 103),Z5304,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6119,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3794,Z7093,(R Z347 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4757 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z1996 39),Z5527,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2872 120),Z6288,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z555,(R Z4048 u72 72),Z7491,Z555⟩,⟨Z1412,(R (R Z4866 u62 62) u72 72),Z1412,Z1412⟩,⟨(R u44 Z2253 44),Z5688,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3030,Z6484,Z3030,Z3030⟩⟩,⟨⟨Z927,Z4358,Z7680,Z927⟩,⟨(R u93 Z1535 93),Z5147,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 Z2446 44),Z5867,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3271 64),Z6682,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z6903,(R u65 Z126 65)⟩,⟨Z1144,Z4579,Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z5437,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2665 120),Z6154,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z374 u16 16),Z3850,Z7118,(R Z374 u16 16)⟩,⟨Z1323,(R (R Z4782 u62 62) u72 72),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5571,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6372,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4165,Z7512,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1445 76),(R (R Z4903 u62 62) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),(R Z5715 u62 62),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z6528,Z3051,Z3051⟩⟩,⟨⟨(R Z985 u84 84),Z4411,Z7770,(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5190 u62 62),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z6734,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,Z6798,(R u65 Z26 65)⟩,⟨(R u20 Z1007 20),Z4466,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5240,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6024,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z6984,(R u65 Z227 65)⟩,⟨Z1186,Z4674,Z1186,Z1186⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨(R u120 Z2764 120),Z6214,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z3979 u72 72),Z7209,(R u76 Z488 76)⟩,⟨Z1359,(R Z4825 u72 72),Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z5612,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2985,Z6418,Z2985,Z2985⟩⟩,⟨⟨(R Z746 u16 16),Z4211,Z7559,(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),Z5104,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5772 u62 62),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3087,Z6579,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z6823,(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z4511,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1755 102),Z5274,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2574,Z6082,Z2574,Z2574⟩⟩,⟨⟨(R Z294 u72 72),Z3735,Z7060,(R Z294 u72 72)⟩,⟨(R u20 Z1206 20),Z4706,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u102 Z1972 102),(R Z5506 u62 62),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2809 u56 56),Z6258,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4027 u72 72),Z7334,(R Z533 u12 12)⟩,⟨Z1396,(R (R Z4847 u62 62) u72 72),Z1396,Z1396⟩,⟨(R Z2236 u108 108),(R Z5652 u62 62),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3006,Z6458,Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,Z7625,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5127,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5845 u62 62),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3207 u128 128),Z6654,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z6854,(R u1 Z92 1)⟩,⟨Z1128,(R Z4548 u62 62),Z1128,Z1128⟩,⟨Z1822,Z5311,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6124,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3814,Z7098,(R (R Z351 u72 72) u103 103)⟩,⟨Z1278,(R Z4763 u72 72),Z1278,Z1278⟩,⟨(R u39 Z2002 39),Z5535,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2879 120),Z6354,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4130,Z7496,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1417,(R Z4886 u72 72),Z1417,Z1417⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5695,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3034,Z6496,Z3034,Z3034⟩⟩,⟨⟨(R Z933 u84 84),Z4367,Z7699,(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5154,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),Z5939,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z6694,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z6946,(R u65 Z130 65)⟩,⟨Z1148,Z4587,Z1148,Z1148⟩,⟨Z1845,Z5442,Z1845,Z1845⟩,⟨(R Z2678 u84 84),Z6170,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z379 u16 16),Z3855,Z7125,(R Z379 u16 16)⟩,⟨Z1330,(R Z4801 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5576,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6384,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4178,Z7517,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1452,Z5063,Z1452,Z1452⟩,⟨(R u109 Z2317 109),Z5735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3055 44),Z6538,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u20 Z991 20),Z4418,Z7783,(R u20 Z991 20)⟩,⟨(R u93 Z1592 93),Z5211,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z5988,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,Z6738,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z6745,(R u1 Z9 1)⟩,⟨(R u20 Z996 20),Z4432,Z7810,(R u20 Z996 20)⟩,⟨Z1606,(R Z5220 u62 62),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z5998,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z154,Z3620,Z6956,Z154⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z1854,Z5449,Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6186,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7143,(R u65 Z446 65)⟩,⟨Z1344,(R Z4810 u72 72),Z1344,Z1344⟩,⟨(R u44 Z2150 44),Z5585,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2967 u62 62),Z6396,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z693 u16 16),Z4187,Z7531,(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5071 u62 62),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z5741 u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3062 44),Z6552,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z6807,(R u65 Z31 65)⟩,⟨(R u20 Z1014 20),Z4487,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5247,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6036,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3688,Z7001,Z249⟩,⟨Z1194,(R Z4687 u62 62),Z1194,Z1194⟩,⟨(R u102 Z1954 102),Z5489,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6224,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u76 Z498 76),(R Z3996 u72 72),Z7269,(R u76 Z498 76)⟩,⟨Z1369,(R Z4832 u72 72),Z1369,Z1369⟩,⟨Z2189,Z5635,Z2189,Z2189⟩,⟨Z2990,Z6432,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z759 80),Z4231,Z7573,(R u80 Z759 80)⟩,⟨(R u93 Z1492 93),Z5112,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5780,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3102 u108 108),Z6590,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z6831,(R u65 Z66 65)⟩,⟨Z1107,Z4527,Z1107,Z1107⟩,⟨Z1789,Z5295,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6102,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3763,Z7084,(R u39 Z310 39)⟩,⟨Z1215,Z4727,Z1215,Z1215⟩,⟨(R u39 Z1981 39),Z5515,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2822 120),Z6274,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4038 u72 72),Z7362,(R u76 Z544 76)⟩,⟨Z1404,(R Z4854 u72 72),Z1404,Z1404⟩,⟨Z2241,(R Z5661 u62 62),Z2241,Z2241⟩,⟨Z3022,Z6470,Z3022,Z3022⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,Z7639,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5137,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z5854,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,Z6664,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z6876,(R u1 Z103 1)⟩,⟨Z1137,Z4563,Z1137,Z1137⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3823,Z7107,Z359⟩,⟨(R u93 Z1293 93),(R Z4770 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2039 39),Z5541,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2889 120),Z6360,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4142,Z7503,(R u76 Z599 76)⟩,⟨Z1426,(R (R Z4892 u62 62) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2297 45),Z5701,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z6510,Z3043,Z3043⟩⟩,⟨⟨Z954,Z4380,Z7733,Z954⟩,⟨(R u29 Z1565 29),Z5178,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z5962,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3323,Z6719,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6773,(R u65 Z19 65)⟩,⟨(R u20 Z1000 20),Z4450,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u80 Z1640 80),Z5225,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3637,Z6965,(R u76 Z182 76)⟩,⟨Z1172,Z4662,Z1172,Z1172⟩,⟨Z1863,Z5457,Z1863,Z1863⟩,⟨Z2734,Z6194,Z2734,Z2734⟩⟩,⟨⟨Z465,Z3882,Z7161,Z465⟩,⟨Z1352,(R Z4815 u72 72),Z1352,Z1352⟩,⟨Z2156,Z5598,Z2156,Z2156⟩,⟨Z2973,Z6407,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z708 80),Z4198,Z7537,(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),Z5095,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z5746,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3066 44),Z6560,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z6812,(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),Z4494,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1735 u38 38),Z5258,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2552 113),Z6054,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3715,Z7040,Z281⟩,⟨Z1198,Z4692,Z1198,Z1198⟩,⟨(R u102 Z1963 102),Z5494,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6244,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z502,(R Z4006 u72 72),Z7309,Z502⟩,⟨Z1382,(R Z4837 u72 72),Z1382,Z1382⟩,⟨(R u44 Z2199 44),(R Z5641 u62 62),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2994,Z6440,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z807 80),Z4243,Z7580,(R u80 Z807 80)⟩,⟨(R u93 Z1496 93),Z5117,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5787,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6608,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z6837,(R u65 Z70 65)⟩,⟨Z1116,Z4534,Z1116,Z1116⟩,⟨(R Z1813 u103 103),Z5300,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6115,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,Z3773,Z7089,Z321⟩,⟨(R u120 Z1231 120),(R Z4731 u62 62),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u39 Z1987 39),Z5520,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2867 120),Z6282,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z550,(R (R Z4044 u62 62) u72 72),Z7395,Z550⟩,⟨Z1409,(R Z4862 u72 72),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z5669,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3026,Z6478,Z3026,Z3026⟩⟩,⟨⟨(R u20 Z894 20),Z4347,Z7652,(R u20 Z894 20)⟩,⟨(R u93 Z1532 93),Z5143,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z5861,Z2435,Z2435⟩,⟨(R Z3261 u128 128),Z6676,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z6891,(R u65 Z117 65)⟩,⟨Z1141,Z4568,Z1141,Z1141⟩,⟨(R u44 Z1832 44),Z5432,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2649 u56 56),Z6146,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z366,Z3843,Z7113,Z366⟩,⟨Z1315,(R Z4778 u72 72),Z1315,Z1315⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5550,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z2893,Z6367,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4150,Z7508,(R u80 (R u76 Z608 76) 80)⟩,⟨Z1440,(R Z4897 u72 72),Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z5711,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3048,Z6518,Z3048,Z3048⟩⟩,⟨⟨Z981,Z4402,Z7742,Z981⟩,⟨(R u29 Z1569 29),Z5184,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2499 49),Z5974,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3327,Z6725,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z6795,(R u65 Z23 65)⟩,⟨(R u20 Z1004 20),(R Z4462 u62 62),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1654 u128 128),(R Z5233 u62 62),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,Z6980,(R u1 Z201 1)⟩,⟨Z1180,(R Z4667 u62 62),Z1180,Z1180⟩,⟨(R Z1868 u108 108),(R Z5462 u62 62),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6204,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z481 u12 12),Z3887,Z7204,(R Z481 u12 12)⟩,⟨Z1356,(R Z4821 u72 72),Z1356,Z1356⟩,⟨Z2179,(R Z5606 u62 62),Z2179,Z2179⟩,⟨Z2979,Z6414,Z2979,Z2979⟩⟩,⟨⟨Z724,Z4206,Z7543,Z724⟩,⟨(R u93 Z1484 93),(R Z5100 u62 62),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z5768,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u44 Z3072 44),Z6571,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z6819,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z4507 u62 62),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5265,Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6068,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3729,Z7056,(R u102 Z291 102)⟩,⟨(R u20 Z1202 20),(R Z4702 u62 62),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u102 Z1968 102),Z5500,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2787,Z6252,Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4012 u72 72),Z7320,Z512⟩,⟨Z1391,(R Z4843 u72 72),Z1391,Z1391⟩,⟨Z2232,Z5646,Z2232,Z2232⟩,⟨Z2998,Z6454,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4251,Z7586,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1500,Z5124,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5841 u62 62),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3202,Z6620,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z6848,(R u1 Z89 1)⟩,⟨Z1121,Z4544,Z1121,Z1121⟩,⟨Z1818,(R Z5305 u62 62),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6120,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3799,Z7095,(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,(R Z4758 u72 72),Z1254,Z1254⟩,⟨(R u39 Z1998 39),(R Z5530 u62 62),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2873 120),Z6350,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z556,Z4122,Z7492,Z556⟩,⟨Z1413,(R Z4867 u72 72),Z1413,Z1413⟩,⟨(R u44 Z2254 44),Z5690,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3031,Z6486,Z3031,Z3031⟩⟩,⟨⟨(R Z930 u84 84),(R Z4362 u62 62),Z7688,(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),Z5150,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z5868 u62 62),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u64 Z3274 64),Z6684,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z6905,(R u65 Z127 65)⟩,⟨Z1145,Z4580,Z1145,Z1145⟩,⟨(R u44 Z1836 44),Z5438,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2666 120),Z6156,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3852,Z7119,(R Z375 u16 16)⟩,⟨Z1327,(R Z4783 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5572,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6378,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4167,Z7513,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,Z5058,Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,Z6534,Z3052,Z3052⟩⟩,⟨⟨(R Z986 u84 84),(R Z4414 u62 62),Z7772,(R Z986 u84 84)⟩,⟨(R u93 Z1583 93),Z5191,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z5982,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z6800,(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),Z4467,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5241,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6029,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z6986,(R u65 Z232 65)⟩,⟨Z1187,Z4675,Z1187,Z1187⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5470,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2768 102),Z6216,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u76 Z489 76),(R Z3982 u72 72),Z7215,(R u76 Z489 76)⟩,⟨Z1360,(R Z4826 u72 72),Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z5614,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2986,Z6420,Z2986,Z2986⟩⟩,⟨⟨(R Z747 u16 16),Z4212,Z7567,(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5105,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z5774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,Z6580,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z6824,(R u65 Z62 65)⟩,⟨Z1091,Z4514,Z1091,Z1091⟩,⟨(R u102 Z1756 102),(R Z5275 u62 62),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2575,Z6086,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3738,Z7062,Z300⟩,⟨(R u20 Z1207 20),Z4707,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u102 Z1973 102),Z5507,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2815 120),Z6260,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4028 u72 72),Z7341,(R Z534 u12 12)⟩,⟨Z1400,(R Z4848 u72 72),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z5653,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3009,Z6459,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,Z7634,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5128,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5846,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3208 u128 128),Z6656,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z6857,(R u1 Z99 1)⟩,⟨Z1132,Z4550,Z1132,Z1132⟩,⟨(R u44 Z1823 44),(R Z5312 u62 62),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),Z6126,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3816,Z7099,(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R Z4765 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2003 39),Z5536,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2882 120),Z6356,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4134,Z7498,(R u76 Z593 76)⟩,⟨(R u20 Z1418 20),(R (R Z4887 u62 62) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5696 u62 62),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3035,Z6498,Z3035,Z3035⟩⟩,⟨⟨Z934,Z4370,Z7703,Z934⟩,⟨(R u29 Z1555 29),(R Z5155 u62 62),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5954,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z6947,Z139⟩,⟨Z1154,Z4588,Z1154,Z1154⟩,⟨Z1847,Z5443,Z1847,Z1847⟩,⟨Z2681,Z6172,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3856,Z7126,Z406⟩,⟨Z1332,(R Z4802 u72 72),Z1332,Z1332⟩,⟨(R u109 Z2122 109),Z5578,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6386,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4179,Z7520,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1455 76),Z5066,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),(R Z5736 u62 62),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3057 64),Z6540,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4419,Z7789,(R u20 Z992 20)⟩,⟨(R u93 Z1593 93),Z5212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z5990,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,Z6739,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3392,Z6752,(R u1 Z15 1)⟩,⟨(R u20 Z997 20),Z4443,Z7835,(R u20 Z997 20)⟩,⟨(R u64 Z1624 64),Z5221,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),Z6000,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3632,Z6957,(R u20 Z160 20)⟩,⟨Z1169,Z4654,Z1169,Z1169⟩,⟨Z1856,(R Z5452 u62 62),Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6188,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7146,(R u65 Z452 65)⟩,⟨Z1347,(R (R Z4811 u62 62) u72 72),Z1347,Z1347⟩,⟨(R u44 Z2151 44),(R Z5586 u62 62),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2969 u62 62),Z6402,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4194,Z7533,(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),Z5088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5742,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3063 64),Z6554,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z6808,(R u65 Z34 65)⟩,⟨(R u20 Z1015 20),Z4490,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3691,Z7010,Z261⟩,⟨Z1195,(R Z4688 u62 62),Z1195,Z1195⟩,⟨(R u102 Z1956 102),Z5491,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u120 Z2773 120),Z6226,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z3998 u72 72),Z7285,(R u76 Z499 76)⟩,⟨Z1370,(R Z4833 u72 72),Z1370,Z1370⟩,⟨(R u44 Z2193 44),(R Z5636 u62 62),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2991,Z6434,Z2991,Z2991⟩⟩,⟨⟨Z776,Z4232,Z7575,Z776⟩,⟨(R u93 Z1493 93),(R Z5113 u62 62),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5781 u62 62),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6592,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z6833,(R u65 Z67 65)⟩,⟨Z1108,Z4530,Z1108,Z1108⟩,⟨Z1799,(R Z5296 u62 62),Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6108,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3765,Z7085,Z314⟩,⟨(R u20 Z1218 20),Z4728,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1983 39),Z5516,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2828,Z6276,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z545 76),(R Z4039 u72 72),Z7367,(R u76 Z545 76)⟩,⟨Z1406,(R Z4856 u72 72),Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z5662,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3023,Z6472,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,Z7640,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R Z5855 u62 62),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3258 u128 128),Z6666,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z6887,(R u1 Z104 1)⟩,⟨Z1138,Z4564,Z1138,Z1138⟩,⟨(R u44 Z1829 44),Z5428,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2628,Z6136,Z2628,Z2628⟩⟩,⟨⟨Z360,Z3824,Z7109,Z360⟩,⟨Z1304,(R Z4771 u72 72),Z1304,Z1304⟩,⟨Z2048,Z5545,Z2048,Z2048⟩,⟨(R (R u120 Z2890 120) u128 128),Z6362,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4146,Z7504,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u20 Z1428 20),(R Z4893 u72 72),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2298 45),(R Z5705 u62 62),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z6512,Z3044,Z3044⟩⟩,⟨⟨Z962,Z4394,Z7735,Z962⟩,⟨(R u29 Z1566 29),Z5180,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),Z5964,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3324,Z6721,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6777,(R u65 Z20 65)⟩,⟨(R u20 Z1001 20),Z4451,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u80 Z1644 80),Z5229,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2521 113),Z6012,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3639,Z6971,(R (R Z190 u72 72) u84 84)⟩,⟨Z1173,Z4663,Z1173,Z1173⟩,⟨(R Z1865 u108 108),Z5458,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6196,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z476,Z3883,Z7165,Z476⟩,⟨Z1353,(R Z4816 u72 72),Z1353,Z1353⟩,⟨Z2161,Z5601,Z2161,Z2161⟩,⟨Z2975,Z6408,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z711 80),Z4199,Z7540,(R u80 Z711 80)⟩,⟨(R u29 Z1479 29),Z5096,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2328 109),(R Z5750 u62 62),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3068 44),Z6562,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z6813,(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z4495,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6058,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3719,Z7042,(R u102 Z282 102)⟩,⟨Z1199,Z4698,Z1199,Z1199⟩,⟨(R u102 Z1965 102),Z5496,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2777 102),Z6246,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z503,(R Z4007 u72 72),Z7311,Z503⟩,⟨Z1383,(R Z4838 u72 72),Z1383,Z1383⟩,⟨Z2209,Z5642,Z2209,Z2209⟩,⟨Z2995,Z6444,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4246 u62 62),Z7582,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1497 93),Z5120,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5788 u62 62),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6610,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,Z6839,(R u65 Z71 65)⟩,⟨Z1117,Z4535,Z1117,Z1117⟩,⟨(R Z1814 u103 103),(R Z5301 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z6116,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3774,Z7091,Z340⟩,⟨(R u120 Z1236 120),(R Z4732 u62 62),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u39 Z1989 39),Z5521,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2869 120),Z6284,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z551,(R Z4046 u72 72),Z7489,Z551⟩,⟨Z1410,(R Z4863 u72 72),Z1410,Z1410⟩,⟨(R u44 Z2248 44),(R Z5670 u62 62),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3028,Z6480,Z3028,Z3028⟩⟩,⟨⟨Z908,Z4350,Z7658,Z908⟩,⟨(R u93 Z1533 93),Z5145,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 Z2440 44),(R Z5862 u62 62),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3263,Z6678,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z6893,(R u65 Z118 65)⟩,⟨Z1142,Z4570,Z1142,Z1142⟩,⟨(R u44 Z1833 44),Z5433,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2659 120),Z6148,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z369,Z3847,Z7115,Z369⟩,⟨Z1321,(R Z4779 u72 72),Z1321,Z1321⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5567,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u49 Z2895 49),Z6368,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4152,Z7509,(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1442 76),(R (R Z4901 u62 62) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2310 45),Z5712,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3049,Z6520,Z3049,Z3049⟩⟩,⟨⟨(R Z983 u84 84),Z4403,Z7745,(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5185 u62 62),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),Z5976,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,Z6731,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z6796,(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),(R Z4463 u62 62),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5234,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6020,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,Z6982,(R u1 Z207 1)⟩,⟨Z1181,(R Z4668 u62 62),Z1181,Z1181⟩,⟨(R Z1869 u108 108),Z5463,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2762 120),Z6210,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3888,Z7206,(R Z483 u12 12)⟩,⟨Z1357,(R Z4823 u72 72),Z1357,Z1357⟩,⟨Z2182,Z5607,Z2182,Z2182⟩,⟨Z2983,Z6415,Z2983,Z2983⟩⟩,⟨⟨Z741,Z4207,Z7544,Z741⟩,⟨(R u93 Z1485 93),Z5101,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z5769,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,Z6572,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z6820,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z4508 u62 62),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,(R Z5266 u62 62),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6070,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3732,Z7057,(R u102 Z292 102)⟩,⟨Z1203,(R Z4703 u62 62),Z1203,Z1203⟩,⟨(R u102 Z1969 102),(R Z5501 u62 62),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2802,Z6254,Z2802,Z2802⟩⟩,⟨⟨Z524,(R Z4022 u72 72),Z7321,Z524⟩,⟨Z1394,(R Z4844 u72 72),Z1394,Z1394⟩,⟨Z2234,(R Z5650 u62 62),Z2234,Z2234⟩,⟨Z2999,Z6456,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4252,Z7588,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1501 29),(R Z5125 u62 62),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3205 u128 128),Z6622,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z6850,(R u1 Z90 1)⟩,⟨Z1122,(R Z4546 u62 62),Z1122,Z1122⟩,⟨(R u44 Z1820 44),Z5306,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),Z6122,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,Z7096,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R Z4761 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),Z5531,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2876 120),Z6351,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z557,Z4123,Z7493,Z557⟩,⟨Z1414,(R Z4883 u72 72),Z1414,Z1414⟩,⟨(R u44 Z2259 44),(R Z5691 u62 62),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3032,Z6488,Z3032,Z3032⟩⟩,⟨⟨(R Z931 u84 84),(R Z4363 u62 62),Z7689,(R Z931 u84 84)⟩,⟨Z1552,Z5151,Z1552,Z1552⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5872 u62 62),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3283 64),Z6690,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z6909,(R u65 Z128 65)⟩,⟨Z1146,(R Z4583 u62 62),Z1146,Z1146⟩,⟨Z1837,Z5440,Z1837,Z1837⟩,⟨Z2668,Z6158,Z2668,Z2668⟩⟩,⟨⟨(R Z377 u16 16),Z3853,Z7120,(R Z377 u16 16)⟩,⟨Z1328,(R Z4799 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5574,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z6380,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4170,Z7514,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1449 76),Z5060,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),Z5732,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3053 64),Z6535,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z988,(R Z4415 u62 62),Z7773,Z988⟩,⟨(R u93 Z1590 93),(R Z5192 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5984,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,Z6736,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z6801,(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),Z4470,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z6989,(R u65 Z233 65)⟩,⟨Z1191,Z4676,Z1191,Z1191⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5471 u62 62),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2769,Z6218,Z2769,Z2769⟩⟩,⟨⟨Z492,(R Z3983 u72 72),Z7227,Z492⟩,⟨Z1362,(R Z4827 u72 72),Z1362,Z1362⟩,⟨(R Z2186 u108 108),(R Z5615 u62 62),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2987,Z6426,Z2987,Z2987⟩⟩,⟨⟨(R Z748 u16 16),Z4216,Z7569,(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5108,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5776,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6582,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z6826,(R u65 Z63 65)⟩,⟨Z1095,Z4515,Z1095,Z1095⟩,⟨Z1762,Z5276,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6090,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z302,Z3739,Z7066,Z302⟩,⟨Z1209,(R Z4722 u62 62),Z1209,Z1209⟩,⟨(R u102 Z1974 102),(R Z5508 u62 62),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 Z2817 120),Z6262,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4030 u72 72),Z7344,(R Z536 u12 12)⟩,⟨Z1401,(R Z4849 u72 72),Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z5656,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,Z7635,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),Z5132,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),(R Z5850 u62 62),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z6658,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z6860,(R u1 Z100 1)⟩,⟨Z1133,Z4551,Z1133,Z1133⟩,⟨Z1825,Z5419,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6128,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z3818,Z7101,Z354⟩,⟨(R u93 Z1286 93),(R (R Z4766 u62 62) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨(R u120 Z2885 120),Z6357,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4135,Z7499,(R u76 Z594 76)⟩,⟨Z1420,(R Z4888 u72 72),Z1420,Z1420⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5697,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3037,Z6500,Z3037,Z3037⟩⟩,⟨⟨Z936,Z4374,Z7706,Z936⟩,⟨(R u29 Z1556 29),Z5156,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z6948,Z141⟩,⟨Z1155,Z4649,Z1155,Z1155⟩,⟨Z1848,Z5444,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z6178,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,Z7129,(R u1 Z408 1)⟩,⟨Z1333,(R Z4806 u72 72),Z1333,Z1333⟩,⟨Z2136,(R Z5579 u62 62),Z2136,Z2136⟩,⟨Z2950,Z6388,Z2950,Z2950⟩⟩,⟨⟨Z671,(R Z4182 u62 62),Z7522,Z671⟩,⟨(R u76 Z1458 76),Z5067,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2319 109),Z5737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6546,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4422,Z7794,(R u20 Z993 20)⟩,⟨(R u93 Z1594 93),Z5215,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z6740,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36112 ok36112)
