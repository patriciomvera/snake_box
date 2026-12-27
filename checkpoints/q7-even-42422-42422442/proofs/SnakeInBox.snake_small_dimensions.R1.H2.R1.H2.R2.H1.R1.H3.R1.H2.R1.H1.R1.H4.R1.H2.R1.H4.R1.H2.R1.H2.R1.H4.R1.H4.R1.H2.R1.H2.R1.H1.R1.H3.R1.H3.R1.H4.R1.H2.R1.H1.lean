import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s25049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 891797948303196180) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 9076680879959936892964) (lf 12685058205) (lf 12685058205)) (lf 942181)) (node (node (lf 9740205143287027277828) (lf 94567664025616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1324087980348203014) (lf 1071964473856475204) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 57729796874249) (lf 1071986469458493610)) (node (node (lf 9961448981879765196806) (lf 109961632350236) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707655931444491223180) (lf 90169483231246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5436448841) (lf 7986667575)) (node (node (lf 117108257235091) (lf 117659958689846) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447589) (lf 114360350015526) (lf 103916265447589) (lf 103916265447589)) (lf 135804116066455) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 237595) (lf 11007123492) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 7674674293757002055728) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605)) (node (node (lf 13490135177) (lf 1179664) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 1098997066737025112) (lf 11879637129) (lf 11879637129)) (lf 119310502109321) (lf 131407344877742)) (node (node (lf 44531361898509) (lf 100066161770526) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221931) (lf 7969732108252646506510) (lf 131403519221931) (lf 131403519221931)) (lf 14295916691) (lf 2007273)) (node (node (lf 7822230220957885309074) (lf 698139315229851656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 114362363281476) (lf 65424767508519) (lf 65424767508519)) (lf 119311441764553) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 990895282651873428) (lf 882795697320525860) (lf 990895282651873428) (lf 990895282651873428)) (lf 1026937276964839556) (lf 7986815079)) (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432230564) (lf 114358336749576) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 15772262603) (lf 1657384043480219696)) (node (node (lf 97316510998665) (lf 7822239236948668891180) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719405) (lf 90170020102166) (lf 3288719405) (lf 3288719405)) (lf 134704470319301) (lf 210014640652350)) (node (node (lf 84023517546404981246148614) (lf 10403020812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 135254426697816) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3211577))) (node (node (node (lf 10134610055) (lf 7895891089861657165840) (lf 10134610055) (lf 10134610055)) (node (lf 55528357404677) (lf 882802294390292528) (lf 55528357404677) (lf 55528357404677)) (lf 57729259987013) (lf 16577781959)) (node (node (lf 112711552835717) (lf 7896107267041817853976) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 6125057699778824273932) (lf 26941055082509) (lf 26941055082509)) (lf 130305886871693) (lf 16443662549)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (node (lf 16308920467) (lf 9076536757075279380502) (lf 16308920467) (lf 16308920467)) (lf 48934106587207) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 738675560569667598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 7969786163542802956324) (lf 1564861) (lf 1564861)) (lf 6241820701) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 119307280507017) (lf 10403102742) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548445) (lf 9002902910864219226148) (lf 1548445) (lf 1548445)) (lf 1925349)) (node (node (lf 10268778631) (lf 95667175669776) (lf 10268778631) (lf 10268778631)) (node (lf 11745419399) (lf 972886381565771846) (lf 11745419399) (lf 11745419399)) (lf 128106595147973) (lf 15906726093)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 5436448785) (lf 16577781975)) (node (node (lf 86321931657349) (lf 116561655005256) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 130853024677926) (lf 103915996881045) (lf 103915996881045)) (lf 9076770979996205891734) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 1302683) (lf 13154607172) (lf 1302683) (lf 1302683)) (node (lf 11953868503918762827780) (lf 8560226095687728234544) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 107598678076773038304034852)) (node (node (lf 9597722763) (lf 7896107262643771342864) (lf 9597722763) (lf 9597722763)) (node (lf 15637733513) (lf 1099009161364930670) (lf 15637733513) (lf 15637733513)) (lf 128107132035209) (lf 7449976937)) (node (node (lf 26939175837705) (lf 116558836432926) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403519221903) (lf 7674638246268285353998) (lf 131403519221903) (lf 131403519221903)) (lf 1089988771796639890) (lf 16443449529)) (node (node (lf 1237015) (lf 828747552714588168) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 118760544075846) (lf 65424633159703) (lf 65424633159703)) (lf 119311441666201) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 1288063580369010710) (lf 1071946881670430756) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 12027736550504451858438) (lf 7449927751)) (node (node (lf 95117487743115) (lf 98966247473176) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936280432214152) (lf 7674728314962298044424) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 44535388921925) (lf 16443662515)) (node (node (lf 792713258540826760) (lf 116559775957036) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702701) (lf 114359276273686) (lf 11879702701) (lf 11879702701)) (lf 134704738771141) (lf 3219847)) (node (node (lf 87421443301511) (lf 828747552983023628) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 135256305746036) (lf 12416639157) (lf 12416639157)) (lf 1827027) (lf 3391803))) (node (node (node (lf 13355901063) (lf 7379400270195359711248) (lf 13355901063) (lf 13355901063)) (node (lf 1315106070263537668) (lf 1044931880975925296) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 44535120453641) (lf 1621353597059760200)) (node (node (lf 7527046280383705464964) (lf 86871887822876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 7305649320498383061004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 121510062301325) (lf 2007253)) (node (node (lf 1220629) (lf 112162266251316) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 101166076067876) (lf 64324987412517) (lf 64324987412517)) (lf 65426781003799) (lf 3244301)) (node (node (lf 7896026205551422750854) (lf 882790748645785614) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 9076590807967389319204) (lf 1564851) (lf 1564851)) (lf 14832803997) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 119309428007049) (lf 882790749182656534) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 9002983975657512042532) (lf 516151) (lf 516151)) (lf 1990891)) (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 1107994370387132486) (lf 100617059360903) (lf 100617059360903)) (lf 114912455614601) (lf 15906676909)) (node (node (lf 711647915559436422) (lf 7822338307344378200092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026184060943) (lf 129751902421006) (lf 61026184060943) (lf 61026184060943)) (lf 14027423944) (lf 2023669)) (node (node (lf 117108257235077) (lf 1736788) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 114361021104176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401685) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 10478164980977407000588) (lf 15570526312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 7674737355146901635140) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413)) (node (node (lf 7453250302387237781643) (lf 6346382606463792283672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416491657) (lf 7674476113383164837896) (lf 12416491657) (lf 12416491657)) (lf 8560226109437932765320) (lf 7449944113)) (node (node (lf 10035389090457605750796) (lf 116558836432926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403384938639) (lf 118757188632596) (lf 131403384938639) (lf 131403384938639)) (lf 48933972254741) (lf 15638143161)) (node (node (lf 47830836387863) (lf 972862740790706184) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 135253218738246) (lf 135802102669479) (lf 135802102669479)) (lf 14564368537) (lf 3506477))) (node (node (node (lf 4764852231) (lf 6346364587667236257808) (lf 4764852231) (lf 4764852231)) (node (lf 855771350710796430) (lf 891803996086911014) (lf 855771350710796430) (lf 855771350710796430)) (lf 126458200129735) (lf 6912794663)) (node (node (lf 86321394720901) (lf 7896026202248525037592) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 6051171644292049518604) (lf 11611234443) (lf 11611234443)) (lf 59928551661581) (lf 1675403390463279156)) (node (node (lf 936845489248256136) (lf 7822338316140471222316) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318457409680) (lf 6493992586751244533782) (lf 97318457409680) (lf 97318457409680)) (lf 134704470204565) (lf 3326211)) (node (node (lf 118207768879239) (lf 972862741059141644) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515703) (lf 7305658340891777351716) (lf 1515703) (lf 1515703)) (lf 1728667) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 6420178585559972954128) (lf 13745036271623) (lf 13745036271623)) (node (lf 15369347237) (lf 891813891691561016) (lf 15369347237) (lf 15369347237)) (lf 48933703852101) (lf 15638241481)) (node (node (lf 1171471) (lf 6641602571436743295004) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 8707601870102859120652) (lf 130303739125925) (lf 130303739125925)) (lf 8707854109071898132676) (lf 16443547861)) (node (node (lf 46731190542357) (lf 7527172400960118521908) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 118758262374436) (lf 64325255864341) (lf 64325255864341)) (lf 119311441748167) (lf 3244303)) (node (node (lf 31337759301641) (lf 1044920335231418382) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 8560118002699601379364) (lf 1466523) (lf 1466523)) (lf 14967038111) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 7969822186296669536392) (lf 1044920335768289302) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292335) (lf 9003056033251550101540) (lf 12819292335) (lf 12819292335)) (lf 7852597349)) (node (node (lf 13490004101) (lf 100065222246416) (lf 13490004101) (lf 13490004101)) (node (lf 12416508069) (lf 1107999867945271376) (lf 12416508069) (lf 12416508069)) (lf 119311039013061) (lf 909419)) (node (node (lf 783713206178758790) (lf 94568603549726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 6493992582353198022670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912656949392) (lf 2023641)) (node (node (lf 117110136348821) (lf 117661166649416) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 114361557975096) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 103914386137229) (lf 16510050422) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276964864197) (lf 8707908152260916215888) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16443547813)) (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637881009) (lf 7674485120582419595272) (lf 15637881009) (lf 15637881009)) (lf 1663051) (lf 7315529777)) (node (node (lf 114908697059469) (lf 7527082324569524437036) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715651726) (lf 6789140490831622602772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 102762089264516544363790356) (lf 1941693)) (node (node (lf 47830836371475) (lf 1107970729612066824) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 135253889826896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761931) (lf 3522869))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 1071947981182058534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 126458200121478) (lf 15638257831)) (node (node (lf 112710479126669) (lf 116558433779736) (lf 112710479126669) (lf 112710479126669)) (node (lf 15771984011) (lf 90169349013516) (lf 15771984011) (lf 15771984011)) (lf 100344827939109294114897932) (lf 1675403389523623988)) (node (node (lf 82814444134824463330082835) (lf 100067235512366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 7969732112650693017622) (lf 12148170899) (lf 12148170899)) (lf 9002984002601856041108) (lf 3514795)) (node (node (lf 100615985488007) (lf 1107970729880502284) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 9002758795676143108132) (lf 12416622745) (lf 12416622745)) (lf 761941) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 6641602564839673528336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 891820488761327684) (lf 125906229502117) (lf 125906229502117)) (lf 48933166948361) (lf 15906726091)) (node (node (lf 25840603750411) (lf 7379508363183486566428) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 7674638245168773726220) (lf 130304812884133) (lf 130304812884133)) (lf 8707854107422429315212) (lf 2023543)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 135250937036836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441649815) (lf 3490067)) (node (node (lf 48929945329673) (lf 738675560972320788) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 7305793448880598712356) (lf 4094074925) (lf 4094074925)) (lf 23623073880) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 84122774184073) (lf 936833944576983060) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 7969885242734605287460) (lf 1548469) (lf 1548469)) (lf 942183)) (node (node (lf 84122371432583) (lf 95667175669776) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324114368627269638) (lf 1098986071620747332) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57730333745161) (lf 1941613)) (node (node (lf 87420906365067) (lf 112160655638556) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 91268994875406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 44535388905489) (lf 13798700558169410289718)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 118758396592166) (lf 103916265447573) (lf 103916265447573)) (lf 9076798002144061571270) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 253979) (lf 11141341222) (lf 253979) (lf 253979)) (node (lf 55531042086981) (lf 7674728336952530599984) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549)) (node (node (lf 7379382255801213173892) (lf 116557896908816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815463) (lf 1071984265065775208) (lf 15637815463) (lf 15637815463)) (lf 128106595131529) (lf 131407344877742)) (node (node (lf 26939175854089) (lf 109961766567966) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015240155303) (lf 8560027918612425900046) (lf 105015240155303) (lf 105015240155303)) (lf 16309215443) (lf 2007257)) (node (node (lf 7822230218758660702340) (lf 10402988040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 127556503011396) (lf 65424767508503) (lf 65424767508503)) (lf 14564384981) (lf 3162407))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 990895282651873420) (lf 891802896575283236) (lf 990895282651873420) (lf 990895282651873420)) (lf 1630279) (lf 7047274567)) (node (node (lf 81000833945388945089052676) (lf 7822194189957278826520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881714614408) (lf 127552476479496) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 13758980235) (lf 7986913395)) (node (node (lf 114908697043081) (lf 109962706092076) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719377) (lf 91269531746326) (lf 3288719377) (lf 3288719377)) (lf 117112149942421) (lf 3162371)) (node (node (lf 87421443301523) (lf 738675560435449868) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 135255500439656) (lf 31339772813337) (lf 31339772813337)) (lf 1810643) (lf 3277113))) (node (node (node (lf 11208351879) (lf 6346382602065745772560) (lf 11208351879) (lf 11208351879)) (node (lf 1315079681447600132) (lf 891809493645049904) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 40136939708425) (lf 15503777959)) (node (node (lf 112711552966797) (lf 112160387203096) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416805) (lf 6493992581253686394892) (lf 59926672416805) (lf 59926672416805)) (lf 121510062301381) (lf 16443662517)) (node (node (lf 14161207443) (lf 109962840309806) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177462849682) (lf 7674638250666331865110) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 65426915254343) (lf 3326217)) (node (node (lf 7896026205551489900690) (lf 747682759824424974) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 8560081973902582349860) (lf 1548467) (lf 1548467)) (lf 6241755165) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 119309428007063) (lf 738675561106538518) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 9076689887159191650340) (lf 1564735) (lf 1564735)) (lf 1990885)) (node (node (lf 110511187370119) (lf 7822203192758487072784) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 1044943975603830854) (lf 15503581351) (lf 15503581351)) (lf 110514274869385) (lf 15906726061)) (node (node (lf 96217938911371) (lf 7527172387765978988572) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349415) (lf 114358739402766) (lf 26941189349415) (lf 26941189349415)) (lf 663625) (lf 16577781943)) (node (node (lf 99516339658901) (lf 117661166649416) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 135251071254566) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061472918) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 1269907) (lf 13288824902) (lf 1269907) (lf 1269907)) (node (lf 11953940561512800755716) (lf 8707800048277673082928) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906709733)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 12416589989) (lf 1108016360619688046) (lf 12416589989) (lf 12416589989)) (lf 128107668906121) (lf 7449976913)) (node (node (lf 44531361882121) (lf 117658348077086) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 90169885884436) (lf 96218744414351) (lf 96218744414351)) (lf 1744981) (lf 1908953)) (node (node (lf 17044108140563) (lf 882790748243132424) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 127556637229126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564384921) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 1288063580369010702) (lf 1098968479434702884) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1468229559387742214) (lf 7449927719)) (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485291) (lf 7674737322161552801800) (lf 3154485291) (lf 3154485291)) (lf 42336231399437) (lf 16309182643)) (node (node (lf 936828446616682632) (lf 117659287601196) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524526737) (lf 118757322850326) (lf 97318524526737) (lf 97318524526737)) (lf 119311307415701) (lf 3227907)) (node (node (lf 100615985504407) (lf 882790748511567884) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 6494001601647080685604) (lf 101717107974297) (lf 101717107974297)) (lf 1827019) (lf 3473723))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927599370608644) (lf 1071953478740197424) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57730333745223) (lf 15638257865)) (node (node (lf 7527046286980976582794) (lf 7379409283991684235292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421184014633310388236) (lf 7674584201973245181964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 130306155323533) (lf 2007221)) (node (node (lf 29139004465171) (lf 1474612) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286629) (lf 107763145932836) (lf 33538930286629) (lf 33538930286629)) (lf 65426780905495) (lf 3293453)) (node (node (lf 1253401) (lf 891797947900542990) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7231952429390097743908) (lf 1564843) (lf 1564843)) (lf 1810637) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 828746454143238280) (lf 891797948437413910) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 9076770951952484466724) (lf 4228243487) (lf 4228243487)) (lf 133056612319460)) (node (node (lf 110510650499205) (lf 7822230214356251344912) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 972891879123910736) (lf 127005875364007) (lf 127005875364007)) (lf 128107668906183) (lf 15906480301)) (node (node (lf 783705509597364358) (lf 116558702215196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 25841409253391) (lf 130851414065166) (lf 25841409253391) (lf 25841409253391)) (lf 114912656949392) (lf 16577896665)) (node (node (lf 117110136316053) (lf 1753174) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 127555160834096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401673) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 10478164998020038606868) (lf 15838961772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111478853765) (lf 7969930296323065118788) (lf 117111478853765) (lf 117111478853765)) (lf 15906676933)) (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 15637880997) (lf 9076428662987640897544) (lf 15637880997) (lf 15637880997)) (lf 8560262138234951729288) (lf 7449747505)) (node (node (lf 10035389090457605734408) (lf 95669054717996) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7010555477762724118670) (lf 135249863294996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610133) (lf 1108019664322756792)) (node (node (lf 30238247673863) (lf 1044920334828765192) (lf 30238247673863) (lf 30238247673863)) (node (lf 135801968320663) (lf 118761215164496) (lf 135801968320663) (lf 135801968320663)) (lf 14564270233) (lf 3457327))) (node (node (node (lf 2617434119) (lf 6420151563962208682000) (lf 2617434119) (lf 2617434119)) (node (lf 999886538786652302) (lf 936839992360697894) (lf 999886538786652302) (lf 999886538786652302)) (lf 117661167575174) (lf 16040927463)) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 6493893502061884063756) (lf 15772000427) (lf 15772000427)) (lf 100344237589254090412032012) (lf 1675403390463148084)) (node (node (lf 936845489248239752) (lf 7822230230848925761582) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 6789140491931134230550) (lf 1466419) (lf 1466419)) (lf 9003002018649834406084) (lf 3350935)) (node (node (lf 118209782161559) (lf 1044920335097200652) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 7969741127546529169444) (lf 12416639129) (lf 12416639129)) (lf 1663131) (lf 3547567))) (node (node (node (lf 40133315338247) (lf 86871082516496) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148056197) (lf 936849887965347896) (lf 12148056197) (lf 12148056197)) (lf 57729796874309) (lf 1908937)) (node (node (lf 17043571204107) (lf 94568469331996) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390243469) (lf 8781388846397831544844) (lf 97318390243469) (lf 97318390243469)) (lf 8117504253868195217548) (lf 16443547829)) (node (node (lf 46732801155093) (lf 7822320306140008218676) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299813) (lf 127554355527716) (lf 64325524299813) (lf 64325524299813)) (lf 119311441748119) (lf 3408145)) (node (node (lf 48929945346057) (lf 1071941932995690510) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 8707691955289546227748) (lf 1400987) (lf 1400987)) (lf 14967029918) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 972878684850667656) (lf 1071941933532561430) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 9076843009546522525732) (lf 12819292319) (lf 12819292319)) (lf 7047258181)) (node (node (lf 10268844169) (lf 7896026197850478526480) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 1044953871208480856) (lf 11208532105) (lf 11208532105)) (lf 128107132035269) (lf 909415)) (node (node (lf 1187857) (lf 95668115193886) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 6789140487533087719438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 5839167571) (lf 2023609)) (node (node (lf 117110136283269) (lf 7896161336625625464904) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 118759604551736) (lf 31339772796967) (lf 31339772796967)) (lf 5973385241) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 121506572181645) (lf 747687708499165220) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284611965060) (lf 8781695128555888640080) (lf 954875284611965060) (lf 954875284611965060)) (lf 15369543845)) (node (node (lf 42333143965709) (lf 86871619387416) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637815433) (lf 96766150443016) (lf 15637815433) (lf 15637815433)) (lf 7181279307) (lf 7047094321)) (node (node (lf 97316511015049) (lf 100067101294636) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 7305649324896429572116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 102762974726248130400632852) (lf 134156258083004)) (node (node (lf 47830836371463) (lf 698136016963354636) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 127557845188696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761883) (lf 3408183))) (node (node (node (lf 10134560903) (lf 7379382255796850196496) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 1098969578946330662) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 16577847527)) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438154) (lf 96766418878476) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 114912724082885) (lf 2007283)) (node (node (lf 10134659219) (lf 109962840309806) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 8560027923010472411158) (lf 16308936883) (lf 16308936883)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 118208171532423) (lf 698139315632504846) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515673) (lf 9076545771971115532324) (lf 1515673) (lf 1515673)) (lf 761933) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 94567664025616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 936856485035114564) (lf 125906229436549) (lf 125906229436549)) (lf 57729259970569) (lf 15906726059)) (node (node (lf 81604190059559036492267526) (lf 100066027552796) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 6051198666989325418510) (lf 130303739076749) (lf 130303739076749)) (lf 8707854109071898083468) (lf 7986896983)) (node (node (lf 83418980840614172431630340) (lf 112162400469046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 96768163708966) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164807) (lf 3277077)) (node (node (lf 48932092846101) (lf 747682760227078164) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 7969876235535350530084) (lf 4094074909) (lf 4094074909)) (lf 23623073872) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 101715094462613) (lf 1044920335634071572) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 8560181053094384680996) (lf 12684992669) (lf 12684992669)) (lf 1594336947366314084)) (node (node (lf 9731907719) (lf 7379481334988652527632) (lf 9731907719) (lf 9731907719)) (node (lf 1324114369164140550) (lf 1107993270875504708) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 114912455614661) (lf 59930564993069)) (node (node (lf 96216999387275) (lf 1277980) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 96766553096206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 663629) (lf 16577880279)) (node (node (lf 117108525670547) (lf 112162400469046) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 127554489745446) (lf 101716973625493) (lf 101716973625493)) (lf 8191327264458147414166) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 221203) (lf 11812429872) (lf 221203) (lf 221203)) (node (lf 46734412128261) (lf 7674737344151785357360) (lf 46734412128261) (lf 46734412128261)) (lf 7852564517)) (node (node (lf 1138699) (lf 7527172381168909221904) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 1099005862830047336) (lf 12416508041) (lf 12416508041)) (lf 128107668971721) (lf 16040935598)) (node (node (lf 44531361898505) (lf 112160789856286) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524477583) (lf 8781388847497343172622) (lf 97318524477583) (lf 97318524477583)) (lf 14430134419) (lf 2007225)) (node (node (lf 7822230220957683957892) (lf 738675560167014408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 135253084520516) (lf 30239992635415) (lf 30239992635415)) (lf 119311441764505) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 8117414155484147122316) (lf 972867689868099620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1468220762355195910) (lf 7047274535)) (node (node (lf 81000834017446539126980612) (lf 95667712540696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 135249057988616) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 128656552321162) (lf 13651122103080490516530)) (node (node (lf 114910844559501) (lf 112161729380396) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702993) (lf 96767089967126) (lf 3288702993) (lf 3288702993)) (lf 121510599237829) (lf 3187075)) (node (node (lf 100615582834835) (lf 747682759690207244) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 135255768875116) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1810635) (lf 3326265))) (node (node (node (lf 13355835527) (lf 6641530507245635469328) (lf 13355835527) (lf 13355835527)) (node (lf 1315106070263595045) (lf 936845489918836784) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 48933703852103) (lf 9076870068535266164902)) (node (node (lf 6346382602072256233604) (lf 116558433779736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 6789140486433576091660) (lf 59926672416781) (lf 59926672416781)) (lf 130306155323589) (lf 134706483601589)) (node (node (lf 14161436819) (lf 117659421818926) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 91270471270436) (lf 1482805) (lf 1482805)) (lf 48934106488855) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 792718756098211854) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 8707655926492527198244) (lf 1548459) (lf 1548459)) (lf 14832804045) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 119307280490633) (lf 747682760361295894) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 8560262117887677497380) (lf 4228309039) (lf 4228309039)) (lf 1925351)) (node (node (lf 13490004103) (lf 7895990169053459496976) (lf 13490004103) (lf 13490004103)) (node (lf 15503646887) (lf 1071965573368102982) (lf 15503646887) (lf 15503646887)) (lf 119311039013063) (lf 130307900154029)) (node (node (lf 96217938911367) (lf 7822320292945868685340) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 118756785979406) (lf 26941189316623) (lf 26941189316623)) (lf 663569) (lf 16577650871)) (node (node (lf 117108525703317) (lf 1671244) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 107763951239216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798001593970114710) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 1269899) (lf 13959913552) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 8781587024572645507120) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16443580645)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 11879620745) (lf 5239505895649074839560) (lf 11879620745) (lf 11879620745)) (lf 8560262142083443769540) (lf 7449976881)) (node (node (lf 44533509398541) (lf 109961766567966) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384971407) (lf 101165002326036) (lf 131403384971407) (lf 131403384971407)) (lf 64327403610195) (lf 1908921)) (node (node (lf 30238247673875) (lf 891797947497889800) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730988573316399126) (lf 129755660517446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14564368585) (lf 3375405))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 105014031999119) (lf 792724804284579878) (lf 105014031999119) (lf 105014031999119)) (lf 127008023060679) (lf 7986798663)) (node (node (lf 95118293049483) (lf 7379517368183718068248) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020251147) (lf 8560226073697495678984) (lf 3020251147) (lf 3020251147)) (lf 59928820162629) (lf 1108019665060905138)) (node (node (lf 7674638247921714299016) (lf 7527172396562072010796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702673) (lf 135249997512726) (lf 11879702673) (lf 11879702673)) (lf 134704738771093) (lf 3285391)) (node (node (lf 118208171548823) (lf 891797947766325260) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 6789149506826970382372) (lf 12416639157) (lf 12416639157)) (lf 1826971) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 7822122127965194256400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148121765) (lf 1107982275759226928) (lf 12148121765) (lf 12148121765)) (lf 48933166964745) (lf 1908967)) (node (node (lf 7527046286980775231620) (lf 7526983236581629083676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 7969732107153134878732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130306960629957) (lf 16443547829)) (node (node (lf 46731190509587) (lf 116560312827956) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 108862657576996) (lf 31339638464533) (lf 31339638464533)) (lf 12618104419557713788950) (lf 3162383)) (node (node (lf 13745439023113) (lf 936833944174329870) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 7305739405685070168100) (lf 1564827) (lf 1564827)) (lf 14832738461) (lf 3457357)))) (node (node (node (node (lf 80273610948740) (lf 3342691) (lf 80273610948740) (lf 80273610948740)) (node (lf 972861642219094152) (lf 936833944711200790) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516143) (lf 8707908128071660404772) (lf 516143) (lf 516143)) (lf 1876069)) (node (node (lf 10268778629) (lf 100065222246416) (lf 10268778629) (lf 10268778629)) (node (lf 1035927981531652230) (lf 1044949473161969744) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 119310502125705) (lf 1067481769849749676)) (node (node (lf 783713206245908618) (lf 117658213859356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34637770711055) (lf 135249460641806) (lf 34637770711055) (lf 34637770711055)) (lf 14027423888) (lf 16577896633)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 130853695766576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973401625) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3162487) (lf 10000375941) (lf 10000375941)) (node (lf 10478164998020038606860) (lf 15973179502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 8560226106682844512324) (lf 125908377247941) (lf 125908377247941)) (lf 15906676901)) (node (node (lf 24740152582155) (lf 7379400274593406222360) (lf 24740152582155) (lf 24740152582155)) (node (lf 15637717129) (lf 78074452492296) (lf 15637717129) (lf 15637717129)) (lf 8560262142083443769480) (lf 7315726417)) (node (node (lf 79724190736521) (lf 98967589650476) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651750) (lf 6125057704176870785044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135043605) (lf 2007277)) (node (node (lf 47832447000599) (lf 1071941932593037320) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 127557308317776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 977398781112287384) (lf 3244337))) (node (node (node (lf 4764917767) (lf 6641512492847125954576) (lf 4764917767) (lf 4764917767)) (node (lf 999903581552459926) (lf 972868789379727398) (lf 999903581552459926) (lf 999903581552459926)) (lf 126457260597382) (lf 16577798375)) (node (node (lf 112709673787525) (lf 112160387203096) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452171) (lf 7674485122781442850828) (lf 11745452171) (lf 11745452171)) (lf 100344827885064449117683724) (lf 13724904574675183108148)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 7231862349700968775702) (lf 3691421747) (lf 3691421747)) (lf 8117540287063797563540) (lf 3449251)) (node (node (lf 100615985488019) (lf 1071941932861472780) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 8560036937906308562980) (lf 12416622745) (lf 12416622745)) (lf 999920077649821850) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 7379409277394614468624) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412773) (lf 972878684984377400) (lf 15369412773) (lf 15369412773)) (lf 44535120437257) (lf 1925227)) (node (node (lf 17043571204103) (lf 7379472334386467536924) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577765) (lf 9002749775282748817420) (lf 130304007577765) (lf 130304007577765)) (lf 8707800064226900869260) (lf 16443416757)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 129753378816036) (lf 64324987297813) (lf 64324987297813)) (lf 122610110881991) (lf 3457297)) (node (node (lf 48932092846103) (lf 1107970730014720014) (lf 48932092846103) (lf 48932092846103)) (node (lf 855787295240175770) (lf 9002839860469435924516) (lf 855787295240175770) (lf 855787295240175770)) (lf 193520221225040) (lf 3424599)))) (node (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850651272) (lf 1098963531296833558) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 9003074047650059616292) (lf 12819226783) (lf 12819226783)) (lf 7047258149)) (node (node (lf 110511187435657) (lf 109960827043856) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733541) (lf 1071975465952673819) (lf 15637733541) (lf 15637733541)) (lf 114912455598217) (lf 909359)) (node (node (lf 9346855575561) (lf 95668115193886) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524510375) (lf 7231862345302922264590) (lf 97318524510375) (lf 97318524510375)) (lf 14430150867) (lf 16577798361)) (node (node (lf 6641530511650192507012) (lf 698134917183275016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 135252279214136) (lf 34638441930791) (lf 34638441930791)) (lf 5973286937) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 846763051944411276) (lf 792723704772952100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649892996) (lf 8781713142954398154832) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1892455)) (node (node (lf 42334217707533) (lf 86871619387416) (lf 42334217707533) (lf 42334217707533)) (node (lf 15637880969) (lf 107761266884616) (lf 15637880969) (lf 15637880969)) (lf 5167996939) (lf 1657385143260479536)) (node (node (lf 114908697059465) (lf 7379517379178834346028) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 8560027921910960783380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311307530437) (lf 25636552766)) (node (node (lf 47832447049751) (lf 698139315498287116) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 130856380121176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 680011) (lf 3424567))) (node (node (node (lf 11208302727) (lf 7526956208386795044880) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338053) (lf 1107976778201088038) (lf 29140078338053) (lf 29140078338053)) (lf 44535120453701) (lf 16040911047)) (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 114358605185036) (lf 1417261) (lf 1417261)) (lf 114912724082829) (lf 16443662549)) (node (node (lf 12013707411) (lf 1425454) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8707601875600417259542) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834291348) (lf 3178761)) (node (node (lf 118209782210711) (lf 698140415144149006) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 7231916400593078714404) (lf 499755) (lf 499755)) (lf 761885) (lf 3162439))) (node (node (node (lf 9740205143286557491204) (lf 7379472327789397770256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1026919682631049348) (lf 972885282054144068) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57730333810761) (lf 16040943819)) (node (node (lf 9961376916589078724614) (lf 100066027552796) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 6936768500368374268044) (lf 82472901722126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1712209) (lf 7986896951)) (node (node (lf 86321931657363) (lf 1490998) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 107763280150566) (lf 99517816152213) (lf 99517816152213)) (lf 118211661586583) (lf 3162391)) (node (node (lf 48932092846089) (lf 792718756500865044) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 8560172045895129923620) (lf 4094009373) (lf 4094009373)) (lf 23623041104) (lf 3539291))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3473761) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 119307280507029) (lf 1071941933398343700) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548461) (lf 8707755005684329529380) (lf 1548461) (lf 1548461)) (lf 1892581)) (node (node (lf 110510650499207) (lf 7527055287578597376016) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282355879) (lf 936857584546742342) (lf 12282355879) (lf 12282355879)) (lf 119310502125765) (lf 7315497005)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 107761669537806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436448785) (lf 16577880247)) (node (node (lf 117110136283283) (lf 1638472) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 129753513033766) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061571222) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 1286299) (lf 12349300792) (lf 1286299) (lf 1286299)) (node (lf 55531042021381) (lf 7969930285327948841008) (lf 55531042021381) (lf 55531042021381)) (lf 6778560549)) (node (node (lf 1006739467) (lf 109960827043856) (lf 1006739467) (lf 1006739467)) (node (lf 15637880999) (lf 1108013062084804712) (lf 15637880999) (lf 15637880999)) (lf 119311039013001) (lf 16040902830)) (node (node (lf 44533509398543) (lf 1294366) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221927) (lf 9002749776382260445198) (lf 131403519221927) (lf 131403519221927)) (lf 16309182611) (lf 16443580633)) (node (node (lf 7822230220957885309060) (lf 747682759421771784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633258007) (lf 114362497499206) (lf 65424633258007) (lf 65424633258007)) (lf 14564384969) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 1302559) (lf 1044925283906158628) (lf 1302559) (lf 1302559)) (lf 1468229558448218118) (lf 7986864231)) (node (node (lf 86321394720907) (lf 7379508360984463310872) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432230536) (lf 7674638242969750470664) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1679437) (lf 16577896691)) (node (node (lf 114910844559497) (lf 1409068) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369121227842879504) (lf 108861718052886) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 121510599237781) (lf 3195139)) (node (node (lf 118207768879251) (lf 792718755963994124) (lf 118207768879251) (lf 118207768879251)) (node (lf 171527639564312) (lf 135255903092846) (lf 171527639564312) (lf 171527639564312)) (lf 1810587) (lf 3359035))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (node (lf 1315106069726666756) (lf 972874286937866288) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 57729796874311) (lf 1908841)) (node (node (lf 7526974222789667537028) (lf 117657945423896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 7231862344203410636812) (lf 59926403915789) (lf 59926403915789)) (lf 114912724033677) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 96768029491236) (lf 31339638579237) (lf 31339638579237)) (lf 65426915254295) (lf 3195149)) (node (node (lf 7896026205551489900678) (lf 828747553117241358) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 9002803831672416895012) (lf 1548443) (lf 1548443)) (lf 1810645) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 119309428007061) (lf 792718756635082774) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 8707836070477622345764) (lf 4228309023) (lf 4228309023)) (lf 1990887)) (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503515783) (lf 1098987171132375110) (lf 15503515783) (lf 15503515783)) (lf 128107132035271) (lf 15906676941)) (node (node (lf 6420178585566483398790) (lf 112160655638556) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 127552879132686) (lf 61026184060967) (lf 61026184060967)) (lf 114912724066449) (lf 1112522164304265398)) (node (node (lf 99516071190661) (lf 116561923440716) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 108863462883376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 1286173) (lf 14496784472) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 9002947953457562779696) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477)) (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (node (lf 15637815461) (lf 6493884492663606050824) (lf 15637815461) (lf 15637815461)) (lf 7969930299079227113608) (lf 7449944145)) (node (node (lf 44533509398537) (lf 7822338308443889827870) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458746023) (lf 114359142055956) (lf 131404458746023) (lf 131404458746023)) (lf 64327403610181) (lf 1777849)) (node (node (lf 30238650343447) (lf 936833943771676680) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 130855172161606) (lf 101717107859607) (lf 101717107859607)) (lf 119311307448473) (lf 3391789))) (node (node (node (lf 2617368583) (lf 5756068777307456864272) (lf 2617368583) (lf 2617368583)) (node (lf 122606218043535) (lf 882796796832153638) (lf 122606218043535) (lf 122606218043535)) (lf 118210990497927) (lf 7986798631)) (node (node (lf 112710479093899) (lf 7527091320773662916632) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 78074720927756) (lf 11745468587) (lf 11745468587)) (lf 44535388872717) (lf 2007157)) (node (node (lf 936845489248256140) (lf 7822320301741961707564) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879686289) (lf 6125057705276382412822) (lf 11879686289) (lf 11879686289)) (lf 121510330671253) (lf 3293443)) (node (node (lf 100615582834823) (lf 936833944040112140) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 7231871364596804927524) (lf 12416639129) (lf 12416639129)) (lf 1728715) (lf 3522875))) (node (node (node (lf 1122313) (lf 6346391609265000529936) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 882806692436803640) (lf 11611185285) (lf 11611185285)) (lf 57729259986953) (lf 15638241481)) (node (node (lf 7527046286980976582788) (lf 6420241642551826022428) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307602444) (lf 8560027917512914272268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130305886822541) (lf 16443416757)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 114360215797796) (lf 64325255864357) (lf 64325255864357)) (lf 12618104419557713690646) (lf 3211535)) (node (node (lf 31337759301653) (lf 972862741193359374) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 7969822192339821985828) (lf 1466539) (lf 1466539)) (lf 1810589) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 972878684850667668) (lf 972862741730230294) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516127) (lf 8781695104366632828964) (lf 516127) (lf 516127)) (lf 7315726437)) (node (node (lf 110511187370117) (lf 7527091316375616405520) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637157) (lf 1071971070926241872) (lf 11879637157) (lf 11879637157)) (lf 128106595147913) (lf 1957999)) (node (node (lf 783713206245908614) (lf 6420241643651337650206) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049777679) (lf 6125057700878335901710) (lf 61026049777679) (lf 61026049777679)) (lf 14027391120) (lf 2023657)) (node (node (lf 117108525670533) (lf 112163608428616) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 135251742343216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48934106505241) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 85837127663780156267462668) (lf 16509747227) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 8560226107782356140102) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845)) (node (node (lf 24740957888523) (lf 7526974227183351070744) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416589961) (lf 6493893499862860808200) (lf 12416589961) (lf 12416589961)) (lf 8560262142083443753096) (lf 7315726385)) (node (node (lf 97316511015053) (lf 7379508371979579588652) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781442908838841073806) (lf 6493992585651732906004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 102762974726248130400632900) (lf 1941725)) (node (node (lf 30238650327059) (lf 1098963530357309448) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 134154378182736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761939) (lf 3391797))) (node (node (node (lf 4765048839) (lf 6715299469142098378768) (lf 4765048839) (lf 4765048839)) (node (lf 999903581552459918) (lf 1044926383417786406) (lf 999903581552459918) (lf 999903581552459918)) (lf 1035945575462789254) (lf 15638257863)) (node (node (lf 95118293082253) (lf 1245208) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 6051198665889813790732) (lf 15772016811) (lf 15772016811)) (lf 100344827939109294114947084) (lf 13724904574675183108148)) (node (node (lf 1543675923) (lf 7379517380278345973806) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7305649325995941199894) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834406036) (lf 3482023)) (node (node (lf 118208171532435) (lf 1098963530625744908) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515701) (lf 8707610890496253411364) (lf 1515701) (lf 1515701)) (lf 1810525) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 7526983229984559317008) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1071957876786708536) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745221) (lf 16040960235)) (node (node (lf 25840603766799) (lf 7527046286976412385308) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 9076536751577721241612) (lf 130304007577741) (lf 130304007577741)) (lf 8707854109071898132620) (lf 134705544077493)) (node (node (lf 46731190509573) (lf 117659824472116) (lf 46731190509573) (lf 46731190509573)) (node (lf 93089501971846011145191444) (lf 134151425392676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804250415303) (lf 3522833)) (node (node (lf 31337759285257) (lf 10403086356) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 9076626836764408348708) (lf 1548349) (lf 1548349)) (lf 193520221225040) (lf 3490135)))) (node (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 1269787) (lf 1107970730551590934) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9076861023945032040484) (lf 1613893) (lf 1613893)) (lf 7315693637)) (node (node (lf 13490069641) (lf 112159850332176) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 1071975468972752984) (lf 12416589991) (lf 12416589991)) (lf 128107668906181) (lf 16040935654)) (node (node (lf 26939175854093) (lf 98966650126366) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510351) (lf 7305649321597894688782) (lf 97318524510351) (lf 97318524510351)) (lf 16309199059) (lf 16577798329)) (node (node (lf 7822122132367603810436) (lf 698136016694919176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 108864805060676) (lf 31339772698647) (lf 31339772698647)) (lf 12691760790363645214744) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 990878240020267148) (lf 828752501791981604) (lf 990878240020267148) (lf 990878240020267148)) (lf 1026937276696404100) (lf 7449944167)) (node (node (lf 24740957888517) (lf 94568200896536) (lf 24740957888517) (lf 24740957888517)) (node (lf 828759099600830600) (lf 108860778528776) (lf 828759099600830600) (lf 828759099600830600)) (lf 1486246156249423882) (lf 1657385143260282928)) (node (node (lf 114910844559503) (lf 100067101294636) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450033) (lf 9076536755975767752724) (lf 1450033) (lf 1450033)) (lf 119311307530389) (lf 25636487230)) (node (node (lf 84022336846697872777953286) (lf 698140415009931276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 134154915053656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558296054108602394) (lf 3178809))) (node (node (node (lf 13355786375) (lf 7822104113566684741648) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 828759098861748272) (lf 55528894341157) (lf 55528894341157)) (lf 48933166964805) (lf 16040911015)) (node (node (lf 112710479093893) (lf 7822320290746845429784) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964965) (lf 135249326424076) (lf 59926403964965) (lf 59926403964965)) (lf 130305886871749) (lf 16443662517)) (node (node (lf 14161191059) (lf 116559910174766) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 9002749780780306956310) (lf 16308953267) (lf 16308953267)) (lf 1761367) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 10403037198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455200006170) (lf 7305703376888051138596) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6241820749) (lf 3211591))) (node (node (node (lf 9740205143287027277830) (lf 7527046280379342618640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 1044942876092203076) (lf 1368103) (lf 1368103)) (lf 48933703852041) (lf 16040943787)) (node (node (lf 9961448974183116652550) (lf 7822239228152575868956) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 6051207674188580175886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448841) (lf 7986798679)) (node (node (lf 99516071190675) (lf 116560447045686) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 108862791794726) (lf 134702322573461) (lf 134702322573461)) (lf 135804653068487) (lf 3277079)) (node (node (lf 10330573011789929414664) (lf 882790749048438804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058221) (lf 9002893903664964468772) (lf 12685058221) (lf 12685058221)) (lf 843877) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p25049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89c0734cd58a3e1b32417c83d105d334e1688014971b012c5c64cd187420a12667c3090d45333632884468daf015c224426b8c4a09ac36b8ccb8f3a20c6411883099930d5c1fa4cc787ce0fcc17e4cc58cbe184a649c2850ae71a9c3ae452982c615cc2944ab3825a04bc5594c7580f61e663cc8b93907a1d7a3dac8370f692e3e3538818971b111c5c4c07b170f1f7441d875c8fe320e43f84b85894200cc21f4b7f8f2e2df641d87dc96f7171c2e984f2968b00140624b4380b6028a589c3330d452c4630d847308552c3e3b4879a96130db430e802704d12c1e30d84770cd12c0e1e287a310761efa567cacf025a047c5854acf959e049c56e40ef82b6067a075c0eb001603ba57ec5e5085e13ca504c223081e06bc12444d98de21b8430942558452095226ac4d50b721362466c5d90b3217d20d3c5e70dd21cea0d0c1a1001a069a3a4c03d08751d1e3af867d800e1d243a344c58cfa13123d0c0ab09ba03a2039c06900e51e062fd85818e7e0bd66228800822f20e43c040738b02320a038c0470092012c022811b00e604a40388b09168e2e3c5bf8325022e18f417a43b38c3a099a17ac2a31756000414b88cd16d9045e02182a31756000414a829707662db45d8861d0c821e82038c1290236011c0248045008601c45048afd16862d141928663022e116463f85f108360952038c1290256046c0248045008601c417a8b9116162e045818c9285eb01c4094807302360124022804316f62c0c5838b890cba0bd422a848516f92c1e0218663054631fc64983b3161e2c4c58a864108aa1a8c2428677160e31d45884b03970a2c0c1948b88970b0c9c1928b1296f72c145bd8b950662324a038c129025601cc08d8049008a00040388b9116162e0419282a3176a0a5c31f8b6f119b18743d0c66910361d243cc826705ba0d42038c11b009201140218b8d00e223343d082a319262c3a466cca917091e8619282a3161d01c65c68b8700e201cc08d8049008a010c5c987a116060bd408b8b7d090a114c0ee81cd11991e8608d80430cc61e84649cc7f0cc6045c0ee845897272e340948073023601240228b9305ea324c242851697270c9433180430f4311542428b070f420a5c5804b8d825201240218b7b0cc611542428b93171932860008ca099870d7c1fa4cc18dde1cca65fc48f1977195c22b4c9586ae0eda647c03d03452ebe65587c08ff320ec40c474d8e9a1fe42cf4bad82b607923e1c8230f852e1e0948047009201140218399175a2e1c57e8b43168a0c9463f4bad873204a409580730092012c022804300022e9c5848b8f16fe0c9414a86070c1a18f432f8659052e2ebc5d58b6d0c3a1e843348c8f10361d243cc826705ba0b9c65d8bac970f04a4095807302360124022804319822e045118b0316f62e1c08b8113049e002c05782f516fa121422a84530c0e15f421e84e30ba90bd6021811b05ea2e2432e8cbf08b12e1e6608049008604ac5c08045160632a45c2812916f601cc08d832917120bd46498485196a1aa45c342f5808632a45c2811b197e1164303860d0cc22e2c64a84c709a21e845c38b6505ea1a5265fc04319522e142c08cbf171533061cc8129025601140218c7f19822e441928b0a9983010c1cc8c7f0cc604a402480451982324c242845499830e640218c7f00e601145c98327064a0a8c14b8b13161e1e845804b938cc604a4039811b008632a422c8b930b022e5c65fcc95098e145265ec03f002932ee2728694997314ac2cf4cb78912329a65ac4e50a2532ce6578668996327cc2ea4caf9956206a656c63b007e10f23ecc7ff0fb132ae41e87989953123c653c65708a932962bc848d08ad328e0ae83f498fb00ec1c581a28f4318fc30d800118fa19a405e882104ce1d4e3a987a086470054058c22d01610c76191831d07e9328630d866918e210b263ac4d118e9327e41187f89917198c19a479584de00523adc7950bf61d6c406478d99161e3264ec6970671326e40085fa993318d434a4c978cee1a7a64ac64118e9324e5838b8d064a2df2648c66308a9323e5cf8c7f16f932360ad81de9917210c4004c89832e061400a4c878302064400a42418bd20902642c5e50aa9320e33084589903198c22c4c7f8cc60a523b4c8370ed131f631f8c748ef7208c3bd47b98eb61ee263dc83d0fad1fce42187f28fef1e1440147af907e1eba3fac80b0fed1d563aa87f498db089c6364c798fb21ffc3cf4c778ce612da071c5ed01c531b62f78c6c98eb000430d842b18e719a4638c7d7107a206a637c229045a0442636c4090485209641286be98d70b3c19a48418c1e184434f48278c0e182434f48259082210c41247578eae209a634c3bf07de0cf2633c0df04853196167830298c7101c349873a8f0b20fc3c24c6184da0ffc17e47b7907e1eda62fc51b0ad931761ab8c5b859e0ffc1fa4c598802062c6204c57848608fc20081a298ab0f3c10d4c5383260872628c637087d203e3cb86a790761e8a352c6a50c1a1a9a08ac115001e045a3a2c745101e18123d9c8290f65313e0ad801484af08a412b4c4d8a3a155a625c27305893126421878c988f212c3c9c80b0f253116421884098870ffc17f40e3844e038c20282428eb31d643c44773844202e411a81310f0a20fc3b94241844e06341204c41844e090261fc0a10439) (q (ReplayFast.packedGroup 6 0x16c6d54ae3914e049c0908ae305422b826d5c4531b5630142398bf89b6b013c07e8d050f4e0a1469b8645180911c623e847117f936b66d68b6e9af7013c6bd4db38c8a0a0a6d7c65d08ad341e5918467163d0406027830d0506341c0804d2780b62dbc2298daf1b6a08240a780a296eb33346938d36829f0aec5b78b6d16ce053c6d9845d16d6352c35c8b749b6b2dbc6d7805b08a6357c6d9c2bb055236a26d7cdaf130d36c62678b109b5f016c6d6c4531acd36ae233845d17f936a65808b6d16ca2d9c6cdc05118cd34c66988ccc9b2718cc21e4d8596e61aec5b34d7397be2c7c5e88b3b15d20c340278021014e03fc3b78d050f4e0a041cc81e502aa19f26b3cb7308ce2db26afcb7108ca2db26acc0c70029353e04d88a69a170dc44644cff81fe341c14148439086300c2338c0c98cf3334328830d1a61315e62b8c0308ba2fea62bc47108ca2fe2421c47d08ca301241fc66308ad20f607c867c9077012467f482b88de342a414c22718ad1dce1fe8772902f19146c948158c923612409c0571abd202e2358d72901301146bd47ff809234ca3fec0531ab11fee02b8d4e8fdb015c6b34233844208ca125c22304951fae2f68c66846b088411a4237844208da118c2210461092611182488fa711dc6cd478b8fa61e2a3bbc7d30eed056640581588fa3202c40447518fa21d423e2c7d10f891d8e3e887628e9f1ffc3a747e58ffe1f923b5c7ff0ed51fa641487ec8eeb20a43ba474b907e1d2a3e6c83f0fd51f2642187c8897f20f425f4767907a1d9a3a1c83b0e851b1641586c48c53205c3144605902a18123e5c8130c0916fe3fe85be8f931fec2df44bf8fd212fa1efc7cd07bd1de63e583de8e971f241ef41598ef20562003c74b000d1d0e3a180068e9f1d3c00347518ea2001a6adc2271ab535260288d489a6f015c69b4d4788da351a670c62119c1333602b8ccc994b01a465241678456059a11ec227047908fe113823e848b089c12242538452094a12cc22904b10946114825098ff01ac63f4c638bd6318a6d3c4e7087936961f783eb076d368e0e1801498e311dc6384da18c3634a63228d9105090c1e0ad8d2886030c041f283069b3f122c22a4d8d88ee36326cec0a701fd366e0148d8c9b33017c6cbc65d08a934ae3208d911a1d1fe669584468f47190c3d187f919e1352e3198d4a98bb106462e47898f120f7c40587cc906f0d940d147dd900617da3d1c7a30fba0a1422483990abe07923b8c8370ee203f26cac013022531c60148b0718e236326c9c0811b232e3c3344d8f8016044a672c61b0c863392679c5ed19e5079e33081e68a6f14dc40187ef907e1fba6c6c61b1a2520860248669104235fa676c15f0ba9153e2a78cec9b1715944cc4d898c8a355a6c3c643088d36166a483171a61360e3218d209b03047403d4d7f803607e403e4d7d8aca11226bdc6451a6535e605585d49aef019422c4d75825201ea6b9c61919e1208641087628aff15cc03b457b8afe15ea6b8c65708b61152249c069092514fe29f85d49047014c4114d6f8bca155a6b6c6571ad7017c22a476d90761db269ac62f0a9634d23e3c8430f8e0f7a6afc5651abd35a6315807e888b1d8c3e887e70889357e3288d5f1acf0e7c69b4d65841a00bc051455d8cae125c22a45598ab2170c2ae4d6386e221526aac0571aa9358638685889abf349c2244d5d81fe34143f04d5b8bd208fa3bec83b0ef935662ff8d57873e0a126a5c0391a9535563268d270101350e0258d4300f9354e1c381a09a07055c0e044938cae124c6814d518612044a6a7c3a91a1a34dc693cd270fc9353631580390912352e277843c8af715ec2ea4d498c92111a6a3c04b0c99204641e88110c0920d641d883499a302a409b81128103193c668407f8cee1a52000c07f000202026a2c01f0859350e3b187d10fce33326a0c6770d452eb61028bac9a7f194c3514d3d8f0a1e3a5c9c2d707e91f5e5c987d69a77007c39c4d398cae124c22a4d35807a34d269bc651050934d624f843e992707c41cf8c9300fd34ce18682829a631f9469382828c9b19342b1844899fb207c3344b03873e0dc45818cfc9a5f002431b8549087d34b62a5819e9a5731ec3ef4d29870e068a693c7ff0f55349617b84ef01d1348e30b86689a431d8c3e887e7088d347e5be88189a3b0c3c14147398c4614bc216458b8e720fd22c4c5890b92162a68dc06b192134662d28d178a3a161a68ac6c70c6e184a689c5310859344631b85491709343e1d48cfc95d7007400c8aea9a1b19342b584489a1733c4025881f0ec301f41dec7ff0ec10eee1dd83e90779342601681351855341e3d38d05906e1dc2681c57908ad3406006800903bd33fe141857300f933f632280530509208e0ab81ef073e0a140e087a90eff208c3bf4cfb80ca11521cbc27303360e4e1cb83e3072533e60e685f10b0d33de0c685e90aad079e2bb845083c7079c00881e299eb056c0ce4cf38026033c62b4cf18c8619a2677c63b04f933b62a185d499d702a40724ce988320ed2673c15b03c120863e8882099cb19a4671c81910761f742234ce180460b9c1334cdf82b6068a616c199072130ae05480e8985330ac61686a91851213642687cf87be1f4c3e74cdd875620e642387bd90721ef2121c2270485336e158873299b302a40734cd7845a) (ReplayFast.packedGroup 6 0x191407e8b57199a2df440c81550f862d520aac45b09422d644058d2316be1cd45ae40fd856e023422d848b19062d4a040c2b7029e0234050809f0132116c5b780fd02aa1dc42568081180a2f545f88bfd00a2333440a8b750fbe305c1cc83a118f6079460d815b167a00a40b185350e263062040c08117a22f3c0288ce481032dbc67f808117da2fac666861b16ea1f7c1cc8c7b03ca004c0ad86b516722fcc01482f71085020602787e10102205c5b648438856131c0744817999a2df440c86690c32186c5ff871318011f863d586a70fca20646668bf90f87186c334477182aa03f40a78b73056e0234050809f0132116c5b7877117da2f345ba839903ca004c69286b517e51dc6250845b0ee22f445e980510c86111c5be88191016348c5ec873517ad1dc6250808d0142027c04c845b16de33fc3b88c0316ea0e640f280131a4a1ad46074771811a028422d861507321dc40f24615809e34a414286150c321eac3f28ccd0e6a30223b8c09f0132116c0098d250c2a0e845b68ccd16fa2064691880b183e1c4460e4615809e34a414286170f56301c3f28ccc82ab0adc0a7808d0142116c24a848b02aa2f345f88beb009e186c30a815b03ca0e64694461597e21914421415582aa2dca0b1c429085a131c2668615182a0bdc03f415596ca013c0aa8bfb0c36205c0398c1282ab19140278b6b0c3636846388817073207940ad8073167d03f615b814f011a028422d8b6f02c61f0c57181550ee203f45e88c57179d1dc65748ae115ce333430d8b7d0e3b206467840fd814e013c67f80fd17f2009438e415588b602843e1808d013e0264250886102aa07ec3b88ae915c22b5c0ad832316e91dc609080a715ca2f4459a80510c86111c67387e1048e1dc2572c0fd16d92b8e5f68bcd01fa2b92430cc0317a603f457647c3980a2f5407e8aee82ab05545748ae100a235543218ccd102a2bdc5be8af30cb620644058d2315ea2bc43d4c6771a290556090886115c6013c67f80fd02aa056c0f283991a520a1430c87a918121f0c2a8883707892b8e5e880510ac6190c2238bdb16fa2064388880b17b10556053804f19fe03f459d802115c60e641d081e5181605543a7881f0cd218643888c0895c7008467f804f014e048414287a50cfa05540f082471b6903f602780a7024233345ba87e1073234140f1824701f9058e15b814f011a028404f809916de12542458162933331ec40d8b068e3b349c3ea86a70e860a140aa8323873207920b1c1630e3a056c1918ce68e3b2cac5b481fb16e1058e6db816303c20c8e0f28015083601cc12b8da50b9602c20b1c15502b6058c5b58323166a2b5c59e804f014e00946e0432396d600a41918bd315da3034027871c86472dac298885f0aaa17946de885c829f2c941548b6f15c60c8c0a78b251332342a6a7c6190cd1349e0128db09a170a846a74d078c4610b24ccc8dd133206d40d889831a4e24b25a0c1b508912c966e1814f1b52370c0a78ae3056e362a38ec0a71b81053e0a7871d16de2c94398814f16de0c8c38e8ae315fe2c946df8dbb1a6a2bec6888b2716360e4c5a04b259a0e2c8c02f8daf0d5e2c92003c00701fd2dde019862f08792d060f78d0a829f2dbc5718dc31ace0aec191871d16c2053c5a04b61824e2d9a5a0cb41057a371c6888d3507262da45958b6116ed33fe322865118092d860f78d629137215c0d8889a8eff0c3467f4101824e040238ecb6f1b86357a191cb0116c2370c1918ae31b0a084410681eb05522db40288b4116562da45b28157073e33343f1877f038215ac38e8b789b0b37245b782a11b0937261088d8b96da2d045b48ad116c9353e5ad86bb16a12d866e1832316c1349e20d825095a30e7c5ba484397d62ce45f88c7117dd11c61ac816686472dbc6e48dc3064608346af8b6e86470c8c01684711ace18bc2d8843e88e3370c5718b6f042e0af4421432395c62dbc6a78471041a08446e48dc306462b4458e8aff15f62c6c58f8d2716461c9c593839306e214d42d889729a4f01546c5432395b22dbc5718d4f08e208346e48db71b862dac5a080a7004a133c0268999114e023c0418323125a06e45b687430ea21f543f38d269b8337046d84dc99b86371e5b6845d16d5001e68280069b8b17942aa85cf09e5362e0128db10c861fe262bc64300a200943fc8db088e3370c5b78d4f08e22d865718b4116da362c5b84b5396b62d4c5aa8b61169e186c027881688e3315c02f8cbb08e22fec2398c0c8647094c2e483229b5b055c01080a70cf9353e5b78db71b5a353a628c55118a1370e02f84529b7f017c65d4dad8112359c019862f087e16c46d6432384a2094c1f483eb0b96059c1914dad9ace2dbc65d8d5e9acf2dbc6d6805f1acd36e626180b09b57290c2ea4c69883231a26b9c4cf0855349e21585ff088d2b8e6d582a90576349c048805b001a36e40f283991b7e32ec017802d16de35cc5ba8ae3162d35ce58f8ae9024235ca6dccdbf1a4e00b46dc8b6e9b7f016c6d58cbb1a4e00bc019800d16de315c10481e103ca106c12b85c90b8216d4393855a9b772c7c22e8b1c9b5736ec02d8d27001a07940f0841b16de00cc0168dab1b7d37063a187d49b7f2dbc12b85c10b9613cc4cb8b6b1b7b133c56c4dbb96de349c019802d1b5636e604788a71b6f2c040908ad89b57))) (q (ReplayFast.packedGroup 6 0xafa19dc5bd099214e219bc33b07d60cda6adc18d1ab534c62008d309afb0a1c1dd4d73831a15526b3c1d10435358e06c8c6c9abf10246204d5d81b208fa6abc0f7114d355634e8d51882e1cfa698c18b047920962828824991b0ebc0338c8c993b03c464e4d2b8c7218d439d4d1d85960d041764d15881209023fac1690a711f2e1488ce88e9f1d3c3e5456d8fea15b2683c0d31a0d342e34e873e9a0f032400a4d058c6610fa67fc6f903520eea41cc8390e7933f606d815299c7064c2ab4ca1988a1cfa641c52102cd3206136838e98cf14742c240d781ae31b262bc1930721314634e8824989f036c1814825904a1cfa0b1c65b02c51d0638083550e81307e0b78232983b06646204741909a1d0260dc7010e79177e1fc85df018230660bc8236982f042419c47f58fea212a60ac6611ad5304e2a98c0d807a364a605c287066530260348452970f0124236865100fa2e1c2244c078c4e2bd2602c20319cd300e593836f0ef53006022812300ed2ffe0fb8af30f3200025fec061189d2fe6097800097ef19441414bf595ea04a463a4bf3877a00025f8c15d06c52fbe031877e8a9b153463e47798c3a00743af875d19561a9c1d982691b660fe4165877897db00740948c7516e52fae3bf833103ba04625f4c1fd00e301f403880008ef319140248db3050a0d54206831b0f661de25f3c11b17192f960328d9697c7006c6bf87d71b192f8629a8d0697bf207c5eec6450cd12f6e3228b0697b3029c1408bd781f61eb60db867c8627187400e8645008a1d7c3ae8cab0d4e0ecc13488091b660a141aa83f906260c543e387ad05d920f600d84791a2506fe3ae877d0d4e1d7c1cf8157050220f40df4bd586da098a5b0c63b16c12f4e312837500ee2f463cc8268906f189c41b4bcf82a203aa5e6c6c906c52f2e01c843a975f048c5c64b75803607dc4154b738c3a2bd25b8c63b007e110233fc01917190b6e33f82da96db007c03e4b6b803201146c04b6982b60e140d14b658af2121c41f4b61807e10fa2b8c5750ae217520bdc17b04d12d7e1928cd096bb0ef467e4b5b890a2d425acc6271a252d5e313842b04ce131c16e8c2a96ab18bc24d8b5096a700f46284b518072369a5a7c62515e92d0e3178afe967f192c68e4b3d85c2031259dc06b196d2ce632587fe964f0dbc5934b3780d2329a59ac4c71657189c2154b178cae2c5a58dc64b0032047458d4b278c4a09a2592c6271ae52c8e324801902562e32590c4c10d012b861ab83b88ef72ebc1e2417b8ef605ea298c53115c12c7e3258282963b192c024812516370c5c58cc07b0ae60a0a58bc48f19f52c0609f811295ff122421e4afb808a35245c380788ecb1d94062420984122d0a57bc45d1b351f8602c813501521f8257ac02305c2099a579c02915e30db41344aef80a6355a44dc89b10352bb61ab841907712ba60c98c4c95cf071c0b34ae58056189c689836d15c71f6c3a9826895c3189c1338c79085906ae0d5874290eb22a442d81b110e91d363b885650e9a1f8a56bc645115f2c2430e8cb2913732ac1344861898e144a3bdc77b0f39210e0c584010bda310241bc02b085a09a429588368f771d2c3dd83aa89f701246bf44f589ea171427d43238d4e1f8469b80130645205e3288057061e34c23f0c65100ae1a9c6a882828eff0cc432f82948a8f190c671453f8a8e14fa0dfc15703de06fa3b8c0551af9000e0018b008e2b01446a483111ab91c4e0ad8c8e8c2b0d5c1c644ab86be33520a7c2d70c25000e001861500a2053c22d8b71095612845b98ce516d512b62a88440848f0c4444440038006091c1548b72848f2dbc30a8051029e116c321844716fa206400182a1013e202c5b08247095918565b6800300ba3202123c563115d078e2668b1082c72104387415587ca090a040c0531b11000e0a78673029e2dbc0408163000504060ae83be8007116c5918bd517c6366c602848b17fa125460682c10142027c0aa8b5b0006193c38d8c1a8007049c0278d3302021dfc3d2800318f61ce460c81e30e2a306a0f1c3a907a2226a0aac08d014205545918bd517c60b04080824707a2078a0b1c0810582053c5b7816308b61f8438986150d762f7c3fd871b0ee11f8622d848b16ca1aec5ee861b1a561c6c5f441638102053c0b18b6e8ee3013c6058c6717d112b635d8be90e222f9a0b1c2c108b6058c25647138d762c62256c4ad0c2b1aec5e544ad8c8a1aec5ef8ccd16fa20643348d230c322f9439a8be682c70234050809908b61254245816315fe2c5c5908b1d0c8a186c6388afb02b62eb41cc83c91a52068c2958ca082c72d9435d8be117ba1914027861b160e31c4694881907321a9c6bd8b51175a2cda040c08116e5055631e84588103020415b814f08b6055458b8b1b00a619146c4839f0f561f94694845b0c32186c5938b1d1a22122c5908d7d163d0556040814f16ca0adc0aa8163056e2fac30d8645011a116c3348d2b10322fdc5be8ccd19062fb20b1c645009a028422d8d89073e1eac35387e5103233340b184ad092a36845fc4163835207d45838163077630042b388d0895b36845fd41638cd2186430d871117fd055615b845b091612840aa8bed17de1fec6668bf716fa2064405871117e90556322839f0c2902060408b0081fb2df46664081829e116c0408b5b169e) (q (ReplayFast.packedGroup 6 0x2aac3198cbd035626744d289af05c2008c5b9846708fa1e6c4d689b10ed219745f28daf133e15dc6f784c70c2610e437086cc83570f9c1f9822d045600145558cbd05fa27d422d8a250452120c240846f15522a4c4e78aeb16de2a1c1708b7317ca36bc3cb879f029a27b42bc83bd10de029c0228a1503563002555caab08f6120453d4aab935e11cc4d549f5800a116c51289f5155611bc6e4866719212aae5558a2493eb001451289f515571ac44da49f5845a08ac65e8a2508f61c563588a8088ab0fcc1f6822d045204646458cfa800b289400289a318e22aac38a8019025227d422a8a27960e372222ac9f5134600146388a2f07e60fb41168229091a289c22a8663066a04640a4429593e6281c50d880902ae07b452c81c107320a52707c6b1153d3826022804713de32944ee4dc98d622a324fac00518e22aac6e489a3144a1c5409480191b8e27d46f88c970c7a197c52880491ba201ec4f5875d0d4e20224fac00515563724116822b197a199c54489f51b2d380e53e8df114f137264d18a25000a31c4555871502520064116822b197a012c03d83bd103e372453e8cf10c321c8c5414dc9934628940028c7115561c5409480191b91354e1de881f0f851c56116822b197a28944e889cb17d21c544ea4be98d62289238ac01f0e292aae6388a25134600143588aab13a2270c4ea801d0e2b37c44e68715160d275e31989d6955728943588c71134600145558be900962fb45104aab944a2aac6f88a3495572aac5224c9199220b0a657c49909ca152421c4715823631bc38a4c71944a1aec5164bef9c0e28425f5c019160d2fa633385d30b9a171c2e88dab17da1ac40248045008e2a3452889eb14261dfc1d782c8960f190c5c64aab97da1ac40248045153e29546f089ee955304bc09489ce94bb04a44e04a2798de1234512889d0e2b048c09489ba8cc3029c08f87148083196c64b4005944a08ac1168041000a26744d58cbd134a2dcc3588cab136a206c116822b197a269430e8cf10d7626b433089ae800b001451449f59b8e0446259865d192d00165128dc707e608ac1f38227045a32f417e80051386187400e89f51036207c65583bd04d204441b281eb03e607e44df89bd143b00f467a49f5845a08ac65e89c30c3a1ac467886bb13aa27344e78661890a365a002c63313ea198400249f5845a08ac65e86330d621aec5248b6f13af139403f46618c3a2dcc6578e02800b04a400c82e116e62fb4358879b0f3e001402580490ed20ef406284c70d2a198433b8a8c808328940208dc68cc327d432e866115550ec60258448808301043af83bd18f6207c5548b06808331c400f8be90c36010463d881b0d622c1c7018cf10c7a19144eb89f5139a2a345488a5116d60ec45f789ea93eb163c2e685d1045a116450e8a5d0b0e2aac4ec8beb16d627d250ec073192e27547048a1a93af325c53b4041803e186c20f87d3085a1ce42958a2713ae04a4038807b03d60104024822714b6354c4fd404193ae01c40f981eb045608b414c8a1d0082005250ec227045228724ebc227137a275c1c381a103d6081403e8047137d287664681a1070e2872638cbe9133a26a46388645134e0a644d28b730f3e1f645544c71804a186c11582270cd231c440d89a118f632ac2168739180e14ac4db89a5070e00ec0d24be98c3608ac1138be90cd231c440d881f18f632ac1de8e0f133a26840128c07085a1ce44d2852b136e00ec708c38b03492fa631e863f1c221d7c64b8be89c2331ec5544e0f803e07f4038811097d326d44ea801f17d12aa631f863d1552325c4da4aa99a761cd464b8aa89c1b19dc6624e0b8c6637f2704c1f300e1381e11582290af20782702c61b0c3a298401f8a3c9c0719043344e0184ee0bf26ffc633093237f6272843c9bf7012c6fcc1fd00f937de37485569beb1e6403b4de79bce33826e3cdc7144937ce09684cf10fd371e6e38a329be312346cb4dd9808e07b403b493987ce089c1f888f712a205e46ec893907aa0e326eccdd911ed37be053811f018937b65158461146137ae048887f025a28b26e3cdc70d6e28c26f4c45b09022f945454de78f3e0ef40384de59bca2a1c23f8a889bcb11a42368a929bc710ac3eb807a9bc308b41148331023134061d78d009bbf08ac11481eb03ee07b451f8a0b075e077a6eec049167d376e08c8cb09bb305c44604dd79bae0c441868a589baf174c2e685c70ba2278c1878cb09bab08b411481189ba7293c18689e896270fcc1f68b129ba308b4114811918de0c2408d8b189b9f15cc03d4dcd845608b400a4dcb827a31ba6e4c04b0c86186c5ae807a9b8f171c1f387210e75044611682290002300408d811113753706144828b08b136fe06082349b7b064c1ea82189b7717a405785d49b6f177460f4db598da00d46af41db83ae076c00a4639871618e2379c2d506711b8e37186f30c25077620d85f103ba09526d8c4b7095e195c22c40b98bba02e26d4c41b039609426d3c5f1039a094a6d2c5f1039a09526d0c41b03b209426c6c5dd01721fdc2fc4d8b8bba02e46c4c7f70bf535ce3c685fc8eef1ddc4064c3781be09121eec24b05df1e342fc42eb85de0f741754c358b4a35ca05cc3fd017208d2566cc35159a118c61b4d85869a05426afc5ef1abd18e631c827c9b0317bc62c44c98512) (ReplayFast.packedGroup 6 0x28b40028a251b8e0fb419988f711ea375c4a6894f12a22dcc3cf87d910fe349c6e9495193e20c3452b494f94760c344f0494d8cee34fa49cca3b1af6291a47aca2d144a23dc09683ed07e60ccc47a800491ef0fb41f98333145a001451289c51376049c18688f5845608b44448091002921a64528869018221f243fc22b045a00cc00a47b587e60fb43da442985c22902135c22d045600140d5c0310029001651283f307da08b4114826b085226bc55481ab152e001419a8a5302320c3c05bc14d111100161358429135e2974543804b10fe289455489cf000a02dc115822d11ea2dbc17082a714e624e400a804b11ee00f42318a7a927329cc50189b1121737d45ea48f785c201ec5fa875f0c4e32ac53d8bd5136d23d6512826b000a297414e80b6886719445c64429886610a443fc22b045a27d465e8576885310cc52e8429139a11a4512826b1552371c5c6863d0c921dfe64b89d488532894002826b14ba02dc21484cf0efe371c51286b315021e5633b86530d3d1dfe2198019144a09ac5548429098e001452e80b71b8e0fcc11583e7045a32f417e8d690d6614045248a8d00963032219c429045608b44ce84cf135632f421989a488532894002826b14ba02dc2e9822b0b8e08b4214877f134a32f427989ad045a08ac65e89ab08ba265c39584ae8eff10a4219ca2508661acc4da443384b628946e3800504d6297405b862b0cee269c218c72d057d10a6512800504d6297405b84290e563792214ca2504d62aa40028a5d016e10a44e6804b045608b421889c3197a15dc4e5807b0ebe31ec4d944318096371c3158a25003a01ec3ae8b7d0d66275433b89a7199a2712214ca25000a09ac52e80b71b8e174c1f983e70b8e00643ca825b13420bf421484f314f235a45918a80885309ac2148a250f2a0f9c1f9825b05fa2aa452e8227086223dc43f8dcd129a053401e843312a224e43bf8a00886308ac116801507ce0fcc12d82fd144a00641358aa914ba089c01e8431086e21f447a894f029a1dfc500817102f200043cc82628eff0064116822900962c8c5fa807b0bfe1d7c6558263023237440bc89fb140e0a1c3bf4795944a09ac0028a5d016e371c2e985cd0b8e17443ca8dab00960064554862b164601ec524875d0cee2df4638479588520064512826b1552371c0028a5d016e174c11585c7045a32f4279890b053a2944024807b0ebe1d743b386a71bde2cfc3ca490b8096174c13585c7045a08ac65e84f3085200645128aa9000a297405b8dc700f62c8c3af87671bde1e5614e822b045a242c3ca8d689217174c1f985cd07da171c2e8822d04520cd46ed442988521d745be86a70ebe2894170826b1552371c0028a5d016e18ac485897116462e24524867718e3269c6668a3a934f0fc42e889a719892e265918c7b05ba00642e9822b0b8e08b465e84f31ad22a044d9cb89085525c617082dd0ba608ac2e3822d148632f42798d69151a2cfc14e8a5092172894135800514ba242c05b4429944a0b84135800514ba02dc214890b80960124528829d148510a6512801904d62aa403d40b78ba608ac11385c7045a274c4d98a95151600645548469009631c44b882e1148e32f427984b114fe242c05b801500762814214875f00f510a663d867d02da10a24b8c9d313662a545458aa918e2012c23480190ba608ac11385c7045a322c5238cbd09e612c453f890b129a005401d8277140a25c40b7817900f21f5c2144c8b98e2012c2348019045a08a4591807b17ea2a8c3af85ff0ece37bc4f88dd102320cc452b4c71809611a400c822b045a133c53f8cbd148e30365fa8b898bfe2e3252ec00514ba28c24d0c47513412c3e36d86cc95eb2bd453e847515252bd623c847f14f529763398ca6945f29bc0fe8a7c937301ec2b98b3e936f00f450149b1940607dc53949a994a611d4527457f809215fc59f49a78db61c5c36649a1980e31e4592426b800a09ac518499f8456089c01d8385041e06724a9c9c514b2294433089e284d70f9c1f9826b05fa08ac11687948f6b0cd46ea45778032007c4e5426b9b8e28943da826b14ba06ac6e387b504d619cc51283f307da254c19a8339053a27d439587170aed254e6ea8a25029224de441834110f523be3248b8c8aef2c5c575857712860d1444e4577823628e45158577145d1ed631585c70ba2139424d8c0d08721cac6fb426b944a06ac6e3826b133919d658780c484d726ac4da83f307da09ac14e833505660a744d3830f0e6a26a44d585c70ba226dc6e6803b04e626842ad853506e2254a1a3c3cd072109ae4da89a5133e0d1c31589a5133e131c34a86750c4e0b8401283e707e2301c3cb82a713521cd43da89b7071e1d141b7864904d626b4210848f126d1ed639a89b70d861c5c4dc4347934a0b844da83f3044e0fb44d38335061e301c477879b01761ed41a3499f8c4e2bd431382e1004a1e6c3cf87690fb237bc215899f162e26b4395845f13612bae575846d08c629f2575ca7908f22a224fac01d0032270a437c45b08c6365c5454639807618e20d5c005035628c22bbc04b1712351a1d8c55f076106ae3298c971b8d00166e383f304560f9c116800513ea06ac2bb8cbd05fa275a2bbc45b1b2e15dc241847b08de380a2bbc9ad08c226aa0d5cdc713ea19dc002845b144a08ac1f885d1045a)))) (q (q (ReplayFast.packedGroup 6 0xbec076406d800a01b4031828f06222e245264311800a01b4031828f146623c4188865b0cfe00644ce89c68cff19140028043012201ec3ae86a71b6619fc1878b8d14c519fe3228091171a2a3232dc0050086024453489d314ae2a8c00c89b88623001400488f5062232e4545431188de19fa147c8f1000a0024519828f062223d463a867f15150c460368a330cee0014030806311e2010c04883110ff627345288a13003201ec3ae86a71b66343c184865b15211fee0488005008623c4036806300c228cc33b831117d62702188ca8b13a6295c50c80190ca21fec03d8aa70eba28ec32d428f946619dc002806d00c2018c478831111ee0a3c5458a5714321fec32d8aa6851f23c40368311000a0184021800901220a3c3d583bd0fca01ec00085770032006c0f589cd137e26f443486430ee22742147c8f100da0c4447b8a330cee001403080630cb60a3c5288a131a1e2a42147c00500da0184031804301220a3c00c807b0eba2df44d286bb14a628543fd8a98934b283c6868a6c91ef00140318043061223dc5458a51134a36ca47bc0050086024447b89d314ae00643288b1891ef0014021809111ee26946d986bb14992696002804301221eac1de807b0032270247bc9cf14a600646e78db28623269454a846f150d0a3e4e989bf138a276423787fa80db23c40028043012228cc147806d1516298c4f589cd014e19fc5b5875d0d4e1db46bd8a5101fe0c241888a8d0cbe350233fc481150e116c23d8b2314f101b60028043012201b423786430cfe190c23789bb1a4230323d4c61b085501b60028043001202445198a6913a627c400c8cb900f61d74353806d1432019c52b86618ca21ffa036ca3314d227c44e98005001232e43308aa30cee0244478806f035201b432f8ccf1466002465c8043003201ec3ae876d1b390a3e47880050086024451989f511ea01ec3af8cab051e2a2c53188f70766290a147c09113ea28cc47888f5160e001403782c3051e019c048804313ea28cc47888f500f61d745be875f195629a452389d313e228646038bf50cc2343453f862515462a9c3d48aa491eb331c002800911ea322c2378cb998ea11a454a4c8b9516120423d8a8714f2275c6e44c7588de11b42318a9b1bfe29fa638c9e11a92292259cc8f514c629a4535863f171923c6002806f00d623c41614b1b890a382a4fdca6908f629824cfc64b167e0a0c18b89e491e30fb4002806507e601ac1998069008602440378a33058e27ec350899f11e229ac5308a4d13ca29a44e3847b163523c64788b3913e61ac44f84b39981a1d743538b8910122ce45514b8994ae1ac452c499f890a2c8a478ca3308b62c8c2bb8b8918e211ec4788a4f1422267c40489ff0f560ef46ec4c71971215dc4e98a1914ae254453f80a708f231c25c4c9f108f627a24fdc06f000a01ac163806500d2010c0048091171227ec63a89f1090227b263ac45b00de28cc63a84811556120c50a89cf14a634145498019014e0c342a580fb14061d746ec4c7593a6286452b8951152a0064053847f18e303ec54d875d133e376450249fb80ca01a4035804318e2274c50c89f114ae25444fd4c71808601ac03480650d76272e4f68a15139e294c6068019014e0c344e54c0d96d627025c4c3ed000a01941f9806b066628cc52689e514d2271c532801909022c7453586a18cee19743504b2389ca32b2505ca53061a27b24a9c95314991f8e3198a450906174c11585cd0b8e1744116803d136600546d580670c86282c0f985650ee21f8c64f8cb91a0a110427284b491c3197c1938d4091a307d42b288d111c20e7c2328a52943f13ac66b458d8b9a0fcc1f6833d0ba2161450b89dd141a284c50d8a1f0ac60c5c4b2456b8b9a06a42e8858d07da0fcc19989e514c629345358a6d062e15ac4b2465b8cb61a8a51dc30914752aa62a88e1094bb07e4415417b8c4a0dd40bd4a3b8d4e0a0a4fdc01916d6029c4e5c0fb0eb9270e18681f1073e30042b98280936f1e6458449b5901e099a4d9c22b045a01ac00a49b18c4e00ac4d7cc7504cd26b619481149357012403d40fb8eda1a9c14080fb036e1d0a4d3c30d110d26962348de89343299454b8b3f14a523d6534846f14c523c623d848314f921fe6eb88888b2f165c0d88a1690d308ac1138d2c835711a4591409988da204a04ac1f30aca2e1a048c005144a270408f812913be01644d14005800a024404c8dcc81230014115822d0356371c002809510c628a45128005012a02444e084c7004a28841708c070f361da46f7886890f300ac31389a1180d21a66e589de812300146e680950122144a135c86904d6118423b8a8890d329e453f846b14f909ae1358a8a90c718cc019849d1bf910a66f68a2884d7117c54d4095800a09ac43f8095139e174c2e384f3144a0fcc11583e7045a0a9414d82fd11ea00545b78a7307ce089c1f8802f0122280c1c68deb06da23c405d8878812b174c2e3800504d621fc2798a2507e608ac1f3822707e208b44e0812d05520a9414d82fd002a00bc0488099012a0e3443489a508e610a44ff886310a205bc43c49a594fe291c1708df2934331e4215499d8d62275247ac9cf05c22dba214c429139509ae13588f518dd25c62458be491eb23d400248f78ba617342e385d1139a0b846d548f581223732135c3f304d6) (q (ReplayFast.packedGroup 6 0x3502188cb6f16b22a4a161c07b1afe04bc549421f95ea012451989ff148229ec53e821f025e35fc2bf8bd30eba2a0454186a70cee184c3638a850c9e1ffc6e889e883c301b40048ca9144607840368009000a00dc01a803905860c4c09782a706210c4e0368009000a00dc0f08a23058600e400b8313054e196c0fc80010ebe31ec655867f14de2d6451f467f8012001401c8037002e19fc5208be10e42292a33fc455164e1c84541465b94fa291453a85318c4e2ffa22ac62715e51126224885502e22192224c17902e6213a189c009000a00d44fb431194f6280c5b78a7315ca2a4a161c0091a710a560048005006e08ac2e685d1045232fc15f83db0e3e0f4439881df0b0d07063cb877d0381087e0fc82c314f907860048d7100db01bc519806d03c2116c6a589fb043e11bc240847b155623d453c8295001200dc64842c383d607b45f742959466089c11689b3143e03b4527813905ba0bec32289e914821ffc00e880f0765087e0f0806d1466116c6a589fb00de089c1168a7f08c611d45458a9509d6087c4d98448843f11e454d8475152a118c545801f08b60fcc1f68009006a087c4378a05154611544f88339008a0a5403b857f0eba295c3be8663107e31fc652855f0732340c50c429583d607b47038a18843f046c0918c6f13e10786518806d00de28cc113822d03c21f8c10f8017003e007400d89b311ea0c44076831311ed087e3f181e100da28cc14a821f058619fc10f8a3311ea110c4d98de1007200d401b89e914f629844ff8a41008a048c701807b03f21d7c5e98cab0cb62a0a161c06d03c20a5416189b300721c5453042c380da07843f18295043e28cc1618313152e1ac453242c394c2293c298804914c227a409182c300f50c4e3198b5a858729846eb87fa843f28cc47a80b3043e089c1168009008601ac03280ed19ae202417d811b1636290403d8a4f062627a214ac7e303c201b451983f3044e0fb411682950586002402180650666202427586a1143e03b408d82dd05f601ec4d88a3d129e1fea404ca651012294a33fc67f14a6012449c467f87e60fb4350867f066524e63228938901327b40918dcf101124e651983f307da1a846e8833285870a54036806f1b9a00dc16148f1824601ea3fdc75d0d4e36cc5c4453181e21ac43fd42958fc607840368295144a14c40358123127114c64d98037006a01ac6f087d30a6229943fcc12313d914c608d8a33044e13ac6f880eb05ba14c4022812317c6299a298c9e10a6227ba3e9c9fd0246276a14ac06d03c226cc01a866314660a544fe86b1192e281a14ac1e1136601b401b861b00d61f8c0378a33044e26743af875d18f632ac353877d0ff210b45f087d3052a37844788b6f07660b745e748f1946637c45228aa10cb70ecc31882dd00fd0a5603589b3006e186c32d803500de0fcc11383ed134a0ce463f82c9079e0ebc14a8a3d14ca299c134848d02f222d214ac66311e201ac3588e0f152e0a54246855f107d269607887fb0d6219fc532499d8cc601ac03d8001008a07e44788de112732fa43fd48f1808a38244f647fb8ba617342e385d1196219fc54b47e38d76289232dcddf02e609a2224c0ed05f60b0a188ca4113fe18d417d827d070a0b1a0f0c06d00de28cc3fd865b03c2005c00f801d00360c4422484fd0fc621a62778a288fc7089c11680ed05f629044fc86331a9611042a584b4889301bc5198227045a23d443480ed05f62dbc52089f90c6611046ff8551148a1f8c5258939171e202a0f0ca33044e08b40f086bb0892046c0738a1f01ca1fe416e82fb0fb623c45b744498d76078458384488ff3131c3d488f4889328cc113822d150e13ac50f813901da27ac16e82fb008a290c03d8799076507865198677001200d422487f9098e03540f08c7b0f521aec47a4449806e00d400482dd01a6078465583b3144107864ce822b04521d7c3ef807b00fa048c0f58a2b0c8611242af8c6f03c2276c0f689dc933b08b4114804b0092011452889eb0662043a3fcc037006a00e4113822901d6046c3fc875f00f600040258049008e07ac53c8a0114862944509861b17fe340453847f9946632ac3fc89ff14821874134869506ea18c454147f998f6186c5838a0114862ffc5f087d314e22a3c3948a888cb728cc113822d14c6012c3fc865b00f61d7c1de8c7b1956207c4ce89a501da381467849a5898e13ac2778a65162229824ceca3305ba0bec1d98a3c8cb7089c116865a8ff3012c5198227045a046c3fc8017003e039c2778a608ff3046c5198227045a1fe40738a1f01ca131c2778a6505ba0bec5308b11147a1f6c478c75307651fe608d8643044e00dc51e88f1007229847028643098e1fe421547fb80da28cc3fd811b133a298c535804b1372005c4d249b994d6287c3578a64934b190c5198227006e28f43578a6509d623c607582dd11e1267608d8a330ba617342e385d1024604bc3588cb1152e287c0048c6e91e30ecc5bf84468ff701b43fd88f1144d21a647a8227045a21a407380ed027223de17d8b6e91eb13ac2778a7a91e328cc00b801f003a1ac447843118ba6089c2e685c70ba208b46d5831114f123c6113822d15020c445244869844e08b44f4831113c11fee0368a33044e08b459c865b802e196a33fc13918dd196e00f801d14c228f4188c4ef051f) (ReplayFast.packedGroup 6 0xfb443181e701da001402e80590666174c2148a248ba701644ef442980ba10a4511830d010a22122bfc72b14610c46395822b045a116c0a684a1094e123c1888a691516005402e805914ae366c4f8448f801200b40024311891e027c1884577844e08b42bb43119466089c11683110aef0bec072448f8622116c04f83bf0529112e53c8a4f1b3627a21dfc227045a039c26380e505ba0efc30d821f0d762dba1dfc6bb14f5087e015821e852b28f4530802b05290ea602b8814866b2f841ba8ae28623023400242c394162992147c65100ae1a9c6678282848f0a3c5198227045a039417d8246851f174c2e685c70ba229645408a97151a2bdc65842479bae0fcc1f683351112091c14780b70f2e1a9c59f89a1024e278a147ca7b024e27a2123cb6f024e27820f3c143143d053600b89a2816f00ac313826680db298c02b8a6b0452016402d89e5133e283c18b87ab123a1f94044844b0362231200bca3300da005c0a680b70e562bac0f08de481db046c50f8090816f289400b806d00de28cc1f983ed136603b4002809100ca0ccc2bb8dd7016e005c4d98a3300da05340f081e7149e11e43958a5483cf01b4512814d002e26cc0768091000a01a40328a3307da0fcc199857703c20a3c32b845b03ce010c2e685d10e56091c38f858708a1091e1238479150228bc2bf4247942e270c53a41e793d2278c4f989dd08f215fc0f889ef0e62279a076c017045608b40768065002903b65198017136601b41f983ed066615dc0a6845b00da2cdc00b89b3144a375c1f683f30666053422d8a331a960fc407689a915ea079c1df8a2d08ea284454283a912b103b65198017136601b40378227045a13ac07682fb086105365128017146601b41f9822b044e0fb4116814d03c20a3c12389b3091e2c5c19986a1002a010c03482c309d6287c076811b05ba0bec38a42c387da0fcc1998dd707e2024403d875f0eba1a9c3b682c3133e27144f18a0d06221cb41da89568587174c2e685c70ba2275452c8cb117b2286a0a6c14d048f0b0c515414d802e08b41158015029a01b45198d4d002e26cc51283f3044e0fb4116804300d201943be83330aee375c12382fb056603b42638649003e01ec3af875d18f61a9c390862a8c9328445278a8114de192c649462b803e10ac2ff86230506296a2bbc6571a81091e3be82470d6629ec4d0801f1b9d091e113822d14922a0400e89b100f60b743af80ed18f62cd20a6c2c3144a005c519806d00de0fcc1f68005012219343248247136601942bb8333029a331c6b4887e848f289416180050122010c519806d00de273400c807b0eba1a9c123806314a22cfc3ca8a8c848f02441f983ed13d605343ca8a8d0672091a2bbc017144a0b0c00280910c9a19240218a3300da18ac03783f307da26cc034806515fe0ccc0a6857700f61d7c159864f138a26fc4dd89c31391193e1f883ed076a08a43278a4f141a278c26780a710ee1eb444b464f8efe193c508876113b91dfe53789e70ec3133c4d3464f87da0fc41e0839f13860ed44f484cf112d19360218a87136601a403289ca8c9300140488a25002e28cc036806f07e60fb432686490cae26cc0328333029a22146a08dd68c930b0c512806d0c9228ca326cb7b058628940368a33091219263ca86b315190b0e512801700da28cc02582c30032006c1478649012215dc4fa89bd139e34d415989d1139207f4000875d16fa19344ec86550d661dfa324c2c3003a288451980170586007c113822d05f621a4076428f803a007c113822d03c215dc52084eb051d0b0e025801700da28cc113822d05861d8432481e109d6287c09c80ed02360b7417d807b0eba2df463889b113d2352454046498ec20b0c0258a25002e01b43da829d0fa61df403d875d16fa31c4025807b0ebe31ec5198227045a2e34327864905ba03b426384ef16562a023e9c22b045a018c00a47b587e60fb411483350cb61ed45f381148f6b196c5c6877d825e1fe23b0c06d0f2a28ca38aca2913622882161ca3300da1e541614311814e2f5a161c04b012201ec3ae8b7d0d4e289403682c306222e342ff864913aa2fd414e8c708587024400280630585196e324865114b10c4622189531bae2fda161c433171a192452c42959466089c11680e701ca131c16e82fb147a189c10fc42b18f2099a0f0c49b1c15005e5128009000a00dc01a8039002e01b40f0821f052a0b0c18882a70cb6012c38a876103ee1df403e867f0eba2df4638477d950227a40918afa8ec300240028035002e281c3e988ee8e2b29dc4f386c78c922eba33fc45503ee1d843cf465b94f2280452189eb14e2189c0918bfe8c9f1d7c3ae8cab16fa111c2ff864904ce2922188c06d03c20a541618009002e31bc08d8a2b11de28d2161c009000a00e43958aea852b01b410f8659192e28ca10fc21f03c228cc03687950012001401c8a4f14a2118c00b8a590f6a19245d789e2843f0024002827f006e01b4037843083c30024002806d00de078413f82951a72012432b8037006a00e400b8009146618ac57a821f058627e4501812f00f626c43af875d05ba31ec3538b2b167e131c6b48a06858700e457a8049006e005c51982c30ebe1d7463d86a7167e0c44097864f107a10ac5228a9f098e26c416e8d688c9f00dc51985ff0c4e0a0c52483138612))) (q (q (ReplayFast.packedGroup 6 0x225e0cc89cf07260d6c44b4a2983322892513cc45105527be0c789ee83bf01840ef4a258b463132511c5f104b1288626687948637105434e831a89e3179427847598eb2212a3a3c74700f9287e13f82be93770b3c4dd4a1b8cce0b1250bc5e1142d28662f78c6d05ee1cea50bc1710465017602c805d066528560e787ca93cb1be40d489e4846302ec1184a138b96033405846df8a461c1436f89c2942316ac2c44a0f88c22b2a4fcc41713f10ed61ab83b4941b10846194a0b8b920952503c30f178d281655b8ad302562ca2090cab7155e04845634a03805a028a4f1c4170fa606f44f149a38826268a500c37d07e927fe1ad838e93fb016c0f249f9859e0ccc63580f10d2e27e412549fb805e0e4a4d1c69d134627e66238d5093ef037417e49518bd225424fac5ab039a085a4f9c6ef03260e4a4f8c273071927be139839293db1bd44ab49eb80b2018410a49e983a2113c2c449e7884213524f2c58d13c7311c12449e183260d644ee46ed9aa2327412542d385a60fd213cc3ff04f21bb41c749df8392368a4eec1c31905276e2d2851d19ed2766115835918b5272608689c893ab09dc0c78392832b065461b49d381ee104c12549a184ae02a44d049d18306065400a49cf880230b24e6c4c31341272e1f783e5071d27260858014938f12d427284b2938b0434144833c93830d5c4e049c386b61b324e0c287076d26fe3398732937b09b41c949bb86920bfa4dcc359002923de2f2842f11ee154a4d9c289021a0cda4d6c1830029053e0a783f49353090c62080351855269e5678adb1722048458249a586b60fd24d1c0f704950c16182839492a70ffc4a949a184aa095c0308112933f00e4220499d89d614524acc5ed048613ac5c84957885e16bc2ac495385fe0dee1bd83f492a3066412245cd8bd217324a7c2d3164123162d688c49273106c1fa471588021c5248ec1bd049123de2e784f091eb064c2ac48d18b5a0664462c42f0ab122a6309870b05260eda44bc2750c2522361ab87fe860b0fbc182470b8e0e1c2c309488984b60b2243fc401188106fe02981be90eb009c5e948718092270a2dcc2271b750cee2dc833a90df01246fc486988da37ea432c0231bcd20fe23b8be2907b11846724837801633ca1a3c6ef068d20ae20a8d0a811b189404648158a3a30d2404c3fb183d01c600c80708fff0ffc64044fb890613ea3fdc02717a91fe60118b24805300a468947eb80723492112c04f1a65056611281588fc707bc581462b87fa18aa3e9c41118350fb62d883ec8f6b018c5af47ad827e26b23cac02b16551dfe02b8bf68efb11e469d4773840a32323b0c05b18091c562f48c1c8cb701a45b2437f844e1faa161c635058505761bf815c823318dc08c465589462dda327c06b107d193601f8cee8c93176c28285fa8c57178c6df45d3995a352c17e45cd9882090c0548c888b2f065c122434786ae06641a3458d882e1cf22bfc40303261bd41c84577850e33a22b5cc49188a09241d1873c8623178c18844ed8bba17e226fc1b1049112b61a28772891f17e4225c2f50e7910a62c88c5e87e3106460543ed8b8217241dfc6ef19c50cd62f68242862302ec11a42c3806e0bec13e429589be13b42ea426b8c623832123c01d0c3a20aa0aec15d1799087e0248db283cf31ec6558836823300f425640ed894635b2072c02b0c4e10b2048c05b02b6080c0f2408d86ea09a2036c633195d010e21784b6802f0e7c694400580c20462001c0171346000c24780851b99000e188808d01da28cc1f985cd07da174400180050122017c02e805900b60ccc2c2804300da079c5348a63141e299c07285651151079e0768003000a02441f6805d07e60164199806d0086017c2e685d100b61614519822912a203940f3808910e9079e506830d13b9039613588630586119c23e8a8880db017c2e685d100b616141148885111a21c4044859710a5010e001800514661e5402183ed00ba0fcc02c833300be298c526865b00d9010e002805907da01741f98333012221fa001c48f01da28cc11385cd0ba208b40f380e50aee352c16e83351b9a010c02f805d00b2016c2c28003043e09ac3298655048e15ac2c6421f845a089c07282dd19ae131c5198577052a087c22543359466123c6a5857703ce0cd41f880a3077e26cc1ed82c0877f335c519822d044e039416e84c70aee03b41358295077e291c53f821f8c4e087a1f8c48f19ae28cc116822701ca1a3416e857703ce03b4021805f00ba01641358b13048e0a5219ac48f146608b411380e505ba352c0f380ed0b9a0fb41f885d105520af46b5833500861e5402c805b0112091c2c283b514c6283c52f88d114cd0cd60768a33091e15dc6a582271ad60af4154822b07ce17341f685c707e2174411480a30e421c5c2a9838f0b060edc0d281e9042d0536313802b066903b60a680ed00be0c462478dcc8423028c10882c081db005c4d1848f1b9a03b42bf83110852174c35d8a868ba701644ef83110afe03b4214805d00b6010c2478a33044e08b431585d3010a02440938d4b01ca039c2bb8a7b05ba131c5b7861b043d18ae519846108ce29ec5298a150c662e146a58d7b0a96273c3d28dad1405174e04288a688530fb402e83f300b20ccc1148a6314ca27942338963125a02146ab40ed891e0c443958a3307e6) (ReplayFast.packedGroup 6 0x200a5f3c5c10ab52f8e25885b48f2305cc3c84be18836072c57048f58dde16c447a4bd98bda35725ebc6eb17ab100c1c84ac388c62b0a4dec3d713792f4e3fb85fc979f10542c04bcd8a0e17ea5c7c2f50be92e2609e8516970b0cc40894b7f883a3692369c5c11881103e20786d296f7107412b4a0f88f6283a5bbc34f04da0c020efc62103bd2db633b867b06712da6303860d0d292d9608e807696bf0114092848100f52d1e0238b4696831a9c5be8b41050926be025801d135d2d1e00e81f100f92b9e37a8ae690f3133c43c44d18c3e13422b1c563168e159c5d845638aca158c5a649978a0a265a585c62116152c662d8855893330c2410f430f861e087a3a6c12900922c6239cc9990e71134601284d083eb07d43a64b5b8732157c0484b598096006c0fb807c876f19641db4b5780d637c25a2c04703e22c820f1c01f03c52ce61c582c2966b00ec5b44b2b8c3611ec6a24b29826e30aa554c03f15512c9600c812b00f51346268842a964311ec5b64b139a3e2be2588c5791811203e3288225101e02da585c2e304cd2c1e0288d8695f3186c2308cf08f831a743c04791835e28241e1879083bf0b8c0ef47bf873e0f143df87c10d4e1ff23e0c7c10f7e20bc3538af88dab180c36a47a7844a37bc3b487a6960b2d1403b4b03803235d257fc01d00f51b5e32886d695f31b543018aee95ef17ec17a858c95eb173c2e2855295e717942a948a58a161434452460199961802575c00b0012025c53f4a5586aa2952573c3570796315a55bc6eb156d286635f8757100d27be17a85fc93db177443546f18d1e1bc439d484d8596213441549dd87f608ca2f1c407143108c62f18230938b10744e248d1832627b2434c6ef11a120de00e88688a4f089c41b43f387aa27ba1f3c18113b90d1e2008346811b009c046436187f636da181c3610a4d000e1f980030d060f9c18149d180ae34823d1c0570f450c8e030832291b300ac5ab40fb809a03ea3a0c4110e810e5620089d113720e52469c8d91312166c46948d98b3a166446c4ae3882225522c0c5810bf11e362bc878c933716542ce859b13352b4e1fe8234956b1c3c3994ab18fa624824f9c3d913e52a3e0bf8a8e950f03dc5434aad8242048c08f812715612a362c8898a825b04bc0968aac8f1b01a422b46d38da617ea21dc4ef0f190e061c08a8d156a04bc5854305860a10ea567c5cf0b8a155a565c633096d2aee1fe8232956f100c39d444b889617ea557c3e907c20e3a555c013001a03a20afc15f033d2a9e2f7873a954b16cc25a4aa3935a3362550c0ad07e9254620089508dcb0d6c3724939845224e254fc5db0bb2263a54dc04b10792a664d68c2a951f14945474a97995a10e43a48637072526a62f789a89073104441c83ac952b2a5446c859513292a562cd859111b524462ee85db0bb22442182c03f06092a4e20186e30e752a4620089b913a20e4206ac0d500292a3e1ac8ae6951b0e04091812715811b963728cd495171e14315499f8c6610e23c6c633133d1b4e3c6824887032c143698b9085df0bbc124437b87020dea029c93b112a363447d401780a6005a182c3ff007200f418243b580c2018c1da4a8993720fd219ac0d90669092e2fd878d04952a1e20983dc950b192c41141678b86059a376cc4518920b3c1a584190dd92a0e008800903492a0604d8d848d7b1af44244a7f8b62321c10e49f786aa1d2a40ac1cf05220eea3ccc5e9102919fe00f867e83bf01f43cc8266821f043c0ef426f84de27da53ec0dd031208f2087c0130022043a2f0c3fb0bc129ee1ed821a94e3357c0be8a711b5117862f08c1894e717b40c48a7294f3074402c821a8b2f17a420280dd0b2d29de2f88d1685db02cc63640b5859a02d41764a7580760bf2539c0df047d15de1ae857694e336d44e44a6f85ee0d424e6c5cb1399140e28181328e970b2c1fc874a8aef0f442bb4a639abe36d40d149f981e2298a4f2c419050e105c2bb89e5076d13e620383f489ef179427c84f7085e145a366c349050e10644fc437986aa0de2293c5270d9929b66248c450dd9010e33985ad008529ae3748c6281c309bc070830094ab06d452a43b986ba0ee2530cc49188a28f46a880f114c1286e037825b143529a623686511075299e1b78b6e852b0a542a94a658a2a2b72531c1a90df21a5c6344a618d2e0cf252fc28718d1296e33982c694b30fc41f78576865b148428f836285b70cb416d4a57881a1a743a04a5588221c0466e87d294a70a441994a5186ba0fd2527c6dd19a9293651885cf15f900c6018821894970fec2f0817904651bb620b86ec923b103c48e46d986ae100c37583cd07220e3c2bb827301dd1b4e0928aba8c031b6430086d294930a5c19e4a47872200ec1c74a45805e0afa521c00f001203a2520c417049128fe20186f50bce1cea2b5c4170ad528f620b824a9477179427c85cf0ab528d616a80cf1b7128ce2d0851d146310bc64247cb83b21f2a13dc27b07251af63ab86bc945f14742d085e5085e154a502c1d903aa00524f8c5e514490e9e208858d074e09224d6c035006e0e4a43fc03513e10b6e05682da82430484502811d024a2be20cac5ed080206523c8c791022e08021bfc7150802089c2f6884306fe20dc4d6887e945b1bbc4e74a298dde17a45144a2b80d2079249cc3571271)) (q (ReplayFast.packedGroup 6 0x11e43988bc0826b131c2758c79177103f6186804914721e5c3cf86a7077a2cfc14188f1178e18f422d847908ea2f045dc84c508a215c4274851081f700ac1868c07014e03ec3cb400f84b6003c09a80fd158a11b45e08731067e287a07ec13508b6003c328805701fa2e94015845d08be2ee45e08655057a2e740a687a5042332ac0f7cb270e4e2f220a6c283044a2bbc1848b15169a01646c7820881fb04d422d800f006618bc21f852b01fa19545dc84651782344469a8bc906ea2cca07ec00f0c5e04d422d8033087e14ac07e8bb908ca2f0410482bd1a2234d45a68b9d17922ccc013815703de05ea07ec00f0ca2015c4318b55178a2b7c67080fd0f2d04d6007865100ae0cfc12d8211158a04d45dc8655095205345d2886316aa2f141808adf1572338443e87970d4e0d0c141414d801e0844562844315a2053415e8b9c8423003c3288057003a0c4c5dc821115be2fd4094874d0c4215cc1848bc5129a2f1a189c01d001e194402b8817025e2f1c57f86530ebe1d7465586a716160a0c1898bc4842300740078b55174a189c108875d0f2e1f5447882670f2a2c5416e84c718d50846328805701fb1a9c59f8283178e0c24352400f80ae2f0c30e8211001e2b1435d8bf50e3a2ee2007cbc3042204d45dc800f16e603f43cb42119786194419f825b04fe116c237846708c211ac5628bb9174a2f0432a800f006608445b980590f2e2c543538224801f2f0c19f825b04fe2b7c38e845b08de11842358ac5174a2f0432a802d09ce08440078a43179617a4202854b18811c7656f865100ae1c74562801d0fc21a9c330821f162a0c2409c80a9022601845a68b4113a201f23f0c01d0c3a1d743cb807b068a099a38ec61d0e3a1f7e35387e11af62c5209ac135051f1aec5e141359b362c541478adf005a1f8409a87970faa23645d284a31a962f1415e862116160b8c5ce802704ca2ccc1b78b5317910a3e40b828f178d1ae63908bc8851f1aec5e186530d722f1433b8721051e2f243cb8b4e8cab19440a1813d15be2c541708023044a1e9c40787a5098e2e94655865507662f0a0a6c7df166605345728bc90e4e2f023efc65100ae079c3d287df050a2d6c36b4ad197620af45a68ad11739326e097857395fe15cc6ee4c6b98d604e46da80ea992b15e45e04c938c360adc15682a1173a2de45c5801715ca2f6c5a68c919666079c40d4c8f8fae19fc646cadf0dc22cca26ec1f903e62ccc3708b4c898b02ac26e84c4954f1024553453d887a10fc27184db0a7a1752640c5710b6929462a5843a801b003400481e4943b0d3c67e49c193820d82001c419059e0ccc14884070006341c1158a508007101c20c82cf0006330c50e4aad8b4a2ab2507c473141d2c0e0248b0294ab0f0c52a477b8bce1dea632c5f119012cd60068c6495cf100c5734b07840a2cd24a7c467160d1bc62f586f08d1b1a344a7499f892236623bcc0490ef10c164cf830497eb008c5fa43bf8b620efa627c5b1189d322e63686e90b46069c277855293b71ba44ed4c4f8dd210240c681a712ae2d9e2ac8d4b15a92b6e2038693189d19d6011867504cd2b663758c6286230fec18847c18a1a1f0235ec6bd1aa127063c28803188d18061e489c086eb0dd4300808c95732ae456c82e315b52ba62cd8c6e95ab17bc11f47898f12177a4dfc3d1137d1dee3748a2483f70db458481fb0ef52ae617382e516cd2ab637a8ae8825b142c453412182422ab40968ab902522b52642c3391c1a0cca073c9c90671003e007800901cd16f647a8cad13e5134e26985bd0a7106c60d8859505dd320e20e810904a1320629281d70b0d319600980111521311e2ca84ec986f10242f78197186d26d616789b4943b0b3c60c834b136b0ccc6328c4705f90be62ab8a1d0aa50bc600e8049136a0a1204bc2f105f20fd2045c097011600525c2c063170931e600f84750092378a454c2e501891b86054803517f9183e12b83e10485183630683cd06ae183c30388a884d71b8413548f1808a23c2229c06508a531d66bd8573180131c65dc8b15024a2b12637c5d90bf131ae09c8c2a98bf00e421d84410c6e1cea5fcc46917f1288623a8a2091371914024861d003a317c1428c6b00fa0f0c44d8bdc98d718745ae4c5f8c8a18746c84b2985ee2ca262dc0490ef22bfa62bc05f1b3d1b5630c86d51a9d2e360928b8c8e27056c1038579145601a4673841b0cb61c4c1e68c948e27152c103871294d3152c64741e782b6080c01781e68ff307f453447d78ff21f5c5924aff80922bfa628c469135d258e34e896294a7347c405487f8286280a1dac419059e0d5c62e89d9045a000c43f8015076a294a1c6c3ef07ca0e3206ac0cb01a931360688d58988f18d470649978a16265a576c3cb15d930d6313802b0e9d30ce3918c62985b0b3c60b4c1f821236a260ec0bb14c9306e28685fc98330b3c1a58338982f107460b4b8f8a162e3c4154c0d8be22dea605c06f05912b065608b9903ee2cba602c41709be16546b94bff868610546284bbd882a1f0218bcb8b178e0c5c58a4ba98eee17da586c1690465285e1fe8a1687532ef45d48b0d07522e0a5fbc22107fa213620a884c94db29b464d4bef88221e025bdc10916f5286650c85fc97d7105c2c04be987a235f2452c50511492b262378ac88fd31fa44034a8b9516) (ReplayFast.packedGroup 6 0x116c237853d176215d4604407780ee01e41898bb080f301dc22d8c751716048c35b8afb178a2f1c33b865f0d3d01de600875d16fa31d45c58cad1a362ec435b894f178a13945dc40519666050c58a8077172e01445d880ed158a006c59d8b8b001e2de465b8069169a21c41598b9c80a301dc5cb8143162a2ccc0288bb916aa126c56f802100f22e2c0928cad05c62de2092c07917162d5456f80a7023e131c2728bc511521dac3cf829d19c22de203ccb5515be126c328800f16f22c8c6568bc5098e0b943d3405180ee2e5c02882a91716003c15a8b7880a32ccc03b8b9702862c54028812700f22b1400d846908662e2c09d8731173a2d64232875f0bfe32ac092413b828601dc27e8151158a2e5c599830d178101e622d84a3093e2b145e0801b086607e45c580790ebe1d746558b7d088e17fc092c2a7053a2e745788b7880ef11745998143029a117c5dc8b15024a006c02282b9055e0a8c5ce8b79171604ec1b680770ebe06fc6558b4d04d2124c2ff8bb108cb11a45c6445f96aa1cc456f8b9d00420aec562813b055e0a8c5bc836d04c505360a6845d85762b120a6cbc102862c54599806f008a006c0fc82b9055e0a8c5ce821d16f20db41318bb918e211fc03c84310ebe2ec4655848904d2216c310814d0295098e5c58b15008a2d5456f8b650ebe1d7465586a704c609a467082dd0bfe2f1414189d7062d10c602280790eba2df466682a31715050e599814300c201640328063169a2b145d88b8b003602542184143828610c63958bc0828732dc0a18bb082a70abc5cb414382862de415a8ac5053a2e2c59981f9003611b46a141439666050c5c582a3172e054c5dc8b55162e2b7c5d882e385c2009c1548ac50252012c1538b9d0276242a0a9cb3302862e2c1518b97004e18bc0a982e31782127c1548ac5025e0a9c5ce813b06da10c42a48439087e131c01c8adf05c2098c3cd879f0ed20ef4582443196662e741b68ac504b62f241c9887510aa012c109849317610b8e59981431716054c1518b9705c610c4186c58f00de04bc23f81f910b60a9c10e42e38b1e2ccc0a982a3172e009c22d84a309122b145d8812f03f22fe4477875f178e32ac19882a7187e2e7442983410ff5054e27e82a3172e1964013811b05c62f04186845b094612245628153176207e402588ef03be21d45e38bc5179219dc26c843a861b0a8c1718bc1172e0c34218c2a915890c3608d84fd004e01bc23f81f902a600046a5875f178a32ac58542e3823613f45cb849f05522b140a98d4b16762f145d8862105c631420a1c00f172e0aec562830d1762122465d8be5162e157c5e38bb90c960ae45ce8143104611fc64a8b4c861b003c5cb8027026e2ee409f849b0a2d04de0078b9705762b141868469023604dc57f88ef15be1d7c5e38cab065225346708bc482f7003c5cb82bb158a0074317800900c201945a68bb1012a2f0424f8d351a5e10fc5998bc90a5607b40ab817a861b003c5cb80fb17860aec56282b9173a0c3422d846908fe2ec45e08cbb17ca34d42bc855f178e2ccc5428b4c861b03ec5e1800f172e0aec56282b9173a04ec00e804900fa1d7c3ae8cab16fa2c9c5e4830d16662d4c2448375999a2ec2186c0fb1786003c5cb82b9173a0aec562801d009204ec03e875f19560db43fd826905ba17fc41d830906a1050e0078b9705762b1400e8049027601f43ae8b7d0abe1b5c65b8bb0827707f40fb8bc11a6a2cca07dc00f172e03ec56f80a9026e1fac07ec6b5178903ee078800f146e03ec562848102561abc62d40fb8c8a18740078b9700b204ec07d8bb108ce03f42508bc101420adc5ce8813115e2d34599815b0f4503f6019800f172e028c15b8b9d01fa2f0468882091aca2f245a687e3166503f63228813115e03f207dc033001e2e5c09d80590c8a18744b8848b178e028c35582b7178a2e7468280fb178211f4457801701fb2ccc1018b4c81f7122c2d28452801f003c5d880fb158a03f45d280ed1786050c18042bf85c62f120a1c0fb158a003c5d880fd174a03b40a14225933e04d207ec0fd044a2ee207ec0fd162a03ec562800f17621acc5e38be5092e0a3a112c0fd162a03ec562800f17622c5c0a1c99f178604d63588bc681fb003c5d880fb158a017c07e81271772267c5e38ca90d622f0a07ec0fb158a00ac0078bb100be03f45dc86bb0aba2f0a07ec0fb158a03f456f804f061a03c420f800f1762017c19f827f0922267c43f8143178e0cdc59f88850f4a32ac58580b7178a0b74275888701d6108444587991b8503f6027862701f62b140078bb105c2301c08f80a70f2e19d435384cf167e2ee44cf8bc681f7003c5d8801d026a2e941128bc30cae0afc23c847517822ee46528b17169a2c5407e812301f62b7a15fc225178604d45d28627003a01240078bb117ea2b7c07e8b15162e2ee40978c9b18f226c45e384c7099a0b746b48bc481fb048c07e4225826a2e940078bb10d6e08943588bc506121a845e341358092003c5d8813517860afc59f8d7b178e2c545f28313890a0c0635d8bb8857f00743d286a719561f845b98b0b08b60af656f814d9a962f1209ac06f067e096c13f843081fb0c340078bb10c4e03f458580b7178a0b7409a8225029a2f0a112c04908f6087c35387e0829b01bc19f825b04fe35a45e38573057e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c64f83bd1af62c0c58a8adf17ca1b8426e85630b3d009e5ce801b007a009c5c5829f172e00fc2a58d05024d00fe1528ac5003a0a7c5cb803f00362f0403c8b4d008e07cc5f681df057901e601e815b0ee6081403383af03ca00542f8806d0a86346c2c1406d807a1d24028c52701dd009e5ce803f00362d4c5e48619146e19140078b97056e2b1400e8049004e2f045ee8d291036206440f8cab0d4e0ef41d98269050601f41b48373081a0b2c0f987ba804f003c5cb82b7158a0124322803f003600f451c820f0a961d246828bc50066009c27384db09c6056c56f8c81169a33844328bb116821e5a01fc01b147200fc5c5800f172e0adc562848308de12045e08bb11772083c2a5874909b6138c640403f854a2b14237814280671ad45dc4027807a152c5348749033e0e0c27384e30485006e0368bb100f200cc5a68135004e2e7400d8b9700a22f0c599803f17922dd43f181ab158900fe03c806d1762009c5ce803f00a22f0c5998d110a922b145b0846f16b226dc5bc407980da2ec403c8027173a00fc0288bc31666116c2508ac516b20ef440f8d4f0e462f22019c033026b00fc0288bc30c3a18645bc8135179100ce0368bb1004e2e7401f805117862ccc0e08b7916121e7c1de803317923444562846f16b100ce0138b9d00a22f0c59981c116f22c24655881b00da2ec403c803f00362e5c5ba8d4f158a119c0198209028e2ee20e0c06d1762009c5ce801b172e01445e18b3316ea0ab4562406d804e2e7401f801b172e01445e18b33090e01b45bc829716c22e2c2a48bc90fc604f65888b4c80db00fc2438027173a006c5cb805117862ccc0368ac5006634445e4813d169a1f8c0d5c2a1171504f6104878d028e19745dc808d8d5e2f1a036c079004e2e740288bc3011a2e2c036889a811b00fc2438d1a80f3009c5ce803f00362e5c0288bc31666190c322863f17622e2c5e38487052e196c32782a1064e2de45a6855f158a31fc584804703da055c1cc81c0804f006c5cb80511786054400d8b97029a2ccc09e8b7900f209ac5628049004e002c004803915be06ac5e4808d0f2e1e7c35383bd05062bfc5b583090236044c58a41ab8e5200fa013c13d16f201445e1807904d62b140248b33004e00fc00d8a3705c22b7c1718bc90c6e152421f848709322ec45dc81ab08ca1de459242e380a22f0c30e82e316650b8609e8b7900a22f0c03c826b158a187459982e117920b8e659808c85c301445e18b33004e00fc31b8549088210fc273848717722ec407d8465162909ae00d82b7172d01e609e8b7900362e5c03682b7158901b622d8051178609fc01f801b172e0124237848117622ee403c800b001200e46f88adf00da1e5c353828306122c0418b406d807e2ccc0468ce1179201b45e24079807e006c5cb8a3916362f1403c82dd05ce2b7c5a884e7028a181c5e58a430f4215142b8845680f32c6c5e2805117862ccc013803f14720ecc3cb86a705060c2403c865d0d46114430485750a7904f600d82ab172d047e02f8bb908ce2ec201fc01b172e047c5ce813d00a22f0c00d8b97023e2e740a88bc1007e2b142418b330c3a09ac4108b8a84d7006c5cb811f03f70a7c5ce41518c8a053614f8b8a823f047c5d8805117862f0401f8ac50906006c5cb8b33029a2de444d88af03f62e2c31f8399178e0c9c63f414d80a22f0c5e0803f158a120c00d8b9716660a5c5c5864509f60ef440f8d4f1a46054208fcb33178200fc56280511786120c025811f173a360c5ac411f80a22f0c5998bc1007e2b1400d8b97023e04f61558b78823f07e4123403f978200fc5bc811f00362e5c0288bc316660a8415b8b8b15ae2e72092cd1b1715047e0288bc308d611f45d88bb910c6267c5e280798d522f1a01fc01b055a2e5a00dc01b023e2de401f8079162a01445e18b33024a12846888bc9060204f4158829b04122e745c587e31699049600d80511786053409241bf822609345504139999a2e2a092c11f16f22d8465685e51bee047c5bc8b6100a2006c2a08cda803701e458a805100362ec45e181bf024a04e20dfc3011785006e562805117860c040288bc3023e2de40df81271666006c01f8051178637fc52e8bc0837f01445e186190c2e05465e48735178904e62428cfa826b15245b0411f80f22c54028811f02762f14562800f17162f0c09a8bb108de1aec0258bb917da1ac456f8bc7015204e45c24135801e2e2c5e181350cc60cc46a0411f9786049c431830080f301445e1811f00f22b140a6c49d060101e608f845b00f22de40078b8b00a22f0c5998027008a23c45f6814d0ebe2b7c5e28cab087602345e4826b02690536028813b8d6e2f0a08fc07916f201445e1813b158a011435b8bc51a962b7c5f6811f0d6211bc0048bc71b2e2ec209dc033023e04ec56f41439a362ec208fc61d023e029c17086750d6e131c6c98bc48277352c093c6b7178901e60288bc3166618ec03c802100362b7c562829b171635ec3d587e5024e2ec44a78bb9093a2d4203cc079158a0a6c03c8ac50c7601445e18b8b1af61e943d587670fca049c5d8894f177212744318cad16a22f142638adf023e029c454412780a22f0c62b81258cba04d203cc63b007e01445e18b331472048c03b81f703da07e45ce8b4d17820a645c58d7b0f560ef45af89ab1772) (q (ReplayFast.packedGroup 6 0x6403887470ff22e1c3af875d0abe15843b386a71a6e0e641ce839b03d20564127854f16c22dc424d84c7177204ac06180c507fa0b2c1ef403f803a2de40008bc300360a745c58d35178211b41598b9d03fa054c330812317e61eaa013c01b00022f0c69a8bc1003a2de41598b9d004e2ec404c829d1715009e00d8001178634d400e8b79056601bc0d4821b17822e740fe862f007a122465b8b3b16862d4c21f801117162f2429587bf06ca1934071819c803b006c0008bc31a6a2f040138bb109122cec5c58b37169a07cc00e817b194d007600d80011786009c5d88b3b1716003c5cb848916a62f2400e803f1772098c15c836f173900fe00d80011786009c5d88b3b1716003c5cb804909122d4c5e4801d1a6a2f0423f807d0ebe32ac59382b91739009e00d8001178634d45e0846d0096110c00e8027169a158c0f9844500f9009e0288b8b003600045e18d35178211b4025803f098e0074037803d02b60a9c0338b9d002a07f441b8027014a1d7c3ae8bc90ece32ac3b68b5309362ee403b8b1518e2119421880ff0bfe2e5c1a0826680ef0a8c3708b9715be2acc59e4051803600045e18d35178211b401f801d0c5e00f451c80950ca22d340288bb916aa126c0f084db15be10fc5e2854f0c42338417388650f2e0bc44d781eb0d4e0e6408d811d0efe2c54184824f021d014600e801b00022f0c69a8051178100fe00e801b00022f0c69a8bc10c5e00f45a1843d1762126c5dc803f1716014604a8651169a119458a8061026d00fe00d8001178634d45e0803d16862ec408c8bc9004e0a9c5ce40278c4a007441b836f17a1000600d802308b600045c5803f1762190c03b81191792009c24c8bc100a22de4123880b03fa07cc40c8b9d169a2df403383af07622eb2028c0770046009c24c8bc100022e2c01f8bb10c86116c028829916e2019c5ce852b03ea2d3203bc077004f2ee40008b8b004e01e203bc02308b6006c24c84e709ca2f0456f8bc500ee2de443281eb03e603f45a6407789c6139c0118499085e00045c5806f003600f402882990022019c10d8829033d0006011845b0036191400080770ebe1d746558b7d010210bc0948499090a139c2728bc117622b7c5e2877119c22d345838b788253008c040842f00ee1d74353821f06120004037801b007a04a45bc8385055619345cb80e3143a35ec0d28a831b2a2c52094cbb9010201dc3ae86a7043e0c243af8cab00de003c00e83b301f62e5c16e86b5178a13bc0a58350810301dc1de881f0046116c00d8119179218645ee40778092008c22d806f003601dc5bc801d15fe01f40f58081093212145e08bb103e62d3407e81191792151c40540fd82b600f421784e709c620a40774081977203ec63840778002008c22d82ab172e2c0c56f801b00020e141618bc505561adc5cb40018c8a008c22d801b173a01dc44d8b9716f2020407e8adf05e6193431c8bc90c32353c00b8819169a2df4370800109ce05145b8871501d5000622d806f18e233340008bb103fa121c5e040818c8a008c22d801b0eba0ef4353881f0102353c5a68bc902b6046431c80e3155103f600c804908b62c94437812880ef2e74333806f067e03f456f82c70032008c22d803f1762012c5f68b7900a2018c0338b15169a07c403b40fd826a00fc07e4135867e199c03782c6823f2d343708b1481fb2e7409a805100c62c5409180fd023e2f0209ac33f0cce302a094cbb909322f02028c027172e00fc5d8804b0c86008c22d801b147218ec14c8b9d0d622f1c0288adf003204a435b807b178a0ef4706881f1a9e2f2431c86c9012e0cbc35240519762190c037802308b6199c0288b4d023e2f0425a84e703ea14ac5b8411f803629440934051803600f40ad86e1002a2c5409180fd1782152c103805116e103f65d8864300de008c22d86670036163c0fe84b50002139c1de8119103e353c5e44027807e2ec4011811f178e0a7c5ce80fd178212640138bb8823f00fc5d8811f178203f40fd411f804612643578bb881fb07f4123829716f100fe0118485177200fc04640798d762e5a01fc023090a2ee435d8b97004f238407e4023803600f45a98bc90c32009c01f8023158a01e45bc801d164e32ac40d811f1a0a2f143548bc7026a33c45d8806b1b2d04d6241846f09022f045d88b571771047e03c8b79004e006c5a98bc900462b1400e8b271956206c3ce883106de14ac2a586d509062f0203cc01b16a6009c1e0866716c2152c3994023807e008c036c29b16f1008e0368bc1007e009c00d8b531792186403c801b16a62f241b78b2704ca008c56f82a11a960afc5cb40799956206c405814280db00fc00d803d0a960a846828127172d00fe00d8b531792009c30c8b8b00f2152c5b08b79007e005c44d8b4d158a080c036403f803601e42a58b6116f22e2c0138b53179200fc562846f003a2ec459387130f2e2d343538080807f2e2c00d80790a96009c106806d169a02043d28cab007d01b601e815b00b601b400a403f803601e41068b8b0a962d845bc800f172e00f46828bc50e92009c5a98bc919c200fc56f80a309ce047a03cc0270782199c00d8b530e6500fe156814116f22b7c0118b26804f006c5a98bc90c322e740138b7916c214ac2a582ab05620a645e08b97158a2e2c2418bdd0d62206440e881f178e) (ReplayFast.packedGroup 6 0x2f0c30d802b0d621aec5e38bb9133e0074014c001174a00645e1861b103631ec216852b10322df400784a709222f045d8873900521dc45e48b33169a080c0f3815b18fa2de2015c001174a00ac036402780322f0c0138bc500ee00ca013c00f00322f0c0008ba500f20ab45bc807f178e0a845c5802700322f0c3228001174a00ac007873517921ce45e084951762253c58a83290d4901de00780191786000403b8ba480ff00645e18001174a003c3578079977201de2538c931781003e03b807f176200045d2800f158a007c00c8bc3103e0ef40408079177102060408adf00322f0c0008ba5001e2b1400f881b18f61ea4263808d172e0514289408d903e0ef440c86a700fe2ec40008ba5001e2b1400f8019178623c458a8be519f62f1c331830f1715020600c8bc300022e940078ac5003e206c63d87a9098e207c1de807f1762349c5b58bb9162a33ec3318b8b009201ec08d851280ff00045d2800f158a006454d8bc280f32d7c58a8be5011901de0008ba500322f0c30d8cf10cd22ec4030c01917861914092405580920532027c01902a22f0a007c0191786013c5d88643001e2e2c0008ba505360a945bc8b9d00aa2be44578c9080ab2d3402a805180322f0c000883d1749013e092800f801e2de40008ba500322f0c1568b97009e2c5430d8d7b0d4e20645ee404f801e2de41568b97007e2e245dc403f80320a3a007c0191786003c40d803e801f006c5d8805f001e2e5c0008ba5005600645e18a3918f632ac3d483b3098e0b7402888190d4e01845e28b6908ae013c5dc8d2715be00b40a080e901d602ac6af823b192615c45e0404f84fe267c67d8b15009e01da030c019178600045d2802b00af32ac1d98c7b0d0e1ea2028c019178600fe0008ba50c362f72013c001174a00645e1861b0fca2f7a011c6110d29006e0008ba500322f0c58980191786015c6c3401980462b1400c801b1715008e0118b9d004e0acc5bc402780322e2c0118b9d001e0ae45cb402380322e2c0248001174a007c01380230f560ef43f2886f00fa2f040f88b4d09260dd2013c02716f200045d2801f00322e2c231847908ea2ec45e08bb909262c5c15780511699008e00c8b8b009200045d2801f00461f543ed8b7d0ec621bc03e807b178207ac0f8811b00f22d342498bb10dae157c1914023804e2de400c8b8b009200045d2801f00462ec40308b4d092601a45e08ca90efa2ee45e4807f0bfe187c141803f178901fe0008ba5085600a426684cf16662f1459c8ade80c3008c5d8802716f200645c5804900022e9400f839f15de1ff4140864b08560c245e3894d178a13345dc82af162e01465cb88711629008e0138b7900322e2c0248001174a007c51c87ed0efe34dc5a68309073201443f3876310de008c03e807b17822ccc0f5811b0076056c2a68bc90c46351429581a306fa0e240308079804e2de458a812302a5018603081bf021d014600c8138807f0c2400c8b8b055e25345038b96804f00645c5804900022e9400f8627004e19fc599803f0ebe1d7463d8cab16fa02dc1348b2705ba0d9c1b58051177201e458b837480f32f2431682dd00022e943ca84c701ca2df435380191716003c5cb8627146e2c5403b807f178a134416f868515be05145218ca9176219443bf86d70e8a0c5428d87cf0d8901de5c58bc7062e2c7a028c001174a1e5426380191716003c5cb8049003e1f5c5108adf178a00d46b48b29178e2c7458a403f80322e2c0248001174a009c00f806f10de2d1c03d8bc1169a046c01f8bb9191e31c201fc001174a12940f7879f0fb221843ca402780322e2c0008ba5003e118c23c8bb11782124c5a6872703e20e7c6018bc8803300045d282a9053a0a8c1538ac516f22e5c5ce801f0032118c23c847517622f045dc8493162e2d3458a81f1180208443af4019804e2ccc0008ba5053a2de431382a9158a007c1538b9d05462e5c01f8bb100962fd456f80770ebe31ec6558795161602dc02884c7178a0b7400c8d6911de2f1a03bc001174a007c4788b47023d01460008ba5053a2de431382a3172e0aa4562803f1762012c5fa8adf003e2c2c05b8bc505ba13ac6b48c6b178e1b1c58a403f80022e941548ac5003e0a9c5ce829d16f200fc3af8cab164e1ae201fc027166600045d282a9158a007c1538b9d05462e5c14e8b7911e22d1c58a8b4d162e1b845dc887915bd009e0008ba505522b1400f82a7173a0a8c5cb829d16f207dc22a879f077a300458a802317622c5c5dc801908ea14c2011c46316b100665dc8ac5025e0a8c5cb400180022b1400c8bc300460aa45c5402380322f0c0008ac500370aec15a8b97001e2de200cc01b16f200045628023093a2ee400c8bb1004e20645be894f162a03ec5c582a100f1009e00d8b790c3a008c22d8019003b33c45d8401b80460004562801b003a2f242a881190c720e2c07180a103410076011845b00322ec43218001158a12845e0801d169a294c3b8401d80022b1400e829b171500760008ac50046006c0ad8203003a2f2430c805b08b600643d18bb0803b154463e401980022b14076848b00462f0a000c0011786009c5a68019176201a465b4019803600045e1801d16f20acc5ce8a39007a009c5a6829d171601240ad8d35178207f40b48a3708da00fc58a80610dc22ff456f80a5015e))) (q (q (ReplayFast.packedGroup 6 0x17642ed892e810316ac0aa84050482038c4948d5f18da030c0be80cd002a068c4f481ab0116113c04041a3924a248c28c81a280bf055463680cd1abe05f400a81d10b56178c39287110436017c2c441df838e00520e0c4fd114a16a404581bf889e12ba0d5c5a9002a022c6b341a38b322832040c71f0965012e20285e90b46012c0408c40815316ac0aa8da7039a17c41ed89f5043629e40be80a1002a02a402585c30b0a30542c3415d8eb6274a011c15d17e22a9c30580228023004400481a2832f051c19941858bb6166421085f703071fa426a40dd81ba00520bdc25d04be1d3a0a0c521028105c651a8a0482cf05cc100415180ce05420b0c6910d16184a0adc3d10dd62232012c41d059e10140aa802501f627244ef8a1304ad00960e1817d004905661fd823480b7016c0f44155880a29f205ccd3d017101d603a850282a7272451a415193b231740f2414782c2051a0a6cd5f02fa31b46da80fb019e277a0a3c06703c9051620b8223189231141d387c682870d5c1e489e482830614518413f9516192209ec6ef145d04ee1af8b0e82731c243828612826f1a4439d41278a1e2932040c239032e049c37085cd00ca020209ac5f103b60962097c9c904ad04ae0e88c6d01bf033c06f8014825331346364115885e143c57a84f281a309046ad83e307c20344063811480e32f6406c85ed14e605f4038403f807e369c0c4817d021d049e2f8851d0bd2089c129860f1af2076a01fc1cd1b4a369c01f83e907c2041c6208167189904963918aa6824714940eb818308e1047e28e86e9034e168c14a411d838a073c626411587ce043c4ef825080e3090c1f0810f04a2183c0e4807113bd043e083810e822336a4062810f8206005207ec18d048229cc6ad83e3019e0f9c4ef801507c216c44f5825081f710744e4825081db0f4c072c287004d03160838da080e3172c03840c3881217bc62f8ad5007a04642208633154d01ee1e6807a816f321c00a84370aa902be06d869316ed02ae2b3858c814f33e42c2870919f5029604e81cd19f21c6c10d40998d062a9a001c34b0005025604f8042811b027410a40818be2319a03fc9c904b101f63748aa7118a2d9a03dc35717a901e602a87f7062101de2f286e915ea154c278851f0d12184a038cc4d02aa02c2036c17d189901861a483f080af072c6d482130206041c64340558bb62f32028c59b1765013e20489a88097101412140498a1a362a023c047009222d40bc88de809305bc0b9890c808f23e4463817112e5011631886790c2500fe11e823f07c2170412a403588020cd2019c6e9145d00ae165831a805310543e04027988a31241248cff0b19007e20e84f8803b09c44dd401b8bd61cea00cc10d021600545028576802f186400b400f82ae01343a14007809a029c003400180322f0c0008ba5001e11ec5628473177211845d8899f178e00745bc82ad0035007600e8b9d001e116c0008ba500322f0c2398bb908c22ec4030847b158a017c23b8bc1003e2e5c68d8147171635945998b090f2e1a9c577813c803f00645e18001174a003c23d8ac508e62ee423082251761007600c8bc300022e94007847b158a11cc5dc84611762267c5e382b700371ac45cb400f80022e9400c8bc30c360074562801f00522ee400d8b9d001e1d7c1de8c7b195620bc40f81e31a4e2f1456f873517922c9c6a78b790c061b441b282c2801f0064000801d001e00a425b84b117722e94562801f17862d7c58a8065005601245c58663004d00ae00c8001003a00a4562801b173a2e945e18b45169a007c5dc8b5f162a01f459281f71919006e00c8001003a00a45dc801b172e2e94562801f17860154015881b103e31ec1de87a90a1201ea015c0190002006c5cb804f174a1f0c5e14029803a2b140148bb100960142014c01b172e00045d2801d158a007c0078019178612345e080290c7a191431f815117162f1c5ce832700d623840fe8c7f08b20a5c5e281dd16f21eb458a80451642015c3af402980022e9400c8bc30c363644007848d178200645e18001174a0074562801f0e722f2400d8b9700522c5409f8065005600cc56f807103d607f40f981f9173a2d345998055070e0a7c0ad8b8b043e0a141848399022604545d6800b049e15f40d185b919e900ce00d8b97003a2b1400c8bc30f6a33444cc8b8a805700045d280191aa62f0a014c00f091a2f0400c8bc300022e9400e8ac5003e1ce45e4861b00522cac2958b5d003a2b1400c8bc300022e94022883f16662dac5908adf03d607f40f98035173a0c1c5a6402980322f0c0008ba50c3631ca012c6d304a9006e00d8b8b00322f0c3588bc70cbe00a45e28677004a0cc4351402580322f0c0128bc1001e1aec5dc848d1762190c0008ba5003a2b1400f8baf162900a600c813a804f011c22c85791699009600c8bc30d622f1c093801900020074007858f0221006e0008ba500322f0c30d8bdd003a2b140008ba500322f0c35d8bb9001e006c5d8848d1782012440c881f0d4e0ef46bd8b2116062c5426e8ade803b003c00c8bc300022e9400e8b8b00562ee42538bc117b6003c0158bb909222ec400c8bc3003a2e2c3228027172e00045d2881900521f7c0128ade8057009c01f8b96803b00645e18027172e003c00e864317621244180401d804e2e5c0008ba50032) (ReplayFast.packedGroup 6 0x1be4400896101e21a5c6248a410352297a001c151052e16542ed85f9100231143e9897d0bb616542fc8801188a20ac4ae8905021204fc001894682a30a5c11485db00ea2424282813f0bf62ef44a5880312c20d2c3c2841d0212320c1678809066605444b7429780ea0a0e2ed8282852b1f4c47e42859b6a0a12147c7d312f90a1666f8d5e8507264c138c9270363105c0d84265882606c203ac0751319059e460885d1b1622da098c34b1832341c20388411369044e1e1816680eb235c14181e9022609c41418265050a228405e85ef0be2107411485db00aa200c40387cd0eea1a1c1a284d709aa04c409980750972107c078806f0baa288c28a851d0a4614a463b8986850b00444a34265850600440758265050a02f4532428584ca0a0c00880eb183a23ca132c28304ca04fc433428384e217c45bd811284e309c446b4281850e0b1213ec419199109ee3fa8ad484e3249c324827b04e2200213dc64902261c3413d409f87a20d34143809f14b509ee4008c49148206a45f44243879a090a138cc49141225f2137c6870a0a09bc3d88d1c84df176c3e885f484d7166c3c842698b3a2ea403a4267882a27da132c0111101098e37b819b04f5097e37189c280bf334c02f41158bca0452096c50d025907a628681e884bb0e24500402b868200aa0e3c59118dd04ae0e3812a849f00444c9413b8e0e04ea030c2cf00c1091e20c8600848b106430640e7883a039a121c3ff076909062cd8912847f18ac4a34113822608f6282898c822725740898bbc84771094211874e844b0b2c11242399a0e3182112c3fd04420d543c4403b868a251a01bc27d007600dc56a402f805a00ba106c71b0e5e1622104c71b0e5e161a00ec5db0039081e34e8bce83ef1a745f541f5995a174c17f41ef984e308c23c8ac68233087408c84b2835730a40d58c390d6230f20d5c6ad0d6e30ea0adc22b1945017e00a805f016101463c2898d12d60c4448240478b3605cc2fb83770f72203200ec5051779004610388a102b6011c1ff8ad90dd602a428a80110b4e01441ec89d5176e2ecc4c8852f1742007422041a38be2073403f40cd83de2642008c0470dd62b640ad80110be210744ec820d07b207344ea807e802300440238ad9122217ec40083ff02b61bac066820d041214641ec85ab17422e640d1856b035507be2cd88d683c7179c55641ab92fe25ec210897882b7011c56c815a81ef03dc493415b9142011c36f8011015207dc3758911044a0f642d5815b13aa078c0d582d103a61e042fd86971002311439e86f90e6607bc0e885c50e6e1a020f1c5190412078c5db8ba10a5e07d2112c04703ee1bac054820d0b4e014210fc6eb01dd083602383650abe146410488d3176e2e840f186230e321cbc395800117322ed43618641041a1b420d5ca8f07b206aa108c161156d03361ab870d08320f340668ae101df0e4452380ee841b20b4417883510362be43818ba7074615e45a44209887218dc1824207808e07de2d186df147e07dc2f3816103de1c241eb8cc0840314345ff41f38bd62a4a0aac507121d011e4508047002225ac0f989050bba055418889dd131a07f60b48a3283e700444b58991120a176452581558f0a200c0aa4047808e04b4008804710d622440fb88a7115a16640f94047808e07de2d1851d0bce101c374877b034e318c60940478a1a00440238517176607dc0fdc5dd0bb2241a0fbc5fb1322200c2cc878503ed07e6525896a81ef03dc4ae41af8b4629dc2d18709035d07de4c489011496259a053c1cd0be2029a0facbbd12bd011e2d58c33008d007e167801e83e72f4c525415d8a0e05720f8c1f103e6118456141f3975611ec55f41f1973e2e8c2378abc826f101c373813683df101c335872102c21cea023c1a10abe229428c8b2f0e321cac391872f008e00045da8bb71732190430c86c306e21b444168833106a1d4c3818b0907460e845b78b49170232b414d857903b507b6224886d10be05bc44941e98a0a22aa0f3c405002a017c0c4824483c714644528bb2834722940d18928803b007433880a1159507861eb87328023004445041df8e461cbc1c841db959a283c5648c3083a7105457141d18cd619bc309407f883a01fa0e0c5fd0eee04ca0d7c51d09b204e421a8af282ab14342fd40dd859e0d2406e402f805e2b5206ec40504dd03360e98aec81130f541a4826d01121322035c1d103bd017e06680dc80970d7427c401180be012c0718d5f18da03340088c8900d6044e2ed898c8023038c4d18227153e07844008c491482044c0718a9f03c220046248a3d01e231b46af801100a2169c0928d650a320bdc1c040518a2a02a44c8805111ad01ae4d185a302aa02a452081a9147a03c420b87810bf61a5c4008c450b1a235c4ae86f9035e16244be806b18d10556624880100aa2632089c8d7035e25f462e895c8103166c4c8405f82aa1014120804b01c62a7c6af8c6d00be030c0be80cd134600540e081d1082e17ec3c088010d2e31246228a3d0b1a03c437c8a1100d60cdc4ae40638a0e238a025c081124e36d402585f103ae17bc6af8c6d019a076c12a82530d4a044c008806500c61b7c3758ab70d221a2c17d8613155e1c24396866483af17c420e825704aa075c4e441e180aa17e44c7859b11a902a6283898c810302a428680808117)) (q (ReplayFast.packedGroup 6 0x434192831f18962a22020c01706ca01a42f58ab70dd60f5c02081230a4e31b459a899314561fac27584b10b6a04b45d9899b0625010600b833f06ca01a42f58ab70d1e1a24375840307ae107410f83ef06b60d64309828b060a075c4e48993067a1a5c02087330b1e0c5418c80670a1a06d2033c6831431005e1b280690bd62adc34786890dd6100c1eb80170e2e19b434f861313660d6c12f837f02be2f5a00bc36500d217ac55b8ad90dd6100c1eb841d0452019c13981d70636094412a810b021a07542e58a89014633ac195845b060e2a545a58b9b177e2eec00b8b82860f0c1c25084f2863727f4048835917ad019e347840307ae107417d82c704a20a9c033837f043d076e28581da86071c5c33683030c250c664008c4505b906d60da8894862f217c42b885b0bb2142c5f743138b22164c46f427384e627ea0eac10b021a0f5c54840ef81de07520b3c0eb0183059c0608adc8533282c2ad41d987fa177411941d587922962077c287053207641e481d505aa0c4c00a40978806025c07740638a0a018c42e4315838e13b4489431384e629141c6430f883a08a45c986e307210c360968bb2832f0fbc0cb4307894a129c17dc10d0216107411482c905f60b1a182c28b18950bee195827315110a3616a8db8824710740918195139228d409a41f18c16181c38741e193c6232a034c0af12ba031403488d702a3104c17d40698abe1bac20188bb00061654138801b06ae0f3403d86890d1e1c2c0f08cd502a2184c336828d19820eec2a58ce70ec201a40f8892285f7137c158c793109620aa0f0c1e1125109c60da892083ef24a450b88e8815f02bc4c941e18bb2081a0e8c5fb0c9209c209cc6df08061bac00d868f0d120ac2057c95d015e08f403a81e3153e2ef2057c0c512ba249c18284030dd6006c341868f0d1204e40e883d90b561ccc33380af0d3a1af20e8c1d103c204f40fb85dd120907de46b89870b3a081a0f0c1fb11ae26442cd81f683a3100c375801b0d1e1b7c344813914520bec2c788d303a20782182c95d002200ec1a886a50d3a2e52180c00311b502be1a080af128d0bfe285892c85f728a4513880118de264217bc12d1721061627f8184856304e4158873280b7085c02d8c5285e71bbc1ec89cf06b62544514834711ea16c451f8c4f1a962da43398ab485d7141417542f187fa2c340c442eb837a103a062c0c512b90b9e3658362818b03144b542e58812069a170c803038d0b7e45089470a1a12b2151c50b130d0a7649d8a1712fd07160d483ac818b0b7c0e280c505462a7c11e82e51056212c3e885f504f316444c840c584f203141708ad9053a264c4c8882b10921ecc4238755044210544be89470e021a741fe82cb068210a442683a506310afe20a88f312060d0415f42e584f2264a171c5dd00510b7e16f81c511ae000c170c035120907160e288a085bf235c2ee8003082a1a745de85810a16166c2ca8987132204f44c942dd8fa6232a161c1dd13250afe34e868710490af6282890e830f1bbc290818703be35ba14ec3d90b62026c62942798b560a740c7829d039a023c10a421387fe0f64114841b06ae2f8413c82d30e15071601482010bae1a0c55b41898dde27c208ccc830212026c54082a10386035428886730b66046439941118136072c109817d0312044205bc5e5016d024e0e283b8810f024c0438014853b369c547810e801f003c3b240c59b52072c06283cb05390aee08286f28573099c42242b7813631520a5c09b02950ace28785af11ed047e2f8811e856319b430942ab813a143c0a5407380e61cca154c0d50541091e385824683e71a3c0f94037881217bc6958036814f029c6d342a787de0d6c642429d8206026c0bf821280af026c1e7805684730d3414e411d87a6047410d4089839a16ac10d40138dd6022411c89bd002605fa152c5b30a2104c6641841d0212070c0e48130854716f42d883d9013a314a11cc34b059e08e2150c09b069a052214fc50113cd05fe0bf818f002908e60448238853b0f3c52c427784ee00520afca4702bd0a661a683f080970b3c20c804a850712dc32b84ae8183030405e80bb1161030642780c110a106d62ca84110e0206d42db848e8007000c4c64097947e1bd433d838f012e3262138c50d10ed06c62ee81b0836b1f4c0da8270847f08fc48240dd8f061e1c06e87c8807700ec49b427d8b1e17f213dc2d504f909a6513880080a302cc265827a8007014403a80031326228402a88011006201c62287af0eea1f4c4a3826912fa22842838055100e1dd43ab88030f5e0a1c1e880bd0d0e0d1436082eb143604ca134c507017a176c01d813304d201bc14183d1177a2552141c3510bb62ef44ad86870ce6222417540dd8fe20cea030c87b0c56219a028c0750006264c4508055100231143e9897d000601d402888a105060a644ae80dd0032018214cc5db005101462ed80750006264c0d885950bf220044018c450f0a1f4c14c8905046205a4028897d00f71bac03d42998bb6219c4398895101208a42828bbd111e317444142978a7e2eca138c7010ad905462d689be8007176c03a80030a0a264c2ca85f502532004622828e8007000c2ed807502a2031411e89930b2a17d44008c451056257464181d5025105462ed82710a0a176c495841715ee19245de824b0f02) (ReplayFast.packedGroup 6 0x2843398c770e6607c422040e7922217ec03fc801188a1f4c4bf407d801a00c4033c279132500c61ec85f1039a16ac547807f031e00c41c940618bb2071c28d8536806b018444f400d806a0d9403480670696090c01a836500d2019c1a582cf15b6034c006807c80cf00d41b2806900ce317412285d10b8e04ec108406781a6003401a801100ce22ea069c00315b200d2065c581091e0f744fc82ee8193142c2fd407d80fa22ea01ac00d06ca01a401a80031176050c03ec00300ea019e0f088da806b235c01a836500d2100c375801b0d12091c033871500fa25f45048c491002021203ec00d124d019e01a836500d2100c375801b0d12091c033807d019226040d888fa819303244f18908819328246248801188e264a060c9e311fd01f6033803506ca01a420186eb00361a24123807d031205a44be8a09128e028e3c7878503b2241203ec07d010b2ba44c8407d9002200c624878514120a7447d4067806a0d9403484030dd6006c3448247001a019c138892a80cf0034033807d027a0bfc2fe85fb0b3a1774475407d95d224c2033c91910061e1447481f70bba0bc202ec2d5020a130c06580b08073143c57e40358c0e18240f940178a2e0c32006c36500d2005c01a807d0692107411483ff059e26940068109185a0ccc4da865f01a6032401c8c9712a500e6167841d06661bbc3ff82891371003603a822918ba0ffc16786ef083a0174085810d00ce0dec17e800d0b2e0e52006ccd90336003401c82550b922f9a033c10d0216019c2cb8a9080cf0ffc1678aa31c02019a02ec3d700ea08a462e86ef00b901f656c803480cf0ffc167841d04520174085810d1511017620e8251032e1ffa01ac05d06ca01a41a6803480c717742ed88b6806b00d41b2806900ba005c08486ef083a28fc5b68b690d2a325c31a8c1707ae272a01ac36500d201741a683d706ca01a400b805d083a1bbc08480350452100c51f86f100ce0a9c1fa82d5002a02144d98121192d00d62f284370336098c01a80630ab6147c642406786b2061a031c437033626b451d405d802e28fc377836500d2107406083d7072e019c001806316d2145402e8c9712a206645168c2b07260fbc5244067802e03041eb86ef072e0cfc51f868306ca01a40338199145a21a4051807d07de04b44e2858f0d2e2862033c0170806025c4c986f106ca01a451f8689048e03041eb86ef072e107411480670086039c07783ef06b60d6430989c9051619b412b82c50b9209746b7831904f903be1b280690806005c3788a3f0d12091c1eb86ef00ce025c4c98397030e0e3c07d82af14560c642fe85fb0b1e164c2ee89c71169010e27e80430259039e00b8403012e264c2ca836500d20f5c3778067147e1a2437883970bce107411485fd01ce0fbc1ad83590c262724145866d04ae0b142e4825d0ab6231465a8ac081cf201408b88010fe6100c04b86f107ae1bbc1cb841d0452061c1fa831d17ae0e3c4e480fb064205a415781a9145607fc07386e50cca053a073c6f90e3215bc5dd846f0751030600b8a3f0dde0d9403480c112a203bc5b48aab192e0f5c1cb889705ae039a077c199147e100c377841d0de2065403e81d5054e077a060c0c10006018c28a805c8183005c51f84030dde0d9403486f10d12091c04b80c1030e1074201822907ea0b5437783d7072e2f5c07d8015012226cc090869e8183100c37885e7147e10741ac82a7021a27240f2843703360a6204bc5e70452047a020c0750601005e00b800300ea01044c98403127223942c8831918dd0176001816680830d940348041063e0b5c167809680830d94034805d002e010420e8229059e0ffc4d28109185a26d40698c5d00ea0ccc32f869f05a627640a380fa80830d94034805d0212030460b801700ea010420e83330cbe08a420183f5028e096434f85c116da2ada060c36500d20b5c02e8109012f005c20e83d70dd6272c13a869507de08a455b8aa70b82025c12c405d87ae0d94034841d045203bc06082cf07fe09b46308c4300ba2694501867305820a2c0b040c187ae03bc00b800300c6048c375827306ca01a420e805d0a2a054c0858d09152203020a9c36500d21074077812307ae1bac139833906662104413829b190a0e4c2018aa702b6067a091c0ef002e000c28a806307ae0d9403482d70dd6272c13a82b50d2a048c16d81aa82470d9403482d7002e0f5c03a86eb139609d434a80ef05360f941f78391083a0cdc34f8245012209642e08ab681df005c1b2806900ea000c031851507ae03bc09181211aee054c33985b513260c4c5d9415380060b245b881db09622372091c36500d2107400b86eb06720ccc1f8836500d201d46e086970a2a000c1eb8163024619cc1c0831682470b243998b7117c503be1b28069002e145437583d707ca0b5c01a89cb04ea03bc4e4830305f503be1b2806907ae005c375803501dd0486145866d058d03be00182cf05aa03a4090885881472cd40a98a9080830d34077403587de0f94523401786ca01a400b8357079a1f2c1bf86d8802f0d94034841d07ae100c2f58ab70d1e005c0848c83006a0d34153821e802f0d9403485eb156e1a3c34486eb08060f5c00b8067008219b415789ff0c25019e1568273071e0e4c0eb8359012203ea020c01706ca01a420183d7083a08a402082510216)))) (q (q (ReplayFast.packedGroup 6 0x244579864d085e145c0968c2f14ce3082021c02300ae16c41cc855f00e20194011855f073216c402b8071083a24142ee802b0386277c4e4828d04ae02cc2e480431ade2bcc0b484ef034e0fdc6c482368123082c1028d6e811b10bc2d886e915e6172457a82290392277c6d8807719d60934044c0ad0b1613da03bc25707c20fac0d384eb1b7100b607d8181042d00262d8800b0012064421b8aeb14fe145c0168dc480e301c407d81810a4235ba038c41d038602444e48d6f0b92095a032c0fb0302085202bc191086e2c62027cda7020e040c64381cd0b4a0234032402b8056008c2d880af12f900ae01185b10056015c027894a80af00ac02b835500460fe4038822100ee21342d8804f12c101de606899280e300ac01185b101a2013c4844057818a3034077404f8a3a0294032402b928e008c068804f081a0c2406283550fa621143a5822100560afa027c95d01ba0d543e988470f7a1c042088023083a320c084809b035207241d58839078209fc53f82d5069a0cca015c02300ae008c2d8802b018a01c401f804f00ca25944c08355129624241fc82211099019628e80a6809f008c01586a5018a01c4027805900ca177447e406580ca260a02cc0590b76177414a82b911e5016602c894300cb164c5c7405980b201762c9898680b30b2c1fc869d153a1d02027c0230056257201fc6e90b620274159842f0a1e0a0c347807680572dec641805d0b9207240e180b680472644015803f00b2013c6d389931b52357c0b48c6d004607a40e9851b0b2217642fa8801100631143f787d30e7e14ec29c89850d9e1084553896314de267401d85b3184d008e015803f004601660158a73007e357c636817d019e037c4ef80e71326369c02c8065041a0222073c5910a3622846af8169000200dc636814d018a176401d83510a1a17d440187ef0a761b3c55384eb16de309c1b7820f1841008e000841d0452357c6da8c6d14e2102407482d500460fd201fc9910056039c01f899281cf00ac073897d0b22176403887d310961f4411e85f481cf0f4c088402b932200ac2ec890501ba292c3c288030bf6143445040dd800225aa015c9910bb2241406e80e700562412047c08f021d00ae2ec802a81cf039c64181c3039204242ec82a901b9039e64181c303922dfc60f81090552039a077c00112ed037606e80ff05860004077898d128e074c4be822512b903fe5bf899281df03145bf896e81bb00044b581790a36164411080ef131a251c06e85de81df17d4401898d128e1e142ef40e7922a164448882bd0bea03064008c45052902e61e98d7c815f072c15b402b815e36a4078895d082a00aa057c0c512ba02bc6d38da501e2102c015c69d0e7e21243d9802a815f2574110882b108a212442587850f661f4405c85e1016602bc078802b8056251a057c2ab029613f405740b99292099c4bf40af8bea233454640a18fa6264a03ec59d0b26236a03dc28f1325016e3e98898800301ec2ec85dd00b60d9400080c5001a23a4179892880f70d9400080af017216440068d8100f6016c1ec80c512ba24a42bf835317ee23a203dc3650002016c062891880b700346c0800d00b601ec2ee85d900fa2b9c0fd407d86ca0004057800d018216c403e407b86ca0004057895d001a081c2c8807b01422b9c48340a180f60d9400080af12ba081c2c8858f00b601f61b2800112ba104c057800d018201f40d482b1049101ee000895d0142039c03d81691576289c3c140e781420ff41b28001015e257410385910b1e0b2c02d8413001a03544f98a3f00fa096c34181a904921e3c3d7834105d103564f1897e81430d9400080af0172157c00680d515ce028206ac365000202bc05c8593001a039c06a88d113c624f2073c365000202bc2af80e681730004103895c80b70d9400080c5001a016c0fd8365000202bc2af800d018a016c07785910142257448380b9114503be1b28001015e257454385f901de200c03d878502d221ec55d886681df104c17781bd00a502e605c89d280fb026c6de4001801a01f4000805b83c62b9c2f3819307b216c41df852100b501f60068d8100f9039e49d894505d6252a06ac59113c62502050c9490b22252a03ec94700fa0004493404d988a16340268223028a06dc37e82cd01fe1dbc25f867d102216fc21382610a5a18a203ec905132201f42c8858f001a0f6409f89930272263203ec5dd1b1a17e4401878515a62aec05f816d0bf220046248309000f29040038a3c80e70d5c50a817f006308b413d4001801a10740008da5183e320c0e4809b07b20d340908459006208740bf82bb02c60462018c00d190607240e18109054203541528a80800310740068001108634c40c58c590b82095c68483d915321c8c10e4001801a100c000835703960f2c50a893919d20b54149817f061d000600683d90dd600c403983f30142145407788a506ca00341f9899307b207ac5cc8bb701de2a5c5d080011766164407340018c461c643958001176a1b0c3688833105e1f1440d83c515f20e8c5d38c09169101ce375800d07b2100c00d83f3014201f409685b300e5028620e89e107da04ba03ec365001a1bac201801b07b20414039807d002d01ce0508673043601cc4e3410583d616cc38c872b0a2e00045cc8bb5176e1b0c30c86d110661f141e340ef8b66) (q (ReplayFast.packedGroup 6 0x1b42e185cf0a4a0f841f58107005a341c53a4071847a1e04037c69d12b901b60e68214800b277c002406b8a0a112a034c5dd14d9019600380d71209018e1e5807280c31644030405d8006018a025c22b0095007e114801e80b307ac069405786ca01a2023c16505cd000e0f5800280871764023403f839a0082013c1310189003e0fe89dc80130d8c0a74007928e001c004899313b6264402c8687000e003c01380590bb600244c985ab05da030c45085070bf6201c3ba81850a2a261c1a2813300de31da004c00708120164004802b831a16c437481a715aa156434180b3083e14140c186488013009c02c85db001200ac45180d502ba105c02a83d312be0394400402b8012071c4008c49123a200c3e68591000e016401382230056000401b85db0d0e141414f84d509ae00fc25d84bd0b66010c29a841708962fac34d8a410df606e40dd8c35181e1cd46084043838e200c3f785910a36176c29c842508461f3428284d7097612f40e388011892164420b844b17d61a6c52086fb0c0a06e40dd8750807f176c44e897902ba00fc4ad402b8bb602f445181c70b22146c40088030fde01443e44009804e0004003803700b2002448f887312520fe405e8507038e16441a2868704de200440381c1123631143ab806f0d822ac43338042804f001c02c8db518da031c02e8009000e01946af8c6d00da05a468a8db50106001c06380b30bb6003c013802b0b66047411e85fb1002311403d4027932a035420b801d0c920f4c4af88010522009a015c5db00ae262c4f185910a0a2ef420b848f12f200ac4ad40659abe31b40368083016605a468a89291256015c0e38923100216cc622811d156101762d5806b00410166007898c80af176c27f84210b321f743e687ef09a5003e007894680870f3c140400f8086001c0078c4f0a1a17ec2ec8990801f200462480910086003c00380090002143402b8993147a03cc07a80f70b5604ac4008c450b1a1be42c48d510d32191c6248a4110061edc6278037007e26444b5897d07f20d540db856b0dfa05ec1bb837916de14d42998517090a2fea02bc04301222004624891d1002312451e800912fa00fc07b4043801e228201fc41701d9008e37e817a801f358c003c9050bba001c11e800e800f241400380f10046177416f4023812224142ee800701e200044b580230546251c51e878f01461e140b4817915a601944c84023812224142ee800701e2105c1254021813629ea00ac8450f1e200c03885f8801f17ec40187850045001e00380591209001e003805d1209001e4a380070122010c482803f07fa177415185fb10061e140ec823502d202cc007877b1325003e15185fb100200540524007898e015c048811b120a001c2ee85f910061e140008935126605644ee841300420f7417780f9001d001e08d8091120a17742fc8207000d00562d886e901260f4c00a8559159e147c058843507de0fac16c870b0c260edc3994057920a015c02ec947027e263202bc94700ae241404880430612046c01f86e9015a017405540ad8bca177451282a302d217ec3fb81d8815717744c58007019102962c989e312f1001e4008c491482200c3c285dd03b22b4c05f800680af024402b8904800f055c00340938b621ba46b740578bba17e4401878510020c2408d800112d605644ee817502d6001e6248006802b31142d886e90ef6015c6b78521002a020c03d83d3039e0862048c009124d00ae37c802a811b17742ed88ec80cb02cc2d781268087010c4c88905000225ac5258783009b3114415895c808701340218907129204fc4c7404383f6000448280430f0a200c11e85fa8087010c032404d809a264203bcc49188a01c60558a40809b07ec0388009120a249c26383090236000403b88450f1e200c2fd896b128e0fe452587830f1628f45208d5103521a6c34c86af0d56013411c897c80ef1e140fc407180e200040fd8009124e17e44018785120a25b40ac830913ba05ac4008c490236252405f800680e307ec0008009124e17e440187851002312448283090236292c49a81d915a605b40bb800680cb292c49a40438c5607644c7817912d100ee4748a4b125100d604d8148805b06941158cec80570f4c40a841901260052011c23f1319002601180090056264c28e85a5039a17c401680010bce1ba43bd851503d2154c0c881810c9a068c5b780c506a200ec617820906de3082016c0230012264c2d885e5045217c40e6851d0b0a34640d784c10af500260118d15001200ac0f4851501d624140168d8b15ba02ec4a2402d920a1774004802b03d217ec40187850069002601180fd005a010c01580091132012449f402d808623f4004c41b039600ac01185b107a60024016803b06a21ba40384059914214346c589468087008c3748023005616c4021803b06a201dc4ab8169085e2bd448280c507f6015c2ee85e500ca01c41f081a700b233ac27984fd0113362411940778a2e0bda02cc3510d4a03141cc82530b922bcc21784e509de01644d3888280e3157c4e6825504a217246758af309ee10bc272812d08a62d8c613856518490196015804300760d4435280c50046015c2d883990abe00044ef806509861724196807107c20fac12681a7016201dc2778b1904060234096805903de256a038c4c30452095c4d0808880cb) (ReplayFast.packedGroup 6 0x6c0048037000617742fc8801100631143c2836110b201e4033824f0fa629ac46740038036009c01b802f000600ec012899300ea1ba42d18a2f002d009652a80248077002447d40258012019a001c24f007629ac0018024807700244278a6b000500de0048007002600dc01d84ed1002200c62287850fa629ac032403b806e004c003800914d6055406085fc806f004c00489ed0bf22004622805a804f009c0048037003217742fc88030f0a0d8403385dd0bf2200c3c2836110b100de013801b001229ac001805d0bf2200c3c2806900062162017c00910cd009e00384070036179c37481a707a616c4011c1370d161c2c25587330cda058200dc0090046006c00981a1004e093c015800900a601141e18b310e5e2cb2015c0091165006e015801b00fe13b2015c009018200240e38906804f093c00980090bba17e4401878506c2277452581ed1b1a230a011c00903f6008c2fc88030f0a0024007899303ba00ec20b802a8047006400d899080330024482400b839602e2004c00b00b225ac01380190012002c00184090046013c04b89928047002c028899314aa24842868c0480130064013811b00ae093c4c9800b0102002c02c804d001e00dc4a380230d062a9c388800880470fe40428805022e201c3ab88030f5e14341a286bf016a1b0431f89910d3217644be841107860d54089848f008606cc0d68022801310742048227154e049436d87210dce1c94632836300120fd414582d505820b1418f802f0269015e00c804f801629544be4019809e00644c980518812147400580030bda322a00cc04f004e002c001800f081230dc37880190812002c00185950abe089c6368d5f034e13ac270850d0be60a5a027c00b03d6003c02c8a63050a15da026c00b009e249a015c287019500660d386890e160f4400c81711af9009616e802b11a9002e46b800b004900e64928ab100570bd402a4025801e001c0128926801701c4013802b0026278c00585db12f500ae00786cd000d002e00980150fde1f344f184170446002c2868af70bf6092c3c086ff0df625ec40080f501e61a646248077148206e42b487c90026001c20280390056035201cc23b00a201b4030400b801e001c20b80a9049603c41678419002617ec4008a610522088c2258c49148215a43e484b90bde012c0f3800b00bd009e01388a08027001c002824e801f2574009800f018a015c482800f002609a45748991000601342ca8038809b01341348c1a809b004c00780c5009a015c48240338066240202bc41506c21e0c34e8ca0809b004c0018d631141004e009804d05c62412026c8d7000a2282014c98f00f2241a00ec005000e093c433801b1145004e009807111ad004e00e80131a2a2a7c014401d805a007403888588073264c2048096803701bc525400f924e257400d8039000a015c026800f00e625aa007c0630bba001402b802111ce20ac4648bbd0a16211446e8785001d018e2ee82650059013600280570bba0134039806312e901ce1b08783188a3552026c82b119223943ac8a4a80732414026801b004200b4039899300721a7415189871aa216744f7407382a200b2026c01b009a00b2031c59b040d01364c8869d0bb2166c5f5403981b2143c01c401b810601cc00d891b00521774474401b80c6093c043804d01061434039801b00f6245a00dc063009a021c12780830a1a0d0c00d4063810601cc031895d0a1a20ac42587d10bfa165445e4063810e018c026408780e6020c4ae80290bb224c2026c04d010601cc4ae80290402023434182e4809b01cc045804d03a1020e039887280f70d1400dc40906a22564374801a80e725744d188a080c729ac003401d913e0074441403187fe0f2c018806306ae185450a827680e3038c003406f8f0a0b82032c8fb062225ea01cc03909860192036c6cf01321352034c8b306222352033c007117e36344594065946616842178141010e06fc644404f92fa09ac4c8404582de05cc483403f8a1e0252016c00511ad009e6b18021800a004e00188d6800b001c01682cf06962b6c03285dd047a17ec4018785000a001c01689911496004c4b54005800e008400280db004d001611e8007080e069c016800500ca17742fd8801188a312401085b1059e0d2c20b844b00d21bb452086f907d225f40d48a4f0142162422681608043001c01682cf06962b6c03285dd132e17ec4018785000e00b41a585bd059e1774010816913ba25aa016c03f005a0014032804f013a143c2ee80070bd6318c09b86a50e421b6c022868d154a184c2fc844d00cd013e00280650bba011415185fa808b2004622806f1aa1009e2d88026807f001c535802c806b278c4bd402d800a01942ee841700e1009e04e850f085e045401c84f505061b740224005800a0d3c0034005800e001409889268043101c37481f516310016003802701b630cc56d869305a200d407080050041009e003802d06ca009c493402d924e00b42d9803f047a01942ee804f009a019c2fa404d809a2002027c007080e16cc05781d3004e069c341895d047a01941fd82210d3a20ac42388490f7a1d5c4c9897d0d7e295c1aa870106160714010402d80ca08bc003802d132e01942ee804d1002013a016c5ab014e369c0168525011d013e2fa89870b26264a016c5ab014e36946d385f1009e))) (q (q (ReplayFast.packedGroup 4 0x46010800500fa00fc4c5400b8b2a00b2003c00b0006006c2ee800700221ba400e824f1326010451780170b3a250c024889c803b1654465802710b1001e001800b00360fec2ee858f001e001c009801d0bce1ba4535802b003e011c2ab8169046607a46c4402b805201e401a8038805322544f18872803b004c2c8800912fe0074013c4110e021434225401b8012219c00d802391661654011401b8012001c0098591052a241c4258a6b0fa20154481400b801e002c010801b0bba000c01286e9005a27041b0859d0f0a200c2fd8027145e0a8a013c09f1315009600280cc8017002c00d800f0832000c2c780090022179c37480250052264c020870d0a3a009c3bd40298b2a005a012c0030036002c008824f14d6165446a807910b1004654a8011002e166c45180491291005e42c8049117d002e00d8003000e0f4c203858f002e003c00380130b22177400488a30052318c28687110bf6200403b800b1251008e01189088037003c20c80030b1e002400d8013132601d42f5870d004a14743bd86e9004f28bc57982f9007a35840ce8d1b0201009600482410055008e03a88b30b36167401989068037000c00485951172000c2c8858f0012001c1e98913080e005e2f386e90046069a001c003003217742fc88030f0a0d840164003804e) (ReplayFast.packedGroup 2 0xc0008ad90012000c00680130bba00543c289e3000a001c014897b046205a40084009801223a4007800900060004006801313c6002a008c00300021bac4de4007800600340008007001d002e47d8007809600c2001c96b000e008400280030012008c2ee83fb0016009437480110ef628bc0b482a30111)) (q (ReplayFast.packedGroup 1 0x2a409485fa800b00642ee80030002003400280070426004c44a8ad908221c04035889e800f000c000800915b2001c001800d0026001401c88728013) (ReplayFast.packedGroup 0 0x5003217740018001001a001c109801315b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25049 : (runProg 6 (evenMask 217) (s25049,get4 s25049 0) p25049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h32 h39 h47 h56 h80 h84 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u17 := (R (R (R (R Z4521 u32 32) u39 39) u96 96) u103 103)
  have u81 := (R (R (R (R Z4522 u32 32) u39 39) u96 96) u103 103)
  have u33 := (R (R (R (R Z4523 u32 32) u39 39) u96 96) u103 103)
  have u97 := (R (R (R (R Z4524 u32 32) u39 39) u96 96) u103 103)
  have u48 := (R (R (R (R (R Z5727 u32 32) u39 39) u96 96) u103 103) u112 112)
  have u63 := (R (R (R (R (R Z5731 u32 32) u39 39) u96 96) u103 103) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z6198,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1532 93),Z7529,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2492 49)⟩,⟨⟨(R Z167 u20 20),(R (R Z4805 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z957 u17 17) u20 20),Z6554,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1837,(R Z2731 u125 125)⟩,⟨⟨(R Z325 u39 39),(R (R Z5138 u32 32) u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1144,(R (R Z7068 u16 16) u80 80),Z1144,Z1144⟩,(R u56 Z2042 56),(R u63 Z3018 63)⟩,⟨⟨Z489,(R (R Z5657 u32 32) u96 96),Z489,Z489⟩,⟨Z1344,(R (R Z7415 u16 16) u80 80),Z1344,Z1344⟩,Z2235,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,Z7635,Z1723,Z1723⟩,(R u49 Z2529 49)⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z4851 u32 32) u39 39) u96 96) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1021 84),Z6642,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1859,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z357,(R (R Z5247 u32 32) u96 96),Z357,Z357⟩,⟨Z1178,Z7088,Z1178,Z1178⟩,(R u109 Z2116 109),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z508,Z5962,Z508,Z508⟩,⟨Z1369,(R (R Z7445 u16 16) u80 80),Z1369,Z1369⟩,Z2270,Z3496⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R Z720 u80 80),Z6362,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1763 u97 97),(R u49 Z2577 49)⟩,⟨⟨Z267,Z4957,Z267,Z267⟩,⟨(R u84 Z1037 84),(R (R Z6785 u16 16) u80 80),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u109 Z1905 109),(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z391,Z5447,Z391,Z391⟩,⟨(R u56 Z1205 56),(R (R Z7293 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2170,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z536,(R (R Z6042 u16 16) u80 80),Z536,Z536⟩,⟨Z1413,(R (R Z7472 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2313 109),Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z902,Z6454,Z902,Z902⟩,Z1821,(R u113 Z2615 113)⟩,⟨⟨Z292,Z5015,Z292,Z292⟩,⟨Z1107,Z6946,Z1107,Z1107⟩,Z1960,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z5536 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z7318,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2191,Z3357⟩,⟨⟨Z560,Z6114,Z560,Z560⟩,⟨(R u93 Z1484 93),Z7505,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2336 45),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z600,(R (R Z6234 u16 16) u80 80),Z600,Z600⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7536,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z4818 u39 39) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z968 84),Z6574,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1847,(R u126 Z2768 126)⟩,⟨⟨Z334,(R (R Z5142 u32 32) u96 96),Z334,Z334⟩,⟨Z1148,(R (R Z7073 u16 16) u80 80),Z1148,Z1148⟩,(R u56 Z2046 56),(R u124 Z3033 124)⟩,⟨⟨Z496,(R (R Z5710 u32 32) u96 96),Z496,Z496⟩,⟨Z1350,(R (R Z7419 u16 16) u80 80),Z1350,Z1350⟩,Z2239,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u33 33),Z7661,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2548⟩,⟨⟨(R u65 Z221 65),Z4862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1025 84),Z6690,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1863,(R u56 Z2841 56)⟩,⟨⟨Z365,(R (R Z5261 u32 32) u96 96),Z365,Z365⟩,⟨Z1184,Z7110,Z1184,Z1184⟩,(R Z2133 u97 97),(R u124 Z3094 124)⟩,⟨⟨Z512,Z5986,Z512,Z512⟩,⟨Z1380,(R (R Z7454 u16 16) u80 80),Z1380,Z1380⟩,Z2277,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z6386,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R Z1789 u33 33),(R u49 Z2587 49)⟩,⟨⟨Z276,(R (R Z4983 u39 39) u103 103),Z276,Z276⟩,⟨(R u84 Z1041 84),Z6840,(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1925,(R u113 Z2928 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z5457 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1228 84),(R (R Z7299 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2176,Z3320⟩,⟨⟨Z543,Z6058,Z543,Z543⟩,⟨(R u84 Z1441 84),(R (R Z7486 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2318 109),Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z6470,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1825,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z296,(R (R Z5062 u32 32) u96 96),Z296,Z296⟩,⟨Z1117,Z6950,Z1117,Z1117⟩,Z1965,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z459,(R (R Z5599 u32 32) u96 96),Z459,Z459⟩,⟨Z1316,(R (R Z7400 u16 16) u80 80),Z1316,Z1316⟩,Z2205,Z3375⟩,⟨⟨Z564,Z6130,Z564,Z564⟩,⟨(R u93 Z1489 93),Z7510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2362 109),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z611,Z6254,Z611,Z611⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7549,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4830 u39 39) u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z979,Z6594,Z979,Z979⟩,Z1851,(R u126 Z2778 126)⟩,⟨⟨(R Z348 u103 103),Z5158,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1158,(R (R Z7077 u16 16) u80 80),Z1158,Z1158⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z500,(R (R (R (R Z5725 u32 32) u39 39) u96 96) u103 103),Z500,Z500⟩,⟨Z1356,(R (R Z7426 u16 16) u80 80),Z1356,Z1356⟩,(R u48 Z2243 48),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z693 u16 16),(R (R Z6326 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1751,Z7733,Z1751,Z1751⟩,(R u113 Z2553 113)⟩,⟨⟨Z244,Z4906,Z244,Z244⟩,⟨(R u84 Z1029 84),Z6723,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1867,(R u56 Z2847 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z5285 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1193,(R (R Z7195 u16 16) u80 80),Z1193,Z1193⟩,Z2151,(R u124 Z3098 124)⟩,⟨⟨Z519,Z6002,Z519,Z519⟩,⟨Z1395,(R (R Z7459 u16 16) u80 80),Z1395,Z1395⟩,(R u124 Z2284 124),Z3533⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4736,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z771 u80 80),Z6414,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1812 u97 97) u103 103),(R u49 Z2591 49)⟩,⟨⟨Z284,Z4996,Z284,Z284⟩,⟨(R u93 Z1076 93),Z6887,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1943,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z404 u80 80),Z5474,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1251 u96 96) u120 120),Z7308,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,Z2182,Z3327⟩,⟨⟨Z547,Z6074,Z547,Z547⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7492,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2324 109),Z3613⟩⟩,⟨⟨⟨Z146,Z4770,Z146,Z146⟩,⟨(R u84 Z922 84),Z6498,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1829,(R u84 Z2670 84)⟩,⟨⟨Z300,Z5089,Z300,Z300⟩,⟨Z1128,Z6954,Z1128,Z1128⟩,Z1971,(R u126 Z2989 126)⟩,⟨⟨Z472,Z5608,Z472,Z472⟩,⟨Z1323,(R (R Z7404 u16 16) u80 80),Z1323,Z1323⟩,Z2217,Z3385⟩,⟨⟨Z573,Z6146,Z573,Z573⟩,⟨(R u93 Z1494 93),Z7516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2421 109),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z615,Z6270,Z615,Z615⟩,⟨(R u93 Z1590 93),Z7554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u84 Z183 84),(R (R Z4841 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),Z6622,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1855,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨(R Z352 u103 103),(R (R Z5211 u32 32) u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1170,Z7083,Z1170,Z1170⟩,(R (R Z2082 u112 112) u120 120),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z504,(R (R Z5762 u39 39) u103 103),Z504,Z504⟩,⟨Z1360,(R (R Z7436 u16 16) u80 80),Z1360,Z1360⟩,(R u48 Z2253 48),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z714,(R (R Z6342 u16 16) u80 80),Z714,Z714⟩,⟨(R Z1759 u97 97),Z7803,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z261,(R (R Z4913 u39 39) u103 103),Z261,Z261⟩,⟨(R u84 Z1033 84),Z6740,(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1871,(R u56 Z2856 56)⟩,⟨⟨Z383,Z5434,Z383,Z383⟩,⟨Z1198,Z7204,Z1198,Z1198⟩,Z2158,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z525,Z6022,Z525,Z525⟩,⟨Z1409,(R (R Z7466 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2299 45),Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4740 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z776,Z6434,Z776,Z776⟩,(R (R Z1817 u97 97) u103 103),(R u113 Z2605 113)⟩,⟨⟨Z288,(R (R Z5005 u32 32) u96 96),Z288,Z288⟩,⟨(R u93 Z1088 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1950,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z429,(R (R Z5524 u39 39) u103 103),Z429,Z429⟩,⟨(R u93 Z1286 93),Z7313,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2186,Z3337⟩,⟨⟨Z555,Z6094,Z555,Z555⟩,⟨(R u124 Z1455 124),Z7498,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u48 (R u45 Z2330 45) 48),Z3639⟩⟩,⟨⟨⟨Z163,Z4800,Z163,Z163⟩,⟨Z927,Z6534,Z927,Z927⟩,Z1833,(R u113 Z2713 113)⟩,⟨⟨Z314,Z5117,Z314,Z314⟩,⟨Z1139,Z6974,Z1139,Z1139⟩,Z1975,Z2999⟩,⟨⟨Z478,(R (R Z5653 u32 32) u96 96),Z478,Z478⟩,⟨Z1329,(R (R Z7409 u16 16) u80 80),Z1329,Z1329⟩,Z2224,Z3408⟩,⟨⟨Z580,Z6178,Z580,Z580⟩,⟨(R u29 Z1505 29),Z7522,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z593,Z6202,Z593,Z593⟩,⟨(R u126 (R u93 Z1533 93) 126),Z7532,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2496 49)⟩,⟨⟨Z172,(R (R Z4815 u32 32) u96 96),Z172,Z172⟩,⟨(R (R Z959 u17 17) u20 20),Z6558,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1838,Z2734⟩,⟨⟨Z328,(R (R Z5139 u32 32) u96 96),Z328,Z328⟩,⟨Z1145,(R (R Z7069 u16 16) u80 80),Z1145,Z1145⟩,Z2043,(R Z3023 u60 60)⟩,⟨⟨Z491,(R (R Z5664 u39 39) u103 103),Z491,Z491⟩,⟨Z1345,(R (R Z7416 u16 16) u80 80),Z1345,Z1345⟩,Z2236,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1729,Z7644,Z1729,Z1729⟩,(R u49 Z2530 49)⟩,⟨⟨Z189,(R (R Z4852 u32 32) u96 96),Z189,Z189⟩,⟨(R u84 Z1022 84),Z6658,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1860,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z359,(R (R Z5258 u32 32) u96 96),Z359,Z359⟩,⟨Z1179,Z7089,Z1179,Z1179⟩,(R u109 Z2121 109),(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z509,(R (R Z5970 u16 16) u80 80),Z509,Z509⟩,⟨Z1370,(R (R Z7447 u16 16) u80 80),Z1370,Z1370⟩,(R u124 Z2271 124),Z3498⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z721 u80 80),Z6366,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1765,(R u49 Z2578 49)⟩,⟨⟨Z269,Z4959,Z269,Z269⟩,⟨(R u84 Z1038 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z1906 109),(R u49 Z2895 49)⟩,⟨⟨Z392,(R (R Z5454 u32 32) u96 96),Z392,Z392⟩,⟨(R u56 Z1211 56),(R (R Z7294 u16 16) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2171,Z3317⟩,⟨⟨Z539,Z6046,Z539,Z539⟩,⟨Z1416,(R (R Z7477 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2314 109),Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z6458,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1822,(R u113 Z2617 113)⟩,⟨⟨Z293,(R (R Z5021 u39 39) u103 103),Z293,Z293⟩,⟨Z1108,Z6947,Z1108,Z1108⟩,Z1961,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z5543 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1304 u81 81),Z7335,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2197,Z3359⟩,⟨⟨Z561,Z6118,Z561,Z561⟩,⟨(R u93 Z1485 93),Z7506,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2338 45),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z601,Z6238,Z601,Z601⟩,⟨Z1553,Z7537,Z1553,Z1553⟩,(R u113 Z2508 113)⟩,⟨⟨Z176,Z4819,Z176,Z176⟩,⟨(R u84 Z969 84),Z6578,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1848,(R u126 Z2769 126)⟩,⟨⟨Z340,Z5148,Z340,Z340⟩,⟨Z1149,(R (R Z7074 u16 16) u80 80),Z1149,Z1149⟩,(R u56 (R u48 Z2047 48) 56),(R u124 Z3034 124)⟩,⟨⟨Z497,(R (R Z5711 u32 32) u96 96),Z497,Z497⟩,⟨Z1353,(R (R Z7421 u16 16) u80 80),Z1353,Z1353⟩,Z2240,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u33 33),Z7662,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4868 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1026 84),Z6694,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1864,(R u56 Z2843 56)⟩,⟨⟨Z366,(R (R Z5262 u32 32) u96 96),Z366,Z366⟩,⟨Z1186,(R (R Z7188 u16 16) u80 80),Z1186,Z1186⟩,Z2136,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z513,Z5990,Z513,Z513⟩,⟨Z1383,(R (R Z7455 u16 16) u80 80),Z1383,Z1383⟩,(R u124 Z2278 124),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z6390,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R (R Z1791 u33 33) u39 39),(R u49 Z2588 49)⟩,⟨⟨Z277,(R (R Z4991 u32 32) u96 96),Z277,Z277⟩,⟨(R u29 Z1044 29),Z6848,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1931,(R u113 Z2939 113)⟩,⟨⟨(R Z401 u80 80),(R (R Z5458 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1230,(R (R Z7300 u16 16) u80 80),Z1230,Z1230⟩,Z2177,Z3321⟩,⟨⟨Z544,Z6062,Z544,Z544⟩,⟨Z1442,Z7489,Z1442,Z1442⟩,(R u109 Z2319 109),Z3594⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4760 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z908 u17 17),Z6478,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1826,(R u124 Z2662 124)⟩,⟨⟨Z297,Z5063,Z297,Z297⟩,⟨Z1118,Z6951,Z1118,Z1118⟩,Z1966,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z465,(R (R (R (R Z5600 u32 32) u39 39) u96 96) u103 103),Z465,Z465⟩,⟨Z1318,(R (R Z7401 u16 16) u80 80),Z1318,Z1318⟩,Z2209,Z3378⟩,⟨⟨Z565,Z6134,Z565,Z565⟩,⟨(R u93 Z1490 93),Z7512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 (R u109 Z2363 109) 126),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z612 u80 80),Z6258,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z7550,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z180,Z4831,Z180,Z180⟩,⟨Z980,Z6602,Z980,Z980⟩,Z1852,(R u126 Z2780 126)⟩,⟨⟨(R Z349 u103 103),(R (R Z5165 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1160,(R (R Z7078 u16 16) u80 80),Z1160,Z1160⟩,(R (R Z2079 u103 103) u120 120),(R u124 Z3081 124)⟩,⟨⟨Z501,(R (R (R (R Z5726 u32 32) u39 39) u96 96) u103 103),Z501,Z501⟩,⟨Z1357,(R (R Z7428 u16 16) u80 80),Z1357,Z1357⟩,(R u48 Z2247 48),Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z694 u16 16),(R (R Z6330 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1753,Z7741,Z1753,Z1753⟩,(R u113 Z2554 113)⟩,⟨⟨Z247,(R (R Z4910 u32 32) u96 96),Z247,Z247⟩,⟨(R u84 Z1030 84),Z6729,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1868,(R u56 Z2850 56)⟩,⟨⟨(R Z379 u16 16),(R (R Z5420 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1195,(R (R Z7200 u16 16) u80 80),Z1195,Z1195⟩,Z2152,(R u124 Z3102 124)⟩,⟨⟨Z520,Z6006,Z520,Z520⟩,⟨Z1406,(R (R Z7461 u16 16) u80 80),Z1406,Z1406⟩,(R u124 Z2288 124),Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z772 u80 80),Z6418,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1813 u97 97) u103 103),(R u113 Z2602 113)⟩,⟨⟨Z285,(R (R Z5002 u32 32) u96 96),Z285,Z285⟩,⟨(R u93 Z1077 93),Z6889,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1946,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z405 u80 80),Z5514,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,Z7309,Z1254,Z1254⟩,Z2183,Z3328⟩,⟨⟨Z548,Z6078,Z548,Z548⟩,⟨(R u124 Z1449 124),Z7494,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2326 109),Z3620⟩⟩,⟨⟨⟨Z148,(R (R Z4773 u32 32) u96 96),Z148,Z148⟩,⟨(R u84 Z923 84),Z6502,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1830,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z302,(R (R Z5091 u32 32) u96 96),Z302,Z302⟩,⟨Z1133,Z6955,Z1133,Z1133⟩,Z1972,(R u126 Z2990 126)⟩,⟨⟨Z475,Z5610,Z475,Z475⟩,⟨Z1325,(R (R Z7405 u16 16) u80 80),Z1325,Z1325⟩,Z2219,Z3393⟩,⟨⟨Z574,Z6154,Z574,Z574⟩,⟨(R u93 Z1496 93),Z7517,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),Z6278,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z7555,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u84 Z184 84),Z4843,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),Z6630,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1856,(R u63 (R u56 Z2792 56) 63)⟩,⟨⟨Z353,(R (R Z5224 u32 32) u96 96),Z353,Z353⟩,⟨Z1172,Z7084,Z1172,Z1172⟩,(R u45 Z2084 45),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z505,Z5768,Z505,Z505⟩,⟨Z1362,(R (R Z7437 u16 16) u80 80),Z1362,Z1362⟩,(R u48 Z2255 48),Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z715,Z6350,Z715,Z715⟩,⟨(R Z1760 u97 97),Z7804,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2558 113)⟩,⟨⟨Z262,(R (R Z4926 u32 32) u96 96),Z262,Z262⟩,⟨(R u84 Z1034 84),(R (R Z6781 u16 16) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u45 Z1879 45),(R u56 Z2859 56)⟩,⟨⟨Z385,(R (R Z5443 u32 32) u96 96),Z385,Z385⟩,⟨Z1199,Z7206,Z1199,Z1199⟩,Z2159,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z530,Z6030,Z530,Z530⟩,⟨Z1410,(R (R Z7468 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2301 45),Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z6438,Z883,Z883⟩,Z1818,(R u113 Z2612 113)⟩,⟨⟨Z289,(R (R Z5006 u32 32) u96 96),Z289,Z289⟩,⟨(R Z1091 u81 81),(R (R Z6934 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1951,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z5532 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z7314,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2187,Z3339⟩,⟨⟨Z556,Z6102,Z556,Z556⟩,⟨(R u124 (R u84 Z1459 84) 124),Z7499,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u48 (R u45 Z2331 45) 48),Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4802 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z929,Z6538,Z929,Z929⟩,Z1834,(R u113 Z2714 113)⟩,⟨⟨Z321,(R (R Z5127 u32 32) u96 96),Z321,Z321⟩,⟨Z1140,Z7039,Z1140,Z1140⟩,Z1976,(R u63 Z3011 63)⟩,⟨⟨Z483,(R (R Z5654 u32 32) u96 96),Z483,Z483⟩,⟨Z1335,(R (R Z7411 u16 16) u80 80),Z1335,Z1335⟩,Z2229,Z3417⟩,⟨⟨Z581,Z6182,Z581,Z581⟩,⟨(R u29 Z1506 29),Z7524,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z594,Z6210,Z594,Z594⟩,⟨(R u93 Z1534 93),Z7533,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R u84 Z173 84),Z4816,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z960 u17 17) u20 20),Z6562,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1845,Z2744⟩,⟨⟨Z329,(R (R (R (R Z5140 u32 32) u39 39) u96 96) u103 103),Z329,Z329⟩,⟨Z1146,(R (R Z7070 u16 16) u80 80),Z1146,Z1146⟩,(R u56 (R u48 Z2044 48) 56),(R u124 Z3028 124)⟩,⟨⟨Z492,(R (R Z5672 u39 39) u103 103),Z492,Z492⟩,⟨Z1347,(R (R Z7417 u16 16) u80 80),Z1347,Z1347⟩,Z2237,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z6302 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1730,Z7652,Z1730,Z1730⟩,(R u49 Z2531 49)⟩,⟨⟨Z194,Z4859,Z194,Z194⟩,⟨(R u84 Z1023 84),Z6662,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1861,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z360,(R (R Z5259 u32 32) u96 96),Z360,Z360⟩,⟨Z1180,Z7091,Z1180,Z1180⟩,(R u109 Z2122 109),(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z510,Z5974,Z510,Z510⟩,⟨Z1374,(R (R Z7451 u16 16) u80 80),Z1374,Z1374⟩,Z2272,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z722,Z6374,Z722,Z722⟩,(R (R Z1787 u33 33) u39 39),(R u49 Z2579 49)⟩,⟨⟨Z270,(R (R Z4971 u39 39) u103 103),Z270,Z270⟩,⟨(R u84 Z1039 84),(R (R Z6791 u16 16) u80 80),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R Z1920 u97 97) u103 103),(R Z2916 u61 61)⟩,⟨⟨Z395,(R (R Z5455 u32 32) u96 96),Z395,Z395⟩,⟨(R u56 Z1217 56),(R (R Z7295 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2173,Z3318⟩,⟨⟨Z541,Z6050,Z541,Z541⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7481 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2315 109),Z3587⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4755,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z6462,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,Z1823,Z2626⟩,⟨⟨Z294,(R (R Z5029 u39 39) u103 103),Z294,Z294⟩,⟨Z1111,Z6948,Z1111,Z1111⟩,Z1962,Z2982⟩,⟨⟨(R u65 Z452 65),(R (R Z5560 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,(R (R Z7398 u16 16) u80 80),Z1307,Z1307⟩,Z2198,Z3372⟩,⟨⟨Z562,Z6122,Z562,Z562⟩,⟨(R u93 Z1486 93),Z7507,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2360 109),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z606,Z6242,Z606,Z606⟩,⟨(R u29 Z1564 29),Z7546,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u84 Z177 84),Z4820,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z971 84),Z6586,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1849,Z2770⟩,⟨⟨Z343,Z5150,Z343,Z343⟩,⟨Z1154,(R (R Z7075 u16 16) u80 80),Z1154,Z1154⟩,(R u56 (R u48 Z2050 48) 56),(R u124 Z3035 124)⟩,⟨⟨Z498,(R (R (R (R Z5717 u32 32) u39 39) u96 96) u103 103),Z498,Z498⟩,⟨Z1354,(R (R Z7424 u16 16) u80 80),Z1354,Z1354⟩,Z2241,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),Z7663,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4876 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1027 84),Z6713,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1865,(R u56 Z2844 56)⟩,⟨⟨Z369,(R (R Z5269 u39 39) u103 103),Z369,Z369⟩,⟨Z1190,(R (R Z7191 u16 16) u80 80),Z1190,Z1190⟩,Z2139,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z515,Z5994,Z515,Z515⟩,⟨Z1386,(R (R Z7456 u16 16) u80 80),Z1386,Z1386⟩,(R u124 Z2282 124),Z3527⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z767,Z6402,Z767,Z767⟩,Z1799,(R u49 Z2589 49)⟩,⟨⟨Z281,Z4992,Z281,Z281⟩,⟨(R u29 Z1050 29),Z6857,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1936,(R Z2942 u125 125)⟩,⟨⟨Z402,Z5464,Z402,Z402⟩,⟨(R u84 Z1233 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2178,Z3324⟩,⟨⟨Z545,Z6066,Z545,Z545⟩,⟨(R u124 Z1443 124),Z7490,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2321 109),Z3595⟩⟩,⟨⟨⟨Z139,Z4761,Z139,Z139⟩,⟨(R u84 Z920 84),Z6486,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1827,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z298,Z5064,Z298,Z298⟩,⟨Z1119,Z6952,Z1119,Z1119⟩,Z1967,(R u124 Z2987 124)⟩,⟨⟨Z466,(R (R Z5601 u32 32) u96 96),Z466,Z466⟩,⟨Z1321,(R (R Z7402 u16 16) u80 80),Z1321,Z1321⟩,(R Z2212 u47 47),Z3382⟩,⟨⟨Z567,Z6138,Z567,Z567⟩,⟨(R u93 Z1491 93),Z7513,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2364 109),Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3774,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z613 u80 80),Z6262,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7552,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2522⟩,⟨⟨(R u84 Z181 84),(R (R Z4838 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z988 u81 81),Z6606,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1853,(R Z2783 u120 120)⟩,⟨⟨(R Z350 u103 103),(R (R Z5166 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1165,(R (R Z7080 u16 16) u80 80),Z1165,Z1165⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),(R u124 Z3082 124)⟩,⟨⟨Z502,(R (R Z5732 u32 32) u96 96),Z502,Z502⟩,⟨Z1358,(R (R Z7430 u16 16) u80 80),Z1358,Z1358⟩,(R u48 Z2249 48),Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z695 u16 16),(R (R Z6334 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,Z7742,Z1755,Z1755⟩,(R u113 Z2555 113)⟩,⟨⟨Z250,Z4911,Z250,Z250⟩,⟨(R u84 Z1031 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1869,(R u56 Z2852 56)⟩,⟨⟨Z380,(R (R Z5432 u32 32) u96 96),Z380,Z380⟩,⟨Z1196,Z7202,Z1196,Z1196⟩,Z2156,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z522,Z6014,Z522,Z522⟩,⟨Z1407,(R (R Z7462 u16 16) u80 80),Z1407,Z1407⟩,(R Z2290 u112 112),Z3547⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4738,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z773 u80 80),Z6422,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2603 113)⟩,⟨⟨Z286,(R (R Z5003 u32 32) u96 96),Z286,Z286⟩,⟨(R u93 Z1082 93),Z6893,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1947,(R Z2970 u60 60)⟩,⟨⟨Z406,(R (R Z5521 u32 32) u96 96),Z406,Z406⟩,⟨(R u29 Z1255 29),Z7310,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2184,Z3333⟩,⟨⟨Z550,Z6086,Z550,Z550⟩,⟨(R u84 Z1453 84),Z7495,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R u109 Z2328 109) u125 125),Z3632⟩⟩,⟨⟨⟨Z159,Z4774,Z159,Z159⟩,⟨(R u84 Z924 84),Z6506,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1831,Z2681⟩,⟨⟨Z305,Z5092,Z305,Z305⟩,⟨Z1134,Z6956,Z1134,Z1134⟩,Z1973,(R u126 Z2991 126)⟩,⟨⟨Z476,(R (R Z5625 u39 39) u103 103),Z476,Z476⟩,⟨Z1327,(R (R Z7406 u16 16) u80 80),Z1327,Z1327⟩,Z2220,Z3395⟩,⟨⟨Z575,Z6162,Z575,Z575⟩,⟨(R (R u93 Z1499 93) u125 125),Z7519,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),Z6282,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z7558,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2526 49)⟩,⟨⟨Z185,(R (R Z4849 u32 32) u96 96),Z185,Z185⟩,⟨(R u84 Z1019 84),Z6637,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1857,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z354,(R (R Z5227 u39 39) u103 103),Z354,Z354⟩,⟨Z1175,Z7085,Z1175,Z1175⟩,(R u109 Z2110 109),(R u124 Z3086 124)⟩,⟨⟨Z506,Z5954,Z506,Z506⟩,⟨Z1365,(R (R Z7442 u16 16) u80 80),Z1365,Z1365⟩,(R u48 Z2260 48),Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z718 u80 80),Z6354,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1761 u97 97),Z7808,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2575⟩,⟨⟨Z263,(R (R Z4929 u39 39) u103 103),Z263,Z263⟩,⟨(R u84 Z1035 84),(R (R Z6783 u16 16) u80 80),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u45 Z1880 45),(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z386,Z5444,Z386,Z386⟩,⟨Z1200,Z7209,Z1200,Z1200⟩,Z2164,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z531,Z6034,Z531,Z531⟩,⟨Z1411,(R (R Z7470 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2306 45),Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z900,Z6442,Z900,Z900⟩,Z1819,(R u113 Z2613 113)⟩,⟨⟨Z290,(R (R Z5013 u39 39) u103 103),Z290,Z290⟩,⟨Z1095,(R (R Z6938 u16 16) u80 80),Z1095,Z1095⟩,Z1954,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5534 u32 32) u39 39) u96 96) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z7315,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2188,Z3351⟩,⟨⟨Z557,Z6106,Z557,Z557⟩,⟨(R u29 Z1470 29),Z7502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u48 (R u45 Z2333 45) 48),Z3642⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4803,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z934 u81 81),Z6542,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1835,(R u113 Z2719 113)⟩,⟨⟨(R Z322 u39 39),(R (R Z5130 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1142,(R (R Z7053 u16 16) u80 80),Z1142,Z1142⟩,Z2030,(R u63 Z3012 63)⟩,⟨⟨Z486,(R (R (R (R Z5655 u32 32) u39 39) u96 96) u103 103),Z486,Z486⟩,⟨Z1341,(R (R Z7413 u16 16) u80 80),Z1341,Z1341⟩,Z2230,Z3422⟩,⟨⟨Z585,Z6186,Z585,Z585⟩,⟨(R u29 Z1508 29),Z7525,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3761,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z595,Z6218,Z595,Z595⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7534,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2506 113)⟩,⟨⟨Z174,Z4817,Z174,Z174⟩,⟨(R u84 Z967 84),Z6570,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1846,(R u56 Z2750 56)⟩,⟨⟨Z331,(R (R Z5141 u32 32) u96 96),Z331,Z331⟩,⟨Z1147,(R (R Z7072 u16 16) u80 80),Z1147,Z1147⟩,(R u48 Z2045 48),(R u124 Z3029 124)⟩,⟨⟨Z495,(R (R (R (R Z5709 u32 32) u39 39) u96 96) u103 103),Z495,Z495⟩,⟨Z1349,(R (R Z7418 u16 16) u80 80),Z1349,Z1349⟩,Z2238,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1732,Z7660,Z1732,Z1732⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z4860 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1024 84),Z6666,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1862,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z363,(R (R (R (R Z5260 u32 32) u39 39) u96 96) u103 103),Z363,Z363⟩,⟨Z1181,Z7092,Z1181,Z1181⟩,(R u109 Z2128 109),(R u124 Z3092 124)⟩,⟨⟨Z511,Z5978,Z511,Z511⟩,⟨Z1376,(R (R Z7453 u16 16) u80 80),Z1376,Z1376⟩,(R u124 Z2276 124),Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z724,Z6378,Z724,Z724⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2586 49)⟩,⟨⟨Z275,Z4981,Z275,Z275⟩,⟨(R u84 Z1040 84),Z6821,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1924,(R u113 Z2921 113)⟩,⟨⟨Z398,(R (R (R (R Z5456 u32 32) u39 39) u96 96) u103 103),Z398,Z398⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z7298 u16 16) u80 80),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,Z2175,Z3319⟩,⟨⟨Z542,Z6054,Z542,Z542⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R Z7484 u16 16) u80 80),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,(R u109 Z2317 109),Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4757 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z6466,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1824,Z2628⟩,⟨⟨Z295,(R (R Z5030 u39 39) u103 103),Z295,Z295⟩,⟨Z1114,Z6949,Z1114,Z1114⟩,Z1963,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z455,(R (R Z5598 u32 32) u96 96),Z455,Z455⟩,⟨Z1309,(R (R Z7399 u16 16) u80 80),Z1309,Z1309⟩,Z2199,Z3373⟩,⟨⟨Z563,Z6126,Z563,Z563⟩,⟨(R u93 Z1487 93),Z7509,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 (R u109 Z2361 109) 126),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z607,Z6246,Z607,Z607⟩,⟨(R u29 Z1565 29),Z7547,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113)⟩,⟨⟨Z178,(R (R Z4827 u32 32) u96 96),Z178,Z178⟩,⟨(R u84 Z972 84),Z6590,(R u84 Z972 84),(R u84 Z972 84)⟩,Z1850,(R u126 Z2777 126)⟩,⟨⟨Z347,(R (R Z5157 u39 39) u103 103),Z347,Z347⟩,⟨Z1155,(R (R Z7076 u16 16) u80 80),Z1155,Z1155⟩,Z2069,(R Z3051 u127 127)⟩,⟨⟨Z499,(R (R Z5718 u32 32) u96 96),Z499,Z499⟩,⟨Z1355,(R (R Z7425 u16 16) u80 80),Z1355,Z1355⟩,Z2242,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z671,(R (R Z6322 u16 16) u80 80),Z671,Z671⟩,⟨Z1749,Z7664,Z1749,Z1749⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4877 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1028 84),Z6719,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1866,(R u56 Z2846 56)⟩,⟨⟨Z372,Z5278,Z372,Z372⟩,⟨Z1192,(R (R Z7194 u16 16) u80 80),Z1192,Z1192⟩,Z2150,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z518,Z5998,Z518,Z518⟩,⟨Z1394,(R (R Z7457 u16 16) u80 80),Z1394,Z1394⟩,Z2283,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z768,Z6410,Z768,Z768⟩,Z1800,(R u49 Z2590 49)⟩,⟨⟨Z282,Z4993,Z282,Z282⟩,⟨(R u93 Z1070 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1937,Z2946⟩,⟨⟨(R Z403 u80 80),Z5466,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u84 Z1239 84),Z7307,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2180,Z3325⟩,⟨⟨Z546,Z6070,Z546,Z546⟩,⟨(R u84 Z1447 84),Z7491,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2322 109),Z3596⟩⟩,⟨⟨⟨Z141,Z4769,Z141,Z141⟩,⟨(R u84 Z921 84),Z6494,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1828,(R u124 Z2668 124)⟩,⟨⟨Z299,Z5088,Z299,Z299⟩,⟨Z1121,Z6953,Z1121,Z1121⟩,Z1969,(R u124 Z2988 124)⟩,⟨⟨Z471,(R (R Z5602 u32 32) u96 96),Z471,Z471⟩,⟨Z1322,(R (R Z7403 u16 16) u80 80),Z1322,Z1322⟩,(R Z2214 u47 47),Z3384⟩,⟨⟨Z568,Z6142,Z568,Z568⟩,⟨(R u93 Z1493 93),Z7515,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u126 (R u109 Z2365 109) 126),Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R Z614 u80 80),Z6266,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7553,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2523 49)⟩,⟨⟨Z182,Z4840,Z182,Z182⟩,⟨(R u84 Z1016 84),Z6614,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1854,Z2787⟩,⟨⟨(R Z351 u103 103),Z5208,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1167,Z7082,Z1167,Z1167⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z503,(R (R Z5753 u39 39) u103 103),Z503,Z503⟩,⟨Z1359,(R (R Z7432 u16 16) u80 80),Z1359,Z1359⟩,Z2251,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z696,(R (R Z6341 u16 16) u80 80),Z696,Z696⟩,⟨Z1756,Z7770,Z1756,Z1756⟩,(R u113 Z2556 113)⟩,⟨⟨Z255,Z4912,Z255,Z255⟩,⟨(R u84 Z1032 84),Z6736,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1870,(R u56 Z2853 56)⟩,⟨⟨Z382,Z5433,Z382,Z382⟩,⟨Z1197,Z7203,Z1197,Z1197⟩,Z2157,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z524,Z6018,Z524,Z524⟩,⟨Z1408,(R (R Z7465 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2298 45),Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z774 u80 80),Z6426,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1815 u97 97),(R u113 Z2604 113)⟩,⟨⟨Z287,(R (R (R (R Z5004 u32 32) u39 39) u96 96) u103 103),Z287,Z287⟩,⟨(R u93 Z1083 93),Z6903,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1948,(R Z2971 u62 62)⟩,⟨⟨(R u1 Z408 1),Z5522,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z7311,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2185,Z3335⟩,⟨⟨Z551,Z6090,Z551,Z551⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7496,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,Z2329,Z3633⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4775,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z926,Z6518,Z926,Z926⟩,Z1832,(R u113 Z2708 113)⟩,⟨⟨Z308,Z5093,Z308,Z308⟩,⟨Z1137,Z6957,Z1137,Z1137⟩,Z1974,Z2992⟩,⟨⟨Z477,(R (R Z5626 u39 39) u103 103),Z477,Z477⟩,⟨Z1328,(R (R Z7408 u16 16) u80 80),Z1328,Z1328⟩,Z2223,Z3399⟩,⟨⟨Z579,(R (R Z6174 u16 16) u80 80),Z579,Z579⟩,⟨Z1500,Z7520,Z1500,Z1500⟩,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z618,Z6286,Z618,Z618⟩,⟨Z1712,Z7559,Z1712,Z1712⟩,(R u49 Z2528 49)⟩,⟨⟨(R u84 Z186 84),(R (R Z4850 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),Z6638,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1858,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z356,(R (R Z5236 u32 32) u96 96),Z356,Z356⟩,⟨Z1177,Z7086,Z1177,Z1177⟩,(R u109 Z2115 109),(R u124 Z3087 124)⟩,⟨⟨Z507,Z5958,Z507,Z507⟩,⟨Z1368,(R (R Z7444 u16 16) u80 80),Z1368,Z1368⟩,(R Z2266 u60 60),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z719 u80 80),Z6358,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1762 u97 97),(R u49 Z2576 49)⟩,⟨⟨Z264,(R (R Z4955 u32 32) u96 96),Z264,Z264⟩,⟨(R u84 Z1036 84),(R (R Z6784 u16 16) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R (R Z1894 u33 33) u39 39),(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z389,(R (R Z5446 u39 39) u103 103),Z389,Z389⟩,⟨Z1201,Z7213,Z1201,Z1201⟩,Z2166,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z533,Z6038,Z533,Z533⟩,⟨Z1412,(R (R Z7471 u16 16) u80 80),Z1412,Z1412⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4744,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,Z6450,Z901,Z901⟩,Z1820,(R u113 Z2614 113)⟩,⟨⟨Z291,Z5014,Z291,Z291⟩,⟨Z1102,(R (R Z6944 u16 16) u80 80),Z1102,Z1102⟩,Z1956,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5535 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z7317,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2189,Z3352⟩,⟨⟨Z559,(R (R Z6110 u16 16) u80 80),Z559,Z559⟩,⟨(R (R u29 Z1483 29) u61 61),Z7503,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2334 45),Z3644⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4804,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z936,Z6546,Z936,Z936⟩,Z1836,(R u113 Z2720 113)⟩,⟨⟨(R Z323 u39 39),Z5131,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1143,Z7054,Z1143,Z1143⟩,(R u48 Z2041 48),(R u63 Z3016 63)⟩,⟨⟨Z488,(R (R Z5656 u32 32) u96 96),Z488,Z488⟩,⟨Z1343,(R (R Z7414 u16 16) u80 80),Z1343,Z1343⟩,Z2232,Z3427⟩,⟨⟨(R Z587 u16 16),Z6194,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1531 93),Z7528,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2490 49),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25049 ok25049)
