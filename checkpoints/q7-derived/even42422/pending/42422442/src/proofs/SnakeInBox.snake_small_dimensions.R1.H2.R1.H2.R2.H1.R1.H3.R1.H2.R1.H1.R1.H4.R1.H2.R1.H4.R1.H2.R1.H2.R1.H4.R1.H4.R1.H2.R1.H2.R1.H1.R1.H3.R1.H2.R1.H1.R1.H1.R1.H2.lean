import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 127556637229126) (lf 57349)) (node (lf 1324114368627269638) (lf 131951865233436) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026937276696404100) (lf 8855256909476329340980) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449976939) (lf 1130504673351368752) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 8781442908838841073806) (lf 7896071241543333707806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 117660629778496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 1130538760359821392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 139650191573046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 679963) (lf 107762542403652) (lf 679963) (lf 679963)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410069) (lf 105563585773596) (lf 3825410069) (lf 3825410069)) (node (lf 8389107741) (lf 8265006130714777223212) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 936833944174329870) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 129753513033766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 1062963869859545168) (lf 4630618117)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 117659824472116) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 1130511270958104632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10537246859) (lf 5829873772398985314328) (lf 10537246859) (lf 10537246859)) (node (lf 12953460911) (lf 131951999451166) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898653896) (lf 9372081002112122585152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 1130533264412213352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190661) (lf 7527136356769936703512) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 139651399532616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1130531058946473992) (lf 1663131) (lf 1663131)) (node (lf 16510779624) (lf 130851414065166) (lf 16510779624) (lf 16510779624))) (node (node (lf 1286299) (lf 8855211860285916020764) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 8855392013067104190508) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 891797948303196180) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8781587024572645507120) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1099008060041363564) (lf 1105927)) (node (lf 130304007577771) (lf 7895981169550786134046) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 8855301946572114755638) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368016167116) (lf 13154607172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 86871619387416) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 7896161338824648720460) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 9298077831044803428376) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526425) (lf 131955757547606) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 828747552983023628) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672121417788) (lf 1071938083765469204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771350710796430) (lf 7822230220953321111580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 8855256906177794457646) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 16845553686) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 108863999754296) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 7527082316872943042590) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1130533262130511942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202701) (lf 112160387203096) (lf 14027202701) (lf 14027202701)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 130851011411976) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985488007) (lf 6346391615862070296604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1098963530625744908) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443547838) (lf 8707691955289546227748) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 7896071240443822080028) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1130504672680280102) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 891820486949388356) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 13288603718) (lf 1138821)) (node (lf 127005338427527) (lf 8855392004271011168284) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504451858438) (lf 7896071253637961613364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726059) (lf 1130512369932877872) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 9371810767442782191646) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7896161332227578953792) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186193) (lf 16846258284) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801155093) (lf 9297942723055982067736) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 116561118134336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643)) (node (lf 17114783927) (lf 9396289548) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 116558702215196) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 7527172396562072010796) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8707691961886615994416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 78582687194285503361908741) (lf 3457357) (lf 130857722298476) (lf 78582687194285503361908741)) (node (lf 1417261) (lf 1294366) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 12349300792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537246853) (lf 6641530511643681980440) (lf 10537246853) (lf 10537246853)) (node (lf 132504104607917) (lf 8855392005370522796062) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 9298077857433082495048) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 1108013062084804712) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108525670533) (lf 8265006119719660945432) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 131955086458956) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321741) (lf 1130537656016338952) (lf 6510321741) (lf 6510321741)) (node (lf 16510681272) (lf 8781442893991406600212) (lf 16510681272) (lf 16510681272))) (node (node (lf 1286173) (lf 7527055294175667142684) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 16845537300) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 134152230699056) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 6715398556030482104350) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 112162400469046) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 6715326495137909162008) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 8855401037858544992332) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 8781478916191355863048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 138554572243056) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 891797947766325260) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 8707691947592964833302) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140077751713934) (lf 9371756723147742019612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543153) (lf 105564793733166) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 792723704772952100) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 8781587028970692018232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 8855247890182446678046) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 9372026953419035902006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144046262788374702) (lf 1107994370387132486) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 936845489046913160) (lf 131951596797976) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9002857884217955877012) (lf 1474612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 139654889193596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 1044909888931430408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7895918115861830975622) (lf 7084261378811794538524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 1144037465621446814) (lf 85221547442188) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841377) (lf 114360215797796) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517413499013) (lf 9371810766343270563868) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115726917) (lf 7896161322331974303790) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1621357445551800420) (lf 1130512369261789222) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424565) (lf 129755526299716) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 127557308317776) (lf 1204363)) (node (lf 126456052375686) (lf 9298122869240100470812) (lf 126456052375686) (lf 126456052375686)) (node (lf 117661167575174) (lf 7527172400960118521908) (lf 117661167575174) (lf 117661167575174)) (node (lf 1941613) (lf 16845766704) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 7822338308443889827870) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 8855401031261475225664) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 16375513115) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 138551351017536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 6493992582353198022670) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84122707067016) (lf 139648446742556) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1130537656418992142) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 882802292578353200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 134156391448686) (lf 13221568645)) (node (lf 59926672416781) (lf 138549069316126) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 9371909858729212428340) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 1071957876786708536) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758603405) (lf 7526974227183351070744) (lf 13758603405) (lf 13758603405)) (node (lf 1466419) (lf 9298122870339612098590) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 138551887888456) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 1130538762373087342) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230220957885309074) (lf 7527172385566955733016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 1753174) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 698139315498287116) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 108861583835156) (lf 2072827) (lf 2072827))) (node (node (lf 846763051944411276) (lf 8855220867485170778140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 9076843016143592292400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 7822203200455068467230) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9298077847537477845046) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 1130538759554515012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9597722761) (lf 7822131139562495524888) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 9298239989218691383372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101521842143284) (lf 7674737322161552801800) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100615985504407) (lf 8855392002071987912728) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 7379481350381815316524) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 10403020812) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 129752439291926) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 4362330137) (lf 7822239228152575868956) (lf 4362330137) (lf 4362330137)) (node (lf 96718788228421268288241712) (lf 109962840309806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040927463) (lf 1130512369127571492) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 134152767569976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989884648439812) (lf 3375473) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957943850287122169870) (lf 7527091324072197799966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9371846814931498893376) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 13959651408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (node (lf 761939) (lf 9372081013107238862932) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 6789194529629104635916) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551422750854) (lf 7895918118056491204636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 8855256905078282829868) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 747682759824424974) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023611969) (lf 134151425392676) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 98967590576260) (lf 112160655638556) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747322053) (lf 9298122879135705120814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551784008) (lf 16845684774) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359031) (lf 8781695121958818873412) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 13959692368) (lf 1409359877)) (node (lf 3020251147) (lf 9372026939125384740892) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 7896125296833490157620) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 1130534360165761072) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 9371864810638310735902) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132506252353737) (lf 9298167925027583557696) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 1048603) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283283) (lf 7379517368183718068248) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 936833943771676680) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 8707655914397899292686) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 792718756500865044) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 891809491833110576) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 8781713156148537688168) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 7084324430306089467934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 7527136373262611120182) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 891820488761327684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 8264843990133075312664) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 9372080983420424912926) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 117661435084876) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 81372987424776) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 9371846792941266337816) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 2080894) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 747682759690207244) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 9933160468) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 7084369475098456277038) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 882790749182656534) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 1071953476928258096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 9371729702649489375262) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162635) (lf 131953610063926) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735783) (lf 13288824902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026924169) (lf 9297870665461944008728) (lf 14026924169) (lf 14026924169)) (node (lf 134702591025317) (lf 116559910174766) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 131955623329876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576213) (lf 8560226073697495678984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 9298239960631389061144) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 8855220876281263800364) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1062934733606715404) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186097745982) (lf 1062931984022339606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6509797401) (lf 7379562406379015110684) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304816) (lf 8855355985369596788782) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577847527) (lf 1071946881670430756) (lf 16577847527) (lf 16577847527)) (node (lf 3359023) (lf 1107986671993798712) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10268778631) (lf 3309941) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 9371765731446508404766) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 8855355995265201438784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202601) (lf 1071971070926241872) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 112162400469046) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 9298240000213807661152) (lf 778323) (lf 778323)) (node (lf 65428660084791) (lf 8707691942095406694412) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1677910025) (lf 9371657643955939688476) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 7527136367765052981292) (lf 4094074909) (lf 4094074909)) (node (lf 15101313232) (lf 882790748645785614) (lf 15101313232) (lf 15101313232)) (node (lf 70926084087873) (lf 828753599491670054) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1026919682631049348) (lf 9371864809538799108124) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 9372080992216517935150) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 1071947981182058534) (lf 16175145189) (lf 16175145189)) (node (lf 3522871) (lf 1062957272789778500) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 129755660517446) (lf 90119)) (node (lf 1324114369164140550) (lf 138548935098396) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276964839556) (lf 7527136372163099492404) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315742795) (lf 882802294390292528) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803497552822404) (lf 3375485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651726) (lf 8265006123018195828766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 131954281152576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186217) (lf 15570526312) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944596496403) (lf 95667712540696) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 698134917183275016) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 114358605185036) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 109961632350236) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 1130517865209397262) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 130853024677926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 129757942218856) (lf 2483200005)) (node (lf 11745452171) (lf 100066161770526) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 131953475846196) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824868412175078228012) (lf 891813891691561016) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11610988683) (lf 85772107743256) (lf 11610988683) (lf 11610988683)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 112163608428616) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1071984265065775208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 1671244) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1130533257969762312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135256306679992) (lf 9530507278) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 9297933718055750565916) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 8855401020266358947884) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 1130512368053829652) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 127555160834096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1099009159552991342) (lf 1006706695)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 9298023804341949300790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298240007368016167084) (lf 16845930564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215997189164187654) (lf 6346391613663047041048) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339638579237) (lf 1409068) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 96766150443016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984211) (lf 9371864807339775852568) (lf 47832446984211) (lf 47832446984211)) (node (lf 864792845495992472) (lf 131956428636256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 1130504670935449612) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 8560081966206000955414) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 7896017197248293535772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9371810785588483047582) (lf 9297978763947629002798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 1044920335768289302) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 8781541992974418231352) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 98966650126366) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 9298122883533751631926) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788374758) (lf 1071965573368102982) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14027202697) (lf 1245208) (lf 14027202697) (lf 14027202697)) (node (lf 9002857885867424759972) (lf 105565196386356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 139652339056726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 134149546344456) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532423) (lf 6420178592157042720796) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 98967589650476) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130537656284774412) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 107763145932836) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29140078338053) (lf 8265006121918684200988) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734143692805) (lf 131953073193006) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 882796796832153638) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 114362363281476) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 8781695123058330501190) (lf 1204357)) (node (lf 100067236438150) (lf 9298113862040845713436) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023060679) (lf 8855301945472603127860) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 936845489918836784) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 7527172388865490616350) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 8855392024062220468288) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186161) (lf 15972810779) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46732801187861) (lf 9371729699350954491928) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 1130494775062216712) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 1044912087954685964) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 117658213859356) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 107763951239216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 134156257230956) (lf 9463472261)) (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 9371900851529957670964) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 16845832248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 6715317487938654404632) (lf 11610988677) (lf 11610988677)) (node (lf 16174686381) (lf 9298113863140357341214) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 9371864833728054919240) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 1130538761970434152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117110136348821) (lf 8855301930079440338968) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 138552156323916) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389402717) (lf 1130538755527983112) (lf 8389402717) (lf 8389402717)) (node (lf 16376463544) (lf 101165002326036) (lf 16376463544) (lf 16376463544))) (node (node (lf 1946329101) (lf 95667980976156) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 11812208688) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 7379481342685233922078) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 7822338321638029361206) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007367613317292) (lf 1071964473856475204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 7084261376612771282968) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 9298122895628379537484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 7674728314962298044424) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558540946620442) (lf 139654083887216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1130512367516958732) (lf 16980353181) (lf 16980353181)) (node (lf 1139548160517701820) (lf 8781478923887937257494) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080612377) (lf 7084369465202851627036) (lf 2080612377) (lf 2080612377)) (node (lf 70922862534705) (lf 7896071250339426730030) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986798663) (lf 828752501791981604) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 9297969747952281223198) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 9372080996614564446262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788341934) (lf 1130538759688732742) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 114361021612172) (lf 138548666662936) (lf 114361021612172) (lf 114361021612172)) (node (lf 9002857885867424645268) (lf 116560312827956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 9298122900026426048596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 1071931486695702536) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551489900690) (lf 7526983236581629083676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 7084369473998944649260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 137998105575436) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 127554355527716) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229502117) (lf 7527172387765978988572) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512800755716) (lf 8855392014166615818286) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960349040712) (lf 936839992360697894) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473717) (lf 130855037943876) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 80273610948740) (lf 3547567) (lf 129756331606096) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 9371909845535072895004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126457260597382) (lf 7822320306140008218676) (lf 126457260597382) (lf 126457260597382)) (node (lf 68727060930667) (lf 1044931880975925296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 7896125284738862252062) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432137) (lf 9298122889031309770816) (lf 14027432137) (lf 14027432137)) (node (lf 111225344864161882050265136) (lf 16375832692) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117108257235091) (lf 7896017195049270280216) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 139650862661696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1130511267736879112) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 91268994875406) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165338640532) (lf 6420241642551826022428) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091053) (lf 8855355984270085161004) (lf 16980091053) (lf 16980091053)) (node (lf 133056612319460) (lf 1130538755930636302) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 135255903092846) (lf 10000375941)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9372026952319524274228) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 1130534360702631992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 85772107743256) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 9298239987019668127816) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 1835104) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1130484879725854732) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 127553281785876) (lf 2089211) (lf 2089211))) (node (node (lf 990878240020267148) (lf 9297942725255005323292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 85222084313108) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1044931879163985968) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 7895990176750040891422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656552321162) (lf 9371864823832450269238) (lf 128656552321162) (lf 128656552321162)) (node (lf 13503521126143666995246) (lf 107762542444612) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11879440525) (lf 7895918115857467949080) (lf 11879440525) (lf 11879440525)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 108860778528776) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171548823) (lf 9371900836136794882072) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 16845471756) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634747998) (lf 130851950936086) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6509813785) (lf 7896026204447548293148) (lf 6509813785) (lf 6509813785)) (node (lf 869299194305118384) (lf 112161863598126) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 11007123492) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 12349079608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3408241) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 112163071557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084202605) (lf 16846028880) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1543675923) (lf 7379472332187444281368) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 9298239994716249522262) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 96766418878476) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 8264852999531353325596) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 9297978762848117375020) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 1130494775464869902) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525345) (lf 11006902308) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125356406571173) (lf 7822338307344378200092) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 9371909855430677545006) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 1044926383417786406) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 1044942874280263748) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 2483101701) (lf 3293509) (lf 8707908152260916215888) (lf 2483101701)) (node (lf 7181033515) (lf 9372080982320913285148) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 1130537658700693552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783085) (lf 116558836432926) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 9371954901322555981888) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107185) (lf 1269888) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1130517864806744072) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 8781442890692871716878) (lf 16577896633) (lf 16577896633))) (node (node (lf 237595) (lf 7379472334386467536924) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130500273425743892) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 114361021104176) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 1062977063999078504) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 7527046288075924013086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 1130512371275055172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552966797) (lf 8855139800492854706200) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 131955086458956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 82472499068936) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044108140563) (lf 112160387203096) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558125) (lf 8781695095570539806740) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1302559) (lf 7379508363183486566428) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7527091332868290822190) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 891797948437413910) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 6715425577628246376478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 138550679928886) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 16845946950) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202703) (lf 94568200896536) (lf 14027202703) (lf 14027202703)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 138552693194836) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 8781587002582412951560) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 9372026936926361485336) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 9297942734051098345516) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 1130533258238197772) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1071939183277096982) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092317) (lf 7527136358968959959068) (lf 6510092317) (lf 6510092317)) (node (lf 106115624272048) (lf 9298077843139431333934) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911047) (lf 90170356400164) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 7674737355146901635140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 9298077853035035983936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1130534362313244752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 8855211858086892765208) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1490998) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 9372026976508780085344) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 828739305840508940) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3825410071) (lf 94568469331996) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 105564659515436) (lf 8389107765) (lf 8389107765)) (node (lf 15101296848) (lf 1130511268139532302) (lf 15101296848) (lf 15101296848)) (node (lf 14167680482238421401664) (lf 107763280150566) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 7527091336166825705524) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241481) (lf 1130534359494672422) (lf 15638241481) (lf 15638241481)) (node (lf 3178809) (lf 1071964472044535876) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506491) (lf 130855172161606) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 139648446742556) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1130511270421233712) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 8855301933377975222302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 16846225512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004497941) (lf 7895990173451506008088) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 1130480481410842632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 129751768203276) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 112160655638556) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 9298023798844391161900) (lf 12953559213) (lf 12953559213)) (node (lf 1594336947366314084) (lf 10403037198) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3293443) (lf 11141120038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 130857453863016) (lf 4630683653)) (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 138550545711156) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 1130512370469748792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472331) (lf 6346382606463792283672) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 139648580960286) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 7822338331533634011208) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 1130534363923857512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136316053) (lf 7822284261949826400280) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 116561923440716) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1071941932593037320) (lf 1810525) (lf 1810525)) (node (lf 16510779576) (lf 1044913187466313742) (lf 16510779576) (lf 16510779576))) (node (node (lf 1269907) (lf 9371720694350722990108) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9298122878036193493036) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 936833944576983060) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 129754184122416) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 9297933719155262193694) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 9371810780636921724982) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855504637150434525356) (lf 1044942876092203076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 6420178589958019465240) (lf 10671480971) (lf 10671480971)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9298113888429124780108) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 8781442887394336833544) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 138553498501216) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 882790748511567884) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703836) (lf 8707655918795945803798) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581552459926) (lf 8855247889082935050268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 9371765740242601426990) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 891813889879621688) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 7822230222052832739358) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 9371909859828724056118) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372026984762366017710) (lf 1130534361642156102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96766553849992) (lf 116558433779736) (lf 96766553849992) (lf 96766553849992)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 138554572243056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 9127854088) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 6641539521041959993372) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 8855247897879028072492) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1107970729880502284) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 8781532974780047196196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1315106069726666756) (lf 8855301932278463594524) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 55531042086981) (lf 138550143057966) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1044943973791891526) (lf 1138823)) (node (lf 126456052433063) (lf 9371900838335818137628) (lf 126456052433063) (lf 126456052433063)) (node (lf 118210990497927) (lf 9298023803242437673012) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 1130517867491098672) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 109961766567966) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 9298113881832055013440) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 15973179502) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801122309) (lf 7084360455804573614104) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 1130500272620437512) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 8781713105571002810380) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 131951865233436) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 112161729380396) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1071941932995690510) (lf 1925351) (lf 1925351)) (node (lf 3457285) (lf 8560172052492199690288) (lf 3457285) (lf 3457285)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 135255768875116) (lf 10000343173)) (node (lf 26941055082509) (lf 117658348077086) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 8855401024664405458996) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 7084252369413516525592) (lf 13758472325) (lf 13758472325)) (node (lf 16174817457) (lf 9371900839435329765406) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 1130534364192292972) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6641530511650192507012) (lf 9298023787849274884120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937314840) (lf 139651667968076) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321693) (lf 137997837139976) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 107762072190996) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 7822203199355556839452) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 8707908134668730171440) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 7527055295275178770462) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 7896125297933001785398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 7526983234382605828120) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 9371909871923351961676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781667380) (lf 107761266884616) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 139654889193596) (lf 1564861) (lf 1564861)) (node (lf 9298167940976408625308) (lf 936833944040112140) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 828744803398647830) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362330141) (lf 7527091322972686172188) (lf 4362330141) (lf 4362330141)) (node (lf 8657575993) (lf 9298023799943902789678) (lf 8657575993) (lf 8657575993)) (node (lf 7986798631) (lf 882795697320525860) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 129754720993336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049777679) (lf 9371756724247253647390) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 109964048269376) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 138001997889606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114361021612168) (lf 139648178307096) (lf 114361021612168) (lf 114361021612168)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9371909876321398472788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 6789140486433576091660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026202252887867526) (lf 86871887822876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 100067101294636) (lf 1548349) (lf 1548349)) (node (lf 8657838161) (lf 698139315632504846) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 129753378816036) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 125905692565637) (lf 109961632350236) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910847266820) (lf 9371900848231422787630) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506485) (lf 134153572876356) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 130855843250256) (lf 1089541)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 112162266251316) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68726792478797) (lf 1130531061630828592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 3408255) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369155862660497452) (lf 8855355976573503766558) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206733) (lf 9371909865326282195008) (lf 15101206733) (lf 15101206733)) (node (lf 111225898279995991998988336) (lf 16846323828) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 99516339626131) (lf 8855247886883911794712) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 891797947497889800) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 96766553096206) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101165338640520) (lf 6641602571436743295004) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091037) (lf 9298077842039919706156) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 15972958318) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 6641602572536254922782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 9372080995515052818484) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091597) (lf 1130537659237564472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 9298239963929923944478) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879364) (lf 9372026963314640552008) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 138005219115126) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 7822320290746845429784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 1966192) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369933) (lf 698140415009931276) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 129752305074196) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 9371729701549977747484) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 8855247898978539700270) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 738675561106538518) (lf 15906676901) (lf 15906676901)) (node (lf 3211553) (lf 8781713125362212110384) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 8855220868584682405918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 936857584546742342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026924173) (lf 8264852997332330070040) (lf 14026924173) (lf 14026924173)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 891787501600555016) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834823) (lf 8855401009271242670104) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 95669054717996) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1044920335097200652) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186634747966) (lf 10067378198) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6510092319) (lf 9297978754052024352796) (lf 6510092319) (lf 6510092319)) (node (lf 869299194305118384) (lf 7822338317239982850094) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863)) (node (lf 3506477) (lf 1044936277210497080) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989885655097350) (lf 3482023) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 97318524510351) (lf 8855256897381701435422) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 7822338327135587500096) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946257) (lf 1130531063778312272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 9372026971011221946454) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 8560081960708442816524) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1677910037) (lf 8855148809891132719132) (lf 1677910037) (lf 1677910037)) (node (lf 8389140541) (lf 9371765739143089799212) (lf 8389140541) (lf 8389140541)) (node (lf 15101313244) (lf 792718756098211854) (lf 15101313244) (lf 15101313244)) (node (lf 70926889525313) (lf 1062939680603734052) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125355869642884) (lf 8855355975473992138780) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713432342661) (lf 9298239972726016966702) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 1130531060959739942) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473719) (lf 8781713136357328388164) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 9298077846437966217268) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 1130538758212337712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879702701) (lf 117658348077086) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 9298239982621621616704) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 1048699) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339658901) (lf 8855256894083166552088) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 10402988040) (lf 1728667) (lf 1728667)) (node (lf 16577798329) (lf 8781532962685419290638) (lf 16577798329) (lf 16577798329))) (node (node (lf 253979) (lf 7527046286976412385308) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 138550008840236) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 882790749048438804) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1071984263253835880) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 94568603549726) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 7822284278442500816950) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 936856485035114564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980775231620) (lf 9297861658262689251352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 138552156323916) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 8707538817509052563464) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 7822338305145354944536) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 138552693194836) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 792718755963994124) (lf 16980386013) (lf 16980386013)) (node (lf 70926889492541) (lf 8781713109969049321492) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080563215) (lf 7527082315773431414812) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 100067235512366) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 8781532985775163473976) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 7084360459103108497438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 139650191573046) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 1044943975603830854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879424137) (lf 105563317338136) (lf 11879424137) (lf 11879424137)) (node (lf 134702859460757) (lf 138550143057966) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 139652204838996) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 127552476479496) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 9372080980121890029592) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 9371729710346070769708) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1071941932861472780) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 6789194542823244169252) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6510092313) (lf 105563585773596) (lf 6510092313) (lf 6510092313)) (node (lf 106115490054320) (lf 9371864819434403758126) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911015) (lf 792724804284579878) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 108864805060676) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 7010555477762724118670) (lf 105563719991326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 9371864829330008408128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 1098992668690514000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 9371720692151699734552) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 131953610063926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778267) (lf 9372081019704308629600) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 107761535320076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 95667980976156) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8781532975879558823974) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 117658213859356) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284611965060) (lf 100067638165556) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175145161) (lf 1130537658029604902) (lf 16175145161) (lf 16175145161)) (node (lf 3211577) (lf 114362497499206) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 1106053) (lf 3522875) (lf 134153707094086) (lf 1106053)) (node (lf 127005875364007) (lf 7896161312436369653788) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229558448218118) (lf 7822284277342989189172) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15906726091) (lf 891809493645049904) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 9298023791147809767454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 139650862661696) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 15838961772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 8855220865286147522584) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 1572928) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 1130484879457419272) (lf 1827037) (lf 1827037)) (node (lf 17114783959) (lf 134149814779916) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122774184073) (lf 1277980) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 9371810775139363586092) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 16845488142) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 101166881374256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 15570305128) (lf 4630814725)) (node (lf 1053937981860438154) (lf 112160789856286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874309) (lf 139650057355316) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873101) (lf 1130517868027969592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049483) (lf 6420169582758764707864) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 7896161313535881281566) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 8855355999663247949896) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 1130537662458789992) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626117) (lf 7896071238244798824472) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 123158993305676) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1130534357481406472) (lf 6510321749) (lf 6510321749)) (node (lf 135256306679992) (lf 82473304375316) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269899) (lf 6715398554930970476572) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 10403086356) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 130853695766576) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 9371720695450234617886) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 109963377180726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368015970476) (lf 1130531062973005892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222795) (lf 6641539518842936737816) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 9371900864724097204300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329300533) (lf 101164197019656) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 117657945423896) (lf 47832446984199) (lf 47832446984199)) (node (lf 516139) (lf 139653010145376) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130511268005314572) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 8781442895090918227990) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459918) (lf 9297969746852769595420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575999) (lf 7527136368864564609070) (lf 8657575999) (lf 8657575999)) (node (lf 7449927751) (lf 747687708499165220) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 114361557975096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 7896017198347805163550) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 9298239977124063477814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080995317913796782) (lf 1130537660177088582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 114358739894408) (lf 117657945423896) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 139654083887216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 8781695088973470040072) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 6715326497336932417564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 9297969755648862617644) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 1130538755796418572) (lf 17114587295) (lf 17114587295)) (node (lf 70927023841393) (lf 108862657576996) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1315106070263537668) (lf 9298023790048298139676) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 46734412128261) (lf 139649654702126) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 891803996086911014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375413) (lf 127556503011396) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1071965571556163654) (lf 1204359)) (node (lf 126455515504774) (lf 8855401011470265925660) (lf 126455515504774) (lf 126455515504774)) (node (lf 126458200129735) (lf 9371810779537410097204) (lf 126458200129735) (lf 126458200129735)) (node (lf 9224444023324234301610) (lf 11812429872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 112160789856286) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884082760) (lf 9371900858127027437632) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084153393) (lf 16846274670) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 86321931657363) (lf 7379508360984463310872) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 131954281152576) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 1130504670667014152) (lf 1810587) (lf 1810587)) (node (lf 16577650871) (lf 1062926486464200716) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 138548935098396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 7896125292435443646508) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1130534357884059662) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 8781532981377116962864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 15838740588) (lf 11074084997)) (node (lf 59926672416805) (lf 131951999451166) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 9298122882434240004148) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091621) (lf 1130533261190987832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119757) (lf 7379400274593406222360) (lf 11611119757) (lf 11611119757)) (node (lf 1080969475564880044) (lf 8855401012569777553438) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1089988771796639890) (lf 131954818023496) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1085498367650955440) (lf 1130537662727225452) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7822122132367603810436) (lf 9371810764144247308312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 1736788) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 698136016963354636) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 8781532965983954173972) (lf 1040507) (lf 1040507))) (node (node (lf 121506572181645) (lf 7895990175650529263644) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 8781695110963702595632) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 95668115193886) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 8855355989767643299894) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 1130537660042870852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783713206178758790) (lf 86871619387416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 100067235512366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 8855446073854818779212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 882780302345797640) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301511) (lf 139648178307096) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130517865075179532) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 114359276273686) (lf 2089087) (lf 2089087))) (node (node (lf 6509813789) (lf 100066027552796) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 9371810776238875213870) (lf 8657575985) (lf 8657575985)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 130854232637496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188963496369373188) (lf 3342703) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169894) (lf 7084369466302363254814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 7822320312737077985344) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 13959913552) (lf 1974385) (lf 1974385))) (node (node (lf 114361021595784) (lf 6715389545532692463640) (lf 114361021595784) (lf 114361021595784)) (node (lf 31339772796951) (lf 131953475846196) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 9298239993616737894484) (lf 778333) (lf 778333)) (node (lf 134705544077493) (lf 90169349013516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551489900678) (lf 7822131141761518780444) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695248) (lf 738675560569667598) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023743041) (lf 130852890460196) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229436549) (lf 7822320292945868685340) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702276) (lf 8855401021365870575662) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621357445551800392) (lf 11141341222) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3522869) (lf 13154385988) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 134154378182736) (lf 872488965)) (node (lf 3154485291) (lf 9298239962830412316700) (lf 3154485291) (lf 3154485291)) (node (lf 126458200121478) (lf 7822338320538517733428) (lf 126458200121478) (lf 126458200121478)) (node (lf 68727060930637) (lf 1130533260654116912) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217674757) (lf 3441023) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369155863667154990) (lf 9298077834343338311710) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16174948557) (lf 8855446067257749012544) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 16846340214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 7084369463003828371480) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1638472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130512367248523272) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 8560081961807954444302) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101165338624136) (lf 6715389547731715719196) (lf 101165338624136) (lf 101165338624136)) (node (lf 9298023808193998979228) (lf 116559775957036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 8781541988576371720240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 16375611508) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 6715389548831227346974) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 7379562420672666271798) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 101165472677944) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093893) (lf 7895909108658213191704) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 9372026940224896368670) (lf 12148170899) (lf 12148170899)) (node (lf 12544200348022960848916) (lf 116561923440716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662547) (lf 76974940848136) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309060) (lf 9298059816646293913624) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 2064508) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 738675560435449868) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 130851816718356) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 6715425576528734748700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 9371756733043346669614) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1130500273559961622) (lf 16443547845) (lf 16443547845)) (node (lf 3326241) (lf 1062946277673500720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 117659958689846) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 1130517868967493702) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879440521) (lf 8855148807692109463576) (lf 11879440521) (lf 11879440521)) (node (lf 101716973625493) (lf 1425454) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 117661971955796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662517) (lf 114358336749576) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 9371909843336049639448) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 7895990184446622285868) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1130531059214909452) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 8781695096670051434518) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362313753) (lf 9371765730346996776988) (lf 4362313753) (lf 4362313753)) (node (lf 106115624304824) (lf 7896125293534955274286) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831)) (node (lf 3522861) (lf 1062950675720011832) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188989885655097348) (lf 3277173) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403519221927) (lf 9297978755151535980574) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 1130533262801600592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 9372081014206750490710) (lf 761883) (lf 761883)) (node (lf 69826975260727) (lf 101164465455116) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13745439023113) (lf 9297870667660967264284) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 7379562415175108132908) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 1130500273023090702) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889394241) (lf 96768163708966) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125356406513796) (lf 9298077833243826683932) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111478853765) (lf 9372026949020989390894) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 1130533259983028262) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 9003074065242245660740) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 2483134469) (lf 3162439) (lf 8781713142954398154832) (lf 2483134469)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 9371864822732938641460) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630630988) (lf 882806692436803640) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9887797121270128132100) (lf 3342721) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030849709) (lf 123155906297886) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 9372026958916594040896) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 2056320) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525703317) (lf 7379562404179991855128) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 16845438984) (lf 2056395) (lf 2056395)) (node (lf 16443580601) (lf 127552879132686) (lf 16443580601) (lf 16443580601))) (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 139649520484396) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1130511268542185492) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 8707800048277673082928) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 1071986462277091436) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 7822194193255813709854) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 7896071254737473241142) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 1130517868833275972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 9371648634557661675544) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849682) (lf 109962706092076) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 117112149942421) (lf 139651667968076) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 8781325793804024987656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 8855355973274968883224) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 139652204838996) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1130500272888872972) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 9003074038853966594068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572064459407374) (lf 98966515908636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 936833944711200790) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 882806690624864312) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 7379508364282998194206) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 7896161326730020814902) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 1130531063107223622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026907785) (lf 109961363914776) (lf 14026907785) (lf 14026907785)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 131955757547606) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549845) (lf 129751499767816) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782145171) (lf 86871887822876) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 7084360466799689891884) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130534357749841932) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678910) (lf 96768029491236) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297071879068287000) (lf 7822284264148849655836) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1613893) (lf 116559910174766) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1130500274633703462) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 8781541999571487998020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 7822284265248361283614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 116561118134336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202545) (lf 1130537660848177232) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 7084333434206809341976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 9372081028500401651824) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 8781532961585907662860) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 100066027552796) (lf 1677893641) (lf 1677893641)) (node (lf 8389107757) (lf 7896071249239915102252) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1130512367651176462) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075))) (node (node (lf 1324087980348203014) (lf 123155772080156) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1026932878649892996) (lf 7822239241346715402292) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461640) (lf 1130538757541249062) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 8560226107782356140102) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p30417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45de01b9176a2f71804310516186060daa411c2fb081245b48b08822a2f316a401b843122ef11dc1ff44db89b6148a13ac5c7080d090613a8241011a089a8bac159032945ce33188578dfe164a40dc6972219161644088570b091e1e3c3881a90db208c329884910d9447602385cd8b9a447203bc6050c8901d603a800100ed45c61858210a2df00741f6510d8c0a199a861c18921850cae1e4832a902f443440b516d8b9e080a867c5d7219d45ae1e58296a22b05f4179911500e945a61308200a2cf208c8b08200a2cb0f048b1c5670389092e42f85ec847f092c11f836aa2c321243e55159904645642f3515f8a2611e28aec01d07d5456e2c8866ca1ff43fc2f651599092217a87fd0f710b113ae1318200886710cc87f44e989d2144427550b180ce42c28abc4a509cd452617d91488813172c26a8408a2ab44c4024885f00e61e6e424879a8637015c041431986320d5c18d515384be19a28a8c2f5040644142f7514f8ec219b23d2c87b0f494536005800702cd452e0038168a29317140278202a28f018420942eb8e0e1c240b542e785d60d3c17351458a72450e2ae8572a12f019c84b514182a61594273513f823e15142654c0da27a30341bf8b5ea27b0dd41b7837116cd2d165a2913b8eee1dc45a64b45968a1dac5a3416f8a1a141c1dd876082d705bc007816aa2731c248665137806a07c289ac0f50259192e29c85728c8f192c2c48646a267222c3e9c8750fa51f5e40987d6a263170c2f6512f842e09c225fc5bb03f10c1e25f8522838f0d4c1a68561038d0c16183830506d544b61db8312a25703d40b4505584e21cbc82a48619012218287dc01f046607927d0c0f502653e7e35e82be9f3b3e7c7d086711f3941be159834b21f6220a2bdc1a320de148a2bcc57b0a0e15e2403c89d0696204c403512985fe449e44b87f390fa1fca892c5b7080615142629046836f06840db51238ac215ca890c4a70d7d447e10f8012903f012440f511d85ea080a88dc5cf080d21de029840890d721ac43b511986a60d9412951178bba164a88ac203222719ac3c9511183ca443e03887bb8f7644364408794a21721743f1c87b0fc544262f591078402441633588588fbf21fc3ef481f880e01c440f887f0f25440e25a9101911220d643e8834a09b1cb482650ff8062100287ec5930e6a1aec29150fb9126200287cc39d07a143de43f881ea1eb0bd457b46b78e6a1ada879c59b084e0faa35bc6b70a45008e163859d0046079a3fdc3290f8a21fc3fd46ed8dda1d22878c0f5025d43be2b383c10ec5415e1dc9056a1db15041f8847aa1d70ed4374c7330dfe1d8236cc6e90db2164a874c37f0c3a1d020e2c1a303891d2e39983b50abe1d842ec83890a7a1d2c67ec605026d11ae2af8c9888cf119c279846a99f7149c2b74cf98e62150c36f874c993714d430b904c99331ccc1da8762992f33e464d8c970ece326267cccfd19f61dac67c4cfd8ede1dd467e50e78a8e1d2a09bc7310e921d2c35a85b10b2504c6098800b026d439601785b907bb0b640fb43db87ba0d341ed478380760ff23c0c0050f061e02871c60b08a5429603290a4a1c31ccc37f87610a221afa86fd04b1095437614d907aa14b138485250db8b5a0fea86cc5af0bfd435e33e85bf0bdd43562ce81e4a1a7010410750d18bc6083a867c309042143361dd875e898312f42608522a1970af41b550c98dce1c9a863c4350baa1052862c03b02651ff685d87fca18703d40b647658e661d923ffc86b0ffd430601e801290f30874129486990fe21a23c3c78710f136366c78d8d0a4542fe2dd803d07fd42f6424881aa17722043dd50b9886a1f0e2ea84128f131e243e14091834e024285bd08907d942d62f1827ea167181433150b18bc6104a857c5e1042142b61c881b4a15704a408b8012a153044c0918012836b15140da50a78a821322852c5df082d428e2f18416a11f068484750a18bc6084a84fc38707b1427640c87a190f61e82846c38907b1219e0d0908c8fdf21ec43347918f221fba84dc7310e9542664408816a12f178c10850958002167c310909387d6219c43d8818907b224c41e50918f5221323e8c8870fa1210e41e88931105210642888428f171e2c42047f7908621443fb50878342421a847c549211b0e1c0db508b903621243e040bb8a9202ea843c54b210d1d7e399875ea113205c440885aa10f0e540db5085912221c630286428d2b21c434a50838fd221f44445081843a09fa83fc58f0b22198a448c5870b12198a438c891112621c2833c37d20cd41f68258882a0f70e141e950798676412283bc31d06be0a1a83ac21d04b141ce39883930c7e1d3282dc72d20b541761cd905c8f53221c3d45071a0ca0f42837c0fd038941b625184d8a0d7176c0328412a0d3186411c50678a6e18643a05065910a2032831c38d023a411a830c1b703660e34099505f84e20d2417f505d85660bfa82dc5370e7d41660928196a0af068c0a881c48cd721fc3e246698cd216343354855913a0f44408c79110211dfe3bf88550b0941563ac88990fb721d43ed47d991261f62829c0f5002541460d181c6a09f1294265504d8d2a1d044398885910e22123d9c8930f65412e4498890a0930e0c1e940bb834202ec1c881b68f1f1e3c3d741b58342047c0da5047834206d2822c44f08f1) (ReplayFast.packedGroup 6 0x10c3ca8793217619ac86a81e71092464410182b306ee099c13587cf90021f3c11c44d18b1e1342938c69d0bfd49be01a81f4a4db16e40f9526b8ba217fa929c5bb24a5491e01c9246a4d3159482846b98d720afa195c17306550b7e01c85b905be07da933c03707f949962ce922ea4c716ec01e8402a4c3022c871525f80e248863cd9220a4bb1f8c14a525b844e0daa92cc60d044d01ce00e8072a44716742df867d244648ba92bc5bf0bd9495600b804300e1494e01e8400a4a3005c2df867b249f2184038424b8f36092a926c26d2321492e21791bca49316b421d91bd806e46f2275c5c909d5491e2d782d703ed21162e488448b4b0b242d2524580ca1f0a921c4552483169c1f552338baa48ca2d2c5a503cd48fe2e3923d802e207a91dc44f0c1d48e62ea85fea46f0ad418b47fd8ffa0ca291ac07122260802919c435228d48c63cf848ea45f007c11681e4a2fb009416381e6809f013c8be50ff883a014487f510b8b7207da2f7c295221617ba916c50709cd48ae2c38412a4530e2c83a5227829a03fa912c5af03e9488e85d9204a443217c2f7521f8a2215ca90ec5bb03ed486e1c283d306b2096290cc5bb03e9485e12381f48873016c21c4483823a0e342a4904688fb11f42858482a2cf173c029826322cd485631c86aaa32b166c8ca916891ab09ec46a51c1a38245a2909c6d30b2509161b58089848a182404440c3809a09d413280c2a4230ad4170520f8bc2083a906c2bd2241482e1128592a41342242f7520781fe004a902c85b0bcd480e0de84d5153913162628402a403163432051ff8c1a02260448226a3fb115c28251fba112179a8fcc3b307b142762cf8085004208c404f909d07d547de28884c8a3eb117c87951f3a0fe1c5a8f8c53d0e8947be1a881b6a3db165c34285e6a3d70c0c0b651a5809e46922f8d19d0d2217c28f4c85921ee446a2f8c66b0be143fe2e184070b3643fa8f3c3c10ace41428f2c59b0bd9478e2cc85eca2d300848b451e18d2217ba2d1c5a307d9477e01891dd8b5a0ffa8edc387208d47661d981c0a3af0adc07f51d5890e2a528e9c2bb01fd47462be83eaa39f132428c847aa39b144c2b945f190b217be2f8857d0bdd472e2b081c2a393016c20851c78ace072283bc451012137466e78dd10a451f2e1db90768f0b1e143e551c58d2e17fa8e1cb1509162c728e0d089231142de8c4859b004a42da8cec04b233946462e28200a313166c2f5516988c243ca35ac72b0d6a1ca28b3d167223545562cc85f0a2a316cc1ff4cad8142004a499c93318da077465651058ac24142874c5d1216541a629f838d036d419e29f81b2a0c314ec2bb49298a22132a46ac5dd041d22e649488d5039a22e282ec8bb03b624aa64dc5e30829224e2e29150910f10948aa48818e5a326a43fc1a120c121f62e2910490f7165c8c848758b8a441a2e6c5c50b99214602387fa909f0dfc834484980864672423c6772311211602391689047014c41148398e5a43a2376c7310dd91d2e3a5846a8e871cb43a141ad833606b2417c32120b906fe0ce81be8eab1cbc3aa475b8e5e1d6a3abc72f0ead1d4e397875290271cb4833473f8e5a1cfa3a0c72d0e811d6639787588ff3204c3fc47b190261ec2415c851109d20a642888389013214441547b790121eda3cec8090f391e164248784805321d4014482790ea20a23f4c87d0fd11df6443877c8697221c1a54803910e209a282c8930a091fc644987f08f3f21ec417478d91021e7a002c87f0009141642285048efb211c282434b90060d2a014c78d005100163be80048f0b1e14002517f834245fa8dfc5db081d09d60268274a2db014c8b651218e6a448287dc5a121f5446e029911aa1cf1cc487350dd8762437286cc5d721b103fe0d280fe8d7f1cd435f475d8e661d723b0c7330ec11d8e3998762836306840d841b3834206ca0dcc1a10371183e39b860e8e931cc43a447478e621d1a3a2c7310e89070e0d181c28393068c0e441c1834607023a6c7310e99416e1c0905a8623018c18844e18bbe1382867c063219d43be39990eea143019c85050738a8e41ca8dec47307fd46ee1af8359062946e607a91b5225546de0a48012a36b031400950af8b8a42bc101425d85a60daa12bc25706a209728d9c70f0e4d46c633885e6a35f016c8d6c5db082545de3028640900b16cc8bb47af8f5e0d2c4288804a357142427151a98bba0842883d0d704c6441a882c2630cfa44222e6c5cd215f44142f64311862242ba8d3c687161d0c2e18588338bc20832261c88710650c1e2618306a34b17148be42418c1209028d1c5c3080d46862ed8416a33f0c2484b519d8b8a45a28cdc08b0a4546660308416a32f166c2df867d0bd545c62f09170a32b422489848618f3a21842f5519390c21e728c8c6870bd5136e26f84daa31f175420c841289c301942708414a31b17548c5c05b0825219644088648d9f168c25986ce8ff70bd43fd85cc8f4721fc3d151898462167c232917a8f8b1f1414a486f8022033a3e6c6530f9a202443751878462119404f4801912620041a551858baa103a8c1c3b507b146062d486050d2e1912268c5910ccd10e62ea843908250c663878318899b133428484d090431c3c27447a5880e030e06187a5104145fe2a281b28fbf162433347c58fbe1f128bec2f30405)) (q (ReplayFast.packedGroup 6 0x1094927539ba32601c23e6c7cd1a5f4ea407247cd86a60d9412c939f0f9a4e6c6ac93ad1a6e168401886770c0200540f287bd0fde1f8c31093a301b24ebc69753ad8a1e14849cf803109020d4c1b282590f9a4e6c33b86011ab24eb42d090fb0f7a1fbc3f188470c424e8c9d780d91af14ebe1328294a75b00c49288dcca73735649cd539d80624e729cdcd5d0a420684287897b273636c401d939d89024944725539b835635723e6d39f06a60d9412c8521034a068428781a7218200e424087cd1c9635746d884650462375e0d5899c8f9b143c29081a7034a4304240939f005e0d4c1b282590c0219dc6eb8d451a06167c3e68d39041e16f42eb939b1aa9375e1188dd724a311945c64dd7846219dc6888dd71bc6083c2f185d71c72391402484250b2e494455f8ac7093a38f26ebc26315751f3613185c9008e1f341004d599bae4e746ac4dd7845a08c46eb53aba75609941308df8a757148428b850f0a3a35c41318d8ca753069c0d180cea74f069c0d180cf04be48d29d2d11300e14e8e9d1846308be35129d1cd4d08ca38f2125c0490b86166c1258070a74342ec42d85e8a73f06940d38012a73b08bc69b539b834e06948608d45005e00e46818d31085642dc2f584b310be35843cd85b900ea060c0f98d408ddb150c1c786eca73304ac08f834283e70b640f946278c4e18c42c95083872a152c841909b0da61baa9cbc7370c16148a9cac545011e021c2918355036d4e4e843803326cd058e0ae816300251df62a9872f033614b43be46eb8c5e18942c946db8db61bac2c94165877215940b281c4a72315442a98c94a71f0ee40a881c09fff15940a981c29fcb15940a981c488170ee40b081c0868b102c221423d8a32144c2734237847a0d1411b4ed99fca3b6420f8ffe80ef1a6403b538d8a8a1b7c841538b8b0e163432486aaa71314c4364874322024e1e25184b8a70b1d9c34a53678a964d9a9bcc37105164de29c1c54b21070e543a442cfa1060b3a99ac54b26694dae2a5936aa70313fc22b84b6a6ff1b0425c537d877e0a1638385630ec10a06142835905014dee08f917ea6a70e349a948398a524b6441c5379842e08e29bbc1ad0126039a9bac65d26dd4dce2328fbea6e3157c9b7c3bf0ec54db629f9062a6d704749b353698162421a9b3c395208d4d9605881b2a6c714f484d533b86824cea9b0c38921354d7e29f9308a6bb0e0c19d83d6a6b7017c1055359851a085c30d809904714c9e99388888ab70eb42ad8758a6af0ed41eb535587620a841e95353823a06c29a8c48b0d294d3e2da81f4a0f30ec483c47b186fa4aac36487b1111e4cda9a6c0e10af14d2e29a8740a5bf085c3e746bb8d7612ba93ec28d25bd1af635e927ca6930e0c1eb5347867a0f5a9a2c5b503e54d0e3848760a6830b140d6533f8a724ab227dc46909f615ba99ec10103614cee1c383d6a11f1f4c99c47ed8162423a3f3c3b105460f62280c2cd0fce1fb440088290a0212e283cc2a120f14ce610b828d04714cde30e85350e854cd61ca909aa66714d441c5331872a06d2997c6c9258d4cb632e9138a657040425b53298b6201da993c835097144b6102912ca64b18cc3148592a6470e843ab532186f61b2439f531fa53e136298ec64f11014c6e1549182a6330e4405781b1021e046c94d850b00f2004c88f92f501ae0242983c393260d418624a9060a62b02ac98a53178c9e1d6298ac0a300254c4e289847e880316cc2005311859a1e4441d530f87a241943a0530d872614f43a45127a24e1d5a985c12509954c262af8574a58f0dec963873ea60f14f496d530580be0a0a97ec39125f94c0e2af8572a60312a407f52ff893e15e297ec53f25354bee1a083d2a5eb02bc0d892f504b14be61da838525ef0d041eb424da10e152c126909aa5eb094c08d92f38b6a07da95ac38505364ad2978c4a509c94bbe0579086a5db02bc0d852eb8af24ba624f8b34a5cf14f495652e5a39a11fa971c12505c94b8602f8012a5bf193c34a52dd86820f6a3fac7db0fe94b6e31b909aa5b32234415856ea5af0b5c01c81f6a5ab18e405982588d2b1a543ac51f38bb247ca969c3af066e0f4a968c56120ad4b3e89982348eb71cbc37e82b30eb54b361d7833707ad4b2e1c492b6a54f0ef495352c98bbe103a963d08305994b161af8254a5870d6412a52c18256411a95fc61d142d4af619e83daa5771b843a452a181324a8295cc6df0e911d6e403875aa56f0a8495ac3b107b14ace29f91daa5631bf43ab52af85662002956c55d0ae94a861f092ab2542119a955c3770a5e0264954c10b03594a9e0669104a54b14e42ba52a3819a0a0a935c89124d54a8641387aca53f210444d529d8bbe462a94dc0af036d4a6612982210c814a5e26584c7209300ec8a8432f875e0cbc8245295807207c2949c33707b54a46521809912e94a3e2d781f2a51b14fc433528b8a7e06da944c06508214a1e2d3922ea257061c89552858b5e4a0e01781f48ffb169416487fca503010c03747bb830645f43dd8074835f00cc09a81a1035e148a829c05d20a549fe2e78200a21f443c917527d81ee0afa93dd25906d521be02e886f02e149e600d910f24c949de2e2859d0d2217aa93ac55f0ec149ce03091ac8b4712cc2d148d580be2352135c5c50bd9099e0198cad0269080e2ce801b0b8a) (ReplayFast.packedGroup 6 0x181434c851706b62e4404a86050d320d4c1b282530b6a1c462e89172849702541b281a506a6069c1258711142a3424860825316cd342620c91ad0f3a345420e8d10942b347450a824a9a07340c215842d1c79340e68c84271a2128562168e6e8e23092c20c8e0f142a340c2128d51199e3a34388867d1ba636141169265273a4eba667c5210a2e143c28e8dd1199e398a681ca151c1e340c6928d09199f19f42df859d2742499250ac24b1a3a069c0d290c10f3b10ac720471186ca0d6c0d381a3019e42d48a342978342068c14a8297199e08a404c929103aa2852125c24b1a3a383c6d581a7034a430400980391b4e368474691971c81092e04a879d1b56092c30285b50a2e0d6c72c85db0b26105c33187110ec1092e6d581a7034a43047208d1d1aa2005c1254b678b662d9a6d5ce0f1a3a35446ea8dd293d7170c40f479d9a3a383c6d58d510bca14840d281a10a1e14740d38e6f1baa374c86080131c8211ec226803922d211842648da7103a27ac65281070f3a01d26ead2792446011c0218e8d1bde35646c24db3a73646226d5c0950d3219bc7078d1d034a069c6a88e8d0b7e488c6e990c10026390401c91891b4e368642f879b1b1305fc03a4ccf8342068c4fa8a95039e333a655c05310f9030e04280c28f4b01343d24b918ec2198a5c4c03b22692d9e238807696cb06940d08039025d2d863029116932b16cc3f24861a2e2139c20b45c18b8217b23f2c47107fd1f863a88caa8f9b163432447c78bae17fa174c6a10bfd07ce32386df099505de33885e8812b025470741038b7207ca04ac0951d0d01be022817700dd02569cf835306ca096404a850f006200b429084811aa208c417484650206369a174c0311c81025604a8d1c84f7021404f42138356267a081c1a11bad02566a887cd273e00541a9836504b2025421882130092040c1748d892752097c13d8df30b9e08049d387c7083e42ec72290fb007a3752174c0490d0e165c21285c3249d040e0248231002a021417487e11c8a00f401d8dd51b5643ec3dc87bd0f8200143d0879b0136040c03747e1883e1f92174c6870b2e10942e1886124a9084e00a82e90462397434389950f2a1f1c3f0829504be2d8401d8da1275235f48ce92811bce05dc0c185dd042636ec1848e2296c3148428784811c7211942158b93093a2e224cac5970a42069428b850f0a3a069c84c90bb21f637448608e3908ca10ac1f542e9846214840d0850f034e068c2ed8413083210bc240899516c2033c13d849b05d211944ce8a3b039e2e42174ce4505d2378a5b0c2311af236242328687093a2e4a4cac7e51c8a1a1c9109254886301ac07742e9808e17149d3409584621f349cf801506a60d9412c85210342143c1b0909503c2168491787b90f821e6c5b28b6708fe10c4024910f00de107c2118e3d1cfa00ec1748da5059626545b0809502060012218c06b002a10c420c80e924e63962218c5a1245e1f043cd87bd0f4208c488792550006027c23193a31b023954218927296cf42543e6939f0d3a143c1a98b650e9a08c41b282591d263a6c345873b17512d962d0922f0f7a1e84118801506a60d9412c835b16ca027c001910f1b661a7438f83d51c522d9c74d4db3883201ac074927319f339642118e6e96cb168400a835306ca0964231918700762d9420c843b0862443c0248e5496cb118c1188e6f08aa436c1a9851706b61a7438f86e70e3233e41ea876116ca36cc71b868b17522e0c3b58baa9b672d9c1638db2a30f1194118835306b64e8c34e871f07aa394c70f8b678d160f2c5c14b6596ca185c5b3509d902e01c284ac2310f9a0d4c1b282590a42143c84a8ddb0d162b1c34e847f1ed2118c560509584621f341a9836504b214840d2850f034e43042d78481212a42740f9874d15822b249d186170d3a2b1a84ec23124a2387a84ac23106a60d6c18f8ac108ca0f5472983cb157935660d381a304f6033a3f2c46521391f361b287cd04be4e7c1a982590fca005484a8677230e340c018802f1a8a356469b859f052a07949ced0bb0fc1461e33b8231052a1f8443290bb108e43ec8c3803d006234228c3cd11005e373284ac5210a1e3574692823127391f961b2835b0f9a09fc141825f273e00543f28d59275a16840f287bd0fc60a5433b8e8c8fcb0d941ad87cd04fe0a0c9cf835304b214840d2850f034e43042408039034e0694860825f002a068c84a91870cee4ec49d98231052a1f843f288650f36211c0378d9d02e605dc0c18db91c3e4ed6184914ca767351420f93b4a76319dc03887970fc64eca8c3cd5d1c9608c49285095834e069486080032762425403a87950f2e1e343f193b71aba461c72553b78cee4ece14a82311aa142560228049034e069486081a302e64ecc84a8167276e0c246d081831c454ede0229095233e4edc0c18da6a12b19dc3008d35212a36e29dbc6770c02350470f90958462119484a53b3808a01246d88e631b8a060c8cf8e30a763012420c93b527664ec473153b588324ec46a453b38cee08c414a87e110ca211c71c93b18bc6451a9d6c0150a42145c287851d1ab234dc6ec8677275a0a543f087e510ca1e6c4238dcd007636546da807500de106402493b09b6b06940d18173030605dc6e58db50612059a9d8d1471ba14eb62de85e30bae373c6ea80490b2e))) (q (q (ReplayFast.packedGroup 6 0x17c4411824b1d0e06940d391111a6a115423b8dc31ade01c43ca8793213219ac6aa90f31bc6212400980611955370e12585f11a6a208c8888dc31ade01c26e1ce8708ee11543ca879b2132217c6aa90f324ee378a6b7c1a5034e358269ac8230be2092c0d281a1034e02f41148d3521aa1f043cd80711ac301040094d359d0e069c0d080bd04a244446e48dc70d22011c2e280710f261e6c335885f109246448c48d608be3208c1258e870342069c00a801d003634d4888869113d611dc05e822904a2371c2f885ef1ac332ac12f8e7c93d7493c6e64823849601ac74389eb002a007400d8d6f090a208c0d081a7017a09446b08dcc9adf3a1c0d081a71a7202f41288dd29acb11546678d389ac3112c40249eb93d639626aac45508ea11dc70590f31c0534d60d081a71a69350611480bc9a7b09447b44d3988ea11dc71e4cab8342069c6bc8cab1add34d600a801d0036380c6e48cab88ee2d9e12880bc90472c5c23b844688631714023910684970254948805f1bde0254948805f08623a1c98288230496017402085c516ce005c69e8d491a6a34e46ae8cab222a16646a0871b1ac12d9e2e28095008201c43c9866b23222d9c131881f1c0d2d9e2e2881f1cc5092e04a80411c2635546f98ea3002e092a218d3051d0e10c4411cb6724aa4e6c72e4431a52210c47438605012a017402f93050082208c6b28d491bce36ec00b80710f2619ac8c8914904be47147344d65812a0104982929100be017474386050862208c6b28d39019647126b2c5c32479208e72e8d551be6370c00b85cf104601c4754879322e6471269ccd551a6a34e46b28425104510c6743869908614e7609b851706b61d829cdc42d1caa106421592811c71376e22a8ccf8b360faa5b3d1191bb6495472e8d49085a10ac72a8e3916ce333a92ac4251d0509d66b782751bb135d621789948b931724275820104da35d2928cdf31bf2465c6f14dbf885e4a026a6c6050bb61a6433340059b0236fc6a68deb24a2005c04282610009494603a925524a14c1604a8061252301ac072528188e242fa061c0c31bb949e6199833f02d549961b2835b00be0a0c106524f806a493a8b8c36506b60c2c98291708f0f00f48e046cf8f0e1b3a4ffc1cb13fd49460bc8d34a49f16d412881f4a47f034406b8094a473072c4d55233805e4702917c6a30b521912911c3530a1e191c32285b10e9147162ec8666a38309249a7517384be45ca8c3c261037a287a8b9c66b040100160028792a2d710ac58b5113883e101a888c1a5034e019c00950d9888a2c5a868c5a7004e444285ac04700e10f7621391c083ff0f740fb82d7099505060d58986800b1e8c33581ff018205040025095a12a27744b681d11165425674d8a7d0396248a74dc1d7039a233a73ec0612751033e00380ce9cdf073c53d4e5393e239160e68a8e9b67165c2f54d039a0636cc71e4e379c1639e42758dea9c6314dc1c087409bb7384c2128e069baf019c868480f8fa6203a430c0670bc621826ead17109cd372e211923e8f8b098c3e284ea9b5717448e24d31839a25f246dc46504f51f962d485fe842716cc018843d0fc9025604a939f005e374c04a939f06a60d94017825311b600b47078213045a34c2109c35306ca02549cf802f04a6383c0d082131aa1236e0d081a3143a25ec0e5807d11b5084e11682129b4308b44bd4861a33e21826b4c109271135166e382611add34be1308ad686570d941ad832a9a4b173c40f4d0980e21e5484c8d089a331a042474d09959a0faa04ac09501dd2d966ec8e31248e36c2566c57d103d285636986be908b39042148e6e852f16a41b0851d0c0a164c38f871d0d7d092e038911309d507ce3698748812b092c7418d1d1c1e0a5c1b28a1506b60a0c04a85d727562b5a04acb651c1e0a5c1b28a1506b60a0c0d381a506a607cc12990c10f8e025435085a90342143c28e8d09041e4eac00981e900721324061804712fa2b340388ad90f26042c3358db1108a35b2061cd391bf2379c0618d709a1310d42ff4b65834e06941a9836503e6094c86080950d4216a420c92391a290a5e1a9836503e6094c04a86a1142a0d6c14b841921b20cae13f93a8852f48cc0d381a506a60d940f9825321821f1c50a8e0f06b64ea413f85d704220bb46848da10a3a143c2638e4100e21e643ff879521323a4c14b924716ca0cac7144d098bae08440d2851706b60d8428e81a30e3e1c6416f831709c6065c0b447c7802e00746a241f3942a02540f984930d4216a41b2835b1a5e1f1c13f41f3812a1a841a9850f0c8e07cc3a442978b46369a0f9c1a7034a02543508013002a191c0f98d1d142a383c1b2835b1a32106421a80e52752097c13f8d090e3e0a5c6924d378b8e207a14bc419093636ac3cb8d690fc634dc6ec8ddb0cfe0a5a6d5c0711b43012472c4d698f2e1f8c6d08d5d1ad219fc8b54da18f2e1f8c3ca90bb045a4a1c14a8e4b0cfe394a692cd411c46387c6e580490b4e443a68cc0950d4216a4322858d0bfd07ce35085a90a1e1474238843b209207cc1fd4d118506083a684c35306c2175c947939f04221b8401c833305c9285604a86050d3228546888d089a2b396420f8e409a2316a432185d106a6145c1ad850f0cc61d2438c87609a13092c7414a15849628547414b918ba2198a50ac5d1012a) (ReplayFast.packedGroup 6 0x383c13a8095008201c43ca90bb250e37443cc87ff0f261e8c33585a91afa03cc0428e630b9209946f380c10bae07dc0319265058236ec17683330f02388c09d8328834f3a1c0d081a708ea035405e8d7d04a2010c1018dce800b030c70780b91d0e06940d38005052e39541b0924f1b9e006c1958e630d02101c71c8d610405101e74381a50342069c23b8013017a010402f822900e235f43cb826524b90cae14b80c31d0e008c00285a90c0a1a5c195806b07be43621b0c0051d0e493c14b80c31bce011c707800501723a1c01185a91b9e006c03887930cd613ac73186050d2e080c195ce3908ee0caa101c01b00e21e5484c81a1034e43441019240852f02e40d281a7002600140118e8722f202e48888e0f06ca0d6c020806104fa0d84927829686c3175440d429786c20a5c71e8e37003a4e921b0c1a1034e3764725801b21a201c41148795017a426492142978342069c3408297045202f422a836109d648c43e443619b8e378c00d909d24810a5e3e28dc721a2378a002c3610172383c0618095000a0a5c0208e87004616a40358d49002e01c43c9866b01d2017c6f384eb1cc6181434b832b8ba20caa1b0c09500d60d82002c0411caa4444032806100090a5e22a809500d60a5c1b0c06101d10a5e04a80410186383c0118e871a921ba400b80710f2e1e7c68c8e628187030c00b8d510186006c14b8dd28657198c1068640852f493c7434275803600740d081a704961f1c6e6847516cd030e14b80c3009202e4743832b249e0d84038879321ee09d402480710f2a426474381a1034e207c20385c7045202f422a84772482392a1b0c1a5034e4b8214bc0c31d0e008c2d486050d2e0a5c320864308aa11dc114825106c201246848dcc852f008c14b8e8686c30124038879521762b340f242978ba21a5c14b420d8c0a0d4c287939c81873a1c01180b9018603ce2d485d10c0a164c34b83610a3a03cc35f86d70da607dc88c864281e716a42ce40c3809201c43cc87ff0f2643dc3358795012a383c05c8e87004616a429083650a2e0d6c287851d0e220a0c06185d700c6207c2be85c71aba36346e2910f010a09d43c081f701e608341608b6505da05f41944711812a017c19540c3880a030c9d5927e8657349419546e98b52181434b85d10b26198c28b835b0dd1167630286970e21092e21d8994840711546a040b99c1e001c011836506b6092c2eb80b904063442203c7950f2642ec87b84070afa171c0f28dd88407001c04a806b006e080c2ce80d521b11eee0ed81d511411e760e788ac8b3b001c04a80371a2902e6011824b0bae001c04a8e870b52181434b80b88497092c1018007012a3a1c01185a90f3a001c04a80371bc6379c20f8015065734dc6fc424b8406001c04a803700463a1c0fd80471a2a092c2ce832b27561eec3c9866b09d608042e78e628f770054038459d8d42001c04a85a90c0a1672125c007012a00dc1018d151d0e008c2d4806b049611146d5479d8c0a1a5c2cec5d1017302e414bc60506a6143c9ce86628497005402380710f2619ac87b84eb2236398a101c007012a008c74382030496175401b8e41006e21140238035002a3a1c03887950f26426433584eb052e0fac6e98e8d08aa43441149180852f00d4743857d0b4e08046ec825f0b520d4c28786050d2e19949ce80b98c8202e432142038046001c04a8035040637bc01b859d052e39046e98e290b4e1eea2f8c5a722f90a5e28e80070baa3a1c28b82968b3b001c04a80331b4d0a5e867829722e2139c851424b8baa1a8421a87e48407001c8c780239d0e092c0118419100a1e74741419988aa4742011ce8304963a1c0d081a7104617c40118015003a006c69c89eb017a212469e40238be2208c1258e871a6a06640118d6d222200dc72040238496208c69a8203222200dc01980351c06392c33e80228407092c41185f11a6a066474381a5034e080c86088491ed239e47058deb0b3a3562101ce031bc6340c023820300e121262d9924a8407380c9d58d6483333a1c69c8093033206840d380070082019c03080bd109209446ba8dcd00e234046f182031af134d62f8882304963a1c1b281a106b6069c1ef8d351aaa001c020806104fa212423a8d4d017a08a4128807121a237246a28d649093382c4248dea9aab34d42f8882304963a1c6aa8d6d9ade37ac0238d6c9adf0d941ad8d4d01aa09f26b6cd6f0b8a35b49d388499b024e944244d6d9d0e0d941ad8d6c9adf3a1c1b2835b1bba382c02385c51adb35349d3827c9aab34d42cd83df0be2092c7078d032756355402180711acb1e4c3cd866b10be46449284d559ae235546acc04710f9340e03580bf1aaa03542df867d1bd6011c6814d358496208c88880350066019c2cd85f11d0e34d46b28d991b2a36948cb84751b6218146ac86991ada010c8688229244535964119111049600cc01a859b1a6a019c2f8806b1d0e36243ca9099217635942d18d6f1ab203b47438dd31d2643542d8822900ed35be1b2835b1ade0a0c6eb4d6f817e35548cb80d51c15355629085170a1e14746c680d51cf134d6003885b10be426485d879b07da01d46d38d351b69008e0d18dcd1b3a167472585bf0bd6216c42f90bb0f36008c03a806f1c3e05cc9da8db89a6b04240f345f18be2092c01b848500d632ae2268b168be3)) (q (ReplayFast.packedGroup 6 0x490e1bd8d44a4833a1c310523f8a864ae291ec3b325f548c609f8474a44b092c911c5470c76487636e8744a427151c87387490c5618ec90952198baa164a90bc4a3096d482e36f87448f0b014c3c28b64895312a425382be84f30dac046c279011944a61d1864f0aae1d6a23ac3a70dfa44a43ca405fa71e054402f8474a3d7094c8e8c5b523a1477e15d836aa37716bc0fb427384e646ea8e8c02f03ed1c3e38781590632375c27451c78b5e095a8dbc53702164cba8d8c4a5228146a62e98716a32b00f490e51918dc6164a8c7c25904aa00d601a910aa2fb144c23d50f1807243c2368c38f1d1a0f5a366c38f268d15fe368857f0d99357632f8d5c8bbb1774331517986e208e28b9c007025d45c61c78f190e994526172803905c5446688c802f05c136062ec8d81002544b62d785ab05cd44ae1f890a68c8716c43214f5d80c60a02778cf891eba08cc778511985c242ec0fa5115a26608ea889c5b50c8544462c6864282c305840ad8012a21f441c031827c9ae31cd46b85107850646a413e50d98a8e43561c792ba9d1b3a349c1408d811a4962734c54b266a39a430290eea1a3151c873862b1cd1433e85d926f05c143061dd9342a1770b842dc82e49aa30ad46a850a38a6a185c3a14f1985c616d46c24f119e3208cc78850a1901211a2137c3ab0fb209ba134c3a320961fc41348800a0bf17f439542718756193c1384ed18a8211e202fc05f062d0c4e189920f062d3aa632c875e9d470bbc4004e938a3614342644e398ba238e2746c2db26cd3a1e3f7885c9cfb015402c827c9cf305548964e698afa43bc2ec81369cc70ecc1eb4d898c6e1aa236bc4ab0e021b5c6c44e5d883a3b42189c2b5062539661f08fee9cab071402e90509c970e2c09380b5036139064418e3da0961e520b3c05702cd38e62e9876480bf178402f4e37912a1e52714c4af0a45388e25793969c3f015c0b64e13850609f42ee821180b20842705cfa71f4619c47d24e078e1215f2701c5571a3137e641990a10416018c2744df38ace43bc2be81c520a219343798139017e417a6f7c6e1270513f627e87569bd70e3c6e447558c6e10d2134c2690ea9379e3738de3824a0b9a6eec5fd08953766384816f0e91374e30882389ba317442c94dcf8c72095a106d0ef0caa08326e6c35904b5372631a90e69b8f00dc2644dc58a121464240420f8a0e4c4a02fc05f041d370e39b822106d50be61c581eb0dca0b8a137c2f904dd36ee0a791b6846b186410b82349b731b941734db582924c02134c34904d20bf26d9c1e105c11eb63e987ac8923124490a4db18ace415a6d5c115024e004a6d3c81f0999369610882869b3b058c0e247df8b0e1f7a6ccc111002536562258471089136360e2857b02d9362615c86be8d9f1b3c2d14d8585c60b9401c81f49aab0adc0094d498a820fc46a484c68e2b1c546aa4d7584fe35d41414d8184460a1a6bed20b06d535e601a92249aeb017c1084d7185720daa6b7c037080535b6008816c9ad301641054d658afa471487742d185a20daa6b0c56707821d926aec6610b25355638985928f2f15143cb4d5187720daa6a6c035242d21161c688449a93146423c4d458c2e4d2a386c12509991b0e36185848e071c0c38685929a830e3482346578cae196c2c94d3d875649f269cc6b9263116763b7859c81d311040744d378b8a36ca69ac1a1272913ce27993809a3b10848ca4d1987564c5a2d3c3b30b4d34562a8906c81e716fc07945c18b321702688c049222534261bd8d689a070e2497b406f803201ba126c3930499340615592d499f3011c9264c9b81f647aa3cac3a70f2910d61c7843496cf009c9204b6580a649fa566c531264127ae1c493568b4700942d1499580ae44aa42bc37f266d21261c8929a908b151496044098a7a4c22028c0510811208e1d991048b8f19dc2e382650c02194a169c387036908061698200827716dc09d481f807a486240dc38926c5201621f91de8f93019c64d44bf807a12fa3e3c3b31fc91e8e2b085748f3342fc40282528f2f411c0db808721551e562ab92b08e23157c1dd87608dd31b9c26546b9815e4d4a34ac0b126f518fe32e90ee8b93354c6a8852285f3412c3ac875509fa0be440045a7854e0f622cec3a10c9e0a3c34a457d8ace0f043b045218a0e1444262c6e7261511d60a883b9062510d63708746880f0e241d992f686c309fc141808725c10cae1c592c505c50ca6383872485d315240db42978c7e439a13ac3bf0cba1d7a125c70510ad08361e0856721de1d8432c885684070f048e3420181ee1ae20d3c047232106662da824f03e904ee01d84c481e7165c8d840e98bae125c2ff40c380ae03d40c3816c8183198c38392c8817311c43204041930e00ae0e68a28800b001468e802b00aa48fa015c35b06ca00ac02c827d1c1e36146978dee80574e7c003802b0129008e01385a703c900167438023017200140208d15049633e2020c06b01820254030804101d1030600284191d0e20144228041800a106474380230baa16a41744005804600140208435162d010674380230172001413a824b0d42030c70785a91c72069c04a804100e21e543c990990cd6030402f8de709d6398c30285d10cc6199c106825f0c82066410040c18a2e030c28785210a3a3a1c01180b9000a092c71c81a71a92) (ReplayFast.packedGroup 6 0x1f043ff90bd16ce0f8c19645f18ece1dcc34943e382e63ce417893fb005a020c00787ed025d0bc620f817d201213847aa422b8bca174c38c871d0b1217ec2d785f90b5216b49fa82370b2a2d0c3c48b3b045640dc3648f3515dd08ae38c85a90b5a4fd42fc85e50ba61c742c485fb0b5e08dc58e93fd07c61154379876916960ed4384870715fa2d0411586c926922bba115c4a30aa214ac39685a90b5e16548158e911ee23f4439e85f10f7a1fbc40e84b91062141417886030456188240ec101058e44b457742f1907a34541788ea28be3128c2f881e7004612e4159822b106220f440082f11a291e269fe84550962150426385191da2120447282cb20563dc401383ef103a1e24011822f01c23ea2165c73b1eda0b2c7e648e59ee640dc7e982cb804e169484583ee846f08dc1654873931a0f5e0e78a2e859721cc1eb93fd11ca40bc7b990371fa618741648ac705962bba472cb1d1686121c3b48b4b076a239430e873b08ca2b1c80b8f07070a03841ea48e58942404a439c3d70c2e40bc8158f6d1f9a1d9c3b982c90d272d1c57683b5269119963b98b3287af2ca45938773205e3dcc81b8fd30c320b245608ae705970a9c195423791ca4fcc58b93f9046e2b9c5948b250d9240ac30c8ac1070a4ad497b8ad5076a2cb433287670c9e410a11bd3f90af212149f992dd051214d457983b508d64d7c1eb864d06da0e149ff8b3b15d62624562861701321a4c43987a90fa222140d682370596428a579d3f9167e0f84a008b4b15e6185c3648ff6967f2cec59f8aeb0c2e1d9c7eb8f7505924102a00c3e125d2185c3b38ff891cb239458e8b150c2e4fcc58c940116361c1c5908767205d500646f8d0915ca3cd61c193d107ad23969f98b2327fe2cec47286171f9a40bc3b3817b030a060459f8f5127f63cd4384870701ea387a9ffc3e127fb3fb47f7873b1fd14fee76f8ee50e763b8a9fcd3d126b94fce29c93f29593186c56453f58b521c649fa53f78a76457c2b853f5a7e22cda9f9c4c70a2215d29f8c3890e8d4ae61d992b8a4630acc91852e3856a0cc497153d38dc24f4a9f7c29107a1489690592250af94fb631a920aa7d70e246e453e986420f429f3c3bf0ebd48ee315923a900f1cbc10b88071a314c9e56686c9264d36261548d88a60b0e4c9824e63870e398a6dac1131b69169e29c87a286cb0e142d3400586ca0014308835304b14f9600d8f688eb70e9c3ad52f587224bd28dcc05d23714f8e1d38bb8a7c33c5446081d912bd046637383f70232132a9cdc3a1073a0e6c5e24f779d9a109c76e4f21a02e3fb42148ee29e2b073c0e988a29e273ddc7898f2104c63c527bbd39d27363dda9efc37f0e7d20860ac88209b4f04943738da71bcd4f762a9855514654f6e99989989bcf0cfc6f353d9801a001c05e42b782220ada9ebc5530aaa154455953d58bc6164a6b7c03707fd11de23b8d6ea78f0c4427153c5a78a3b349e38edc882b161c20a53d3871e1d329e8c357069a0b8a9e7c11d032d4f360238892a797152c3a643f3888e0fcc2c953c988563f8a6a8c1a31aa136ae6d59046a78b4f147f3841f20014f1e20e8ed2a78b10942158fdca78714a42938c74a78316d432442b7895a0ada9dfd33313650b9e85f83fb0f0616dc17353bd8b5616bc1715127a77a0ff2180c3a7224e0c024f9c52d0a52149c4f953bd871a049c01b81b0a7770cfc0cb53b9815a004a913c5b525050ade15b92268f9b161c3e641198232004a9dbcd61078213840e253b1a76207549dac1db12bd4ece295852d0a4e282a9d8c7bb144936660198d989cdf3ff480884251dad25a64b48e6f13b525a60ea81db12d51eee0e789808f3b1eec3ce87bb119607644b447bb83ba1eea3cec1d30f394eb62d983fa9adf16cc6b753ab805a36640415363a6c6289216ac37306e20dd44d142d185aa0b429d4c2b7022203fa9d3c48710714e96295852918f54e8e1c681a1274335541b5539f80b603b29cec26504c23e0a9cdc26d1f4d0ba605882e8a72b3bcc1198f5ea70f14ac294852719894e0628480fea6c7287c1458a1c9adb00346b653578a8a21228c8c00f000e04d236ac6d52321482e2a1920aa6534e0c9949334a5e7096401c92f2a697207c9a2913708f94d0e85481968db3150c36c8748a66f186c04c8236847f08fc8fc532f9a3241f46a25321a0fa1d0298cc2b3250d4c5e2a281b6a6270c3c1b5527b80220aec93d4e69872a39a2985c0b5023606c2954c3c11c0e0a140b6430f861e4aa211fc57d070e398c1e08567038a0c3472a91e721de068439992a906d6023411f81b1050a430a982c63d25f71b743a352258c564892954c0fb1f3d14ce1bc8533255135a61058d6900c6063a05bc549023602da42ac8550f294b861ba8321159a4b5683290f8a58b1b9c97152c1842e44a295cc5651b39093612691f8a4db49b49a28746a5630e2496944fd871248fa166c36f059902de05b81b284d3412c39784fd04d14abe1ba8740a53712b407f83630a4543f62ef90fca52304249c35287842e0ddc1a551f9870e47e23a1c37b0e85456e2c7915aa4ff15a4291527da6ce4e4c099429787260a5a0f9c39303e549de1c9836aa4df16d4320526587f200fa92ec7090ec9496619182fea4ab0e8c95752518c6e463c3a3524d8992132c37183fea4971b242988109258d)))) (q (q (q (ReplayFast.packedGroup 6 0x1804338924102ed35e602584050832390c8ca92530dce35e2025ce27085639ec213804b1a3d2b3e6938d0b06ce0d7413f8acf1a19012e39a87370b26176c361802f03ea08a47398e8f01b2038c6c38e111be219f402587c49cf7389c21584192456016c68f4e5786ce147c1aa80df0106038c048825900260adc0f84e279d0a23962d788e4959f098c5674ba18e6e1ccc2ed8ba10d3f1a7c331493790ba1f8c1e48298926324dc498861d11e5386e00e91f48d871cdc39a93d48c3f2194361861e84a31cdc39891130c82094422a8d050042333a05cc7370e62385c05c8e0c9bdb1a4433d8e189b6f10742d14d1b8e6e1cc433786910d0e346c05c8d229b37211c43585991af2386c21691e090d7366c21685eb0d2221aa6cdce0d1cae176c73d867d0bd1360e706919d09d639ec72b92731b0535e62cb85991d5e39fc6df8e6690f71cdc399887a8bdb17140238e05003a166c6998e1b0bda166c42d885f21321e6c8b785a300e612c46cd817300720b5c09980f502f236da699c59b0e6a1cc416c85b90de212c41f6908904d52efe2f5919321692e8639b836706ba1ccc2ed927304fa19b25b2c229108e011c70a85db1d4a2d946ab82511d422d9e33b87c496cb211c2ed8ea50452011c70a836706aa024c12c87c51b7e1a0473a48e58e6e1cd490c46a58d4a23925a1c7370a3e0da428a850d1ca243f471d4183830636a259fc597110d2c9e00b80191a652bce1ef8a830ce23a22576c46507d52bae6f68de51bd236fc6fb48e58e6e1cc44724a839cb6390c74785db108d2396124911280e710ac03941778b2e05da26ace85084a347a17dc2fb09aa23924f1cd1f1cb6107c72149739c86109c73948e584c62efa45cc79d117223940e881cb13c5239654181d712e507e61b3835d04fe0d8c18a8e811c1a37b47138e7b05ea19f41318bc1242a43240fc48db9cb61074721487b8bb619b243bc1871f4121ae33d8e090bb63862423c7370e6a16ec2c9483384be19b23dfc7370e6a1efc2c985bd0bb6479486b8e4c8ffb3ab48cb8e488f7f16d42dc87bf0b8a37dc6fe868722a91efe43d91e31d5d1ef62cd85991c9d1e261c4874883cb08bc0f2473d809609842d246cb845e3bba344d0e30a45199e3b893228ccb166c20e91308c470e1c0d845cf85ae44da2d2c5c5221116561c282a907b1160e1c7853d257516061da87608aff15841d981c4806b0b6401a42f385e64022270c6810f89137e26f92c886573b94804842320310bc6178900885e73b9420f8fee85e33fbc20d9018859302c423e427790663de2115c7010b25079e123881e82fb091c6bc404f8b9e21da013c4650042424c423402380362bac011871d0b5216b411587890036013c8018fc120121a2c344817d1f25008e38c871d0b2a16bc2d485ad04561e2400d804f11ca106c01187bd0f7e1fbc3d0886b004e079c071901283cf1c6438e85950b5e16a42d6822b0f12239400d804f0836008c3de87ef0f421efc435802703ce038c7e341e78e321c742ca85af0b5216b4115878911ca006c027841b00461ef43f787a10f7e21ac013817d81c6037480c847d1e060f342328b048183097c5b24027883603040f38277004e05f213bcfd30d163e1a0f3d0370d163ea2013c41b0592009c7d58f9b0e7615fc36583e10b06188c11980df1de5009e013822f0d16406406f80d91e12236c79140c19eda40bc7e6902b20263e9416483cb15c60cac55e822d01be3c12011c7190e3a16bc2d485ad0f12006c02780c100463db47e6902b004e1692011c02302fb3d7c3458f728047009c011822f1f0e16947d440c1803616a42d780e301ba3da480990fb1e05013e7f78fe90d161a247c580e31fc5006e47287890b5a16a42fc85af0bf6162438e87190ba62bcc0278ecd1fde3d8c7f48fed0ce61a2c00d8feb1f16169406087b91fba19ac333825f04ee2d947bd404f8ba61c742c485fb0bf216a42d6878911ca2bcc2d785950e320bc40f38f21009e10a43448ee4809f406476b8f6927ca1cec164841f0b4a3ff43dc87bf09c219ac4358f4f0d9605f42c087fd009e0bb484b8f7e85e33db476f902b0036107c80184e11ea205f43fe82ed05e6425c7c041e78ba61c742c485fb0bf216a42d6878911ca2bcc2d785950e320bc49fd8ee31d823b9416480270d16079c76187bd0f7e1fbc435857f0d960f842c186230466038475b42f18ba61c742c485fb0bf216a42d6878911ca2bcc2d785950e32107c00e82f120123d9c8038aed0d160b242d28f930f7a1efc3f7886b0afe1b2c1f085830c4608cc0708f0085e3007420f84e101821994593867305e240dc3fe82ed0e792c9e7a9903102fa1ff417682f3212e3e0a579cfcd1f763f4c7638673083e3f3c0608fc095db400c39d900695d717ec8c648e58bf62c5a40ec1cd145d1ffe29d92ac8f8314ec98447898bf22cd239ed00909c2425c7aa82f31f091a4e22f84651f8e037c77b46659eda3dcc3398f6e8c070e1c98b45f18a32142c26343e397421874661432d8aba4bc211bc0e307b508ae2d685a90bf216bc2fd85890e3a1c642e985e527ea08dc115849527ed0b2e0079172845717942e987190e3a16242fd85af0bf216a42d693f5046e1654115845527fa0f8c19682cb11c90f8e3329036865b12c49fe86c9096617c47e98f7308aa0f1401381e70f7e) (ReplayFast.packedGroup 6 0x98444385b911c21cdc39a87311d123a140fc864091c3147c28a850d0a3634742e4ce89249e1722443c3cb02023a4c02884050096221c2f28443163212cc74a488787960404749805104c2101402588871a0212cc58c8443168a1cdc39a8731249e16d46ab85930bea1902443c10106aa1434049846103722c944c284b30216041c7538ae711c20cfc4434665a132216c3324d118b861a148c44d019d5e493c6b1444780a20984202804b0e62353412385af088e2c7c58a861d157d0f2e1e58aec961b0d5428682d7031a04c406e81b695db0144739429987a60f245888b050c3a0a622e6c02115d90f2e6d4803906aa0d742e6845f08c22c349238b45249e47046a18d3f07aa35ac1e58b06968b16bc02587370e6a356c6a68e170b26175c2e88df71637459c7564b0d88f2236e02884050885221e71a87370e6a0d741b185af0b26175c2e983151bfa3acc17a8af88b9b0144130804b162a101439b8735088616bc0e443118b720b7c16c8e930de1014602580510b9a236c4438e431c563a5c2cc85c323c6216c42c90990cd643dc6db8d011b52347c5868df1062243fc6e04b0d80a64694857804f1b820bb426980c292e72d1458648db8f0a3a144b985cd1636216c84c88da9a03170c6884cb3a1ee1cdc39a85930bc2446c6f248db80960d541ae87310e66390c7158e950b720b7c6d480251d3e0fac3748e1107aa1a3c1e58b0f11b62c4a374c51f0a2a143428d86a50dd12c6e02591308b9b01443c284051d0a3a5c2e185cd0e363a547218e850b36012c74f8b1b1b52168c84c885b0bce1a0c3478d0096373a14025873125ae0b5c94a85b51d121a0c39d8cb3017211222e6c71b1d2a390c742804b093a17346d4804b0a1a1cc428d82df05ae131c74a8877963e2c643648ae48b9b19bc2cd8b1a80a31e1420285cd0cde35e40288e8510ee1122590c04b0bcd2c6e8fd85a280a3173433785cb0f0a012c7428e430b362c6c6e0915900a12c6e72185cd0cde1e147428d790096145420286f30a36138c2e5873323122c8458d88590dfa19ac8b68af7061237c2374ce891a9a1ba26bcc7850de61ca2586cb13161a35de3b48b1091b72c0c58884990ed22c322e6c5cd08f11b3e18a90f48b9b236c3c2840500961ccc7428e431d1e112401785cd21ca3a54359889125ae07dc6d482c10d9d17362cd804b0e6e1ccc71585cd0bba37c22e6c0530b9921de0178e430b36172c025850d0a3643942638e950bce216c42c909921ee36dc0288da91b820b5c43b4d2f9bea1bcc1ae83631c5a0c5417a8afc9a033844575c6a51d11278e69186a51a1925ce2cd8e4291b710143c288870de6012c3998e9f0ea219e465a84490e42439439448878f0a3a12428c185110d1e1620d84788dd311942e444ed84fe13565908b1d0c9e2b4a23cc04b162d106e2d787370e6a07220fcc5f30b2502e61b38355017107262fb859280ab1cdc39886a10c81012e0e4804b108e174c2eb919505821064929805503f2491c74b8d1f1c5637c40c288508097015402589e285f7174493842618a3e143423d924f08f107e6286851b0dd107260e480550096135472f41c98096015468f84251cb502e606f80e304b1015602584190392015405c805982ee42fa02ace1103f201646f880551b0e07e41ae836700aa016413e8d2e83930d740fc80550a2a015c0e4805900960d9c1aa80df01c6106c130841d1b820bec40f821304b10bee1ae836704fa37946bd91871c09098602581f900aa016402b80e31b82106c1ae851503921cdc39a851b04c237d46b985af0b26174c27692031bfd098620d835d06ce09f439b87350a2a0d8c28d82611b1635dc2d785930ba6174418e84ed1b260bec6c742618e6e1cd40de878504c209b470a8e190b5e37423c2c35d06ce09f41ae85150392287a20dc35d06ce09f428a81c91afe37a46de91871c1107e61b3851f03f2106c06f80d9012107e601784190106012c39b83670a3e1cd41aa851506ba14341b1851b002603c40fc841b01be036454193ab01fe062c0a591192176441c12c85931ad2084c46d8e5b1d0a38442e48e431b0e37c42e8939d004202143c2447f810a09843c2441b883200bc041804b0a1a146c05c9195098a494a0fcc04b0832147c286923301c6037423f90bf0173390c72d841b1ce5012e20c851f0a1a012c05c8d1f15d607e491980e301ba11fc85f897283f3106405c8d1f005e016c04183670a3e07e406f80d90122004c54182b723912a0e1b3835503e207dc2da825883f3106402580b91a3e2bac4b98419009602e468f8aeb005e016c04188e5080a1cdc1b3851f06d20d5428a835d0a1a146c40f85bb232a211c21990bf0d8643f42ed81251a02420426590e503f237b47088a831be22d961318ada95d700bc02d808311ca0d9c1aa835d1c8e207c2dd9195108e10cc85f86b90d86176c09280b31a0237d47528dad1aae2bac70a827f04b2098c1098e750d0206ac4d84aeb81c605da2f4c8e50b761b0c6fa8b65103d05de28f850d0f0e079c23f40b99c4e012c20c842d1af21014721881f0b76211c85f82290d8616f42ed845515d63a3c42385bd0b76360c2f481770cde19f405c8e778f0e3a226c1c047217e115440f822910b62164432866b1b0636fe30086710c41360e2028dbf1cee1e1c6c14dbf9b7e3a22575caeb1bf6)) (q (ReplayFast.packedGroup 6 0x1844242826103ea00d41238e050d56011622f8cba806b00bc0fa82290b2e000c02580351a8e118c0798e871b7d00d601781f5045216fc2cb80030096117c6df8865004f216c8f64003804e39cc001805100961cdc39a80351c76397c2cf85af008a491c0748da31cce168c40a85930b7a17442e98e651cd61804359877e808b014420d85af00961cdc39a85931c4a0d741b185d30bae39ac3678de8806b389c013ce73004e014472d80671a3d009e0288e5b004e39cc0018597006a3a3c39b87330bb619b4331825f0cde01140258df10087011c2d24035804e39cc01a8e8f0e6e1ccc2ed869e806b009c739873706aa0d7439887331d1e176c33181a709323a7c1ea8972804f009c7088e73004e010c01a80750b7e000c3388d1f00e6426404d80030b2e01440258e2b0bd6216433580b91c9e16e43618b43223a379205cc04b003a333c74a85b90dd1026e739802700861b042f2872a80e716fc338859700964812021c03500ea16fc00186710b2e012c021885b10b24264335807301d2011404d8d131a5217342d18d050172341a04dc0e92132000c2cb804b013633e46f28dfd0b9a168c69d8d970173091c2e7409b80064264074804b0136165c05c40e98e6a1cc418840b99c9e36442e680d31ac5026e3988e9f0e762cda039c04b1a1a01142f68dde8087000c2cb8b20806b01d42df80030ce2165c028804b1c76382468b804323f6012c2e68d4b048e00d489b8e6705ae168c6d140438b7e19c42cb804b1c4a462442d885f21321e6c2e68d4b01a635fc021818500e501d60288e5b00cf012c0af40279ce6000c3088015004e00bc02d843701b202e472b841503e9009e0138e42808b145428d8860804f39cc001804b0b2e009c6a9804b232e21644348e73002a16fc00186710c020114329805584be098c6eb8d0a808b012c7399197003a193400a885f0f360a241b3835d01aa42d403882830086375c6b9401580a2396a001c05100ce38ec730924f1a96008402a8e5f0d4a382400a8e650cfa000c68b92270452012c8cb885d0fc64ebc06c8d7e802b000c68b92270452493c6a5802100aa397c2cd804b0d3207e422a8ccf103242643d0885b04f635fc46a826b1bd1000e9278d4b0042015472f86a51c12012c39b87330006465c732869903f2005422a8de9199e205c85a40158d321772001c59b249e352c010804b10b6217c84c878d0f3600541f6807500e208a425881730006011404d8dbd0352041c8788da280ab1a9470485b500961cdc39a80550d4203a468b83611bd2175c2c943618e6e1ccc02390b50f2619ac275829397223992074c04b06ce0d74399844101d20bec2768e6480cf23940338e8484a3011c91a40678e6e1cd403385db0b2616d474441a7a1622e82033caeb00cd057e21b8b1680cf069c03382511c2e057c844801484a31cdc39882511d5a444c24b83ca84a3012c8cb885b21323a2400ac04b269e0f2c00a8dda834f012c1b3835d1c92393470285b50d86379413f826310ea2b4c02384371a25019e025806702be1ff42da86c30f7d057e2cd804b24ae3862033c8e500961cdc28f83690a2a14340338e17249e16d469f86c321fa00846ef87211a661ca2033ce8f10b642642cd804b0cfa019c58e84371d1216d40fc825108aa4572033c73500ce177c9928e8880cf19f442e87e310b219ac114836706ba1cc4399806704fe069c6ff826315be2b74149876b1d69019e1b3873506aa14541ae851b1bae178c84b80670d864c940f6841704b20d840af84e6834f0d9c1ae827f009637c43998263034e2b7c5698751086e34b21e5c7370e624f0214cc7370e621a5c32041f98e6e1cc493741eb9976328c2fa859282831cdc39885b504921922028c05104c2012c0fc8e3f0282367c16f87851c8e170c3de81eb1a8e493c72486850bd6216442e90f70fc60f2c702829925ae0b5c2c3929504520a5412f8446896719b47264447a236468c8698de4853338141aa835d0e620a6471043cb83f207ac6a3924f1c92037422341eb83f205046cf803900a238fc13081eb1c0a47047248463164507ae049878503f205046cf82df00720144025828915060b5c0f5822904624d3c72441eb9c42393c71f8e470b861a4449b91e2828307e41aa850d020207ac724924f1a8e06e40a041eb820201440fc8e3f04c2012c39b87350e621ccc30887851c8e170c2cb86850bd621641e58b1f162a2c7430e8463157e351c12386ab03d632cc88b8e51009e37920f5c04b0a1a1cc428d85b903d6133c43b8e4e87971e1446d404fa1ee19ac8b6804f0df21bf43bf8b4d0c2a2cb20fcc05104c2012c39b873503f20f2c2d78aed08be072458a43cb83f20f2c012810100a20984025850d0e62146c30985b9099e19942e186f71cfe12cc59e8b250c2e42da37bd1f521123442332ce751d4e117c2598b248c2707e42cf83cb004a0144130804b0e6e1cd43988733110e199473a845f16562cb41f58b290c26164c40a86750b7a19ac752877f222e17646fa8eab0dee45b2332c88703f20144130866508be1a14594466583f2167c028804b11c235346a786650b99238644381f900a210140258e0d0d0e110c58e48878cde07e430883cb004a0144130840500961ac46a688871cea117c2218b14910f167c2e185eb10b642648fa85cd1a9d07e60288e7300a2) (ReplayFast.packedGroup 6 0x12600088470b7a012c39985d11d4237d49278d57002e454c12840438092009433780030002211c02587331c2e377c9278d3f002e010c70a8ded00e21e4c33580c10cd1010e2e88074804b000c00088470096009403980431c2e385492785d11a7e01d66e58e188087012c0008847004a01cc2028003090a16f440f8733008617442ec8ea11bea493c01a825104be19a431c844b217d010e0218003000216ec40f804b0e6e1cd48b38ead1d4a072485f8639163901ce1b3835d1a1a342c69085d104fe349c1318bd10bea2f8a012c04b004a01cc6868d0b22ce349a039c00300960124021922100e2005c033924f1636385a033cd3f22ce357a021c0031bee37ec9278dcb1a7500962f280030002211c02585d9004a01240218df7249e00d492f40438002012442385d90006013c02580432169013e2f280010b76012c00c8035249e40b46d7889325ae38ba021c04b244100d600085bb0096005c59392d70069009600088470bb246540258d0b1a56014c4498d0f05b234a48f485c08007121400088470b7618440018025008601cc690868500ce013c68b40679a1a0d9c1ae86c30bb6342c3558d2704fe2d92027c001103e18441b38355004a096402588470006010c0398d210d0a165c2de87310e66101403a8d0b00ce17642f58d2b10b202cc0274075880a010c00180731a421a140008611004a12142dd804b0e6e1cd488b86ab089632ba039c001103e18441b38355004a09648ca850d0a3602cc05190bf00f60464931406b9b3203fa021c001103e18441b38355004a096400188470b7a012c2f288e50ba2175c021806701662012033cd171a1a349c685860104c621b488d40258006121400088470b76012c39b873500b2079c0bb8025087e17446828d2708c619d40f54025800212140bb926303ce01648ca83670a3e143428d80250896035c03d809102310096000848502ee498c8ca85bb0e6e147c1b485150a1a019a001c611090a000442391950b761cdc28f83690a2a14340358003004a01640bb85f524c6112c033c01d21fa432201acd571a76359c9e68d42804b12140008847004a23942ed86aa804b000442385f300d61214025844b162d000e03584850002207c1148847004a000c2f4804300ce112c01a40678ba2175c7478df11c22011c5b340438d1a19d470a85d11c31000e03584850002211c02c80430cea014422585db000501462e88e8e80870004242817724c6007402c8025108e16ec2fb806b0e6e147c1b485150a1a112c36190fd1a5e3aaa01ac04b163900963428b34803b00042dd803d0a1a146c0ff4015a5ae132a001c6850cea3a92000c003090a0004035801511ca007422690b0803b00d400a88e50002000c0258025003a1a142cb80511c0a3794023804310fa097c43d8e4c80a3000c01a804b000200544728025003a1a1470d909910b634dc3df8dde804b00d400a88e50002000c0258025003b391c6fa801d0b3e117c023909d07d5009601a80010006012c39b87330d0a165c0288de51a6e010c42c825f0cd600942318d471a9a034c2c38d7b19f212ca028c04b000200d400186852412386a022c5c50d222efa01ace89004a0054472800100061214130804b0e6a493c2da814103f20f2c99286c30bb600d42308d571abe34fc69d859b1ab100d600a85b50d86000c242826102822394000804b1c8e00d470284311bc9009e1318250804b0004035801511ca000c242844d00061214130804b16290006001848504c2014402587370e6a00042d788e51c7600940138e6108be07aa013c05111ca38ec2d78003090a098402587370e6a1ccc92781f90532352c73284611cda164c2e985f50fc239aa012c051000223940128e0900061214130866f0d1a07e47304025800201444728d17250a08a471d85af00061214130804b0e6e1ccc0a08d4d1cc2352c2cf845f0b9a20643f780250cde19d414940258e6e1cd48bd8dd11cc900060288e5b0002009401380351d12000c24282610e6e1cd492785b503f2164c33785bd0bb60f746af40358e6e1cd47248e4d0b6a00be2ed8592804f000c2428261009619ec0138e490b6a05041e586c31c0a08a46f282630bdd009e2df80030cf6012c2cd85e710b642648b4851f0a2a143428d85c8804b0004001848504c21cdc1b3873506ba3a84723924f0b6a05046ab86c30b2638542308df50bb63a9413f826315a9000601380351d0a390c000805b0d8616e484b85e3082e46cc28a851b233e3752000c00308be1a14308848504c2012c012802f1be217142ed86850b2e1cdc39985eb10b642648fa800110661692012ce8f0006117c34285971be21cd439b85db0b2616e42e28025063e1caa012c003009600948fd90f2804b012c01291fb00960fa42588e2b161a36a201ac003090a09840258d1308be113458a4027804e347a017c6ab1651009e00186750c9a1844242826100963a1401382890d56011414485970cea19341b3835d005e03441418d7b1bae1cf46f2402f851218441b3835504b2351c23182311725009e74285bf000619d4300804b1c22009c079885910ba21a43cf802f1af6034c6a38463091d00be329825f04da375c6f24027805e16e4742800308be16fc2cb804b1d2a00d41f49099004d00d622f85bf0b2e19d4300804b01e6187c42d402f9d0a00bc00186750c9a))) (q (q (ReplayFast.packedGroup 6 0xdaa2f5c5eb0ece1dbc58845eb969a1dd458945e9961e2d2c3b58b488bcf157c33445e58e92141c12587608bc741442eec34d036d173e1c193548b9b14f42b08395208e4a2c9c99105038a021c82945c9872607cc982909b0b8b18b42c945c38bb233f484d45c18e121c422dfc061082116f6302802e8b731adc26086f08b4b48fc905834f069a43843af85a38cb21baa2bdc733078215ea26bc4a30aa2135a2d0c9292549166e0a5815508f111de01b8477080616662db874c8b2f181c04584528ac7158c383875c8ab70a94140451f8946146e2989326862f00c41fe420ba41e0c5c10544ed88e24122275d29d09c9138654b837f1475133e2eb821089674a1c4064499810e00cc829449199c62f843278cde891f03e42bd834d208d0b861af835105c1006e2e9801b0bfd11e605293b888e702a465644638b6a2d8200ec00b2295005e00b801d194d117e22a84872385111e22384631e06117c77e446388c611947f14447a0263c142308fe8887f062c394443d843a10ca21dc0cd271d0a0e10e829d050510ce1de92a2886312340798d18885f159402a441b8abe1d7220ac64104ad10162b38c9887db154c68c43eb876616521f4c0af04a50c5624e831487bb1da499943cb9e8205fc775436999360daa1b3c3ab100d0d8e1da875e86c34b64013432f831613a218ac5fd0d5d0c4630d8d3c861b14c42518109264d0c266f7927c85eb20ac67d42d79d9e0b5c76a4055819a0152172d3210ab50b5e20e8ee8857f0a9c1c29182853f0e1c1e94299819a479a14ac3b526750a4e2128eca83d70efc0f5427b87820a1213cc3bb0ace07142be830d07b509b6373870c84d718dc99a42638c6a4cd2130c3930c6e1d1a128c39325b5091e15f827883ff0ab495e41f98c6e4d820f5c65d0505079e1ca81b883cb0f047f241c98a924d920d3c341032d060e1bd9071159905de040819682bf0ecc9a341418bfa1ac208cc5530ccd03ce86f856e81d31bc439540c1876649a205cc2ad25b9026e29f857480f716840f24075877a3f92039c507208d01c620e8f8a80df0e1498d4067845a3c1202ccf8b083e3e4a02ac3bd20a1014e2158e5c80a30a7c914404f85420cba025c3c1055a01261c183d8808f074c0e788ba808b181430482828087161c2c68644806b0e1c3f3402786fe18642958740804b1e8440c83ee803b122c6514017890e123465d4015a12215ba001c53d0f1100060018e730002465400a86e70002465400a82d91c560b7c9299263087a10ec217847308e2347c7428e5b1d122c9c0c18b3e802b000400a85bb25ae143428d84cb24a6124c931401580020054929843b1d0a000440f801524c611cc1b3835508e20964144925308aa10ec21e8229108e012c00b89e31a5216642de91e30e4e216c2ec88651b7e349a00bc001002a498c2399253085e38ac74a8e5b1aa6166400b8850802b000400a843b0e5500563958001232a0d541b182e5024a207c94083670b7646f412c884700961a9c715836306ba174c2eb83150e66014457b88df09aa0c9414d8b028007000400a8003004a17948ca86e70e550056001801d000216ec286851b21ca0052001c0250bca1214000881f0b761cdc39a925324c605dc0019117004d000e242800124c605dc92980250bca207c00180279bda124459a4003890a000493181770b76007421980250006211c8ca881f00961454399851b0bb2138c72d8e891c2237c474b86390d22014c5a0889316961bf4715833315f9009600e800108f210fc742401d800600042dd8025006a4b5c021801d004e23942f487871d41009e00088470b7a012c7308e5f1b461e1c2e885d70032382473280271bd1007602180010b7600d496b919505b200940018485108e16f440f822900961cdc39a801d1cc2399c6d187870b3200647048691008a21ac6f4885d10be445c3f1879b1cca0a549d7806f04be35fc6de830926b5007601a84850002007400085bb0d8637c400088470bb637b48ca80430b761b0c28a850d0e6e147c1b490fd006a0b640128003090a16f40258047009e01c43cd885f1b35010e00080250006207c11488470096348c68b878711ca176c6868d211bda349c02a85ee806b009400088470b761cdc28f83690a2a0d742868363008600d468b8d0f0d8643f42ed8d0b062a34ac17a8ace806b010c0128001103e08a442385bb00961cdc39a80350bae178c88b8e5f1c1238947328ded126e435a01ac043004a000440f8229108e00d42f48e5f1c1237a42e8804709c2399201ac043004a000c00088470b7a012c024924f006a352c7048e251bd2005c3488251008e224c1318e6b0bb2399201ac5e50002211c2de881f045216ec02587370a3e0da428a850d21fa176c6f6803500b2380471980271bc101666f88047112638743e28eb08093000440f8229108e398470b8df70bb62bcc02387c51d59010e0018e770001009600184850002211c202802500b2079c3c38d231ab6010c6e58eac80871744225401d82ee00749314025880a121400088470b761cdc39a80250bae445c021844b0002207c24290bf242a012c0248ded163901260018ea11d4a493c6e58d56808712140018d23249e03ba012c001108e16ec01280431a1a346c3408d210ba2349a021c0250cde000c02580430d221a040248ead1bf6493c03380171a49) (ReplayFast.packedGroup 6 0x32443b68c948b934c148778d1b0af907ce98285c903e6357438293e69a371bfc6ae463d8ef2337a2e2c63d0b8933d63bc877119e901ce0a4810f00e509be327821704de220a1fac3f508f9345e9708c569a270e449854d1194ce1b24553484fa266213a687c3ed20fa2b32686c6170c322e3a685c60b0f7d1cd639a90ca9a0f0ec41c2821d22c243723a1c5310d921d0a682d2670f06419a043c38d010d34063b48777192933f61da9346857b41d41298463057a0002494c2b500bd2396409906511c9021e29f928b208e00cc1dc8929010e441267cc3b52119333e74683da9967189c3584caf8c220b8c0f0823a8097012c11f4cad8bb2443421a4ca786ea1dd414788809947150423c83f9239d080e2ef820283df07bc6dc4c9b87260a5c1fd93ad0b6e1d1a58dc3b31635105e15092dc8407105c8528061040505be38490c10a22326c0b791390cb21954375921d0b25326e15e8a148d7f1c2c39245a3a1aa10d41c786e10a12141c31786250bca092c1ab86bf0b461d72609c8170c5e1894115c70b04551d96021910c8e270eec38987648c0f181c84d4bbf8caa183a0dcc391015e06e25a2c473210d17c61f884930be211ea590c3210305184e1e0861293df00dc89244bba20212ea43ac1b526f60d3c1a680a901422d122dcc1c90162152405b810f1641103608e82b726a611cc0ab807903210fde43a8fff0236043c5a141298aca21142528545034204a48279047099206cc371834d06aa0fdc2dc81c50116058a094c565094a045c094835d1a6a058c009840d13dd0d762b284a50a8a06840e190510bc6058c1ae919a9743085c4324b9387224bb243ac1531fca3ffc43a8357069a0324823938108e52e262b28b4303862e242f14b918aca03041d9908726ce12640e24b898142058a5b3c3b516192d96999828b25a912b6256815d022a475a5b0c6590ac52d1e379857c82ab052c0aa8472968b36d45a18dbb038117765a185dc90af12d4880885687c70f8c3a04b21836e0d345a181c10bc6053c5908dba968703248da4b3fa71e102c8da4b3d88160ee42a281c120a2056c289847312e62c92205c0c908152c9e57b91e6964b42ac8bf4b218a2625ca57bc0c915ed18061c383b30c0111de1ca854b08ee079c01d813b080616cc40a486d876621b48ed4b1b855a4232588c15f047d2c36156909e8f27479c939879295ef031485581c895e742a400983f90991195e35686d30cad2bb620784110b0e001c1ff4aeb8a7a15d256fc6c922052b4e8a084e50e16451a567c53d0f45081614e8204950702040c849ef8aca4bc24f1c38f0dc23762263c4c71fe6107c80644c7885610947f044a78a821b7c2f884c71da2129c31585928e9b14f43a6497388e647bc0484937821e11ca494c56102c20712487c471275923961b893ee891f0684247852291c3184499a48db81ba23561118090915f0e440db4893a5de4da40219334910f0334140487d90fa221c457810b1269221e082810913dd21f64dd890f020e304a2f4c5eb0bd121ee2d886070b2521d60d881b3069a21b628381c490d71c1c6b0486587564152430c49301dd217e29f914290bb0f0c9d0485b871a0ba2138c21704e10d6e1ad85170ec521661bf93330c3a4b3a428c6192099211e29592d9159920ce84b93c6903f1abc30286b080e701cc0e248178a861b7c905862f0c4a1d24390834f0be644842c94815872a4f2a2eec1c30382141c2ee48078016001c0b647fd8ee21da449647ef93222d1c0ec88ec8fc7465423e47e1820206b22fac5f512be3a6c51245f5839607444c04205876e087413e82050e620e4c2fa9315034a477a2fac3930e620edc10e8005219617d234fc0810329169632c91388af71a7c36f85a488bf125c164424f8d724bd2000c001049d109e2b3857a802f117c00b415f8706057a029c42700a51e161919230846b0a3411a459785561e121f6c76d07d90c6619c831888df11bc2cb4437886e46ba013c773004d1f161d18df28f7f39546c64269874609a23dec5e11b0109be397826e8f5f069493d479f86ee4b023adc5570eb51e6e1c68daa846b0dfc11a47938ace4eda3c6c845224d0b4600082d08f130cfc9624787876a0a12309d1630c26479a3c2c0b31b9d1cf6398927687d30e441f442cd86420acc166473b8dc241ca387c3390e1d1cde3b487948e53185c817472781c615e2388c2b324951c362a987588df31cbc10b864f04dd0b16162928683cf152c0f346f78ece3462374c2b306cd1b3e3d792aa8d87126c32546b79ec23e241168ef883031adc76381811d711ade0c2817f1e551ace359817902fe3c9a359ceb902ea3aea1a3c88b111e1f4c4089179068e0f42355c53b25c91a9e3b3903e8d4b14e498446a18dfa1a8218cc15906311a8615992588d3f1c1437f86eb2415183e312869f0ec6141c289909b06a2183a34fc34d06b2426c285860e816b1c5486640a7814e02d400946979296122c49d44438b2616f42e8844284db09b485f8de68cd74a9437846678ac24182332c2252475194e1de80cd0381187e382866127cd185614590f88b87170c3b04613818a414a2fbc3870a7e4a2c2fb90468c03414472a87968bef15fc24c882288c7087423145f5843a0a0c14e846384fa41d423182528b03157c2c045ef89962e2426345ed893615e2127c243049e)) (q (ReplayFast.packedGroup 6 0x28147108a011406267c245864f0bc50f4e1d98385054e0f4c19e8a050aa6280450189bf06f6325a017c02f0252100c70b8df91205385e15691f89bf3074c0178a1e8807240c0ec89aa805f04a470b8403005e07e658d93e0805f0ab40178389259a4cd484381f90c5e01dc06a8df91e25385e09482ad1c2e0d948fc866d11c6076470e8e25932238863b48a029c3b28142a98a0313da4e9c4cf4e179c2e238a70dc1cf1179386670a88ce9c2f04a415692bd03a64f84586835907d219b458b84871b4628cc2a98aa3107228f270ac1cf11651d4e2a980f30ea538366958bf90ee62fda695c7690eda2fd265ac61b257d1c2e2458a008daf334c3b98cd48b8b2c341ac92bd07d107e60fc84fd055a420c184939326ce17cc385800f1f421abc8d684e887d30e1c05783e925e6188a0fcc6e10dae10d419e92bd0dd61a8c0fc43d5890e27b20fcc70b0e4500be156838904c218dc3aa81411a56098436981f90a0e1424982875507120f5492885c50442138c0178cb48cdb12743364cb1890e32c2704c3ab0e5e4c62702c565172218049c34dff870a1f3615392d28cdb17f40a087cd0cd937d67d081b09b732ad49998a429b570e041bd89649b3b4f6407248fb91f64ccc4ac4d898c2e186c5224d8786ae3c6265ac1f91b1214242838db91ab5110e243848b1969100e27e85fd093a0ab40a083150c5e456c22185bd1b0e100a6c0c3d901b60302545ca95091a2a2a67ec7790eee334264bc767265d17161c985c4814f447c05341a5834a4a6a472c77511c917c62a085f093b31dd46fa468d8d1a36aa138c28d04e11a861d386a0873f362c64b42d1873e360214dc38319f9001686e821d07620a6c002838505a11f161e087c4868f0dc41a344438c0a110a350c13f0d41168629c85a086134e34184448f873a0e6c5dd4129891e04a4256c1dd03aa233a247c129091e077449d448f8252123c0ed81dd116612b42948d9d120512b63b8877704f633a2247c12903b6077424788b2825312b4094834598e6121c63641299bce0d14256856d124607640b289dd02c604a46f0434598e612b42438dff090a248c6368b89182617f484184770689247e48f81d913b138063978c068db70e3c36d87489bff12b46fecc83091631ca6fbc771129d37d630b92ae9be70a2c47d4c07842e1b3a083c107180d304e609920a828312740a04d298c36167267dcd2919f512b625681d503ba233c25681dd120612b40ee893b095a07746f9848f1bea207c6cec565129a37dc1ae80c9018a1e5c592834d015236726fbc16302ca37dc6fdc91b064224426fbcb65123624444a288f50d920acc1c880af267a4b1a6fac7710eee09ec4ae4df3895a37c60ee8ded83b622ca30ac3710c292d961ba8b648bc70dfc1468880895b12b46f3435d8a8a15941ae80a90bc537866428c7f18761c4460244ad98e637846ef827b095a09ec64385531bda4d5c642883916f537b60b18553181b321463f8847180912b66f08d7682c715942568c0d015202845a18163038537a639686c906460acc0848500981b159425681270bba058c5a18c0c9bc337846f3c9231bcb074c53e4de1891e377e4918b8983b22772367c37d03360acc3674127871a049c0d8448f8aca1cc499a854b210e4e4c237848f1711376e0e98a7a9b3731e43b68c7c9a9f193c6414c0da0a20d646a785e285ab0b546cd8c0c8f33193c81a4255a17e1e6412a4dc1870a370412942d185a2094a6ecc5a9238d375e283915e9bab0d7c07f911e9ba3250c0e98a989b9f087c0484dcb806200b42644915922a074c53445c58e0217126e0c35907b1131e3a384c70e491716385871b0b8936f66de8b4b0ed22d226dfc76919a117162e287469b7b1dcc3b68b4c9b7349142714db78b0e48026d7c58f0bfd36b67ce8dab203619f480f4dab8cee1a1c80e4da9a532095a6d1ca330ed228c240fc52b0a522502336c6af103e19b235aca590ed2295a074c6b501d123b6476876911d5367e12c85b504a5029e00980a70121366e1bd837913cd366663d876918f935de6bb8c869b2f2d845df85929b17362c3bc87710eee33fa6c9c7791b231ddc6724d8f990636363b68c869b17362c3b4876d1939362e64f87731941361e018844a9b071294271806522ad36061d0839b14f1181e30381369aff14b429389de9af714b429389fa89cf139c2718157235935e6929825695a7054c2b28ad2887f10fc2744d73806200ec0c84d6b8b0e100a6b3c25904ae00e488f45fb888a112c2fd8402811f182c04784529ac716243b08d5fa38a1d8a6adc50924590a4e201844880a73b6402982931fb535661d083ab27c5355e88f809083db07b412b44c78e02171216bc4c705ad354e3278cba9a9f142c04841e7801204cc0f34d4382ae350a6a6c3e118d9092619d86cd0dc210d496e824927a1131625285410989352e5448769150d351e2438cfa9a8705340094d3f9a7e2adc3b98ab89a7f1da43b68ab49a77122c4234d3789f2146a69acd3512b61dcc4ae4d358ed21db44ac4d3387da252a388c3230e2134be1f6848b01e534b62a983ed091a437c67d4d2b86b2463a694d0df07d9349e237927e8e2b1c5413a4d25801e001c0994d23802203dc92d4d21872648fa307c65d0c1e4dd428382750e0a1bfc68e86eb2439347e982824a9a3b092c9f34cf599ea) (ReplayFast.packedGroup 6 0xaf414d82bd0fb6022401782bd060a15443ed81d316ce191c1b185e3070e15440e98839156a186c966816b14ee04fc7ac43638a52291451a8e3314850c1614d81d3148238d45b38aaf0c36122c0448ab1266622244468835105614a42b784fb09f2024c311860302022a9c68884b881132d9c1c383b503421ccc99a9367210e4b2c4f58893221a02241b1836b060a1af21b4c567078239548b291e703461ccc1c4840513d602341b44d25a7b6279a34cce3d0d320af45c48e4b0716074c05781b10c2629f234cce3d03a62e241c882bd005e02bc9ab92ef0362349472191651bea184c07a802d0c5237f46408551181918a61558d6701de18cc31486990169390e52e8a8114fe0c345434e3d857e0af2719c48b1c5f4b64921462da2ca479c40391b9036117961c586e1086a4c1431685e49beb02bc1c8916526ae201c6fa42bd83ba0af26a8c3bd0cd9341e06680550816194c283851302b625cc3cd48af815e0e4472588af0362102c2868115223e354217cc2b50772068c39e821f0716370c17c4cd98dc20ccc8b84c0b910a38ca279c83509e50fa637e931e87ab0e2496642bd9672341c1ea8529005e154c1f482bd1816122c640856f1096412c7174c0b98b232443ca86fd0f0a04fc44b8c0b0f1621148368c8a922b38f442542bd87d2154c68383d50a5237942058dfd190615bc425884d209622141f68bc9019a194c15e815b168a38ca1f4c5531a0e0f54294802f03a6395c1f483b3122a122c14f8cd90ade212c82583ed0f2a2ef45b682a11072423462d4cd9805e2cc2516ce4317e10a7e1d980af10920a9c3118507053e395486181c4922b316466f87950dfa1e1409f88970f16345466c884518450fa62a98529005e24542458a2d0ade212c82583ed0f2a29241d882a107d228dc41c908d14ed28b60178a2c922b316455787950dfa1e1409f8897122a1e2c4228d151551395e6838e51870e4b323e6c2a1019a1f9a381c3870f990be619986e105f245243818161246d341e68381d91409341e72487db07aa2e242a8852903b2341c500848b0ade212c726d04b1c75341e2a881a30a522804245856f10962134825888507da26ac15080550ca61454683899f26663932727c795177939369588a029c9300bc0ec89fc9c8f0a841d9821d0cd9390e27e8be89c7f0a849694e3583b2074c4b843d587aa2c1a43fc1c3018603923f3c3b920a20704283887e87ab074c01782ad07aa0e1c96991f902d628b47aa813f14450f5615681d303b200bc95e83db066e0f541d887e706a219b471a89708cdb0334887865287ab0ab429489fd0aa238d458d83650cda281471d889b10560f542b74e3b8f2a273a71ac97912ca1e144b34e2d872a38b243fc40b167a056c239887f01ca00b40d94e2b872a37bc91f93931c5538ce642933316f538be3ca8c3a9c5b37bc91f8e2b9f424d9a713c0cd1c42194c3f38351221d388615692929c3b15446714e15804e2e32702c77119cd37e66fc87790eda24ba6fcc95b0ee224aa6c0c94b1aa71db44a74b918c363272017cb910aca01540174b919722238a50ac1d5124512ae2558a149757354c5c387791755354e3b8876d17052ed65da87771435352e521861d156934be5ce8617173534ae0e98a88972307740e98b9099a3031c0658012857b0edc0d08391043a02bc14e82bd05052a2654487710ef22ada544ca850eda2a225f6cd4b0ee21ddc55c4beb8ee21de46734bb593ce1da44f44baf932e4ccc4ea4b9194fa00bc1d882a1213e1f6a52cc88507b925ae112866287d30a8410e83e9015e0012480ca1b0eda285a450c769101307640e989788fb70764300c1d312d9178e2458aa08253122c41c402f82521e1c01743d387a623340e788b087a707640e9896a82bb186c060c48b09f61f5499c402f825200bc0ae80c1120207640e989a9149a2e440b18e170aca05945ed8baf1a5618045dd871117a905760178129128607640e989f915322e440b18e170aca059466a8c1f0dae18046298711198d0306017893b07a600bc09481d901821da43b6815d17222c6c4fa415d93ee385c66840c183b20f4c09480c1076615940e2815d168602fc72a83ab0aa600bc4f88e051c2e11cc6a986230eb200b444c889b0fb620ac40485e3051244bc5604809854e178e07784850add0f4e1e9802f12750f4e01780f383a62a3a017c129005e03cc1e9890b17ee07640e989b514b22e440b1856502ca2fe45db8601178a1dcc3888bec87a703cc017812907a6178c48185650eda122c2a981d9135618040b18b9117ca2f7c4238bb08bc7178c07989028bc7074c0798a4e87a7241c0ec81d3136229542b28b9102ca18040b18d2b17ea2f045f58711176903ce471812901e60e1c01783d3076615945c88e55038a18040ae83651b02057c23986470c46431422343d387a6100a27dc5291056202427d440383a62a921e9c1d3005e0f4c3b68a2e87a7154c2948d2f03a600bc55040f3805e04a4079894f025200bc2f183d301e604a406080bf0766252c1f688990fb609c420188f48bc703cc2f18e151141178e0e780f3119d0f4e079894f0aa6252c4a688b30702325a079c1d907a628140ec81d301e6178c6fc876d131937e62a98a01133e122c18845e38766100e153908c81e714a44ba897909160fb43b6855301e50f4e9f081d907a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e438181d9139a27d40af876d0da11c0e9b39087272613f46f7908d1f42034c0e043d3806a012c01786d90e060f4c3b681d315290f4e2a9804b03a61c541e9470383a62a4a36cc3d5053f154c01a804b005e09340ee81d903a60a7c63b93a514f6276c63d86d918721e543c2813f0dfa225c601878b108a41b463a46d998f2154c3cb8c751bfa0c342b78c031096341c82583ed178d0a7e0258035049a154c01786d90e061cd43d78cb9197a0a7c3ed879518911ebe6648c4f0f2a1e1409f86fd112e306c3c5884520da330a381c04b197a1ebc02586d90e6a1c0c3e687db07da2f4a3edc895110a38523d7c04b006a32ea39ac1d913e11b660e9804b006a09342a9802f07a62a4c36c871594e21e543c2813f0dfa225c530878b108a41b454846d9870e2a5c54a87031476009c441904b07da38fc526424d8eda36fa01ac6d9006a149c126804b271a32da36cc0350a561b621f4c795027e0fa236cc04b197900d602580350f5e00d436c824d009633543bb8c7d03a6385c54c40358db20934025802f0ee21da40e987db0a960e543a48b3104a21b0401a90d5271a2c6c6018c750fce4a4438a8c38806b012c12686d90ee21da40e987db0a96094439a803514f51f6e6cc8e17152d1c5635087f910751b6602586d90e2a1ebe0ee81d318fa2c6c54c47158db209346f787148e6b29ec1568cce8e2b00bc02581dd16621c5413587e7163630e43c28c028e2b074c0ee804b14f629841568785211a0ebc53846d983ba012c36c8c7d049a385c0258dd08db3093402586d903fe31ca36cc04b005e2cc436c87151c2e300a38ac7850e2a385c61c47159ca231ec186879718e91b66017804b03a62cc453d8a61070e0ab43c292d314e109360ee81f100961b640ec89db13f22c6c12646d99c9207c402581d913b627e4710815f139a1b463c289bc8d33088c0094609886a1b841c78755067a361c366424d8ed227da0f8c3d3009707740f88529005e012c113824d0c121a64734854b072a4cd49c18cf521aa48fc30886c126ce421c9c981011f42024c641876d181e323c25184b925de194c41b8b87179e1f4c1bb93388d3309340f885e3009609346414609849a2e222e4c5c9078243bc2be9165195a47141878dc2880727943b989e686071e9c41e8d14849b089c0d1804b0766100c39883890d3247e4731824d266a4e0c9b390870b62034c32281c10c120dac18182008d3300bc2018699044e0da61b283688d33012c0f881d90c5b28043b689908807089c02581f108062c446de4403809607c40ec898d0ee6280a113c04b0a5200bc11393e108060e5499a93830d8216c430181d326ce2a049778101147219143028def247e44e452e8a7f14de0ddc948832305664c42301c3b50da202222f1c7731909100e02581f103a6100c3b98a308807074c517436d870e4ada184ca850ee62a1a113c40303e2012c2f18d2b03e200bc11383090a521db49c186c1072a074c6f784fd14d22aa494888310fe24b34350836c8613074c18445e383e2012c0e988090eda14060ec897486db29d43b68a7886132abc3b68ab2844f36f40f840fb94321da450b404b8612089c02580fb1cd22e2207dc309044e012c2be86f321de18fc2b383c103461ccc294802f03b2479c8b28e55011e04e470392a90f7e35b440380fb13ba0d8c2a2808d27460dac1b685010c0620c46028c850bc631fa301c83d1a2a31fa280cbcb16fe324c6048c3f19120e8c10b8de88097012c0ec8986844f0c249f08b671bc9079e05a86590f5e1b64375873523fe079c11343eb827e04f4537430983e2180c38a8e170fb622bc1f586030e2a385c0d081f1005e35dc398839521064e0c9c6936727260c242c686c1020238b43298d2307323014643872f0a52247c3168377187631fc2808bc88c5b18b43fb8698923f2dfc61f8c8917960ddc280c3230a0122be1f586030e2a22bc3f3d0830b1a0e5439883b903421f9c9b38d23061122be30187151c2e35dc0f847e7819a0a943f3479788162cf40628797164a42ac1a780a908e6058498048a18fee41b23edcdef1aed1c561f586031bca07c429481ff006b0e1c966803503a60ab458683db07320c7c38a84fd27064d9c36081011466288450e8a1f144628ac39783770a030acc10b85008e2b074c6d1469996d62df437e813f1a29180e3ed8603171118b65b586a116bd180e58d81f103b2389227ccd8708690fae27c81d907d6180c31b826b1a421d544dc813113be0aac0a08109123e326c1f08f2c8c0707c427c83eb1aed178e364929089e71e9c3d584f30a0917161c880af055622bc09381b1109204542838b4310fd16566808c9289f313e431b8393266a1d543ce859505560d6492844f983e213e42e281d903a625da2e2c1f1114213e66bb82a9855217120f8c1dd03e110165df87150c5e426a1b1c391015e18b2182c28f13410af69df899284f32efc12882610a0e4c1468f86d30eba19642c941f1857a1a640ec830503e209e473489dc84f30af418291e7018a00bc34c81f11712159c1e08e5522ca1ccc877808f011a430440387bf274615146f041f1857a2c441b182bd03b20a6c15e8551005e0da429481f10e1615bc426888514064ccc4cf41f1a3ce03148b282ad04f2201c05e81f11f563c246d08f7286c70af401781d9162227f2182c6991bce) (ReplayFast.packedGroup 6 0x4dac4c34789878a21643b887891a3a37e23c4c38f1b921e246f781db117d216642c88a503b624ec079894311fa22fc4ad83710c36421c04980c09277076c9b48a04914b076c6f580f31bde22fa42cc85903b624ec0798def0aa622c445288bb091634a249dd3691a3d21660ed8deb1bde171607988a282330f1408c88590ee2362c2e281db176921660ed885900d6261a42cc1db03ba046442c895d117e14ac1ba85c502c6216c4ad89571286122c2a892d91a8921660ed81dd0232253442c8d2306ea154c0ee893b192e252a691c0bb114521662e288b28f5f38ec4fe41e981660e2c31c82ab03d104661e281dd03b604643b88777176a01ac4ae446183b6281208cc11900d6076c4c3411983ba253c0ee894d11ea07746908df1071a2114017821705160dc429585531276251c4a293330c3a2d9442c84a311062224445831f03c220e482588350fa6046411c87af08c24cac9084d2190b637c268fc1dd116501ae83193530152028403546eb8dd60484375815300fa06423c4c29f1cd200d239bc6fd0f2a4a7c68a46e787ba41f439b42b9867e1b9c3c492e30e561c9415c91a893b34b644ec45e58782179268ed0d900691f8e24b80b30c721f8c2cb4d11a26a00ce019802d01c933f60a791d8811b068c39983c121de15f48f3808d22c931ee29b872d06ee026463d933311062234400878f268133d624b80b101d5336624e844c995b0ecc21d8cad24792bce2a08af2995f0ecc7134cad86a219b22cdc59b022611e263dc61d013244549994c4f892e4d2a601c07d031a481a438d137097d0b3e56686c902160b3a321d10d0b0e21c22f8c37b271111f61f890ed089e11f432185f086bb2bdc1ae4bbf8016001c0b84b5f81b6479a046c08d26252cf606b91e68d371a6c8774b0d9eee3b5a2e1c03b07fd0d6e26887df0de1033e00480ce84b7143c28b85c306b5087e9d6825a83d3095c12c81e906b2087c6dd81c50382144406481111ba9228603e81968ebf161c4488d748e8b0a9c96e46eb9ffe0adc5a1406b9b76142428381c503860d5c064806b1685178647085e1050118d688c818e848b0804122424b8a8e18d43a286d31b920d349118bbf04963aa42c940bda7b202f2320c641082502f605e90a91b8d044e15d811326011a862ab86a10dfa04fc450462f842a09f2312c6250c5e1bac11584aa8caf0a942a38635092e488c32b87448d9b0ee420581c10ebe03aa27cc33d07121b3437084f893ff27fc0c2817b1d7d27fe76481791e9525264ff8948953f382444a49ff93fe2a7a569c33922e929061be935892530a3496f475f82b611e2389c4931a9118ae2be90ef0dfe47143158e22897f12fc9a284808ccb1344389462ba44648fc36f920b069e0d34870862b0496164c3af85d10e4119861df92230cc2484c1a789291aba19942c949298da64382330c58d0cc2347248fc2b519b11f3619288548cb70dc43e6455b86620ee4494420995a63ffa065c54b072a411c8439083126e196c06582090ab50d261588349071e32bc3a348e1977e09d49ba8507026d210616687eb842e0a2c3f587d311c208e23fac82f0fea44ba127c29d043a093a2eec29d043a2102053c0af168617740a780a68367046c0d948af81464c546a18079032921561d08854898f0e4c26348aba6f6047c0aa8192908310ec6a843bb87764972418c3cf106120a64148fb690630f347c4482987923f5a407c07900251afe04093ce898f1afc263480984da0cfc040905883e70efc0f945bd89d2356c2de909a8b930e4c0d185c88ec30ce40aa81948223044409080128cbf443489c41f383e6141c9b787610cbe347a2bbc53d0aed1fe61bd838111511fde29f92ac8fe320a43ea47e79c824cca3ecc859058e146a3e2d0f910161f643f887c48fbb0a2407747cd8f9a4ce2172c64f05c91f6e3ed8df312551f6e147828d11e11f3640786148f5f246c37e89468e6b22ac37e88b68b7f16fc2074115871a350408a871588e606da381c8410fb917160b185c484b7498c12d46db8826451c9cf45bf8b7e1902368c8ad124a042c48646418bb642c41404445889a175422244058b5219042c687e484d71c1c20d41e78a6a276205ad3350c5e09ac2a58bbf072a068439983bb016a10140f3427199fa31ca09ecbd917b6009c5a940f3827a03cc01a804b005e07c4138812b07a71ccc1e0856706c6459472a91e71ada201c9d1808d21dd09c60f8804b04e107c609e829b006904f601a804b005e04f40f88e6906d209c60ee81d913b507c609e8035009607c4044812a827b03cc01a8733009600bc09e83c10ace0a7c8f381dd162209c42a287bf011e43ba14fc04b0e6904f60798035009600bc0b581f103ba074c5498a7114c22a5c53d813d0e222d9c5488a9526ae191c51d86191eb104f609f813d14e103ce01a8e0701e509c663b8c7b18060c3463a4127a2ca102c8f3815b08e6049c5a1412b83ba376a05acbbf0db6161c05a40f3809603ca05ac659016900d60258cbf006a012c0178553053e0f4c368827103ba076463b8c3913b61e141f493671806128c0958c7484e3012c01a83d30da20a7c2a981dd03b2074c63c89db14f6421c9c983b925de1e5c0508dfd16f24f0c0b0856f0382194c42580bf178e1f6413846d9809631ca368c7711b350f4e14f8035009600bc1e983b30db2)) (q (ReplayFast.packedGroup 6 0x85c11d42f588aa00bc19d890905ea1154017833b031e0e0c3c38d3f056e0e0426283a307561c3c53c43819486291452383810aa6325a262c19b1a7e14a410b809906fa13146dc8ab5111a1cb43c787e10475131615c884f157108ee999837f0c3a08ea17ac455098e00ba15bc96112f225d41d582b8849b196430488a1122a02e40e7833b056e4d741ed83b505ea093415384f885eb120c86c80fa856f073c3c382b7130a0cec0c742b7839e0cec2aa8483098a0adc15388a7162e28042468a050f12226c17a8988856f120c26384c52766073c15b46d7943218ac50d42b7856e2802126c24d0dad03ee480877301f51a7e09c869e856f280c50282e5133d063e15b811d26a6028405484731a8601e40c749159142196401787ed1e29242615383da920f34cc4a748a18cb2182403588a1120e289a263c33b0dc2131c27c49078172120c19d8787098a436469f8909054e02cc90d88a70c222c5c4858aa1120e38c4441904b07da28ca484d0d90f0e34fc484490b9a7e2ad455c8d2d1555242686c8787105a2a8c55283ab0e1a22544428aa1004e28f2483c48d12f225bc2a98cfa901f01f4407482d905a2a92453c1770926020412480ed093312640ca48a18cb201ac45048a58d5a1abc2f98626914300bc3f693e090c323640ec89768a03140446b484f842e0a344278026905b193c55042b1804e28c211dc883111620043e982b11b6608ea113c227124d20963bb8ce090134ed453e47d79b22320a3bec3090eee2ad23aac7730e771de4642471d83aa073c4f0470b83b625c232cc65900d62a7435ac1d51901196603586590d6a07549da840d005d1ad60ea81db10b625b232cc06b14fa1964017840d0f7519660358a7d039e2022172c61906fe0b92060c37d0c360264060460982322ec200cc3e7003212da08cc60900d6046435c8a4f039e26aa124c08110c1046652781cf1356196414d82490172383452785550d6a14ac19f8483023a10340aa8177162e1c2c08c844316b24e9c5ec44438a561234315856f122a2d3a08cce0d17ee2f7422181188e172d5c3158bee8d6b092432c829b067e2fe452b81cf1366120c08e862303fe1ae4206815517b6024c5fa8e0d16b62fc45e1861b09161e5427d889a8493196412484f88cb3293c0ea8bc882531dcc094401782ee005a31ac383067e047499d862306ae433a318c9b309fa26b20aac2b5071a04749a981550c6918ae2958027091a4b62304cbb10c6218ac35a870b120e182448487690cb11c2e19e87730eda24244f5890a8d6b18ac318806b03a61c2c14d86b48e1737bc86c829e8c5701ac31586308cb30a6c485462b920607c442d862a8c6301ac31888ff03aa2312318c1dd179118ae0e981d912c5156e42d88b886c3264c14889b0823315445ae836117f101ae08c815f00d62ec208cc06b02322f222a6d1650292159c1e08e5523ce1ccc0d18b1121d60d042038c992686023c2a68e2888bf159c0d1862a88b345948f380c51b7601f40a48567078239542dc849708f203bc156873a86930ab42b3857d07b6125c64c865921d61c7465942f7892e117a101c1d9137d045e3cb8af7022e070470f80e6824f1db44e4406b95d201ac385812682c7080c8d08d60824f01ac08c829b12460a6c0b181271711058e14d816317110bbe2468c6c80d7046445088a500d6321a15cc28d0c6101ae03582778cd2320c0f4c76d0f3101ae643806b0dd607a415c88a707561cbc0cd833f1aee31fc5bd86e11bd610d41be821720be31cc3088c6d068a02641a441e98fae01ac37593910ab60ae413b81e90eaa14b461d8c7f18e632143ca84a3112a226c3be8885105638c422c856e84ef0cfc2ad83ab0e5e066c61d8c7f16f61bf43ca837d042e225444b834b0f16345417b82ef04ee3f623ebc6eb190101ae03589dc86930f842338825105a20043eb8348914f1d546bb48a587664d72450c1190eca057c49180351013216c4ee478987da28023b2c1d911c51d4e478802712551d1e61d869b82ca320222fc0b10392184c016803b01de1a6c22f462b8a8e18aa39dc7e304961cd61cb808c8233046457440a797262124689810f0a16029a358c0c9018a36d48548ca3168518c62a9864f0c364d422fcca591129046608c85f90d6201ac318470b867e0f042b391e722ca395406281490222228400946b18d62076c3858127053e229a385c03512051ac6375802e8c63076c4d542b99b4e0e2c15c45f98232076c42d89aa8bcb1c2c4f843f5851e26320f7c5531409046608c81ef0bca07bc2d1838f0dc21d1c87790d10ec907be2b383c103de479c8b28e55018a04446dd807d27750f4e14f8dec83df07bc690802f024e0f4c14f83f38ef21ddc4ac43d381e637b2093c12707a50c16145830486570a2c1478ba885f3124c0648b4308f20fd20f7c1ef0eee2cda0f7c56707820be48f391651caa03140888dbb041a0cfc0f742f985f203cc0178e0707a637b217cc4971c0e083413d858b0b0e16242fc863107a615f43588203167a0fcc195898303ae237a08cc11912762fac3c482f925de118217cc93b0f120be42ad81db0aa64bbc39d86eb101222944f98a01113620ac4f8848b0add0be697781db0e760be4079802f11621cd445d85290916193c3a9493b8eaa1e22452c3ed18b21e5450748598ee211823c4c78903b6) (ReplayFast.packedGroup 6 0x22e41608154815303cc45888451279013e160805d03fe173c027884500ba014c296852b01521df40ee89e681531bb4027c05d00a6216c16081ff0a4e14b427884ef116a07746bf8299085e013c5068a0707d2274202ec2c100ba01ac029852520c6149c29680a91b4e014c2929063276613e46bf40a983aa02a202ec05320f2017429290630a4e14b405481d51b4e35fa054cda712dd0176292906300aa14846bd4053815204640df812101e6228416080a903fe015428380cd0ca6014c1528121005e03cc056838d1a0e411c08a80c300ba0194076869d093a1e3416b88de815b02a409080f3023217140ed892280a702a4090802f01e604640df856b00a6230c46b88d3119a22e42458551107237bc46c40538152048407982c103fe04640298d0700af37c4491405381520484079811912460b0405481ff0ca604840178d6d100e015428380f30d2e0a6408c856b1be20e34422879b036e015c031806500a602b411280e10bf50896032806300ae017413e8891052502b6323878d09420bc4498902080a70b040ff80550a0e0a646f8838d036e211406683bd0ad611dc9e9804321660a1c443822501c248bc029844b126501fe056849300fe039a090c0a90232216c6f88dde815302a4160806b04ba0ef432980cd054a05240a7843b056e048434c42b7877a194c1af80cd054a0cfc21d82dc84bb02a4160806b067e194c0a4814f00aa145421d80cd05320d7c1de8fe50346065c09081110446097439291f30f7a369208ec99b03b62dda054c2b726a602a4050811d071a0cfc49d93ce85eb2ad42458a96856f06fc08c8808846b25d40ed8a84844f2a1c0ed897683571c2c5404119858204640aac5cf03fd0466160811920f201aa08cc2270e720cec0df82c120f204640c784d30aa206ac422811d0906188c0aa80b901260a6c19e82b7162e250c42791d50add06ae1609079031e0464113833b070606fc14d80b91b4e0bd415a832915421544013884f11062224445904b106a1f4c37b823512f22ab40f081ab09464dfc17143298aa21ce40df89611486291c1c086f7147622542188885162e247c04084930d82361417187170b76113217acda701720a6c1609079031e0464113833b037e0adc5178551004e220c82586f714650ade2a88a43148e28dc51f86f70dfa128c44b84310f162c5c34f84d884770dfc42842278c6a0b0411385cf00d5089e14d833b037e0b0483c84f90172369c08c818f148a2ad44bb8ab91216154410b828d06fa0eac15c8d190c9e2c5c4328a97112a05dc0408493017e1ea408093768433030415b41bf83a6075410c8923067e089c396823b26a6024c8318507023a086442d838d037e07542aa819d05820bd419e8b170c560ca49ba8119075213145824329865231e219ec33f0d7d0ca62aa8dfd10710bd610c81d51579089e10c822703aa321211dc1d5039e277410cc29b037f07540e982f512460ca442282f510b6089c0ea81bf02aa103410c8b7d18ea323461e86e719110866194822705ea06fc206815503aa32044b58c3a837f4d4c049833f023a211442d838d03aa15540ce8ca1170e31f4647872d02aa10349998c45192a220c44683a5028a128c3d9883d1056131411d81bf09ae13646a382190b961e92194c1d5039e277417ac2c107060cf417a935503fd0bd631a84c6844f37bc0dd822705ea0e3c0ea81cf0aaa15ac45c86e121aa48fc86c85a313c610d419f850713be0ca44b489e51396278424581450ade212c41e8d150de61c8c8c0875c85eb0b044f5833b259607fa113c1d503a606ec27c895910b64dac4228921125e00bc49282f5044e245c4b5c1450e6d256627c895783aa1eea246c48d13d9250e425884d209622144a1933314e22a4c3ca8a98928729dc55c8795156124ee03c8d552231055619881548bc319742f093e6923f416c9ef896091b741f49ef405d80ba3d7216ed10f06a20b721afc653029e052402a8513087603341de807d1b76236c34c42dda21e0d7c072425d85ba097248acbaf13991f5e3bb894c8eab23643bb88ca88a3255c3b88926818f1d543eb40a58446031c22880a50121242624990ec920339f4041421184220a02331d0450cc50ac651782b1143923ee01a8df891cf44ec6bb47fd8ffa253a40fc5531c39173e19e85ce8847108c800427d819a0ef4443827d0ba225aa38bd3bd1b09014e029848d12951a6634c910686bf0d7c86744639c16118c33b867d2045118e8148687204910f606683bd03460a7410e838b087a02cc6b8846282c701940b141ff831e182403588e703fe24040e787171146239c6f78717053634d448a88fb0fda154440f890891f70a6c6f78d35109621348258885123e380c3ca88fb1bfe247248fc29b129d24563f6881f1a6a15444a1893f1c06226c41589098d2e15ba480c7171181239e38b8a150e2e228625688ca8fc31ddc24589d88e2f4f8438b829b0fda00d238bc1dd03a615ac2ad804b14f5162e2c585870e2d1df6295852d117919665548027147d0fce1f9892b0ee624b2184c77d0ef20c2217ac54b123d093612681d3039e22da126c8d303b225c20c7c18f0cb201ac54e81d3039e093447386b913f9093654e81d3039e251c31a89fc831f1964304806b049a063c22a80b9005d063e22a802f06760bd422a802f031e131e0e78986898b))) (q (q (ReplayFast.packedGroup 6 0x434674414780ea2f92086c01900ea01ac2dc84fd27da051c086811d09222f840cf89d303b630fa0cfc81f0566067c64a8b7f13c232441bb819b06cd067e1d1836f0642338c386889d03b6204418290f8823b1294104410d803201d4334806b0b72043408e819f0a5a273a0cfc55118ba311c2188c58823b047427a84f70a5a067c4f482dd153e26620cfc3a305660dbc190830502aa43e425989a4823b154408e819f170e2e0c2188b76833f085c1bb8c871a9e3a2c3ad411d8aa2067c0ed811d134a10c44d0419f86de0a2c0aa846083070dbc0aa410d803201d403585b9179204340ed8992828f1b7c040871307e2124c222863b094d043619e81db136101d602a8653014a14440a7814915e501ce1908b64803301d400c83c10ace39548b2814923ce2d0c08d84730c4601f40398e69021a336c0a38197063e31fc5b28b96828f01d42dc8073196d043603a81b317be01ce00c8075162201cc0358db103ca39a40868be1190233845cc822518ad043603a801922ca05248f38b4300fa07940b18b1100e601ac2dc81391b6239a42a8810d028e060c5668883107a2d1c68a4183890a32f4658848b1bba33920a3c5270ade211c4298b9d18b632140a1c811037d04362a88075003245940a491e7168601f40f281630782159c72a8473162201cc03585b91b6239a40868b5517ca04a44238be3090a121c6ee8bd0821b15445dd8bc7091e2f6c1908847030612143ee407385320062014c3b3070e01cc9c98b45168633f200cc07507ee00645cb8cd700ea0aec00c802900be06cc03585b906ee043466e814305e2220a0a1c3ab02860ae41ee8cef017232320a1d38718ea331405c802707c5043615d8019080e31fa014c1b317bd006615d807503660fdc40f85b9003201ac5bd83b30172340c5c68b9d1a762e6a00cc2bb00ea06cc03583f7103e16e400c837d0052338c04b8acd1106412c68c8c810172337a04bcc930652332a014c3f7080e320200cc2bb00ea017c1b08afb0946149c0d9806b07ee207c2dc81a9037605cc1c083830f2a1cdc44a8899028e050c26188851c12077c566819f0f6a32f43c081e3021a0f9c04b801900510e0e6438cbf19d202e40948ce68703128c2939367080e04046438795112a130c25c86c127050d8603a805f03662ef415d807503662f241c383b300e62f9c39b813910da476408d8b42857701d415d8b9700be06cc03585b907ee0d8462f8be919820c841c08b6519d50d8602f81b300d616e456c836118aa0a2c1b7832102aa33c45b28cc686c306cc02f806b26ce421c080809306c2315215dcac300ea017c0d9806b07ee0aec1be838118ae0a2c9708ce0870306cc02f806b07ee4d9c843810101260d8462b437d83660fdc5f042bb80be06cc03585b909460aec145821706fa0e046248c5b0fb22d921c0c28b06de05549708ce886fb149c9b390870202024c9c193350d82184425c87f126f10d8610b828b06de0c843f58615059a203436087d11ba6205215dc05f036616e415d8be717a62ef45f285f90f290aee251852700be06cc03593672706040436084b910761e441668bbc80bf06cc82b840b07720ce4283805f069e0aec38a433d86de0a445f38155177906ce02a8653019a141c289814f029211cc4b981b300250cee3e38c8685bb27a43ca89ca856f0ee415b424797fe1e5461541a7842e0e8c63d407580ea091c0d381db22ca479c0628dbb00fa07942b5854d160d069e03a916523ce03146dd807d053207941238db10ad6069c2a689dc834f01ac1b7899f139e26ac14583210f8901d616e81db033601d4123804f19ba32dc63f83b3034e01ac5cb8bdf0756085c05c8d03057231ec67242f1a0961e5462a42dd80ea27ea16bc28b02ab0c8442a4075848e27cc027898703b601d43e3815505ae0b7417881a7080e0ca43d88b9886532fc45d283ab01720ae467942f18f8e32e216ec7c7174e33343d8840719ed0b5e3e38267809e30820aac7c7103e128c0aa810b0a36099c16e82d70916101c05c8ce485af042c251851b05ad0b76397810b0946146c0cd856f1096213428287a9098614cc25b845b05af101c65e426782aa042c251851b0f8e207c133884d0ade32fc2458ce7163633a2133c3b30f52099c9558d031759099e2038cd482ab1f1c40f83b3009e01ac1af8653019a10ec150813901da12140aa873717f905560278b69183e20e46818c3480eb055464380750d36013c1338c7316f635643978c3b180e2f2203ac0751901099e0358075181105560aa804f180a042c39784a30aa2066c1338c7316f613cc95542678ade21346398b7b0f524aaa0aac4a30aa2134c0cd804f18fa2e1c60792ab02161e9c3d587a9106a21340aa856f08ae3a7428241a786be194c06682a1029e05240728267034d09f61bb89a913b62734145832121f1091e1238987165e1f1c598827d00d6042c251851b080e2cda15bc151032a017c03e82bb167d0a4e68c8ce484fb0d7c32980cd0542053c0a4847901c9091e123898684bb328428f8c94848f076c583422585164b820dfc3210c2906de268824682ab323c90b8c94824330ec6408e091c6d02b6145897a81530dbc9cd8a0500a6017444e881107a20c844bf405d8f1226aa029c3f506c1013e029852d0a4e14a402e80a910b6014c29685270a520174054804f0ad6) (ReplayFast.packedGroup 6 0x213c0ed8c690172311208ec097001201d400c873910ea044c4eb89151c9a220a056c0ad021b10ec004810d03b630ea056c00902a20062004c019015201d404b8009015a01ac43a89fd023a154c1bd813d171e2d5c64b8ba30172076c5bf413d874e154c0cd806b06f60acc0ed8121266631ec441821720962f2c3ac80b90921048663b8bd701720d9c664411d83362e9c66681a717e502b6004801910ea088c0ed81e48013025c056806b06f614ac08e8795112a22143a083a70566002439c8121266604f405c8d2e827b02b40358097023a1e5444a800905660e9c09087391815048604b872d00d60dec00c887500ea2214090819b06961ce40a180b9027a085c5c6414396f24a1c5e341218e7204846929333248602e44d04121933a276c01380b913e90476056806b0012025c03a801910ea281408e80b9197e2e7c04c8ce7109e2f9a08ec19b170e31f40d38bce817b085c63d40ad828600240868c8680130bb404b873900ea006443a83c506ea002403580bd0f2a055444a889d03b62214408811d015a0af208ec27d133902f619081db134a27e45b289b48013006417680970a5601d443a804f077a015432980cd06be050c2888507029e052400481db07360dd439c89c9134a27e450c8cb506420a4498740a99ffe032406290a902a62a0c08e409780ea006404b8113017a04840cf80a9041206fc13383ab0572097c05c8c43182630fa054c1db0151067e0898b7304d22dba054c0bd0032025c0f1811310ea274c4ea8225182602a2090c11318b902f6089809716da01d404b80bd033e066c26980190226076c0df806b0412086c1d582b904be02e4090425f98ce13f4620421b978613f45dc42099872101c62841bf8226043461d419f8032044c43a8997033e06fa089c43b022506fe4ea84fd1395067e00c8875078a054403581130436269a0a8c8750876273a05ec097003221d405e825f022631ac4eb84fd0525025e00c8151012e067c10484fd04d22dfa0cfc1db003221d44cf409780ea05440df855303c60acc1d3801906ee067c0cd81db03ca099c1b38e09112a1d5c37991b1012e13f440b8c9084cf12c415b87c71fca099c5e642b7945a2f2a0f2c42f021a32020cfc151003221d40cf81e509fa2784134cfe504cf0d3491f419f82a206fc0f183770566006443a8321044a067c30a880b209609a4379805d102e280a112c8750445067e43a81a3135e067c4d94223885e27f20f1c06b085e099a0dfc1510032068c0df8ba7033e2eb20dfc01902a206fc11180bd03c602e464a8c131941088e00c815103b606fe43a81a31426286c0cfc5651fca054c25284e522821cc42a1834d033e148a0a8c01910ea054412f806b037e088c11281db16f60ecc6818b9c844b268c27e899906de02b40aa4223837e1e5444a872f003221d40a8825f00d60acc1d18e99250d06fe5cf801910ea05440df82bb03c7097c035837705660e8c03a81db03c60ecc6818ce883c714b40cd8c7d193e026430d848b148224a43ea8503214106fe43a8a0482a302f40a1897d017a076c0a18bc90766340c5f2414382860acc3ca88970fe622543d486fd074e006403a80550ca603340d9835f0a2604e40a7882f05fe0c7c086819726860404111809101262c144c0852906f206b20a1c04f00d606cc08689bf03b63012089c339056d02f600c811317f213f49988bcf03b626d2004c2a501ca02f40048698822706cc5028225021b0a846564075809e00640898151037e315c0f185b9009e006403a806b022605440df8ce3021a02e45cc814303fb076c64041438f5e27840a1889c821b078c2dc804f003201d40358113021a05440df8ce30756124438688951732221470480270336283a0f1c019037e054403a8be0837f047424981e282a3013c00c8113021a01d403585b902a206fc16a80b903fa2db410dc9cf0336134c0ed812083fb02e433783ab06f614ac396845505661bf43ca8895112e22143f987410e7e1b1c36282d7133e066c1a5821b0c42218c3bf81fd05fa0c8455e42d78f2a2254704819b05ae277216ac2d50032013c0898afa85ab00642dc804f00ea044c086806b06f605440df82d5033615442958795112a2214704905b0e821b043088713171610c45cd42d58aa2134c29587af112a226c442882b0e821cfc30886c10e262804246856e837f006403a85b9135606fc05c81db179106fe00c85b9009e01d4089810d00d60dec0a889ab1c9e15442958895110a416c3a086c10c221c4c5f1861908862d420a8c1bf02a20aee05c82248527076c622422583b6321a0a8c04f0032044c62e8019009e044c086815100ea01ac0df8b9f07460acc0cd837b0e5a085c4008883004e339a0dfc5b91409054600c807517cd044e2a09057271e102c0a88513018a166c0898871002642a403e9264833f177c3034147897e00fa086c5b90032013c03a806b021a051c0cf80b9092e0b540f18c85037e076c50841e39fca3ffc1ab86b0837f06fc0ed89a305ae27520dfc1db1435067e00c810d028e01d403585b9033e06fc0f18553052622540f2819b0412382463187c7188508265d287c7170907964f387c71421078e19d8ce2837f013c89e832b19d2154c149889d102243e419081db13a9067e00c8075021a051c03585b9033e316c3ca88951406066c7048b9c833f)) (q (ReplayFast.packedGroup 6 0x5de09e8201068202244538555039e1b5c58b413d82420ddc04480170402002409e870f14660ac45178a23143e220c14686f8827b0d0415088a7162e28cc2a98a310c5628ba090c0890012013c090813d0aaa0bbc0e789c5025226f209eca6b14d22984536855302510486100834101124ecc027812105de04f4304817705ca073c4e24177839e272209ec55506820a8445382f0824302249d982010012013c5358a6914da36ac0f18553110618ac8258a5f03560a844534089840202e410080170f0e080400b808926ce421c49b807902ae03061a081948113022406083770aaa06741008389009e0d049aa926d1fa63dcc16181cf05ad0306044804f0279022600b82010f0e00240278a2106ee08041c48009009e0d049aa926d1d323dcc7e982c3145e287c51993dd06cd005e10080b90402048414a81770aaa030400b85290526022441c8b3b033a099c2518b4081130a4c0448b48852705dc2aa8017091604a430d8201011204841238add1a7a2d320bbc0c10242022400b820100120a540d48529078a05cc9eb824702ba4ccc0948883156e2abc5548a552096128c0ef83ab0eae1c3414987b50dea1bec32883e50b0903060908201052a013c0048017011203040908201048e05dc3044247870e0d049aa41778aaa013c1d48aef02520ae461a4121809e005c0448009024205dc2aa81cf048e28240948a0a848f073c2aa819d048e14a450b883904ce128c5074267a666220c39691fd0525091e0e78555043304a45014177802a15444b88aa70f622ac200ac01512ea04a44bb40158a5211540bb82f5002a2aaa0bbc7b102522aa20aec45515720bd455a831114ad04860608555039e271c09489c48183299c2a88a6b025229a2044c2010172013c0048201002e0304090808927ae05dc0ae8b410402013c0448389259a31640a28b3b0e6e2d2a0aec377210e024c294861b091605742b7884d1006130c23484ff26ce04041c4834126aa4e0c9bf8ad882ef02241c48177185a30a461992cd12d631620bbd08701260224294861b091613ec2b7889b109a200c23484ff184215bc42684c326ce04041c492cd27064dfc1234121944228bc1bb9087012605741c4834126aa287a060c0c10402005c027812102ee073c4c5417784020e2439c83411a064b344f59355073205dc10c81cf141108660e78c5912d628620bbc5550a52122c2b7884d0f5205dc0e78631057228320bbd2ab12fe25ac4c8412187120d0496689eb05a903061008389002e0024027812104020d044f580c0802b005495540c184020e2400b8009009e0d0468192cd26aa0e640bb821912de2aa40608a50843308644ba8ab714ea380452a42198c36122c10c89632542292a090c96514d203041a093550c11005e10080b904020b743f68121270e099c00b8cc919960e1c3f68295068233349aa82e517ad005e027820105fe1fb49c38387002e330c66282950682331c9aa82e517a9005e10082950aaa08043f68305066a32f428f88470202005a182c201070e1fb41a09355060a31645dd8c5305ca3142182c96b197d0bfe3f69387183630741c387ed052a0d0460f935505ca1822133c12104020b743f693870012013c53084e115222a5c54986c90946078c28f8551111204044238835096a0f7c1334121840202e416e82ff0012013c100808927ae1fb41c38a29033a394409083051986331c62583410f3e4d545ea412186ee0e1c3f683c5189a33341a082b326aa0482182c201009e02243f68b2d12d62be217fc04f040202241c387ed00124b345fd8a61182e30644b58c1e85fb0acc3968377159a220c400821712f90bc60e789c50c5626ea177c1cf138d0b560e782d485db042c28f4177868205dc0409191032a03d40b842dd8012131c51442d792fa26441b3898c85ab27244e089c312d626da15ec5fd19b10aee2a88555150108061008b06856f18745c8429395be4cca13ed3290ac509a61cd93e884cf121454b8647152a2a2c30c8081089a065c38f902a84bf12bc93f4225867222aa111d367021e421c2a5873103424cd4841856908de163c714421b85de320a104c1d5154508060ea81eb801228a20f2c82d149d078e02780270e7e19643648a68837f06540dbc0f5026906ae5348a6d07da18220d3c497054a197413a86ff1149067e0048a3c82ab4aac3d68a4082a7013c5b1415183d60d442f0414f839e29f20a3c71d0355050e0ea8808827b073c4df40ad8af602b208ecdc5214d0436159832108e9040e08f8545227e13243718d6e817b412c02e8a04812f12a410090a680eb048c1fc84cc803345948f380c51b7601f41e085671caa42a40a48299015221d404b8af30a8211e41fc8519028d0026004916523ce03146dd807d053200640548875009e15ac03a8097a2ca05241e08db123ce1ccc0d1854d012e02b41cb81b721dd02b68778d650c0a482a04bc57b0e6901d6004916523ce03146dd807d0782159c72a80192152052423c83f9007e42a49a181030999002608e80ad0012025c03a8019015221d40898c4d18ca2dbc4e98553021a02f208ec0ad003202a443a81db13f902b608e8097015a01ac1bd8551001201d4089813d0286312405e8b6b169e02e464b8b70817b01ac1bd80bd01722ef464b8c58817b066c6ac80bd1771050e0ed811c827b2dd46298bc50132) (ReplayFast.packedGroup 6 0x254c0858f388547015c0a9894d0e5e0b0400280f302a613f414b8389259649b409889031e720eac69988f51d323dcc162889484cf033415086cc80a3054c6f6400584ce083c02880f302a6074c0ee81d9054614ac00287ed10b62972002c0f302a615ac45c8965000a07fa151c2a30fda4da418842a38ad60c149f588b880a303cc107806b00a2013c178826703ba076415189b8841f0ca407982dd05ee2d9c058826705fe0c3424b84d302a6074c0ee81c914fe083c0b583eb14de0c8c9cc8f4c85bb0ca413382ff01e6054c0e981d912be0d2439c82c10fc60b72194c2ff04ce0c3407984d303a6077419487ed14fa03cc3f6849702a631fc08bc2e9069a072405881168653099c0ec81530ad60ca4710897f0f0a1fba194c267063307640ee89dc8623074c0ee8a86860b074c43042ff84ce03cc0ee82ff0fda098c64242ff83b20774079898127d6263a17ed36901e5083e89c90c10e12169432a820f0daa483431342f582a62532178c2a5019a33d208cc1531245001608c80b300090bbe0ff815d039e22a2172c15309590b7639a879c85af23440ea8924818703cc1748351069a072408080b109a6054c169851f05aa41dc0e080e7018600b40b042d595ee2512169d3691299015e0a98056859f24b40ea88d88587230c0ea88f08553159c1dd426782a6238a057d1e7019245945c980af0722099c7d080f5005a18a2123c51f128908366ff8e46821b2554495895b021a31620f7c92703b622da0f6c9190f2a24e20d8c8fd11f223c408688ee82ef151439991650f2e479c2b383c11ada03243df8b2524c243ba079c15301e6238a0aec1ff00d6231a0a9c0010e8a00220a1c28f15a9048e0748daf0de104766a78c868003000458340c19ab22f3c1d18c448003076c00040979a9e2f2201ed1e722ca1e4c06480c5029236ec0c59315278a00f412b40898352073c11a4001812e15540448009130e42b40578001055634e4077848525de1ae41548c0c817b1c1c2738562812f02240008009130e029c1548a7c8113002400082ab130e34e405780ef03aa0e4417490ad036212743c186b9014e2c5c0448a611cb22992044c009130e029c97780af072206c485682e900020aac69c80ef093a1e0c24281d50202025c0448009130e075405390ad1535025e54b8e59155501d6155820d23ce459406480c50c6605246dd931503d9014631c8597048e02cc028405d9a860302000c0090e8a000403a809700ba2c3c00492ef0d7221246028c73091615542928e2f1909017602e8a7d012f01d400480af072206c408090ad0d724bbc69c805d0002075404b80bd156a2aa456686c90a3e222455787e9059a2b4c62c40bd80124bbc05786b9049e42b41c881b1020234e40ea8097017a075408e812302862b4c54e4143851e0e740ea8aa314e62c8454d412383aa15441618aa2823b294452b8acd0d92147c4448a530fd22b4c1668a48817b2a5c5268a910a3e0a3c9708a9315a629c204bc1d514c501d64ee814300bb002405389dd0012029c5008009014e01746d885dd02a601d41348a031356079c4478811051e096c4e740758012029c000898480bb00240538a0100121774053800100ba01d40f380bd110501d600480a713e1017600480a702ba00042948009014e07bc2f285dd02a6044c02e856e8003002405d89dd001202ec0a18455001202ec0ae80b30346054c0bb82c123ce45941e08db1018a36ec03e800113ba002405d81530bba0b3c500400182460fe403a803f023a025c00042cf93560a3c4fd92e1139d011e0238500858714d43f042b98ee618aa151c2a3195d0ac61bc82ce843f499c10f429fa7c22522149c55707d109a613c85c884cf029c1b1419f800e067a008c00d0021096e1b78268848f1f8c627421986a6096a0f8c17303e1080638084aa83ff0b040ff418f8582063a01ac173006903ce0b980f28097115402541eb82e60a7a0f1c39324a106ae3b3931c833f002c6514011802225ca0bbca010012177433489ab0f3228120aec17703b631cc0ed815d190905de4f88a0302bb0a5c004405d90a62044425904b00ba27a41b789b513ae0a3c13441538bba01aa004c1eb039e080400482d3130d04f606c8e12825315443154121a78a2c5a004c12100122e5a090c12101720802090c00917360024090812902ba15540a9820106820e1c9aa813d0fda05dc5ce837b192e2d520bbcb951a1e2d4a0aec0090252080414a8b9e827b08041a0838726aa1fb414a93351a064b74308839905122b1c5658abb1582193c9a84129801204840e7899e824300240cf40899a6e211a00bc01700cf4e5411886ca802f3db40338fa4802b12640cb40098402005c3c382010172005c1008089002a1fb41238009009e1c3c090819d0aaa04f41bb815d0e5a04a456d8b3b15fa0ea410b906f159904a6013812911062cb456a904b0ded05761bb8aff16922d343748adc827b2bc4577812915cd04860908a2f144e4f740944121952e2ae42a9815c802b00240448121027a00542aa81cf131a08644c240159466154c00a8a26827b005c09e8ad30632208404090b0827b04f40ce812104020d040448177075a06ac0e78989131e0bf44bf41ab8aaa022410082a1114e073c4c6898f0c56260a0bbc13d0242080404481770542073c0ce8a1b136a28344eb83a905f9)))) (q (q (q (ReplayFast.packedGroup 6 0x15c086824b02a104360148057020607fc08687e3072e29f40adc7e30119043602b8150820718fc0d381030ea902d63f1873480af015c014895680af02d402b80290af609e430783cf03b60f1c404857d21de479c8b286f30c9a02fc09c89fb133e26ac061cd150e0644ba05ac74f0cde015c39c877b113e1edc2bd824b04f2168c0b981df014b31cc53e8b7b18fe30142be916525561bcc09c830280af015c0ea80290f76015e02b863f005229f43bb822681274724208806180c2039202bc02900ae29f43bb8aa280af01ac03a82c10e6900a605280b500ae1fb430180351b02029499a93830b6202d402b87ed25de19142c8854b23b6219c30187310342134c2b593310052043c2578d2680bf28bc3b68a3280af02d4052805f00ae4da447d4057814a4da4052938d00ae017c0ff80b525de224c086405f816a0294977805726d24cc49b58893021a2eac9c193350da621ec9b3810f210e1cc426984af035e040404986110d8215ac2b4806b00be030c3bc877118d205845fb40c380d60ddc06193c30946320c25c876d106e423c5e7410da6ce040499a9087012618449c186c11cd2197c086877918b2075452a8a4302b629a2086d3c31792301463f8c8316f6128c146821706ee12e43f88238816b029499a854b0e620684269856b016a0ab43018b1b199e219c8ed81b109fa49f407c8d26816b029413180b5006a04346fb817683634cc41114177814a098c0a8810d816a029402b84d30ad64cc4086822302df1dc49b3810f272601ac59f8be70ee24e0c2a582510d822c040b0c15b173d0436052936704c64cc4843893700f204040499383072a27bc99a86110d820af41a293c3160a31fc25184b9106e209c6a68466816b0294131810d016a07540a840b5814a098c734810d0206015c0ff80b50a9609449c186c1118e232c46188c51192056e1b7908726ce024c0808840821b04340ea8b06821b029402b8e690a9609449c186c1016f4dac0b78a2514c628f450f836f26ce040484380930fd60b3451140a58ad6029405b815b0fda0e7c1f98161164e0c240bb80a502b61fb43bb810c82c302dc052815b0fda0fcc2b5839f00ae07fc269816103a60c220bbc73b03a232720b0d1651c0e07244038fa082b702dc052815b006a34d20adc0a5016e056c02b81ff047e05840bb8a9703a625020bbc04b11d505863b9816102ee074c49f4177809623a20b0c8d700962a520adc27100960fca05bc0a51b7a0a540528d93021a029605280b70fda239a05bc0a5006a23b405c80a511cd02be3648856814b029417b8b67014f029c58340a596ce029405781030fae02945b38150815f015c05281ff16ce134c035817721de381c8b2857d23ce02bc32681390de602fc0a88777016d054636c8922814f1ddc10440a5814a1ddc10480a50eee015c03590ef1c0e45942be80a723ce193409c86f3017e02de1e383cf17ca2e743fa8c5a814b2d9c5834057814a015c9b480b7266a4e0c2d88395077e1ccc0d08def0c3e07cc3698d7d26524f9c89c86bd26cd02de1ca8275054a19740a888e10ba61abc06a908680af02dc3bb8057041104ae0a591d2816f0db405b810d8bc6320a05bc0a500ae0db405b81a71246040e025812a816f02949ba85130a0e144413a86f30cba0a9402b836d049e418c05b8c85180a29f46398b7b0c3a4cb418a8c3b0206051463f8d1510861d0a05bc0b1092e1a5405b824908f61004356410382064dea052c05706da043405281d5151102960ad810d0ee20294065894e821b04340adc36d11cd0436052810d06da032c491410da66a4e0c1ca854b0e62029402b836d0342134c2b58df9036a1b4c449936710f6043c12f40c399161db464740a583ba0db406180a50ed2321a061d3690069029602b836d0621015e1b6856b03660a643298057006a38ac3fe405785320db41789369073d01460a9805100d62444079843d009d0146079815300ae01440528b270392040412340a580a20a6402b82a3014a0bb40a98944814b03cc2a080510782159c399800509a6054c0528e0700a102963df844f1ac90146079815300a21fb4491805700a203cc0e481010a3e054c061894502a6134c002805101e61fb402b81c90202147c3298139014a015428980bb01621e5c48481b10252237a061c05700a203cc0e481010a3e0ba41a680bb0fda0014269815301860b542428493038204e4052810d11ee1e5c0d8410d8a5604a414884d5047502964a8879702190146028805706f61ce439682c1000a154407981530546066c1768215019a015432985110a0e056c08c82a1041a3444052816111ea07b448d41618a5603cc0a9895311fa04a40b041ed9c82009a0b0c5ef22561b0447988db03d90296002820d0e7203cc0a98267014a124c47b81291269056e3298139019a0ef4495895b12a20a84052891d05660e9c3ca86fd060222540fd862f0695029610682a100aa144c2838653014a102c969815b02c20d4423c83f908664214240421580ae0144151819b06f614ac00280f302a60b14491894f1206241c44a8885004e1d0447a8611070a0a9c6ff80b304b2246c10a9128858b00140a9894a8547054c459405780ae0bd42b381a3000a134c07985470cc248946b290ef0b22113c9cb8427095d015e079815305a60b040a980570546257445f84fd0262) (ReplayFast.packedGroup 6 0x3cc0a98009004e07240808029008e074c540851f14fd011e00c82d70a3e249a014c3111259009e00c82fc8013006407987ed00120a640a993e080130064004806b02a605da004c009076a08641c482c1004e00a4004804703a6180c4af40478052002400c81530c0622ca014c0090f0e00a420383688053076400483b5039e340c46040278afa27ac67c916523ce0234187871b0e7a09049f84009803200240b981f103fe1fb41018019001207c43f6802700521e1c4fe402983b20022013c019001207c43f6817300520ed439984d303b2009c18680470ace381c8778d650c161efc2a08988808f002400c81d903e21fb43004027803200240ec81f10fda280a004c8e325f2011c58880470032002401380510f0e2412013c0190012013c023804b0ff201ac0138019001200a402b402780a222cc0cd80270f0e23e2013c01900a21cb40138217110649544a381651235015e028878712a9012e00c8009129900be00c802e808f0064017801900123862017c7ed01e500a65b3801900520d24079402980521e1c00c8005049900a600c806f0011006600c802900ae00bc3f6804b008e1d943164057803200a402b92dd00ba101c025804700be073c4c8876d10e501769c990870142037402e40578096011c6de404b803200a405c802f27d61fb4023810703b223b2023c0190f0e00a60148b308033019c00c8beb008e012c13d80670ef2006402b936900e9015e023804b00ce1de400c827b00ae0f5c0ad407583aa08d2033c0191b1e012c2b5827b050a0d340338089005d019e0258285069a1c1c023856326fa0064033814d02ae01d423c82972426439c2ed85d1087e365415780ef08e202969e28b0280eb012c023801900ae277413d814e80cf0a141ab8201069a1c1c2b185bd1ab61b743a440578a96212413e404b8052006431e8074808f031c00cc047014a195c02587710032015c01780cb08c1015e00c8047014a195c01a804b0ee200a422880cb00ad012e023804b00ea27740e7842f1449012e0238029014a195c065802f0095011e02380670ee200642304067808e019c6ef40478032011c033802f04c6239a033c01900ce011c387885907ee029c0ea8bec80cf011c014818f014a019c15582610c6e094498281410da6142428381e30442164c11585f309ce1aa2033c019008e1c3c05280a700ce37241a68fe52761019e0338019008e1c3c05280a72761019e00c80470e1e02940538c13018200a40c7806b1fca0d349368ad11ffe2dec639856d00ce02b457a4067893a036c06a8067161226049508b02815b085c73889810d9e2c22053c73103420fdc1ca9383266a421c9b383c30489029600c88e6808f00a40528019008e098c03a877100ad0296014801900ea1dc405281d515650296014801900ea1dc401a8451008e05bc02bc1db1425011e68085950ee233da00cc01900524df43078046803300a400c80570496029402581dd03aa07bc73488d28097249c0258c7680af00642b58057005e09ec142834d01130ba445c40578052011a00cc0290032022402b8147014b2d841428357069a080431292fb1b2d022600c802900ae4e0c97790830d822d8435a80b680eb00a46404057814e0066014818f0e6615ac0d1827b00ea11642b3857d21de479c00c9165011e052435d852303fa011c2a589fc808f20946404029814a0224056804700ae00a496580fa815b0ec415092b707b60d4419b866c8113011c04487791b19022602b80471c0a320a023c0a501124b2c0148057014a02b40238773053204e2023c299008d02b605284170113029414c80ad01121de40a74089814a0a640568057011102b60528057005202b43bc87730186040c9658a02820722b4084866103d5030e0528417015a1de408140a5821a030c0ff8057005202940b081271389029608680a50eda00a44c881d9018604346a980a5814a069c1c492cd014a069c27e810d0186015c01481b103b2015c061894a8363286462c88bb0d4228220d3c057021a36f20bbc1ff02ee074c531417783fe24420b0c1d905dd043608680c300524f8209cc3051c362182086c0a50186015c01484d306d204343b98a0303b22532086ca0103b223a2061c0a50272030c02b8029021a1db402f81cf132104e605283b51a06030c3b98b3681f703ec0e78d3e821b101c6de40c380ae2cd2056c05700522802052c0a5021a015c01484d30ad622e40b087790eda05dc0ec8df911fe09a4703857d21de479c8b280ad11e21f6c48b86f30c9a02fc09c89250746030a0bbc731115a27a40f58e070ace43bc1e08d650a8e342a0b0d05d03b207744f2415b8ef22802052c057005202943bc81db1401029601487bb014a29f20a8cbbf036d02960a8876d021a02941348c86814b015c0a8876d021a00a4643806b0582134c2b591650032052422f806b058202944ee415180ae320a086c057018d042620187790eee285a02bc057017200a40fc80570052041c05c8764820f389405c856b020e0d2414f410783d6228a02bcb070ee2015c0148460820b1b4405a8106820700a44ee40b5820a04244ef405780ae00a405a81bb0f3902d602b8029021a02d412583d2816b04343bb80570052040c0ff80b502a21f8c1cb815b03ae1d520a8c10d0052015c3bb8150816b22f44bb80b503d505460f5894c821b)) (q (ReplayFast.packedGroup 6 0x1a3c345867f1fce3fa47f585a922ed015e02b805f877e49d202bcd1b26e1015614486b7045e08c4776405180021a8c32385831665013e29f8d408097122444040198a6e1cb40cd8018807b0014014d2ff00521ccc98485c10812143c29d85390af2126c4c3804b009e391495383c122ca479c2be90ef16be35940a480d501b21c147cf910d0b1218341b5839704ae006c0f080e9007a0c7c6088ca519521dd4158404f8096261c014857909364c2429c850f0812170439992ff009e4a9c1e0916523ce15f48778b5f1aca052406c87051f3e44342c4860d06d60e5c00d80e9007a2c7c3ba8728809f07345158aa3153a298c30b810b0be1012e014804f0af2126c98485390a1e10242e0873325fe4a9c1e0916523ce15f48778b5f1aca052406c87051f3e44342c4860d06d60e5c00d80e9007a2c72014d2ff005600a429e8acf0af215d424a849b0a220154028857909361254242804b039a2a3c30d8a63151a4a8454d4051940a28044f8876f0c3627b44fd83e1008f3fbc9d6902e805300ac4c3802900a2015c0238c3515724a9c3338bf919aa05542d38cf0808f011c3338a32808f1dd4409888f1022222c3e986190a6e0a4402f804704b62a640898c5280bf29b460f92a714822eda02bc1cd130d01460cd837125fe33fc619872d039a2adc08992a70cce4e6c6348bf719a60acc1458217013218743e740298056261c028876f00ae073402f8c2f1562044c953866718c62fc46658321013200a202fc76f074214dc30c88e510262a7461081130cce0c840238c4c80af073402b876f052230940c18aa30226316a02bc76f0a6e186440988832096380c3ca8057008e01743338a2880bb2f4c9538a8e80af298c0898bfc80a34bfc0288cf3185a1dac0e68aaf02264a9c3338c6117de01cc6644051839a4bfc02892a7154101460e692ff19ca4bfc3b5805700a2199c55040518ed64bfc0288a5517b2044c3f38bc080a31dac1d0819b042e31ec0284057a5fe29a4089866718021f9c60d402b930e00ac02b8acf039a2a7202bcce300ae01740e680750ede30846708a9d17c2335c089828f1a2d01761b98539039a017c02e8075a54e2a7202ed2ff0922017202fc6671539017602e848519c22f846538cb880bb448c2b98ab11526294c2a78c9680af4bfc66f402b930e4bac0158acf00ba14f42bc84950aea144424d80550a9e2b3c02f805680df4a2420891c92322064202fc76f090a0e4c64d909b0c22167402f821d053a16fc0e6806b05e62a32035c0df23d5017e0e68a4e805700ac59c405d839a2a92015d2eb130e00ac02e876f02264a9c033805f18b61dbc0c1828f15b9019e7018e4e80bf199c953876f112a22140f3805f0286060a02fc66702262be202ec02b06e6309433392a70aae2ec464b8c1480af073451e40558dbe4a5c9054051a5fe2ca2027c98700974bfc40e4047911a1e3c44587d305220dc404c9337035a0b1c1a340198216128c5668883111a14143c780190a6500d630d8a7a805f2c34017901108523f9a017c42d279100b63fb80048053186c32d40278eea1dac55b40198a621b2422d845d09761d0a004c6190c2e2de2002cb33000300040ed81dd00ea22cc002801901e601d400081dd03aa216c004815d00ce231a004c00500ea00040ee81d500ae00640798027001202ec002807500020774481894711ea0a2c1ae8165128a4b8448d402780ea12b40004009804e01d400081dd1299001600c80f300ea00040ee81d5078a15ac002805111ae22e442d80270162072405d88c70202011c161400180ea1d944c3802f0002012c01a8009005a0bc4004802d085e320400c8001009600d405d804f180a01bc000804b006a02ec058802d001210bc02a851303920404014865301ea033400c830d0f0a01743cb890900bd017600c804f00ea01bc6458b7d026604a403f8c6e8053006402787390002327c02e8b87025224246384009805e01d40378019005a01ac079804b0012001424b802918fe1c443a3400980122f24000827680eb00640a9406f80ea280c037801901124fac079406f80ea280c03a80892596280403780010cd207a44d5408980ea00640a98dde80eb00bc0138c8480df00040378001004e2642037cca1005e286a033c42f1225017e61b8c4102522daa02ec0010032323c12e8c0e80af233c217894680530d7408b4009990e000600080570052002400c856b02a6156c0794029800200a402bc29900d500a600c8153000200a40ea81dd118d00a600c81530002002452e81d312190006000802900120c62000c0290012006402b800100a209ec0f74001801200640004057805200249d84029803200a40a980f3016207740e480270176015c2b3805522ca0bdc02891e70c2603d401d89470e0e21ac32182f91b8a1e4c27140578052006417240478032054c16780f30a3e04a416b805d162d00a6014827b001200b66f2804a8053006407985490162054c0d082c100121ccc0148567078239a4593805522ca479c72a80bb05ee07240b180f51f4205b4862802d00721c2415486650c8612bc17c82c9272e2d7c8a780171c724f145bb4029803203cc058815300120aec023938d00ae00a405d805d162e086c29580190ade2134442875303a62a1415c8a3880bb124c23e4057803200241078c808097006408c40478032) (ReplayFast.packedGroup 6 0x2caa07dc61901f5050e65d8ac70c3a2d22082c5d5271502d608280b5137104e679881391e6505061fd93ad0b3101c67d180711f2504e620e8f2c826b46ac2ba413386fe18643b3826f0e81040e00c907a8193020424d80ee817b108476e404b885a108a00cc00500960aac14e82a725fa032405e864d0bea43bc04b81d7140200643278a04817b02f42bc92fd00960a9c5af9094817b02f42b08102825327c40e581d714f502f6094829d055619a405e8fea82531c9c09484850af104a614e82ab0cd2032409a8133025227fc20c8139248a3b840c2841f1f8504d614e82ab0cd2405414e82ab0cd202f497e804b054e036c24d8135162e04e4922871f05e64c342f441399dc210ac812413583864252099cedb030a3f22094c49b162d049609281e503a2025a092cfcf02f63d4a08ec61718e5045e284921e817b02f4081d2fd00960a9c84a40bd809615842bc80e101b6125424d91050386071c85f8359017a0ee410f9151267e201a064c04b11c502f61a68dcc816705ec0c28ebc810f1c9400d872a809700142f6804b05562cd2025c00501320a9c0258a7d0096026497e896d022e026458b829d0206021c059804b01920aac1448373143e02f45188a330356289a064c489151d03163e19245001e001c0ca8191067e04d205ec55f024a4c243ef85790192047428482fb278a02f40624117a5fa0a9c09941078b6e1d32025cb1725fa0a9c1448117020e04a40258133039a280a099c53d0b064ab401e404b8eea0dd40254129962e045c14e8103010e026405992fd0556193409481250c9e07345024129822e0a7497e8d30824b157c20d826b0192006c964811d2789041e08b829d0206021c04c80b325fa026472940b3892a02cc355810701ce033c200411d843e0fec1a68d62812f025c08e8bce810f0a9c5838229010e049408f80050a724c2499f802a822f0a9c5834087810e0384054c5790009021e0548103053a0014043849b032e06448a280e7067221ba054c127022e00140548495033d02a615582a7024e045c0058007000a040c0cb819101520ce499f8170815302640548c82824f14e40024117800a045c28884cb099216dc1ff8119892a15e208bd061249a040c9dd84a503720a9c08ac03d160d044e58986fd15e9043628591cc8213356c8a141078a7645f483041038e4e0012079c14b10b9034e03c807d01be03646ab880e819b20c441440c98abe0d6410e82211abe49d2062c40f2592176c20d40bfa6da238a058c0d923cd026604c800480b3016476140a990ea02a41368028813302643e0866f01322c5c8f380c522ca052440792a70f260f042b092a50ec635942bc858907f60bec9e240af8c320dfc1cd8291064a4c3a04ccb1701320064567866716722cdc591864f0912329a04cc03f160d0176773817f1e7500fe2f6805d0ffe0d9401f4067a75a35e201fc03f104615e406d92bc807f01742d387c71046031495c80b10262019c86d857901aa0364947803e80cf0174337827b015e191c9538669104615e406d846280bb208c06480af0afe006495385610cde01742358581057e359433385d90b1217b40af92a506b617fc1fd80f302be381c0b180b1100e020c9e28b19157e260c58a815515c90176953866f0cd2208c05f80af016200640af85a70cce0d9402e8099019a019c5c6864f0aae0a345d08767197903363278557133e0a345d087671405019e327866f0c8e019c697903f0ece2e72033c61b00cd026666e8a05197e2e7c0aa8c2680cf0a3404c8fb501a63c3202ec66f0c8e19a4248806700ba284c6668c3119da1ec45d3406799d628446658ba502aa30ba02ecd0d0d4d00662d392a717be019c05786670cde0d9432392a7020603340588823037600643b389ab00ba2d542bc809901aa3c3a00cc06706ca199c08180b1254e00640af8107021209ec4d78b570f622eca084c9b516ba1ec45db410797ba09ec5eb4019a54e040c333806706ca033400c88e31a122f9c14d8bb082074a9c0338be5015f0ecc4118561211a036c2bb40678b4e019a043c5610d85019e086801911c6021c03392a7020d021e04387f7254e2f82043c0670032128c04385ed0ac20f0472a92a7120606ec5e887c100ba14bc1f081d7135614fc97e8e69022a2d545f280af1761021e03381030eea128c00c92a712062f9c186829317622ef4043810783ae26aa081c067254e2f9c00c88e309461dbc14992a717ca2ef41dc81d70b9a26aa033d2a71791006608192a717ce199c08492d1254e2ef4953810700322f243b7806717c20fdc37589ab17620c8415991b70225019e953810700322f243b792d100ce225444281e702272b3c5f240198f8e2b3c0588be117ca26ac2ab87670032057c5d8410da54e2f7a081c103254e17b45e8410983760172081c1030376199c02e41038206041e9538561254a2f7a081c455083219bc56792a709620f845f2861721de35942c4860507f63fa2068c49f17050056068801481f7185c5c640f386821caa074c5872221033630c861716a5032e8598662818f267430c89f68187362451d8619152d03066a58a948177268465a89f481733c6c0de8f46816f4bfc00240b18bee0012056c03d0685029e3468dad0d021a4481c408d83ee1052044c18b180501fe1ba930e800300045c04075a04e3fbc20e900880e7))) (q (q (ReplayFast.packedGroup 6 0x4ce76180f71f1504967d180ff9f1603447c940bd87922c1a05ac0b5017a02d457a832315c5022e04580fe823b31fc0ae8c7281ff11b422940338b42001200ac0150065032603f853103a22a6a038c00525d6001408c80c901fe0ab41508019024a00142e08afb0192001407f82ad0542006408e855d00e24184092c6691672193c3238147207e1d9c59b411d823a00fc514411d966203fc1d180c9000a00641448559023a2cbc59b8ac30d4a18642bc8b39090a193c9c2411d828a15640648005055a0a8400c811d0bce418425186690b020a6c37984d9107e22140a38b370e862ba208ec0c901fe0064002828908d62cdc59c8ac30a6204ca064c00501fe00643a58acf01864b9c1ea80c915f62ba4514819d16622ce43cf8ac281ff0a8456b40c9a5d6001205ccd83082502861a0802880a714e49264029800a028419f805300522c1a029c071010200140c5810901720204002818d0aba01e407f818b01c6127c06c929d0c8208f46ad81a501a6014c09240b9800a15740c584e50a124ab2029c18b000a020408480d901be127c071880f021601f403c80a1047a13a406480d3023a46b42c3804303ea02e458381cd00a502e67af8ef30172025c0e6899f1e2208cc0de8f448213157408b84eb021104960f280a70cd24d8c7d3411d99a22352085c119000902860028089831a14fc823834f20ce037c0508117011103fe0c6818b000a15840e28357239601f406c8b43022e03fa036c06d162d03f62128b1681ef107c58b40d1883a2c5a057c775015d0006068800080530f140144067a4ce019a078c3c5007900fe01f80048187160c00240c1815622ba05ec327064a2b8205acdfb11b901c60388004814f0064157407585220a3c55d407184d61c1c95680590bda41ac6ad406b823a2c3a02cc55d026901364c8864f12f900e606180c0806742fc1738de3097a1bbc1ff8dcb20b100ae0538dad029e36b433d86851f69007e00280a9093600cc00f92e72391007e054803301b2037c00280190072013400f8561220a0ee443f401f872648fc01c8033009a265400280a908120e4c24a849b017a036406f8059162e4bf4983814d003208a40b785131b9e426c3a4807100f20634069811105be03c407b806b00560d6410e80970416179c6398c7f07c23bfc7c78f1d1efa3f7c7b2801f08fd01c6002803925fa160c098404da5ce001201cc00525ce00e400280a9006610241c98495093602f406c8059162e4bf4983814d0452426c3a485750a22144c038817301a601d40c5814b016a087412182e10bce35a4015809718e603f438c903318fe0f847de8f1d1efa3f7c7b28f2f058e01343fd40fd82722c244c0810b15c502d601980a9000a05341c9909b0032160c035407580f201f40c98dd502c901c600280a9006605342ba856107261d2484d840901b20164983801911c601d405a8071099e1c7c07e90e9050101c600280a9092a238c01983930072126c05e8059162e4bf400c8070816b01d400280a9092a238c019814d0aea15841c987490072102424d80bd01b2016458b92fd260e006410280fd0e3e01c62c1807080eb00140548033029a15d42b0849b02ad01c60388139016a0f3c03a40fd8cd2049201cc005015200cc1c9814d007102f601881068073426c2ba821323ed00ce1c9923f0072001497e839302de158407c80330b0606fc05e40f9832e06044714039800a00e4986406f81f203f40b64039872648fc0374033803200e40b1803280df053400280a909360e4c24a814125fa05bc2ae8b170b061c7c9e28411251201bc0adc2cb02b505be575800482db06440ad412d8a3a146426d84dd0639033e0bf8ee080b30014054849b092a4bf4983814d00320e4c9748049057e000c1ed908d0cd20d6412a8165019e02ac96e908d075e000c5678b1711c615d42ae816b0d660b6c096800f08220bcc02c867f1ea605e477040cf872602a4002800300320f6c846835902ca0124567825301ca0b64067910a82cb006406f90e504a5020e005800f0105058e00c80ab10f2033a0b0c28f15ad00be0178caa82bf3b140bf8f28820f454408383fe8197057c34780ca82bf3d1c33c8f42816b05cc05a404b8896012c58b415d87c22c5a09ec3fb275a04f20adc6b311c5055e00e831a82ab4ab48df4153a3e200120a4c6df241616849f984ed0af104f636e91f081db157400240e9a54e001200ac49b00290326040918b065d02f606488e2811301e4044404b9cde012c05e8ed280930a8496e8048819719fc7ab404982a60ec415083d906a24a9c0a485ed0092032c2bc849511c603a48a686b281d30ffc1fe85b70b41032e018890080934bfc15083b107b20d4495a908d0292012429d849520c2375c98180e9019635d2024c2a102a60ec41ec8351254e052447180490ebe1e1c0b586b301da384a024c057256a0a841d88049211a191c47185ed02a60f641a8909f254e05242bc8155027a1acc0b5910f0aba4ab4284883304fe49ac83f9273278a19ac43e8877028e3cfa0aac53923ee4a920a9c3b105420f641a8804907b6427c0a481310a724cfc2f685bf25fe4c242bc84950ebe170c9f9871f027a0482076c57901b21aca064c131030100560648081002a03b20a7cfad0cea3eba0a6c53d0009052619b82a107b5015602a8ef0828f050c07dc0fb1592) (ReplayFast.packedGroup 6 0x204050812b0152029418b8073021e011a039c00d1f0e3f047dd80d11f9601fc0648fcf1f9a1a4c0634047810204ac18b80a9014a003409f8125079204f47f391a7161e01cc023413d810204ac18b800d027e04f4092413f810204ac18b80a901be029403f800d027e3e2c7f783c900e6320a09fc0c9001a04f47d58fa71f4a3bcc3398465197504f61e4811c82730204136412d825a12940c38052821f003496e4005821e0012016c02d0009004e0098004826704f4002412d865a0012029c0530009017e02f8004802b0054002410982120012024c0490009013e02780048257418400241299a0a0012091c7a3000904862f3800482374acc00240038006001208cc5a70009045e40d800482274a2c0024111a51a0012086d2a50009042e9748004820f4bf400241018c960012073c46b0009038e2af800481c3158400240dd892a001206dc5750009035e2b880048193010c3f240c78cee32ea061cf8b22d63b0a021c043003e36da05fd309000902ce224812080c3176c02dc413001a016c03040118022203a057c00d01b20842056cfd51f7e03447e240a79f3203447c840a5893e001204dc00d1f0e0f347d540919f162bb47c9407580ea2c1a044d35f0009021e560815d158901c603884410d3a01fe2e880050bfe49ac011801280e310dc028806389360012028cfe92046034480140418cee40d201dc34d258500d607b9008805f04cc7c9402d8aba026c6ce40138836017c3ef400d805a004c00680c700c6074454e40298252186c4cf81d7039600d2013d33f0009006684386468027001497f800d0026074403140138052004c04380c7154600149a6908680271ce4013800d018e00641448013021600e401783a10ed62c8c29a807f064e2882017c019018e1ce4013810b0072004c006802f18462adc684803a805f003406380190eea00bc51a8a47061a00ee00d8a9a805f1dd400680c7000a00bc54d8531061a02bc53685c114b500be063801b1549009e0638071144a030c01480c7000a00ec02082b50b820144013802f010f031c4b6402f8186031c00c800510b62114027838d20d200e454d810101c203742518531255e222441a84b9096e1b041ef82e302fa00ba028c0c71545010601d80c309a600340b980c7003205ac020897714ee216c192813f0072191c7a4404189a6031c006817302d600ec0618019000a0a24020853f10b6211483480390c8e2a6c07080dd0a624c0c1688027016601fa020c4d302e605ac4ba89670eea0c9409f8f4c807700340638289063e0ccc01d83750082211400d896712f2009c3e64041818600340638019000a0a2454d8531008214fc42d930900720b4401380c8808325d44cf80af12cd00ee26980c724f20ccc061800d003225dc53b885b027e00e43238f5080530034063807103ae29f200dc6a50009003600281190019004e063807114f90036038800511c600a4020800d002602a424d80e3093e036c0538ad301e2006c0288059216200ea02cc12122a20512028c071014e001409c840900a21f2409e812080a30edc01d812107fe0294083403ba59246fc94487ca8037001c208812100760ce407c4013800a15e400280710936038c24f80db0036029c1db85c1067249ac1398287040e17fc2d58086801b00140388019044a004c0068051210e4a2c833810f069e046c97f8339014e191c73c8cd115a6039c24d90c7015901460098760801b004c0028225001a126c017804b0ec2217c07390672332046c6b5400d800a14fc0d080711a0a00bc09080e1093e036c858928b014e0d3c1a6835106aa0a1c8d691bf001a157409686888027001406b80dd01c601f403c928b021e043400983510121010601488e3008201e407180dd01ae001400c8117021a014440781110255014619882b5012223541ac83512232061c189404191c600a41988005017e065482c8159015203e400c80050936127c1739289024201440618113024500a6020800511c600a4054849b01c2127c06d800520ce4a2c1a8834d0032421c323937b0f06022429f8071014e01649569185015b051c0914059800a14fc09090b102aa0a1a014c0050bda001405692e7015a010400288e300e24bfc014933f0292006c06280588293001499f92ff00e200a400c86470292044c09d414980e200a400c864707fa0fec00385870826044c0a2d023200603f476f413d829204f2056c04111c601c419f80ad160d04ee76f8fe922d6408a091c78300ad00d651c80351509044e06380190289015e76f8fe901ee400a020c057005b00b40204057800a4d34471800525fe01c4053805701ae038c08688d5101e0104087c10f20cd0106063804100c701c45834057800a238c0638195177e01c497f80a701f203d466880e7093605c4031814b010e015c05f811f25164d7c091834d014b0d44448828680af001407c92ff010e04ec0ca80c701ea05c4032814b00e2029c08986e500ae010400c864700e20292089c019000a03e409d8195018e03d40b8806525fe052c3238071232203c435280a5814a04e400d902d02262c2a0a5c005018e030c2bc85ed01c603840a4819501f2421c0a841458272050601c81cd0175031e00292ff01d201c405340bb8176267c30d80c6827301c400c8009990a00245c18619056e32ea077d267062e03ba09ac53f0009)) (q (ReplayFast.packedGroup 6 0x16b4002810b01ba17ac7ba8ff91e1e3edc1168086801300b403180a500460014448810b001e0374006805300260384076858b00aa002494980192129004e009802301b60d3405280051122042c06e8063001a053409a80550166002432380d9070a00ea009c063014a008c00288910216003c06e800d0026015c01680db026a002402a890f0b6a191c059825301b20d6482883d92129015e0318023000a003c06e800d01c203b426f858b02260024949909480a7243c029402d8b0e0052009c5890b0e015a002c5890b0e0294071800500261d8c1a6802d00af053409b402d814a0014009800f001a038c3b18359069a367c01680630046042c06e864700a900b62c380dd00c600348a3918b259200b4209405580a6005c0234053a1b6118a002c03300a602943ef80e900be022402480230166001484a4053814a1f7c07480dd00c6436c18b878307fa001c8d68013009a0bac0b64037814a00da01ec0a501d202c4334403780c601fa019c00f00c6018200ac00f00c6016a007c0a500c6003406f8015001e038c0768037230a00bc01a83cf007a014c641868b0cfe015c859803280a7018c06f800f002a03b401b9185006a003401780a50092042c090804f8cfe00ca01ec063001e005406f80ed006e461401a800d005e1744019867f021500de00780ed002a037c06e80a500c6003401e80b300a6103c02180370275003e06d8127026a005406f8063009e003c02e8034801f036c02781270a1a142c284801501be018c006805500b2042c007802f0d16015a007c7c3248a003c0b692bd035d016606d804f024e04d406f806300b201763e19245018a056a02cc055002a037c0528063001a00bc02b83cf0d16320a02ac04f029a037405280630809013e0938135029a005406f80dd014a018c0598053009e010c323840f082602ac007806502da04bc8c8833f0181014e772902722d63fba027c063002a037c09d800d007a00de345810a806740140198fea802b018c8de80dd24ce4924006801501be00dc02c80530b0e1624045804f0d0e042a029c0df00c600dc06e9249001a005402c9267237a161c2c4808b009e029402688e3217e035476e806d1d063c7c7b590011d0a01ec0bf87b91e6621a418385c701c622448124015802a499a027cfa307be3b0c09380fd1c1e38440488f9301da136c05c404d81ba018c00440359fde00d4772404582e619fc33b804d0bea0374052804f008a0d0c05a8fd6809b0294024803f0236039c0f281cb00990146085800d00c605cc02880550106059c02981751e6d01561e580dd014a018c345868f00ba03240678f3c80a703740528063001a3d6c065868b01923d42028c17302be3ca4041817502ce3d1a025c00d252500e601c81cb0175011608393670c8d00f60618fa28033041c00c403ba0a24252019c0f71dc100060768000805703ec0854015804e2bb2008cbbf02e20ff403780528013002400281330165002600a8005016642fc02580a5001203e43c1904920b205140a38005032a03e407a800d04ae00ec060810301e201ac64240098012004400680050166019c08c802700b2002c0038d73067205c2008c00d000a02cc0048067021a038c28890bf009602943088257007603548de8037014616dc448805300220a0c0c4806906161c82004c00d25ba001402580a50c8e051400a8009028602640a04015800a012c059812926f6047c8de85b7006500468548052800b02a400085130a0e005406f80d9000a004200ac045005602840008237014a037403c808101da1044283800d190600f400a8125079e0f24056404581ba02940158cbb014208dc06f807d010200348ee80c91906033404d83cf07924dcc77d402b814200ac02285ab00461c92022c00d0102000406e807d00564774052807f0192011c050823701be03642ff858d0bae00341408045003e01d2022c0e3001a0a040228521011a01d2023cfa71f4a19cc7d5404582c2025c6428b0918e6057430b8ff480570284000823701be01f404080d9014a037403c80ed0822038407185170a2a144c288800d0056010c10990b3024a011c0228051250647440cc824301a6373c07993a880a3003403a801f020e36a41c58114808b029406e8043001a02bc1db804505061912023c0a10b621caa015c0a1000201f404080dd00f203b4208800d005604941ff85b70e5500ae000807d0102029406e807901da1044071800d002e0ffc4488462802f01443458687204d000604080790256000400b80a521722cd421b800d014a462c0218462802f00040958081001a0404077801701d649cc02380b700aa00ac2238cba80ab02040068054808f10e40004017808e005c000404781ae0534006812b0102000403e80790872462c02385870b1a028c324810500562cd202ac0430db5011e2088d430211005e040807923590006050800d07b601f4040812b008e04b405480df26f602940068001027203c400b80c900a9005e00b8124800302a409580a10102000406380bd014a01cc7e582130d0e3f3200bc213217e005a063c081008e02a406f80a50256028403e800d23ba0324039826d079201568dd801784ae005c55e400180fa02040958047025a02a406f937b024e029406380df014a0284040800d00e6084c85f801500aa095c0788000818f0f24641404782de) (q (ReplayFast.packedGroup 5 0x3740028805001a084c0858463000a018c06e8007006200ac1ff400582160034002801301ba029403180c90006049c091800d00c6042c0028009014a013447180dd001e006400380d90bea039c024800b00220344053867d1ff5004681e8fb31e4a079413292388017002c01181248017034434786791f1d0026004800b201e19f47cc400b8d1e19e47cb4009a0163e5433f900c800b0014001800701ba02940388043003642ca002c00701b2000c258810b001e0374052800d0c22002401e8011009a001400588e30d163e3477a8f170b3e0214232802107de20643d0809f013a08a40d48029022e00e2008c0370011002e30880030962003c00680051e163ecc7928ff3010a08c423280210b3e009404f40098c220052003c10b00c6003400480070016005c017400b8006003c031800d004e024a003c0090216003400385ad0b66118a003c06301ba0ffc00385c30006042c01380f902da002c04c83390021002e06e80630b86000c1ff80070016009c0b68127024605a2004c00f001a039400180dd014a018c019808f00fe0134471801f217e00ac2e1800907fe095c0038095004e00b433480e9003a1aca016c73301c613040a98147028900ae0018127014a02fc448401f814a00cc031807f0165000e0528063000601fc00a80a501ba018c0648002802f013c01a401582160034009c047002640bc33f902880271a2c02040038006004c085800d0066118a001c01300c6037400183fb0216003400b81248027018c06e800307f60294006804300260054092401380060024009810b003e008e33f9024803f409c009c06301ba000c1fd810b014a00340028611008600240228015014e19f4015400981ba02948bb801f00ed00160318005001201c409d400982161a1c031800d006603fa002c10b001a118a001c10b001e03740528063001a161c00288910012004c011803b000600fc022802c807f008c81d803f2071000e2da85b100063704323403b801a042c05280051122004c01180090b0e0374031803b008a00fc7d79039121e3fc41e7811c808b1a3c33c8fb5121e3e3c8b580d11d8a462c7cb403f8cfe3ec47d68751121e3e3465f815d19b900ee0099027005b003408580a5000a224400980230b0e018c016867d1f6e243c00a80a6805b003408580a5000a224400980230b0e018c81f890f002a00ae7fd80d1201d008e011802b0ce21a1c7dc402b804640f433b8fb2804719cc34586831f5d004e06e800d001e37642d485ab02a600ac05285a9000a2244085800f001a004c01f804b25ba4af408888e30262011c0228050802716a42d5815300c600340078dd90b5e) (ReplayFast.packedGroup 1 0xa90006049c0078063001a001c0028093253a000407684a522ae372c18d4005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30417 : (runProg 6 (evenMask 217) (s30417,get4 s30417 0) p30417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s30417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7776 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5168 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),Z5594,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2682 49),Z6452,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3868,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1197,Z5262,Z1197,Z1197⟩,⟨Z1975,(R (R Z5726 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2850,Z6624,Z2850,Z2850⟩⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨Z1386,(R (R Z5362 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u45 Z2308 45),Z5915,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3028 124),(R (R Z7002 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5077 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1510 29),Z5459,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z6138,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R (R Z7613 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7811 u128 128),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R (R Z5626 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2757,Z6496,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z275 72),Z4904,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u72 Z1235 72),(R (R Z5288 u39 39) u103 103),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2077 u103 103),Z5752,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩,⟨⟨Z499,Z5003,Z499,Z499⟩,⟨Z1414,(R (R Z5381 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7154 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5098,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5490,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z6198,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7847 u128 128),Z88⟩,⟨Z1125,Z5216,Z1125,Z1125⟩,⟨Z1863,Z5659,Z1863,Z1863⟩,⟨Z2781,(R (R Z6542 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4921 u20 20) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,(R (R Z5318 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2179,Z5796,Z2179,Z2179⟩,⟨Z2946,(R (R Z6799 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z524,Z5027,Z524,Z524⟩,⟨(R u124 Z1458 124),(R (R Z5404 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2360 109),Z6058,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3182,(R Z7289 u128 128),Z3182,Z3182⟩⟩,⟨⟨(R Z771 u80 80),Z5120,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),Z5528,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R (R Z7698 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z5238,Z1154,Z1154⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2831,Z6584,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4943 u20 20) u84 84),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1354,(R (R Z5340 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2235,(R (R Z5826 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z2985 124),(R (R Z6865 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6090,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3260 u128 128),Z7517,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,Z5142,Z883,Z883⟩,⟨Z1723,(R (R Z5560 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6408,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3546,(R Z7740 u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R (R Z7781 u44 44) u108 108) u128 128),(R u65 Z20 65)⟩,⟨Z981,Z5174,Z981,Z981⟩,⟨(R Z1789 u33 33),Z5602,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2714 113),Z6460,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z5267,Z1201,Z1201⟩,⟨Z2042,Z5732,Z2042,Z2042⟩,⟨Z2854,(R (R Z6636 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z475,Z4977,Z475,Z475⟩,⟨Z1394,(R (R Z5366 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3032 124),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z594,(R (R Z5081 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1530 93),Z5464,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z7638,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z61,Z3675,(R (R Z7823 u44 44) u108 108),Z61⟩,⟨Z1095,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1095,Z1095⟩,⟨Z1831,Z5634,Z1831,Z1831⟩,⟨Z2764,(R (R Z6506 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z284 72),Z4908,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1242,Z5294,Z1242,Z1242⟩,⟨(R u109 Z2116 109),Z5759,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2888 u128 128),Z6666,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z503,Z5007,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5386 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z6020,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7234,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z671,Z5106,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R (R Z7670 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z5223,Z1134,Z1134⟩,⟨(R Z1868 u108 108),(R (R Z5672 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,Z6552,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z331 72),Z4925,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1322,(R (R Z5325 u20 20) u84 84),Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z5803,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z6835,Z2965,Z2965⟩⟩,⟨⟨Z539,(R (R Z5031 u39 39) u103 103),Z539,Z539⟩,⟨(R u29 Z1477 29),(R (R Z5413 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6066,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3207 u128 128),Z7348,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z776,Z5126,Z776,Z776⟩,⟨(R u16 Z1623 16),(R (R Z5534 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2588 49),Z6354,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,Z7708,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3818,Z139,Z139⟩,⟨Z1161,Z5243,Z1161,Z1161⟩,⟨Z1948,Z5704,Z1948,Z1948⟩,⟨(R Z2837 u103 103),Z6594,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4948 u20 20) u84 84),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1358,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R (R Z5837 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,(R Z6873 u128 128),Z2989,Z2989⟩⟩,⟨⟨Z560,Z5062,Z560,Z560⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2433 u103 103),(R Z6098 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3267,(R (R Z7539 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨(R Z1733 u33 33),Z5566,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6416,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3566,(R (R Z7749 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7797 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5181,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5608,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2734,(R (R Z6468 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1216,Z5278,Z1216,Z1216⟩,⟨Z2068,Z5739,Z2068,Z2068⟩,⟨Z2859,(R (R Z6641 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z488,(R (R Z4983 u39 39) u103 103),Z488,Z488⟩,⟨Z1406,(R (R Z5371 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,Z7083,Z3037,Z3037⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5087 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5476,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6160,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z7651 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R (R Z7827 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1111,(R (R Z5206 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1847,Z5642,Z1847,Z1847⟩,⟨Z2772,Z6518,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z288 72),Z4912,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1254,Z5301,Z1254,Z1254⟩,⟨Z2136,(R (R Z5766 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2892 u128 128),Z6696,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z508,Z5012,Z508,Z508⟩,⟨Z1442,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2335 45),Z6034,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7258 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z5111,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z7676,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5678,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z380 72),Z4930,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1335,(R (R Z5329 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2188 u108 108),Z5812,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2972 u60 60),Z6848,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z544,Z5038,Z544,Z544⟩,⟨(R u93 Z1486 93),Z5421,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R Z6074 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,(R (R Z7378 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z783 16),Z5131,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1628,(R (R Z5543 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u113 Z2602 113),Z6368,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,(R (R Z7715 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3826,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1172,Z5249,Z1172,Z1172⟩,⟨Z1962,Z5716,Z1962,Z1962⟩,⟨Z2841,(R (R Z6603 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨Z1366,(R (R Z5350 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u45 Z2298 45),Z5852,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,Z6971,Z2997,Z2997⟩⟩,⟨⟨Z564,Z5067,Z564,Z564⟩,⟨(R u29 Z1502 29),Z5450,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6118,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3274,(R (R Z7549 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5157 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1749,Z5575,Z1749,Z1749⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6424 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3572,Z7755,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R (R (R Z7802 u44 44) u108 108) u128 128),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),Z5189,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨Z2749,Z6480,Z2749,Z2749⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R (R Z1227 u8 8) u20 20),Z5284,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2073,Z5745,Z2073,Z2073⟩,⟨Z2869,(R (R (R Z6649 u44 44) u108 108) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z495,Z4992,Z495,Z495⟩,⟨Z1410,(R (R Z5375 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z5998,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),Z7113,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨Z1553,(R (R Z5482 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6186,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z7659 u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z7833,(R u65 Z69 65)⟩,⟨Z1119,Z5211,Z1119,Z1119⟩,⟨Z1854,Z5654,Z1854,Z1854⟩,⟨Z2776,Z6534,Z2776,Z2776⟩⟩,⟨⟨Z292,Z4916,Z292,Z292⟩,⟨(R u93 Z1287 93),Z5312,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),(R (R Z5790 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z5020,Z512,Z512⟩,⟨(R u124 Z1449 124),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2356 109),Z6050,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R (R Z7277 u44 44) u108 108) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨(R u93 Z1591 93),Z5521,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z6254,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R Z7684 u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,Z5234,Z1145,Z1145⟩,⟨Z1927,(R (R Z5683 u39 39) u103 103),Z1927,Z1927⟩,⟨Z2818,(R (R Z6574 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z386 72),Z4935,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1348,(R (R Z5333 u20 20) u84 84),Z1348,Z1348⟩,⟨(R Z2212 u44 44),(R (R Z5819 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2978,Z6857,Z2978,Z2978⟩⟩,⟨⟨Z548,Z5052,Z548,Z548⟩,⟨(R u93 Z1490 93),Z5427,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6082,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3235,(R Z7391 u128 128),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z790 16),Z5138,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5555,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),Z6386,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3536,(R Z7732 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3848,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1190,Z5257,Z1190,Z1190⟩,⟨Z1971,Z5721,Z1971,Z1971⟩,⟨Z2845,Z6614,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z441 65),Z4960,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5354 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z5864,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3015,Z6987,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z570 16),Z5072,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1506 29),Z5455,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6130,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3284,(R Z7587 u128 128),Z3284,Z3284⟩⟩,⟨⟨(R Z934 u81 81),Z5164,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1756,Z5586,Z1756,Z1756⟩,⟨(R u124 Z2665 124),Z6434,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3579,(R Z7762 u128 128),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R Z7777 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5170 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),Z5599,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2687 49),Z6454,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3873,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1198,Z5263,Z1198,Z1198⟩,⟨Z1976,(R (R Z5728 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2851,(R (R Z6630 u44 44) u108 108),Z2851,Z2851⟩⟩,⟨⟨Z460,(R (R Z4971 u39 39) u103 103),Z460,Z460⟩,⟨Z1389,(R (R Z5363 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u45 Z2309 45),Z5954,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3029 124),(R (R Z7009 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z579,(R (R Z5078 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z6140,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,(R (R Z7614 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z7818 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R (R Z5628 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2759,Z6498,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4905 u20 20) u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1236,(R (R Z5290 u39 39) u103 103),Z1236,Z1236⟩,⟨(R u45 Z2084 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,Z6658,Z2879,Z2879⟩⟩,⟨⟨Z500,(R (R Z5004 u39 39) u103 103),Z500,Z500⟩,⟨Z1416,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6012,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7157 u44 44) u108 108) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5100,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6200,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R (R Z7667 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7850 u128 128),(R u1 Z89 1)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z5661,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2782,(R (R Z6544 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4922,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1309,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1309,Z1309⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,⟨Z2952,(R (R Z6822 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z528,Z5028,Z528,Z528⟩,⟨(R Z1460 u84 84),(R (R Z5408 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2361 109),Z6060,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z7337,Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),Z5121,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,Z5530,Z1604,Z1604⟩,⟨(R u49 Z2578 49),Z6270,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R (R Z5239 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1940,Z5696,Z1940,Z1940⟩,⟨(R Z2834 u103 103),Z6586,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z398 72),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1355,(R (R Z5341 u20 20) u84 84),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R (R Z5827 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z6866 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z556,Z5059,Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6092,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),(R (R Z7524 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z900,Z5143,Z900,Z900⟩,⟨Z1727,(R (R Z5562 u39 39) u103 103),Z1727,Z1727⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3547,(R (R Z7741 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7783,(R u65 Z21 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5176,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1799,Z5604,Z1799,Z1799⟩,⟨(R u113 Z2719 113),Z6462,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z5268,Z1203,Z1203⟩,⟨Z2044,Z5734,Z2044,Z2044⟩,⟨Z2855,(R (R Z6637 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z478,Z4978,Z478,Z478⟩,⟨Z1395,(R (R Z5367 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5980,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),(R Z7026 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z599,(R (R Z5082 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1531 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,(R (R Z7645 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R (R Z7824 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z5201 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1834,Z5637,Z1834,Z1834⟩,⟨Z2768,(R (R Z6508 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z285 72),Z4909,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1243 72),Z5296,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2121 109),Z5760,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,Z6668,Z2889,Z2889⟩⟩,⟨⟨Z504,Z5008,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5388 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z6024,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7241 u44 44) u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5107 u39 39) u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),Z5505,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R (R (R Z7672 u44 44) u108 108) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,Z5225,Z1135,Z1135⟩,⟨(R Z1869 u108 108),Z5673,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2786,Z6554,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z332 72),Z4926,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1327,(R (R Z5326 u20 20) u84 84),Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z5805,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2968 u60 60),Z6840,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z541,(R (R Z5032 u39 39) u103 103),Z541,Z541⟩,⟨(R u29 Z1483 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6068,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3208 u128 128),Z7349,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u16 Z778 16),Z5127,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1624,Z5536,Z1624,Z1624⟩,⟨(R u49 Z2589 49),Z6358,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R (R Z7712 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1165,Z5245,Z1165,Z1165⟩,⟨Z1950,Z5707,Z1950,Z1950⟩,⟨(R Z2838 u103 103),Z6596,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4950 u20 20) u84 84),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1359,(R (R Z5345 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z5841,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,(R Z6880 u128 128),Z2990,Z2990⟩⟩,⟨⟨Z561,Z5064,Z561,Z561⟩,⟨(R u93 Z1499 93),Z5443,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6100 u128 128),Z2435,Z2435⟩,⟨Z3268,(R (R Z7546 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z927,Z5148,Z927,Z927⟩,⟨(R Z1735 u33 33),Z5568,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2651 u20 20),Z6418,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3568,(R (R Z7750 u44 44) u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3620,(R (R Z7798 u44 44) u108 108),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5182,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5610,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2736,Z6470,Z2736,Z2736⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1223 u20 20),Z5279,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u72 Z2069 72),Z5741,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2863,(R (R Z6642 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z489,Z4985,Z489,Z489⟩,⟨Z1407,(R (R Z5372 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R (R Z7100 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5088,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),Z5477,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6164,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3351,(R (R Z7653 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R Z7828 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5207 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1848,Z5649,Z1848,Z1848⟩,⟨Z2773,Z6520,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4913 u39 39) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),Z5302,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5784,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,(R (R Z5013 u39 39) u103 103),Z509,Z509⟩,⟨(R u124 Z1443 124),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z6036,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7272 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z5113,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R Z6230 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7677 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5229,Z1142,Z1142⟩,⟨(R (R Z1920 u97 97) u103 103),Z5679,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2810 u39 39),(R Z6566 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z382 72),Z4931,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1343,(R (R Z5330 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,⟨(R u124 Z2973 124),(R (R Z6849 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z545,Z5041,Z545,Z545⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3232,(R (R Z7379 u44 44) u108 108),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z784 16),Z5132,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1653 u80 80),(R (R Z5551 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R (R (R Z7717 u44 44) u108 108) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3827,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1175,(R (R Z5250 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1963,(R (R Z5717 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2842,(R (R Z6604 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z408 1),Z4956,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z5351 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z5858,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z6975 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u29 Z1503 29),Z5452,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6120,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3278,(R (R (R Z7551 u44 44) u108 108) u128 128),Z3278,Z3278⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5158,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨(R u124 Z2659 124),Z6426,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3575,(R Z7758 u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3639,Z7803,(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z5192,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,Z5621,Z1819,Z1819⟩,⟨Z2750,Z6484,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u8 8),Z3885,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1229,(R (R Z5285 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u72 Z2074 72),Z5746,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2870,(R (R (R Z6650 u44 44) u108 108) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z496,(R (R Z4994 u39 39) u103 103),Z496,Z496⟩,⟨Z1411,(R (R Z5376 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6000,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),Z7114,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5092,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6188,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R (R Z7660 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7836 u128 128),(R u65 Z70 65)⟩,⟨Z1120,Z5213,Z1120,Z1120⟩,⟨Z1856,(R (R Z5655 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2777,Z6536,Z2777,Z2777⟩⟩,⟨⟨Z293,Z4917,Z293,Z293⟩,⟨(R u93 Z1292 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,(R (R Z5792 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z513,(R (R Z5021 u39 39) u103 103),Z513,Z513⟩,⟨Z1451,(R (R Z5399 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6052,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3169,Z7279,Z3169,Z3169⟩⟩,⟨⟨Z724,Z5117,Z724,Z724⟩,⟨(R u93 Z1592 93),Z5523,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z6258,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R (R Z7690 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5235,Z1146,Z1146⟩,⟨Z1931,(R (R Z5685 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2820,(R (R Z6576 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4937 u20 20) u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1349,(R (R Z5336 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2229,(R (R Z5821 u39 39) u103 103),Z2229,Z2229⟩,⟨Z2979,Z6859,Z2979,Z2979⟩⟩,⟨⟨Z550,Z5053,Z550,Z550⟩,⟨(R u93 Z1491 93),Z5429,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z6084,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R Z7394 u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z793 16),Z5139,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5557,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),(R Z6398 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z7733,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨Z1972,Z5723,Z1972,Z1972⟩,⟨Z2846,Z6616,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4962,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z5865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,(R Z6991 u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z5073 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1507 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6132,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R Z3286 u60 60),(R (R Z7590 u44 44) u108 108),(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩,⟨⟨Z936,(R (R Z5165 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1759 u97 97),Z5589,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u124 Z2668 124),Z6436,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3581,(R Z7765 u128 128),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3595,(R (R Z7778 u44 44) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z979,(R (R Z5171 u39 39) u103 103),Z979,Z979⟩,⟨Z1765,(R (R Z5600 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6456,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,Z5264,Z1199,Z1199⟩,⟨Z2030,(R (R Z5730 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2852,(R (R Z6632 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z471,Z4973,Z471,Z471⟩,⟨Z1390,(R (R Z5364 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3030 124),(R (R Z7017 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z5079 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),Z5462,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6142 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3325,(R (R (R Z7617 u44 44) u108 108) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R (R Z7819 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R (R Z5630 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2762,Z6500,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z277 72),Z4906,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1237 72),(R (R Z5291 u39 39) u103 103),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2110 109),Z5754,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,Z6660,Z2882,Z2882⟩⟩,⟨⟨Z501,Z5005,Z501,Z501⟩,⟨Z1419,(R (R Z5383 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2329,Z6014,Z2329,Z2329⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7162 u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5101,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5497,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z6202,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R (R Z7668 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,Z5220,Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z5662,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z328 72),Z4923,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1315,(R (R Z5320 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2182,Z5800,Z2182,Z2182⟩,⟨Z2953,Z6825,Z2953,Z2953⟩⟩,⟨⟨Z531,(R (R Z5029 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1470 29),(R (R Z5410 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6062,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3205 u128 128),Z7338,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5123,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R Z7704 u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z5240,Z1158,Z1158⟩,⟨Z1943,Z5697,Z1943,Z1943⟩,⟨Z2835,Z6588,Z2835,Z2835⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4945 u20 20) u84 84),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1356,(R (R Z5342 u20 20) u84 84),Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R (R Z5833 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2987 124),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,Z5060,Z557,Z557⟩,⟨(R u93 Z1496 93),Z5439,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6094,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,Z7527,Z3263,Z3263⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5144,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1729,(R (R Z5564 u39 39) u103 103),Z1729,Z1729⟩,⟨Z2628,Z6412,Z2628,Z2628⟩,⟨Z3550,Z7742,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7786 u128 128),(R u65 Z24 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5177,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1800,Z5606,Z1800,Z1800⟩,⟨(R u113 Z2720 113),Z6464,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,(R (R Z5269 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨Z2856,(R (R Z6638 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z479,Z4980,Z479,Z479⟩,⟨Z1396,(R (R Z5368 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z5984,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3034 124),Z7027,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z605,(R (R Z5084 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1532 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3334,Z7646,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R (R Z7825 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1107,(R (R Z5202 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z286 72),Z4910,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1247 72),Z5297,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2122 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u128 128),Z6676,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z506,Z5010,Z506,Z506⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5389 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),(R Z6028 u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7250 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,Z5108,Z696,Z696⟩,⟨(R u29 Z1569 29),Z5508,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z7673,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5226,Z1137,Z1137⟩,⟨(R Z1870 u108 108),Z5674,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z334 72),Z4928,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1330,(R (R Z5327 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5806,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2969 u60 60),(R (R Z6841 u44 44) u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z542,(R (R Z5034 u39 39) u103 103),Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2381,Z6070,Z2381,Z2381⟩,⟨Z3209,(R Z7352 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z780 16),Z5129,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1625 16),Z5540,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2590 49),Z6362,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R (R Z7713 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨Z1954,(R (R Z5709 u39 39) u103 103),Z1954,Z1954⟩,⟨(R Z2839 u103 103),(R Z6600 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z4951 u20 20) u84 84),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1360,(R (R Z5347 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2241,Z5842,Z2241,Z2241⟩,⟨Z2991,Z6948,Z2991,Z2991⟩⟩,⟨⟨Z562,(R (R Z5065 u39 39) u103 103),Z562,Z562⟩,⟨Z1500,(R (R Z5446 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u16 Z2455 16),Z6102,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3272,(R (R Z7547 u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨Z928,(R (R Z5149 u39 39) u103 103),Z928,Z928⟩,⟨(R Z1736 u33 33),Z5571,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6420,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3569,(R (R Z7751 u44 44) u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,(R (R Z7799 u44 44) u108 108),Z35⟩,⟨Z1042,Z5183,Z1042,Z1042⟩,⟨(R Z1815 u97 97),(R (R Z5617 u39 39) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2742,Z6472,Z2742,Z2742⟩⟩,⟨⟨Z256,Z3882,Z256,Z256⟩,⟨(R (R Z1224 u8 8) u20 20),Z5281,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u72 Z2071 72),Z5742,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2864,(R (R Z6644 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z491,Z4987,Z491,Z491⟩,⟨Z1408,(R (R Z5373 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z5994,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R (R Z7111 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5089,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1536 93),Z5479,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨Z3352,Z7654,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R (R (R Z7829 u44 44) u108 108) u128 128),(R u65 Z67 65)⟩,⟨Z1117,Z5209,Z1117,Z1117⟩,⟨Z1850,Z5652,Z1850,Z1850⟩,⟨Z2774,Z6524,Z2774,Z2774⟩⟩,⟨⟨Z290,Z4914,Z290,Z290⟩,⟨(R u93 Z1281 93),Z5308,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2157 u44 44),Z5785,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2921 113),(R Z6712 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z5014,Z510,Z510⟩,⟨Z1445,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2337 45),Z6038,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7273 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z5114,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),Z5517,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z6238,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3470,Z7678,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z5231,Z1143,Z1143⟩,⟨Z1924,(R (R Z5680 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2815,Z6570,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z383 72),Z4932,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1344,(R (R Z5331 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨(R u124 Z2975 124),(R Z6855 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z546,Z5043,Z546,Z546⟩,⟨(R u93 Z1488 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6078,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3233,(R (R (R Z7382 u44 44) u108 108) u128 128),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z787 16),Z5136,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1654 u128 128),Z5552,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3533,(R Z7722 u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3830,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1177,Z5254,Z1177,Z1177⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨Z2843,Z6608,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4958 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5352 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u45 Z2300 45),Z5859,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,Z6976,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z566 16),Z5069,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1504 29),Z5453,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6122,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3279,(R Z7560 u128 128),Z3279,Z3279⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5161,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1751,Z5582,Z1751,Z1751⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,⟨Z3577,Z7759,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,Z7804,(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5623,Z1821,Z1821⟩,⟨Z2754,Z6488,Z2754,Z2754⟩⟩,⟨⟨(R Z269 u8 8),Z3886,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u72 Z1230 72),(R (R Z5286 u39 39) u103 103),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2075 72),Z5748,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2872,(R (R (R Z6651 u44 44) u108 108) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z497,Z4998,Z497,Z497⟩,⟨Z1412,(R (R Z5378 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R (R Z6002 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3087 124),Z7133,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5093,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6194,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z7661,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7839 u128 128),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5214 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1857,Z5656,Z1857,Z1857⟩,⟨Z2778,Z6538,Z2778,Z2778⟩⟩,⟨⟨Z298,Z4919,Z298,Z298⟩,⟨(R u93 Z1293 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R (R Z5794 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,Z5022,Z519,Z519⟩,⟨(R u124 Z1452 124),(R (R Z5401 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2358 109),Z6054,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3173,Z7283,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z729 16),Z5118,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1593 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6260,Z2575,Z2575⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5236,Z1147,Z1147⟩,⟨Z1934,(R (R Z5686 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2822,Z6578,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4941 u20 20) u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1352,(R (R Z5338 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2230,(R (R Z5822 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u124 Z2983 124),(R (R Z6863 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z551,Z5056,Z551,Z551⟩,⟨(R u93 Z1492 93),Z5430,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6086,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3258 u128 128),Z7501,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5140 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5558,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),Z6402,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3542,(R (R Z7734 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3861,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1195,(R (R Z5260 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,⟨Z2847,Z6618,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z4965,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5359 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u45 Z2305 45),Z5868,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,(R (R Z6994 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z573,(R (R Z5074 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z7593,Z3317,Z3317⟩⟩,⟨⟨Z954,(R (R Z5166 u39 39) u103 103),Z954,Z954⟩,⟨(R Z1760 u97 97),(R (R Z5590 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2671 124),Z6440,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3582,(R (R Z7769 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7779 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z980,Z5172,Z980,Z980⟩,⟨(R (R Z1788 u33 33) u39 39),Z5601,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2713 113),Z6458,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨Z2041,(R (R Z5731 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2853,(R (R Z6634 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z472,Z4975,Z472,Z472⟩,⟨Z1393,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z5964,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3031 124),(R (R Z7019 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z593,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z593,Z593⟩,⟨(R u93 Z1529 93),Z5463,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R (R Z7636 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R (R Z7822 u44 44) u108 108) u128 128),(R u1 Z45 1)⟩,⟨(R Z1091 u81 81),(R (R Z5199 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1830,(R (R Z5631 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2763,Z6504,Z2763,Z2763⟩⟩,⟨⟨Z281,Z4907,Z281,Z281⟩,⟨(R u72 Z1241 72),Z5292,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2115 109),Z5757,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,Z6664,Z2885,Z2885⟩⟩,⟨⟨Z502,Z5006,Z502,Z502⟩,⟨Z1425,(R (R Z5385 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z6016,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7181 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5103,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5498,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R Z6206 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R (R Z7669 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5221,Z1133,Z1133⟩,⟨Z1867,(R (R Z5664 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2784,Z6548,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z329 72),Z4924,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1321,(R (R Z5323 u20 20) u84 84),Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z5801,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2964,(R (R Z6832 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z532,(R (R Z5030 u39 39) u103 103),Z532,Z532⟩,⟨(R u29 Z1474 29),(R (R Z5411 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6064,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),Z7339,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z5125,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1616 16),Z5533,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2587 49),Z6350,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R (R Z7705 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5241,Z1160,Z1160⟩,⟨Z1947,Z5703,Z1947,Z1947⟩,⟨(R Z2836 u103 103),Z6592,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4946 u20 20) u84 84),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1357,(R (R Z5343 u20 20) u84 84),Z1357,Z1357⟩,⟨(R Z2238 u108 108),(R (R Z5834 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2988 124),Z6870,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,Z5061,Z559,Z559⟩,⟨(R u93 Z1497 93),Z5441,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6096,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3266,(R (R Z7532 u44 44) u108 108),Z3266,Z3266⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5146,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1730,(R (R Z5565 u39 39) u103 103),Z1730,Z1730⟩,⟨(R Z2649 u60 60),Z6414,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3563,(R (R Z7748 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7793 u128 128),(R u65 Z25 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5179,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5607,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2731,(R (R Z6466 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,(R (R Z5277 u39 39) u103 103),Z1210,Z1210⟩,⟨(R (R Z2053 u8 8) u39 39),Z5737,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2858,(R (R Z6640 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z486,Z4981,Z486,Z486⟩,⟨Z1402,(R (R Z5369 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z5988,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3035 124),(R Z7030 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5086 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),Z5475,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z7648,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R (R (R Z7826 u44 44) u108 108) u128 128),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5204 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1845,Z5641,Z1845,Z1845⟩,⟨Z2771,Z6516,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z287 72),Z4911,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1249 u84 84),Z5299,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2133 u97 97),(R (R Z5764 u39 39) u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2891 u128 128),Z6680,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z507,Z5011,Z507,Z507⟩,⟨Z1440,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z6030,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7253,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z715,Z5109,Z715,Z715⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z5227 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,Z6560,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4929 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,(R (R Z5328 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2187,Z5807,Z2187,Z2187⟩,⟨(R Z2970 u60 60),(R Z6847 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z543,(R (R Z5035 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6072,Z2382,Z2382⟩,⟨Z3211,(R (R Z7370 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5130 u39 39) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),Z5541,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3527,(R (R Z7714 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3825,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1170,Z5247,Z1170,Z1170⟩,⟨Z1960,Z5710,Z1960,Z1960⟩,⟨Z2840,(R (R Z6602 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4954,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1363,(R (R Z5348 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u45 Z2297 45),Z5848,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2992,(R (R Z6952 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z563,Z5066,Z563,Z563⟩,⟨(R u29 Z1501 29),Z5448,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u44 44),Z6114,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3273,(R (R Z7548 u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨Z929,Z5150,Z929,Z929⟩,⟨(R Z1737 u33 33),Z5573,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6422 u44 44) u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3570,(R (R (R Z7753 u44 44) u108 108) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7800 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5188,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5618,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2748,Z6476,Z2748,Z2748⟩⟩,⟨⟨Z266,Z3883,Z266,Z266⟩,⟨(R (R Z1226 u8 8) u20 20),Z5283,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u72 Z2072 72),Z5743,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2867,(R (R Z6648 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z492,Z4991,Z492,Z492⟩,⟨Z1409,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z5996,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z7112,Z3051,Z3051⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5090,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1552,(R (R Z5481 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R (R (R Z7831 u44 44) u108 108) u128 128),(R u65 Z68 65)⟩,⟨Z1118,Z5210,Z1118,Z1118⟩,⟨Z1851,Z5653,Z1851,Z1851⟩,⟨Z2775,(R Z6530 u128 128),Z2775,Z2775⟩⟩,⟨⟨Z291,Z4915,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5309,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u44 44),(R (R Z5789 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2927 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z511,Z5019,Z511,Z511⟩,⟨(R u124 Z1446 124),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2339 45),Z6046,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7274 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z5115,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),Z5520,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6248,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3475,(R Z7681 u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,Z5233,Z1144,Z1144⟩,⟨Z1925,(R (R Z5681 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2817,Z6572,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z385 72),Z4933,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1347,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1347,Z1347⟩,⟨(R Z2211 u44 44),(R (R Z5817 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2976 124),(R (R Z6856 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,Z5046,Z547,Z547⟩,⟨(R u93 Z1489 93),Z5425,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6080,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3234,Z7384,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z789 16),Z5137,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5553,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3534,(R Z7726 u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3847,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2844,Z6612,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),Z4959,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1374,(R (R Z5353 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u45 Z2301 45),Z5862,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3012,(R (R Z6985 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z567,Z5071,Z567,Z567⟩,⟨(R u29 Z1505 29),Z5454,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6124,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3280,(R (R Z7571 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5163,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1753,Z5583,Z1753,Z1753⟩,⟨(R u124 Z2662 124),Z6432,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3578,Z7760,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3642,Z7808,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5624,Z1822,Z1822⟩,⟨Z2755,Z6494,Z2755,Z2755⟩⟩,⟨⟨(R Z270 u8 8),Z3892,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1231,(R (R Z5287 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u72 Z2076 72),Z5749,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2876,(R (R (R Z6652 u44 44) u108 108) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z498,Z5002,Z498,Z498⟩,⟨Z1413,(R (R Z5380 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3093 124),(R (R Z7152 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5094 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z6196,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,Z7662,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3718,(R Z7845 u128 128),Z87⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨Z1860,Z5657,Z1860,Z1860⟩,⟨Z2780,Z6540,Z2780,Z2780⟩⟩,⟨⟨Z300,Z4920,Z300,Z300⟩,⟨(R Z1304 u81 81),(R (R Z5317 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2171,(R (R Z5795 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2942,Z6775,Z2942,Z2942⟩⟩,⟨⟨Z522,Z5025,Z522,Z522⟩,⟨(R u124 Z1455 124),(R (R Z5402 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6056,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3181,Z7284,Z3181,Z3181⟩⟩,⟨⟨Z750,(R (R Z5119 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6262,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,(R Z7696 u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5237,Z1148,Z1148⟩,⟨Z1936,Z5687,Z1936,Z1936⟩,⟨Z2828,Z6580,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4942 u20 20) u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1353,(R (R Z5339 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2232,(R (R Z5824 u39 39) u103 103),Z2232,Z2232⟩,⟨(R u124 Z2984 124),(R (R Z6864 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z554,(R (R Z5057 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1493 93),Z5432,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6088,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3259 u128 128),(R (R Z7505 u44 44) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5141,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1712,(R (R Z5559 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6404,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3545,Z7737,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3866,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1196,Z5261,Z1196,Z1196⟩,⟨Z1974,(R (R Z5725 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2849,Z6620,Z2849,Z2849⟩⟩,⟨⟨Z455,Z4968,Z455,Z455⟩,⟨Z1383,(R (R Z5361 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z5871,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3026 124),Z6997,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z5076 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1509 29),Z5458,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6136,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R (R Z7605 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5167 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z5591,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2677 u84 84),Z6444,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3585,Z7770,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30417 ok30417)
