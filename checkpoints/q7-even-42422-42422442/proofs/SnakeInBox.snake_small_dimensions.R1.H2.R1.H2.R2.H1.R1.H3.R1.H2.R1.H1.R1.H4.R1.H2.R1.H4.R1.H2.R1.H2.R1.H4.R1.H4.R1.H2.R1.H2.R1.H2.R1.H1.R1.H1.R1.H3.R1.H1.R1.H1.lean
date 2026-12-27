import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39318 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3547567) (lf 118760544075846) (lf 90119)) (node (lf 828746454143238280) (lf 1335360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 783712101364776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 11677974574) (lf 761931) (lf 761931))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 140750776959046) (lf 79791760605864921497911300)) (node (lf 96218610196615) (lf 8264843985735028801552) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 7822194193255813709854) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1080980466318344256) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 7315234853) (lf 79173293539344) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 774711503340535848) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 6125057697579801018376) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822122132367603810436) (lf 107212987432990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 100065759117336) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1008900880973955116) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 118757188632596) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 3375389) (lf 140751984918616) (lf 1597587)) (node (lf 120958896808084) (lf 1335372) (lf 120958896808084) (lf 120958896808084)) (node (lf 11511025036863824265240) (lf 7822239228152575868956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 1008905279020564532) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 756683907336044560) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 810734802801426462) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 963880279876485192) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449468971) (lf 702645109854011416) (lf 7449468971) (lf 7449468971)) (node (lf 1663115) (lf 8264961092519480180776) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 8560181037701221892104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301523) (lf 13087604776) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 10201169944) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 8855401020266358947884) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 118757322850326) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 118758396592166) (lf 13221568645)) (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 1008892084881031196) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 963870381587300406) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957888523) (lf 3514795) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999369) (lf 7379481334988652527632) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 900806791993557022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 117661971955796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 756688304577249304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 123156577386536) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574823) (lf 101164465455116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6715326495144419672198) (lf 95668450885678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 711654507326717980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 8855256906177794457646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985325) (lf 107763145932836) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 118760409858116) (lf 4765048839)) (node (lf 99517145063557) (lf 6641512492847125954576) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548469) (lf 1080949680932519964) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942040) (lf 963870384271835190) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 6346382602072256233604) (lf 3178869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936279962452104) (lf 100065222246416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 963857190132301854) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 76974940848136) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 954848888547205148) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583670289) (lf 8855220865286147522584) (lf 7583670289) (lf 7583670289)) (node (lf 1744981) (lf 7896017206044386557996) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 118756785979406) (lf 7584211049) (lf 7584211049))) (node (node (lf 48932092846089) (lf 12080144436) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 7895963154052764991516) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 1008901980485681198) (lf 119311441764553) (lf 119311441764553)) (node (lf 70927023743041) (lf 107764488110136) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 135253218738246) (lf 1138821)) (node (lf 972878684850667656) (lf 13087260736) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 8855220867485170778140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154291384394) (lf 100067638165556) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 92918464454791) (lf 3342663) (lf 129756868477016) (lf 92918464454791)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705601592) (lf 783713200876404766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 1080981565829988416) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 783715955024183312) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739125925) (lf 123154966773776) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 8855220874082240544808) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 6789149491433807593480) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230220957885309060) (lf 13087522846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16308920467) (lf 963853888912883736) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 8855337969871575646252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 140753998184566) (lf 1409359877)) (node (lf 1288081172555022350) (lf 13087260748) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 101716973658265) (lf 819740902544556060) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843421) (lf 8265096207105371308084) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174537) (lf 92368640737296) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 7896026205547059920926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 13422805064) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724190736521) (lf 783715955561054232) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449468943) (lf 8855139800492854706200) (lf 7449468943) (lf 7449468943)) (node (lf 12249124504285601153092) (lf 1008898681950699560) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148748914294828) (lf 130851011411976) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 100615985504407) (lf 810742494416699427) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 954846692342661144) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 131952938975276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260759) (lf 140747555733526) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 108863999754296) (lf 11074183301)) (node (lf 1466531) (lf 16107044931) (lf 1466531) (lf 1466531)) (node (lf 1564843) (lf 7896161312436369653788) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 100064014368822) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168335497) (lf 8855220860888101011472) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430052551) (lf 900806795349000222) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 1008922873220038740) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 711654507528044572) (lf 1220629) (lf 1220629)) (node (lf 7583686701) (lf 92369177608216) (lf 7583686701) (lf 7583686701)) (node (lf 130856783528078) (lf 11275321384) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 118756651761676) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7896026205551489900678) (lf 11678277678) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508531) (lf 7895918118056491204636) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 95662612414510) (lf 1777753) (lf 1777753)) (node (lf 17248919741) (lf 129753378816036) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 134153572876356) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 83572547584016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 6641584558137745408030) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 131953610063926) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7181017131) (lf 954842291477413904) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 131951999451166) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 10940022812) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583834129) (lf 810731500105793560) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632900) (lf 810742499382820908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 91268994875406) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988168) (lf 12215148598) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802505339063) (lf 756690507761254428) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441666201) (lf 8265096203806836424750) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248944352) (lf 127555697705016) (lf 17248944352) (lf 17248944352))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1933420) (lf 1138823)) (node (lf 1279072873654419468) (lf 13422362691) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 31339772813337) (lf 7379508363183486566428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 1008905279020466228) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432581) (lf 3391821) (lf 140751984918616) (lf 84122371432581)) (node (lf 8486322024707362447522) (lf 711647911062257680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 8855220868584682405918) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 15033172032) (lf 1990851) (lf 1990851))) (node (node (lf 10671480971) (lf 1080953530431176720) (lf 10671480971) (lf 10671480971)) (node (lf 130303739076749) (lf 5829873772398985314328) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 810740296198815784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 8560036922513145774088) (lf 7449960523) (lf 7449960523))) (node (node (lf 30238650343447) (lf 783718705078321192) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864371) (lf 83571339952152) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834291348) (lf 1080958476085723180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1675403390463279156) (lf 130851816718356) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 104464276177038) (lf 14228414548) (lf 104464276177038) (lf 104464276177038)) (node (lf 101717040758936) (lf 1008892084880932892) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810589) (lf 963869284760207412) (lf 1810589) (lf 1810589))) (node (node (lf 5033287691) (lf 3473755) (lf 5033287691) (lf 5033287691)) (node (lf 2751766537) (lf 774698305845559312) (lf 2751766537) (lf 2751766537)) (node (lf 125907571875973) (lf 819742002056183838) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 116556688949324) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731948684) (lf 819744752580083736) (lf 9731948684) (lf 9731948684)) (node (lf 105015105872015) (lf 6641539518842936737816) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 7896107275837910876200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 8707836055084459556872) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782161559) (lf 954857684640038947) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 123155503644696) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 810743595539005486) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 107762206408726) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 130854232637496) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 1335422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 954848891365916700) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695256) (lf 900819989488533558) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160357) (lf 7822230214356251344912) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 10603823134) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 123159664394326) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362461201) (lf 6715389545532692463640) (lf 4362461201) (lf 4362461201)) (node (lf 5839167571) (lf 7895990184446622285868) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 140746884644876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759301653) (lf 819754099167117364) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258007) (lf 711654511487467548) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 1080959575597252654) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753327849660) (lf 101166210285606) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 8707836088069808390212) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 6346382602065745772560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 8855193846986918133790) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 116553870311488) (lf 843843) (lf 843843))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 15772000427) (lf 9664200720) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 6641602578033813061672) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 101164197019656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516071190661) (lf 85770363232284) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161132302352) (lf 8264952076524132401176) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311307530437) (lf 7896026213243641315372) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 108861181181966) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307280507029) (lf 109962102112320) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617327796375) (lf 774704902110019612) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622395033) (lf 8855401021365870575662) (lf 123709622395033) (lf 123709622395033)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 2097280) (lf 1204363)) (node (lf 103914386137229) (lf 116561319460940) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542185) (lf 98966515908636) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 7822320306140008218676) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3391829) (lf 135255500439656) (lf 110511187370117)) (node (lf 1384489) (lf 6420223621556246741008) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 810734798640676894) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1032256) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 1062952877763674252) (lf 6641530511643681980440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 98967321215016) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 107213658521640) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987297813) (lf 954846689524023320) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 8855392013067104190508) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 101165136543766) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 78582687194285503361908741) (lf 3195173) (lf 8560118003799113007142) (lf 78582687194285503361908741)) (node (lf 999903581552427150) (lf 14362894422) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516147) (lf 7822320292945868685340) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 1080962875072053300) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 94567664025616) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 1008893184392560670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 15033172044) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 83567984533528) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664260774) (lf 86871619387416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681615) (lf 116559507521576) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 7231790286609372577804) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615985488007) (lf 11543273516) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 819750793988456494) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928128694) (lf 129752439291926) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 9076770962947600744504) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 5829855753602429288464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 8855446047466539712540) (lf 4094074909) (lf 4094074909)) (node (lf 1585337444088922200) (lf 116560447045686) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 819734302119346192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503777927) (lf 116558836432926) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 131956428636256) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509573) (lf 89620667170844) (lf 46731190509573) (lf 46731190509573)) (node (lf 3020234769) (lf 774702707247513624) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 6715425585324827770924) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 101164599672846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48932092846103) (lf 98961147322420) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104703966975552176150) (lf 6715371533333206204444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332377) (lf 109962840309806) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093889002892771967038) (lf 118758396592166) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 129755660517446) (lf 40133852209159)) (node (lf 88859811084653856798556166) (lf 702640711002193936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 622656) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879765196810) (lf 3383707) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1417261) (lf 109960827043856) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7895981175048344272936) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 127552476479496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108525670533) (lf 774708756708950046) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 819738700165857304) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319253) (lf 819749698637578284) (lf 134704470319253) (lf 134704470319253)) (node (lf 140753663525096) (lf 82473304375316) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 101715094446217) (lf 123156241842240) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 8855211860285916020764) (lf 135802505322663) (lf 135802505322663)) (node (lf 977398781112287384) (lf 123156980039726) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3178761) (lf 127556637229126) (lf 155659)) (node (lf 972861642219094152) (lf 548928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 783712102170083356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 819754092523339828) (lf 778323) (lf 778323))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 8560262136579375169606) (lf 79791760605869319544422404)) (node (lf 127005338443943) (lf 85771570872336) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 14227767360) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315234829) (lf 116557896908816) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 783718698434543656) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 6789140484234552836104) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7822230220957885309074) (lf 107212987531294) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 900803493190172696) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1080958476085624876) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 140747421515796) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 120958896808076) (lf 622659) (lf 120958896808076) (lf 120958896808076)) (node (lf 101717107974313) (lf 7896026204447548293148) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820701) (lf 1080962874132234292) (lf 6241820701) (lf 6241820701))) (node (node (lf 6198790635083801870468) (lf 3408215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825541159) (lf 7822176171160722800656) (lf 3825541159) (lf 3825541159)) (node (lf 46734412128261) (lf 819741997895434270) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 123158724870216) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973581) (lf 756694357796782104) (lf 1140973581) (lf 1140973581)) (node (lf 3154436111) (lf 7822122132363240767512) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710789) (lf 100066832859176) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 118756383326216) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 100615582834835) (lf 92369916510248) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 83571340050456) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 117659287601196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 129752439291926) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 135251071254566) (lf 10000375941)) (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 1080949679992700956) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1008906378532094006) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932939) (lf 3539297) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168335525) (lf 783705505100316688) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736542807803314182) (lf 7896107270340352737310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 963886876946251860) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (node (lf 3154485289) (lf 756688305382555672) (lf 3154485289) (lf 3154485289)) (node (lf 130856783528134) (lf 1008898683964227624) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826572574767) (lf 107761535320076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 95668450983982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 7379409283991684235292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 100067235512366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985309) (lf 108862657576996) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 127556503011396) (lf 9597689991)) (node (lf 125906229469349) (lf 6715299469142098378768) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 10470015004) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 8855446061760190873654) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 702640716170477700) (lf 3195253) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 819734305474789392) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8855446048566051340318) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 954870333855924252) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362412049) (lf 95667712540696) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610181) (lf 8264952087519248678956) (lf 64327403610181) (lf 64327403610181)) (node (lf 8657969263) (lf 127552879132686) (lf 8657969263) (lf 8657969263))) (node (node (lf 10330428896601853558792) (lf 13087703092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669491) (lf 8264898035527627112476) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441764505) (lf 1080959575597350958) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023611969) (lf 108863999754296) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 140750776959046) (lf 1204357)) (node (lf 972878684850651272) (lf 954873085252239432) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 819754096684089396) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 3457353) (lf 130856380121176) (lf 110510650499207)) (node (lf 127005875364007) (lf 6420178585559972954128) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 783713201681711134) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 14362001472) (lf 1990891) (lf 1990891))) (node (node (lf 10671497359) (lf 89619861864464) (lf 10671497359) (lf 10671497359)) (node (lf 130303739125901) (lf 131951059927056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 95668786282536) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110232232) (lf 7305658325498614562824) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1237015) (lf 89620801896478) (lf 1237015) (lf 1237015)) (node (lf 8929043885775664726162) (lf 1008889885857677336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 109962706092076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019665060905138) (lf 118757188632596) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 1288081174635470870) (lf 963886881576763476) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 833265998702641304) (lf 85767007764508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101304989) (lf 116560312827956) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999399) (lf 756683910691487760) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 8264961087021922041886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304034852) (lf 963886874261880908) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 79724123619464) (lf 810737553325326360) (lf 79724123619464) (lf 79724123619464)) (node (lf 96218744414351) (lf 85772107743256) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 1080956277062369320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177963) (lf 134149546344456) (lf 16175177963) (lf 16175177963))) (node (node (lf 118208171548823) (lf 810742501865848876) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 8855401009271242670104) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 11543756844) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975162455) (lf 7305658333195195957270) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 118759604551736) (lf 13221666949)) (node (lf 1351717) (lf 16107724912) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 8265096193911231774748) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 7896107283534492270646) (lf 1826975) (lf 1826975))) (node (node (lf 42334217707533) (lf 3457381) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160359) (lf 95667175669776) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 954849988058906654) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 131955623329876) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465171) (lf 878288799225069596) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362461225) (lf 756688308737998872) (lf 4362461225) (lf 4362461225)) (node (lf 130856783495310) (lf 783720897457799212) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 127552744914956) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551422750854) (lf 11677491246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 8264852999531353325596) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 954858784151830574) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753864851676) (lf 130852890460196) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 135253084520516) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 684626316653428752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 6715371534432717832222) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 12214845494) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 774704907479523460) (lf 3309943) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884478223274941366282) (lf 963849490866372624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 1080950780444147742) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 82472499068936) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908652483279650832) (lf 7379508360984463310872) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102762089264516544363790356) (lf 819749694476828716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 101164599672846) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560971784) (lf 12214362166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 8855392014166615818286) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 129754720993336) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1949806) (lf 1204359)) (node (lf 1279072875734867988) (lf 13423370312) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 35737953558569) (lf 7822230220953321111580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 1080962874132135988) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454789) (lf 3440973) (lf 129757942218856) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 86871082516496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 95668115193886) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 123153758814272) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 9663963152) (lf 11745222795) (lf 11745222795)) (node (lf 846771849111306380) (lf 6198808653873847435288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874296258696) (lf 7822230227550390878248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 101164197019656) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 810740302842593320) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 7822320290746845429784) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 11543347244) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 134150351650836) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 122056462221454) (lf 14227767363) (lf 122056462221454) (lf 122056462221454)) (node (lf 101716906541208) (lf 1080949679992602652) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 8855446060660679245876) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 7822194185559232315408) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276696404162) (lf 86866519392286) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 1080981565829988428) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731948680) (lf 89620398735384) (lf 9731948680) (lf 9731948680)) (node (lf 131404458746023) (lf 7379409281792660979736) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601103884) (lf 109962437656616) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823917) (lf 8781623031379431981064) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 1080958479508570156) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025317) (lf 131951596797976) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 8264952088618760306734) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 108861718052886) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 135252279214136) (lf 1543577607)) (node (lf 88255274414894044227608610) (lf 1032259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 8855401011470265925660) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1008906378532192310) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 86321394720907) (lf 3195245) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 86869874933790) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 131955757547606) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834159) (lf 774702703086764056) (lf 7583834159) (lf 7583834159)) (node (lf 14430150867) (lf 8264925065921484406828) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 108861046964236) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945346069) (lf 98966985769012) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 6346436651858344083484) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 11677466670) (lf 53332287348761) (lf 53332287348761)) (node (lf 134156258083004) (lf 107763280150566) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 8781623064364780814404) (lf 13355901063)) (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 92369580261406) (lf 4228309039) (lf 4228309039)) (node (lf 876611) (lf 117653516156992) (lf 876611) (lf 876611))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452171) (lf 79173293441040) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098123534404) (lf 774711499179786280) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282160193960349040680) (lf 108860778528776) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108257235077) (lf 107212853723164) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835160998084624) (lf 98966247473176) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704738771155) (lf 8264961094718503436332) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124990184) (lf 118756785979406) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 101715094462601) (lf 10939367488) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418983) (lf 774704902915325980) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638600) (lf 117659421818926) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227907) (lf 1605700) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 127557845188696) (lf 1335435)) (node (lf 121506572181645) (lf 123156241842252) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953542169) (lf 810733703289798684) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 8265042163909842763828) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001391241) (lf 3424597) (lf 130857722298476) (lf 92919001391241)) (node (lf 2751782949) (lf 6715371526736136437776) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 13422395464) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745353871) (lf 89619862372368) (lf 11745353871) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 6715317487938654404632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 810740300359565352) (lf 5167996939) (lf 5167996939)) (node (lf 1071986469458493610) (lf 7969876220142187741192) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 954855490918711336) (lf 47830836371463) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 963853888912982040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 116559775957036) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706483601589) (lf 107762206408726) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 107763280150566) (lf 9463472261)) (node (lf 303139) (lf 117660831432790) (lf 303139) (lf 303139)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 12080627764) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 3825541129) (lf 774698309201002512) (lf 3825541129) (lf 3825541129)) (node (lf 1026937276495052932) (lf 1080950779504230430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 16107044940) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 954846689523949592) (lf 10134659219) (lf 10134659219)) (node (lf 1071952929991475342) (lf 711652312464211992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845511) (lf 117659019165736) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 6420178592157042720796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 7822239238048180518958) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 134150485868566) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 9445705844422462865464) (lf 2617368583)) (node (lf 99517413531813) (lf 6198790635077291409424) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088905816) (lf 954863185017077814) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 7822239221555506102288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486466154191170060422) (lf 954849990877544478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1080987064327864416) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 85766403784732) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583670313) (lf 783709902341521432) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 810742495222071340) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 954862082686615587) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 756690503600504860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 900815591442022446) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884494345342271550) (lf 127554489745446) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 130855172161606) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 7379400270195359711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 6715389548831227346974) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 8456339520) (lf 1925349) (lf 1925349))) (node (node (lf 9961448981879765196806) (lf 3408255) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3020251173) (lf 954842291477512208) (lf 3020251173) (lf 3020251173)) (node (lf 110514274869385) (lf 8264916056523206393896) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136348821) (lf 878297595452440606) (lf 117110136348821) (lf 117110136348821)) (node (lf 7717953587) (lf 7896026202248525037592) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237781) (lf 94563100786732) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 90169885884436) (lf 1990771) (lf 1990771))) (node (node (lf 119307280490633) (lf 131952334995520) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 94568469331996) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008925627905540248) (lf 1008901982499110958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3391749) (lf 134153572876356) (lf 3391749) (lf 3391749)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 1597504) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 7895990175650529263644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 7822239241346715402292) (lf 778315) (lf 778315))) (node (node (lf 79791760605869320014209030) (lf 3260743) (lf 8707836089169320017990) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 702640715162943504) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015575691422) (lf 94568603549726) (lf 105015575691422) (lf 105015575691422)) (node (lf 1990887) (lf 116556688949312) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 774708755769425936) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238057828838834188) (lf 954842294296150032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 7379481348182792060968) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 7969732104954111623176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230218758660702340) (lf 1080953531370700830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 83567984508952) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 11543248940) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 91269397528596) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3440925) (lf 140753058660456) (lf 1089541)) (node (lf 990895282651824268) (lf 1597516) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 12080218164) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782921) (lf 8264898028930557345808) (lf 2751782921) (lf 2751782921)) (node (lf 55530505150469) (lf 7379517371482252951582) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852564549) (lf 1008916276150272072) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973577) (lf 774708756306296856) (lf 1140973577) (lf 1140973577)) (node (lf 7449468967) (lf 7895909108658213191704) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 900812289283194920) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 127552476479496) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118207768879251) (lf 107213659029544) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 8265096191712208519192) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 123156845821996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 134150485868566) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 1368227) (lf 123153758814275) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 10469605404) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1080963973643763766) (lf 15101321375) (lf 15101321375))) (node (node (lf 42332338626565) (lf 3195235) (lf 42332338626565) (lf 42332338626565)) (node (lf 92919941079177) (lf 7822203192758487072784) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 8265042151815214858270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 8855446078252865290324) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161436819) (lf 107212585287704) (lf 14161436819) (lf 14161436819)) (node (lf 4362461229) (lf 8264898033328603856920) (lf 4362461229) (lf 4362461229)) (node (lf 122059348295822) (lf 131952670539816) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826438324271) (lf 108861046964236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551489900690) (lf 1080959579020197934) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424645268) (lf 711654508132024348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 819750798149206062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985277) (lf 1343524) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 129755526299716) (lf 10134560903)) (node (lf 99517413499013) (lf 684626312492679184) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548461) (lf 6346436652957855711262) (lf 1548461) (lf 1548461)) (node (lf 1153045214564942040) (lf 123157516910646) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 774698310208405636) (lf 3228021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154485291) (lf 900799095143661584) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 123155906297886) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 1008892084880957468) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583834153) (lf 783709906502271000) (lf 7583834153) (lf 7583834153)) (node (lf 48933972254741) (lf 8855247897879028072492) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 130851414065166) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573011789929414664) (lf 100066497396790) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 8855193845887406506012) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 11677564974) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926084087873) (lf 1507384) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1769560) (lf 1335429)) (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 783712105525526556) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 98961147297844) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3195211) (lf 134154915053656) (lf 92919001325703)) (node (lf 127005875298439) (lf 6715326490739862650896) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 7822203200455068467230) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 117656200593472) (lf 1925315) (lf 1925315))) (node (node (lf 11745239183) (lf 107212048007184) (lf 11745239183) (lf 11745239183)) (node (lf 103915460010125) (lf 1080943083862753296) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 783718702595293224) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992018976014504) (lf 91268592222216) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 17044108140563) (lf 107212987940894) (lf 17044108140563) (lf 17044108140563)) (node (lf 1482805) (lf 1080947480969347096) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 954857684640301100) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 1288081174635470862) (lf 1008922871206674499) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101717040857256) (lf 954848888547180572) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810645) (lf 954862085505450036) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 6420241635954756255760) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 8855256897381701435422) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1008922871206674508) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724123619464) (lf 878300893584719896) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971431) (lf 702645113209454616) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 11274813480) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873069) (lf 135249057988616) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834823) (lf 94562295316515) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 810743594733699118) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 91269531746326) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 127555697705016) (lf 13221798021)) (node (lf 29140078370853) (lf 131952335110256) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222563498) (lf 8855392004271011168284) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843297) (lf 8265042165009354391606) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888517) (lf 3178857) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447402121) (lf 783705508455759888) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 1008893184392658974) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 14228111444) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190509587) (lf 756694358065217564) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154452497) (lf 6420241640352802766872) (lf 3154452497) (lf 3154452497)) (node (lf 1071978770662473870) (lf 783720898263105580) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 129751768203276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 8855148809891132719132) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 963865983540789294) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753864851644) (lf 134151425392676) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 140750642741316) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 5829873768000938803216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 756691603112132638) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 13422362688) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3342711) (lf 1171471) (lf 1171471)) (node (lf 11745468587) (lf 1008885487811166224) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 10604232734) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 90169080578056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161132335144) (lf 7822230218754297856024) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726248130400632852) (lf 819749695282135084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 9445561706144642564110) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 116559910174766) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 130854232637496) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1998964) (lf 1335431)) (node (lf 1279072875734867980) (lf 116559171977292) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 35737953558553) (lf 8264952078723155656732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 12080119860) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3457357) (lf 130857453863016) (lf 110510650499205)) (node (lf 8486322021408760414342) (lf 711647914417700880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 783713205037154334) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 16107044928) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 10939924496) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674276) (lf 6346382606463792283672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 8264952085320225423400) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 7969822176946659196936) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447000599) (lf 819747502097350696) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 109961363914776) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 94566456328236) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 135249863294996) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 8560262117887677497380) (lf 4630683653)) (node (lf 122058542669974) (lf 14228676692) (lf 122058542669974) (lf 122058542669974)) (node (lf 516157) (lf 10469507100) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 123157382692916) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 954873085387358340) (lf 954849988058808350) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 14362001484) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731932296) (lf 107212584779800) (lf 9731932296) (lf 9731932296)) (node (lf 131403384938639) (lf 711652309108768792) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 11274911784) (lf 16040681671) (lf 16040681671)) (node (lf 16175177901) (lf 78074720927756) (lf 16175177901) (lf 16175177901))) (node (node (lf 118208171532435) (lf 11543085091) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 1080947481909264408) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 98967723868206) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 118757322850326) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 140749837434936) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 1597566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 117658213859356) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450695256) (lf 12214435894) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160329) (lf 810727106220032016) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503909063) (lf 8265096195010743402526) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 1080981566769725526) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 819744752848519196) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583686673) (lf 7895981166252251250712) (lf 7583686673) (lf 7583686673)) (node (lf 16309199059) (lf 8855220876281263800364) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 118756651761676) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301641) (lf 107214463828020) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 6420223628153316507676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 95665967857710) (lf 48934106505241) (lf 48934106505241)) (node (lf 70927023792239) (lf 108862791794726) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 118760544075846) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 6641530507245635469328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 756691607272882206) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 123151745384512) (lf 942147) (lf 942147))) (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (node (lf 15772016811) (lf 7822320286348798918672) (lf 15772016811) (lf 15772016811)) (node (lf 12101460469257547055112) (lf 774711499985092648) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807456308923179341512744) (lf 1114120) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136316053) (lf 756694358199435294) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 819738699360550936) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 8855256905078282829868) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541484) (lf 127552879132686) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 119307280507017) (lf 13086851136) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 8265118743802991411352) (lf 963865986225324078) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260675) (lf 118760409858116) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 130856380121176) (lf 1597579)) (node (lf 103364630315148) (lf 123151745384515) (lf 103364630315148) (lf 103364630315148)) (node (lf 31339638497305) (lf 819740898383806492) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321741) (lf 109963242962996) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3473749) (lf 134156257230956) (lf 110511187435657)) (node (lf 31338833174565) (lf 756683906530738192) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 810734799445983262) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 116561655005256) (lf 7047258181) (lf 7047258181))) (node (node (lf 6420178585566483398790) (lf 107212048416784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763625100) (lf 702645109048705048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12175328511995280900106) (lf 819747495453573160) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 1080956280485314600) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 1008889885857775640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 954857687458938924) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547861) (lf 108861718052886) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 7969876236634862157862) (lf 10000343173)) (node (lf 319523) (lf 15033172003) (lf 319523) (lf 319523)) (node (lf 417835) (lf 900805695837372444) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 100060658925622) (lf 6376054815) (lf 6376054815))) (node (node (lf 909820592747806859) (lf 3473761) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7046897705) (lf 6715398548333900709904) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 10603724830) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 131949851967564) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 1080953530968047640) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664260750) (lf 6641584554839210524696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14966907023) (lf 963862687690440744) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574827) (lf 90169349013516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 94568939765804) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 6641539521041959993372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 7896026214343152943150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 91270471270436) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 108864805060676) (lf 2617434119)) (node (lf 95119098552453) (lf 6346364587667236257808) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 1008892086894460956) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 8855401025763917086774) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118005452542083208) (lf 8264961079325340647440) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 8855401012569777553438) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 15033417824) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 89620667269148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362444817) (lf 783709903146827800) (lf 4362444817) (lf 4362444817)) (node (lf 16309182611) (lf 810742496027377708) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 108861181181966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945329673) (lf 1080962877555081268) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730988573316399126) (lf 756690504405811228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 954858784151928878) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105473) (lf 130853024677926) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 134153707094086) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 702640711807500304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 774706001621647390) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 963886874261880896) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 3020251149) (lf 1008885487811264528) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906183) (lf 8855211866882985787432) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 130851011411976) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283269) (lf 810737553727979550) (lf 117110136283269) (lf 117110136283269)) (node (lf 92487031301390908245950482) (lf 8264961083723387158552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 954857684640202796) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 101165002326036) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007061) (lf 131954482479168) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968320663) (lf 774704906270769180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627771322520) (lf 131953073193006) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3449251) (lf 140750642741316) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 130855172161606) (lf 1106053)) (node (lf 7969822186296669536392) (lf 10939777088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8264961099116549947444) (lf 680011) (lf 680011))) (node (node (lf 84122371432583) (lf 3293511) (lf 127557845188696) (lf 84122371432583)) (node (lf 127005875314855) (lf 6198817656675055681552) (lf 127005875314855) (lf 127005875314855)) (node (lf 8657575993) (lf 774706005782396958) (lf 8657575993) (lf 8657575993)) (node (lf 1892547) (lf 1008923970718318656) (lf 1892547) (lf 1892547))) (node (node (lf 9731956871) (lf 783705503086960656) (lf 9731956871) (lf 9731956871)) (node (lf 95119232770189) (lf 117657408552976) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 8264925063722461151272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 8560027915313891016712) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 954846689523925016) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 94566456229932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3473693) (lf 140753461313646) (lf 872488965)) (node (lf 1302559) (lf 8456339523) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 100066027552796) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305045) (lf 98964502839348) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454313395251101828) (lf 3490135) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7046766631) (lf 8855193839290336739344) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 7822239229252087496734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 131954818023496) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957193) (lf 783709901133471768) (lf 1140957193) (lf 1140957193)) (node (lf 4228243471) (lf 8264843990133075312664) (lf 4228243471) (lf 4228243471)) (node (lf 59928551661581) (lf 963862685005905960) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 129751499767816) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 87421443301511) (lf 783720904101576748) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025331) (lf 116558433779736) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 1008900882987483180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 107764488110136) (lf 13221601413)) (node (lf 1400995) (lf 16107462768) (lf 1400995) (lf 1400995)) (node (lf 1564851) (lf 85770363306012) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 12214337590) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402149) (lf 8264925050528321617936) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 109961766567966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 123159530176596) (lf 7986815079) (lf 7986815079))) (node (node (lf 945853788350218387) (lf 734173611149213724) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3154485265) (lf 8855193843688383250456) (lf 3154485265) (lf 3154485265)) (node (lf 130855441318030) (lf 1080956278002286632) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826438291503) (lf 1146892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026202252887867526) (lf 11677319203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 900815587818078254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248919773) (lf 127554355527716) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 130855037943876) (lf 11208302727)) (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548445) (lf 6420223629252828135454) (lf 1548445) (lf 1548445)) (node (lf 140752589668572) (lf 1008906380545622070) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 774704907479523466) (lf 3277173) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3020251147) (lf 79169937997840) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 1008893186406088734) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 6124994647185017716744) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 1080953531236483100) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583637521) (lf 6715425574329711493144) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 98967589650476) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 140747018862606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 12214255651) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091735) (lf 92369446043676) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 7896161322331974303790) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248952545) (lf 118759604551736) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1900648) (lf 1597573)) (node (lf 1279055281468375052) (lf 13423108168) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 31339772813353) (lf 6715425576528734748700) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 963869282075672628) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3375437) (lf 135254426697816) (lf 110511187370119)) (node (lf 6715398561535624495238) (lf 711647910256951312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1080987063388209216) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 954870333050617872) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884133) (lf 9664708624) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 6715425583125804515368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 7969741112153366380552) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140551) (lf 774711505823563816) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339638579221) (lf 10201071640) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 1008900880974053420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463279188) (lf 129752305074196) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 105014031999119) (lf 1080980466318344259) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717040857240) (lf 963856087936139292) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832803997) (lf 117659824472116) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 774698305040252944) (lf 3825541157) (lf 3825541157)) (node (lf 117111478853765) (lf 100066161770526) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 14227767372) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724123619464) (lf 819738698689306648) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971407) (lf 6346391613663047041048) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 92367432974376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726061) (lf 8560262102494514708488) (lf 15906726061) (lf 15906726061))) (node (node (lf 118207768879239) (lf 94568939257900) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447573) (lf 963853891597418520) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 7379508373079091216430) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 9076626829067826954262) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 131954482593904) (lf 55528894275589) (lf 55528894275589)) (node (lf 1548349) (lf 116558702215196) (lf 1548349) (lf 1548349)) (node (lf 70925010329689) (lf 109963377180726) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 42333143932933) (lf 3211625) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168319113) (lf 810727102059282448) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 1080950779504328734) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 8855446079352376918102) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801122323) (lf 774708756574732316) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583686697) (lf 6641602569237720039448) (lf 7583686697) (lf 7583686697)) (node (lf 1728595) (lf 7822203208151649861676) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 95668451393582) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 86871887822876) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 1008901980485582894) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753864720572) (lf 140748495257636) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8560262135479863541828) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 6198808649475800924176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 7822176178857304195102) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 109959619084352) (lf 827459) (lf 827459))) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611234443) (lf 1080943082922835984) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 6420241649148895789096) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 91268592222216) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525703317) (lf 89620667678748) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124825265393434640) (lf 7896017195049270280216) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762974726248130400518164) (lf 7822239236948668891180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837160) (lf 107761669537806) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462613) (lf 100066497904694) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307448473) (lf 954858786970566702) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195139) (lf 140749837434936) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 2015350) (lf 1597575)) (node (lf 10478164998020038557708) (lf 116553870311491) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 31339772715033) (lf 8855247889082935050268) (lf 31339772715033) (lf 31339772715033)) (node (lf 122060556353738) (lf 98964502741044) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 92919001325701) (lf 3375445) (lf 134155988795496) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 6346436645261274316816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 6715425577628246376478) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 131949851967552) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 9664225296) (lf 10671480967) (lf 10671480967)) (node (lf 1062944631225090188) (lf 6420169582758764707864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 8855247895680004816936) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650327059) (lf 92369916002344) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864341) (lf 900803496814116888) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 7896161321232462676012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662549) (lf 90170020102166) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 101166210285606) (lf 4630814725)) (node (lf 122058542669966) (lf 14362001475) (lf 122058542669966) (lf 122058542669966)) (node (lf 499763) (lf 85770363207708) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 131953475846196) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 8855211853688846254096) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 963857187447767070) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 1080987063388209228) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 89620398833688) (lf 1204243) (lf 1204243)) (node (lf 855780147877691534) (lf 7895918115857467949080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 92367433072680) (lf 13624729743) (lf 13624729743)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702859460757) (lf 10201579544) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 810743598894448686) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 127553416003606) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 8560262128882793775160) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 5756068777307456864272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 963856090620674076) (lf 4094074925) (lf 4094074925)) (node (lf 1585337444088922204) (lf 100064014467126) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 95118293049483) (lf 3211631) (lf 95118293049483) (lf 95118293049483)) (node (lf 828755251310133384) (lf 819734301314039824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430036103) (lf 8855392005370522796062) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 14362329174) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465157) (lf 819740898585133084) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362444841) (lf 94568200896536) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 95669054717996) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346057) (lf 98966985867316) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 6641584557038233780252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 900815588086579246) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093889002893308837950) (lf 1359910) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1122313) (lf 3522881) (lf 127556637229126) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 6715317483540607893520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 6420241643651337650206) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 131948912148544) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8633859947400709554314) (lf 8265042144118633463824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 7822194198753371848744) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 118756383326216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626117) (lf 878294296917508126) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 7379517368183718068248) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 100067101294636) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663541480) (lf 82473304375316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 119309428007063) (lf 116559171977280) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 7895981168451274506268) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905638552) (lf 8855446057362144362542) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335443) (lf 3490073) (lf 135254426697816) (lf 1335443)) (node (lf 120956816359564) (lf 131952334995532) (lf 120956816359564) (lf 120956816359564)) (node (lf 35737953443865) (lf 819740899189112860) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 954862082686812212) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261177481) (lf 3539285) (lf 140753327095916) (lf 110512261177481)) (node (lf 22542605918217) (lf 7379454313390888255504) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 98966650126366) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 117661166649416) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 734172511369134104) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 7822239234749645635624) (lf 1925323) (lf 1925323)) (node (lf 62129722662989) (lf 7969885227341442498568) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84023517546404981246148614) (lf 11275624488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 1080947480969445400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 8265105209906579554348) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1228822) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 108862791794726) (lf 11074084997)) (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 1414164371881738282) (lf 954848888547278876) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8523603999) (lf 954863182198341686) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 783705504295010320) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504451858498) (lf 86869874835486) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 1032268) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664227982) (lf 6715371531134182948888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040648847) (lf 8855446054063609479208) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 91268860657676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145159) (lf 810743601377476654) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759956) (lf 6715326497336932417564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 8264961095818015064110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 101166076067876) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 125905692598437) (lf 6420151563962208682000) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 131951865233436) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 117659958689846) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 8855256889685120040976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964805) (lf 117658348077086) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 16107159664) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 107212853313564) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583834157) (lf 7895990173451506008088) (lf 7583834157) (lf 7583834157)) (node (lf 8929188018558074372242) (lf 7822230229749414133804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 1163278) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846101) (lf 12080930868) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 7822176177757792567324) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 963865983540887598) (lf 123709622509781) (lf 123709622509781)) (node (lf 70927023743073) (lf 140748629475366) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 135253218738246) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 774706002426953758) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1008922871206674496) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020201997) (lf 9664299024) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 94569274638376) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388457) (lf 140746616209416) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6641530511650192507012) (lf 89620801388574) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 8855256894083166552088) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 963864884029161516) (lf 119311307415701) (lf 119311307415701)) (node (lf 13651122103080490516530) (lf 1212436) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 119309428007049) (lf 524323) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 6715398554930970476572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1080959576537169966) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 1622086) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p39318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a8b1c6150c2616f21b8c27906e2210e8b18842902723c440952078c2a16f22dbc493008e12da1d7c5b707de07121d2c3af074a11321e6c23d0799474636e849509fa47428ebc48d07a6475c8f591dfa3be221a902c04301c5480e314914aa3cb015c8f243f98f0a11321f9c3f307f21132476c86d11d9231647988c50ced23ae45a88eaa403091414a51ff803203a21e6c6d5079947f6389873887db0fb414a51fb891600b425451f9817e04d28fbc6d722c147d60868132a3e7208c41751f185ea11328b3c53f026521ee8b3887aa3df08640c351ed847a1b541e9827aa3d708f436b827aa25b1b7c89651e99172194a8f3c32304f1479624686d30b2a13128f1c5a10efa1eba1cbc3cb072e451c47451e18b020ed40c251df916a21228eec6e121ca16c634587588b5b16c42d68616a2b70c9413c45c5892a13ec8ad45c38b8618442e248858916017c27085a123ae22140cf51db8bfa13242fb51d9820204c285fc493217d221640a8884a3af1b4c2d084c4900f22d440351d580ca02a2203c6e700d2136a202c405088e101a8e9c03b02521ef28e4c6af0e1123a611e91c8908f211c406c8e9101947462da84daa39f002c00381c0a39b001c0e151cb847a0aa413c916f01054726365805d04f5205646c8814878b09840be83c1878a110c1e051c78c6e11f48e2c7d7238742c411551c18c8e13242de51bf8c4e190433150f580ea43d28dec16f0c5e162a0e4c6430ccd07160e48013038946ee20c91b69f8f46ec8de8fc7056a3fa28dec2b905823efa8ddcef91de20adc77651b9848601141344b75883a103c20c8b74a36f2dcc20f8e149eef3ddc7c08fe703a23e827bbd1b71efa07647bb51b783be074c7cc51b5827605fa8d9c6270bd6198a8d8c6290fce199a8d7c21f027643228d6c54b0a8602ec08e51ab8d7e09c22bbc5770c2d46a63898758a34f02cc07051a58882468e3228236a343044401142978902120c14b519f88fe0ffa8cec13b0385466e33c867b0eb146661d5817ea32f04ec0c2519582f60efa8c9c0b30239464632386168f7b02cc07247b98f721a143de518582ce46128c7c6e9052d4636305860f0a8519ae2498627097519a6335860b0cd1462e1eb918991fa21864778860a30f124c35d84bb0c5e161411051858c5e08828c1c315063a0bbc07150fb890643ea8c0c3ef0b7d45fe3228662a2fb02cc071517b8aaa1e2a471c8f311c545e61d2817ea2bb091c1778022810b1b4c02b84c322ba02128b0c05722c10f361e6827a9103041c09947ed8fda22042615177802a1a528bac6d70987123426147958f2a20f4473c8d911cd45ce1bf844ca2e309143728694a2df42ec401516d828616b42af516b8c8615128b4c2c90dca019c14948399072459e479880490ab23a442a5165a17623328b1c8f110a1458624684c322bf02048aec88111e2200a44dc8ef1135456e02084b8a2b31b643835157847643cc12c5155917219528a9c4550911129e24584a69e7300c401b8f38897f123425f515191e222028a7d14f1fb60a6c7e3514f85660a9c7de4255847609528a6c0650149452e3218662a2931e0c30b51478842210c4788862a28b0bb405c811ca2873d1c0918f5ea2831e843e7513f82760602075c6490471039e073800901d5430624090c0a27b11d40c8822a8c031e743cb86948a6722fc46088748a5b14b43008532a277186c2eb8650a273169c89bc7fd106106263e787d10f021ad434a41838306002c0c440ad848600fc35e83b3059e09ba055c0ad000e02aa3f8c04b09691fbe00287f10fdd44d632b91338fb244c647b88b6903b23bc40e512f8d6212ca896c24507d60b2c14a512b8b0217da894c0b906560472893c387089944961bf8400a24742a462280cb17f5219646c8864a243015c7ff511f8d6e12ca88ec6b70975446e35f804d096d21f645a887ca23323cc41c5117881a2cf288ac5651725210609e844c8ff31fe4420510584ba008a400c8350cae2004461482da20a20b2889c73b067944463748294a21f091414b510d82820702885c13b0381442631590aaa20f046c19e510591f222da881c17902ce008a0b9c16302e6008a880c25d062543fe08d90fd85da0cf2853c62f214d43ee325811b046d43e612286eb052d204646c881091ab23a446a50f791e621ea87ac6eb0529228647c88a0914f208c45c484f91ea213a452c8c1114d1ff63fe88a4a1e721f445a883ea1e3216c4778824a1db18c487650ef86d20d4c56050ed88ce088a875c47108f6371a874c2ed0671439e36d87048e1b19e43db470b8e1619e438650e58dc21eda871c47d1949438620490df88960d0286ec2470492113286dc2ed0631431e23590c6a1b321c4411c8f51045435e12d845d06254356438885991ea2162869c4970932185a868c5510b4d433e1bf90cd85da117422650cb88be05b411050c98446087c22f8184a18f0ddc1eb50c5884e0822861c175041543060d48234a17f1aec25c50bd906e42ee478884290ef200443b50b98276008a85bc5530b1542d643790b391f220b2858c8ff1067230441948f791f223da857c45d062942b647b88f910dd42ae23182228fff1ffc41450a9a152364c0648ab8a153031c0688afea14f05bc11050a58c3e115410950a38c7211bc115465b8142082a32cc65b0bfe1962850c51f0a85) (q (ReplayFast.packedGroup 6 0xc2973c13b0762061287ac2c321e94b9602684b8a5c716bc2d58616a5434a8412b52e18afe1fc285fc04b217d215e297889110ad4ab616392aca44714dc911515b8da2456a96fc2d10d664b761d8826ea5b71abc38244a78d52129a96cc37f08054a86950815ca5af04ec11a52d589ba43ca969c6dd25a313f438452cf80e24ab2966c3e708614b2e3758292a5630eb495852c980ce02a28a6c1f5229900c601882ff04a94b1e01a839304ad0f2e02e83cb04f521a644d8868a58b1af413752c38c161702960c67904d94afe22e90daa57b05d485b52bb834a051a95cc6b304d94ade88c88cf0de946462a99190a56b1844331487f90fe1fe412b52b380c21b5c8ad52b1861a09a2930c6d924c14abe01f8316a1e71aa412a90f309514ab636f86b324020a4c13790cf04d94aae35f826ea5531afc13652a780ca07cc05152a5807e09a2951c6470b794a86408883c90bf217c1eb529f8c9a1fa294ec6d700c20c9446f529b960e2c2494cc5cb16050cd619a86e5221d490e09d92432339232e19a88caa52f15743c38146a44b15ec9125295889a4a4e18592818e2a4a02948c6550ff622e2947c37f07754a363748292a517174c58340fb85ea1a5207cc6110c2a1522000c0fb000203e2944c3290e914a1e2c284baa50b106456952838e324a0605a82f6a4ff1ab4383527da19e10c293dc6290f9549e641190a4a4ef111411143e187c2071a93ac3ef0f7149ce8a89174a4e305a40a34e4b8f0223b2661c6a5095132966528cc30322392a652c19503263292937c32304f149b616680a88fe71fcc07b526b8db61c22934c4810461499e2a49265816e038a931c381028d49863b58704a4bf1b6c90b525d848a1b94900802311b30e140a3480d91b240c4153902a8fe720343f9525b8c26198a92cc645046542fe2c290bea4af01a445f50e188fe438292ac44b0811494e3258232a4a319e425b524f80ca231a915c6b1096d479e32185faa3c314842a451d780b60c8c3658278a3971a7437a51998dc6136a423c05b064609e442380faa2f3477c8f5516985fa0e3c3fa48df91be45d2863c6b7096d23e630886150a8923d6290802291e7034c01148f18902468a477c62b043d237e444884b04f123763b5870a91b30af4151902e91971b9414948c98c4e0722463c1c3038e1204325823691831bac26d48bf8dba136a45ad14b0c8645a2459d0d3245522c602a91ca8b071b842c148af83fa4782456c05523cd22ae03091d6912b04f48bc4879827a4662129c23b04a5096611d825884a308ec12842578476095a255c48b095509f620690c6847b08f413e4275847a09d2262c48d098909e611e827884ef08f413b44c7891a131a41ac879106920ae43c882a90db230445f481f9182207a407c86d101d1fde45a87f6910f22d444346ab91ba1aaa448c8dd1129222e46e888a90b723bc42d47fb91ea1fea3fac8f50fe900e647a8038911b23d4448477f91f21dfa426c8f91099217647c885c86fb23641be451d91e61472175c8f305d51fae47887ea8eff237c3bf46ab91961aaa33bc8c90ced21ae46386768c1322cc3044869915e182242bc8b10c11213645586088ff722b4304451d911a147221fc86b087d1fd6434843e86fb215c1be42eb909a0baa01cc7fb007100163fa80048fe71fcc00247eb8fd600123fbc7f700094936315917ea37f177c8df51eb80c247aa203c495080d479627391e4852f091414b51ab848646aa8b6c49922d945d603091749e7300cc79c47f189261fc288fc493223d4476249911ca25f124c897512980da44a217bc24705ed0a4e1228292852309141484271848609c2137c24304dd09ae121826a84db090c136428f848a0a3a25ac493096912ee24984ba89b7125426d438b84920e2a2afc4990abd09a61218268896f124c25b44b3892612ca1fec07107f916ee37385baa25b01c489650f980ea43e288dc4932235492e22584490801492601186870525491e2a985bca48b0684011524381fa008a18ec2c921e90c5e18b8445063949063078548a47f1d4c3b9523d821a04c291dc4ff092a16cc20352398082142a91bc60b22d3183c2a245b78d6e16da475c8eb110d433e23f90ce905320a421f88c110d50a561648067048a45a4372832d06660a5291ac06705920fb2425c86d10950a5614a911187be1132476c6e10f69205e38990a0872f0aac1cb47af8f5e23b440b43fd848a0ff48885233848a0a5c1184885879e2212918c6150b8d0fb612283eca45f15a4916c8b9113323d444c522ba292185c0a1855e8b0716c43da45778b0615da254c48b095109ee11e827aa4531184226518f80e209141fe918ea1eb091487a52278226008a8adc23d22b543d61f590f4a43b02dc30b43ed8dd20fb20fcc1f9243945be8b7807ea3a301cc8e852258aea185a911c53d0c2d16ee24a80730b76136a001c00301ed44d631b913491a7175c5d3454b91e6234a2a3c5470c26152a404c8f110114886421836e875f07dc1d7521b8dae018411e832524350dc611e8370a43f07ec90ec03d0151486e38782790e924866425886d11b5219e47c8867087d479e11e82a523cd485e3c087b4a42b15842fc44c1891a1302909c461077548460fd920f807a02922c8c24521e916362c6860d0b214836357876b22b112e624984b8a41718bc10f52098db6) (ReplayFast.packedGroup 6 0x2cc99f51ff88ba4cb41de4439819208521edc045062209c21ecc3db08720f6214bc297046947be021821923fe47baa41c13d25f14a1e0259286a903019409d81ed038d51fe68583511a5951f62d987b8a8f7011c0744cc387a627a243fc6a9006e21fa46fc06111bd21fe661839910fd51e601b86a904a945de00b917691bf1b5c46f511583ba4452963c6a9258d29d6a3c8a6102a629d2a3cc15b02aa295aa3bc15504ad22b636b88aca8eb1c4c3b48758a8970114a2540038006067aa39c1ed0145512e35c831104d94a9e0f9944b254d4a863538399254151c685e8254a8df010c074546d853e0202a35c63f045951a65849467961e1f8c5785465a16a1222965c075259542a68548a82a8c70c8c54c544da89a0dba910c3252442456aa30c4950a85517e21482d6a8bb1b7c383516f80aa45bc8ad54578dbe515aa2dd45b156e2abc1a48aee956f0d141a98ab6a8b72ab4564835f157d51663679160a8af0b2c38354238d5a1ce43418704a3cb0124a11515f80ae457c8f24031856600c2a2ac04b2369514e3899170a8a3124c24a851083c30994189408385520784041544f8eba1bcaa26d11910a5512e1f591cea89318e49ff54478dbe0a4aa22c3250da201541b7884304f1510e24a854ca8830a6c7e247ed89ba1fb2a1fc09f0e06143aa1ec46f091150ee0c98228a28318b42309140a873034410a543784fe109c16f54358bae2be2a19cac50bae2b0238bc7170c2d50c61238245066d50be31780bb0c2d50b630f9330a85743b402193bca85306d40dd8022a84f18dc30f87faa84b170c2e385530bf9508e1dc93daa8430bcc19e541f8e621cac34a541d8f321e7c34a541b890219240de8234a83318d431b8e8ca82f1a1433c87a4a82b43b431884670442010c25d91870e621f4aa09c61f27e9504624081a90461503e32481ab0465503632481ab0469502e24081b90461502630f93f5280f229c32a54058c3e4fd4a01c8a70cad500630a86130b814ffe11693fd905a19529e4c5e327914fee47b90b308fa4ebc116873b01da15329fcc647246215329fbc5530c8e13242f091c10b7e471e3d3818b238d4fd622d80c704294fce31b8639197d4fc68318f2509c641da9f7c6850d0e1a243d2918500454fb613f833aa7d7041c26b8546a7d30a1420253e7817e03b409853e5811204ca9f1c4670f9d4f862a885cf0ad94e5e3189396a77b18c49de53df84fe0b5a9eec09b02694f6e35e8270a7b318c486553d785020b5a9eac427067f0a1416b433b867e112419d53a988be4ea29e9c10d0ea60cf29e8c0bf02594f3e13f8404a79b45242af53cb9c3a103472753c982de16229e3c27f278b492c19c53c38fba07229e0c6b304e14efe31590caa77b119c110538d8c524e329ddc15f2773156c0a353b780da0a3a9dac62903914ece2c88546a7631d0c9d7c47d0c7e1f629d6c16102e2008a9d5c52101794ea60b6821ca74f1ae413653018d6a4c0439c45b18d0a16c29d2c62b22954e8e17d839aa22703b488953a1886e0f529cfc071051d4e7635c826aa73718ac0e446658c4e19929ccc6bd0d721f4a9cbc4670fa14e5623390a6887b10f417d839ca7271d4c0868548a72305242b5538f8c82199a8fec6b523f94e363f381c8a6eb14849ba538b8512467a396c7330e5a1a529c4c09102694e1e23887d6a70b043419b538387fe10040d88582a70322942d3537f84b60e041dd535588c6037410e815f02d6021c04d915d26a94d662329358a6ef036c9bb537d84b60eea9bdc6df0e094de63a187d8a6ef03540115375820202f29b9c25b05ad4dc61bf83bea6df1adc25c536d8f4e062c202536b850a0ffa8c4d1890fad4da60ba858aa6cf18ac88482210086035c0af8022a6cb218441853598c524d629b1c6bb096d4d863728290a6bf18ac110535788c64d5a9aec38526b7155c0a3489f9056227a9acc7e7267919a63f38668a6af18ac98d535581ba087418c831302d61ae4137535382da0efa9a8c25b269a4d3e3e08314a69b096c1de534b8aa616fa9a4c0dd21d94d1e26a8694a68b179c8a5534382ea0efa9a0c5ed22954cfe0368022a67b1cd43e8533b8c8a4302991c48326454ce623e87d7266f42c41165335a2921e92999c7ad1da54cc60a88212a65f0f0c996c44b06294cae0bd8220a6531eb43eb532786ee219a332c6410cc94c7698e852aa64b115c31080d102b6085a991c109234519962ef8664a643042419e531f8dbe0a4298ec891104d229645288fea637037411153198b164c5e2c3804b218d4c5687883a09f57062c3d384029e1709fc19b4ee98c56088a773cfab1dd2018402f8ee69dd33eac785805d1dd13eae029805500ae3eaa989c1ed23394c46359930f807e09b292bc50124ad0146028812500fd086e02181870436185a85cc06b21714c3636b8278a6171e94984c37f24514c1e09e838a866b01b419a53058c9208d2981c0450269330e2b38cc2919701b446553018d161e9297fc04504d94b9635f92e49093212426e880701014bf615886a7073201fc41c8256a5bf012496f52fb858e09ba97cc785071547be02191eea5ef0a4c8679200a5eb01c41f59200a5e7012435e83b904dd4bc645185a2a5df011c25a40318d3e00c2976c6bf009a12ea975c2f708991c6638c82f6a5d31a2c33d87a4a56f1a7c3628761256e))) (q (ReplayFast.packedGroup 6 0x574e22e817701be0872ae8c0a32b9a00f410e55cf91ee4ca2ae6c03b0145572e8d08230ab7b1174ade55c980ca0702ae3c6f90d2945168a291930631571626495c38c8e150aae0c44b062556fe01d80a4aae3191cab855bd84ce1abc1de55bb80f6105c77855b991f64ca2adbc063014e002408e55b58abe185aacec63d08fa4ca40ce91c29f7b11e4ace4eed9dda0ad41548fbc9ddb3bbc14e8eec9df356d415582a91df156d67ed82c11ddd56ce33e8706ab63105c5d84b7d88ba01945be80a2a90b06a4ad89484aaeb192c11a9575046d56c620186e9052601b41184b7d84ca2df2ad7c45d04ca05dc1dd55ad80ca071aad5c03b062556a63d387daa1630bb419b90e901da1cec858946aab4f099c8ff55a585160ce2ad1c33d066e1b940339200ab430044071559f82920f0aacec7432a0a42c685893aea6d706e49b5559b8c764de2accc2ed1d9d531624190cc8e671ccca624ecf89063b3aacbc0df062543462e790d0ab2b062c11a55939d46176c76354eb8c5e53aaac5d3612b15564631f913cab1f001c147558d91f216faac5d0f9276e151aac4c46b082a1222ac3c4311fdd2df601e83ba968b2d1420f84151a412d165be8413168956161c0813b0775560e22583c2aacf018426351079762107c6a04ce3a7b2338ca9d4ecf8ea6441a731c7a7295d338e1b18ce308523502671c3691dba559ca988c5908aa3adc86784391cc6208441188712afe23dc238932909123b3ca55955519c5559e1b1811f2ace3502394c44707021c9e8d082368cdb1ca43368726ab031fa47f7557f8fc23b62abec735267d55ee0ba83c0aaf31e9c39d87daa9a31174a6883baaaef096c18b4edb86d23b6aabac1a1234155ce17a871aaae354642df556f89921432ab6c7c321a65072ab5c261077555a613083c0aacf118412d873523064cfc0b883baaacb115421c556386c63502ab0c06300d6080aa72d4e51201557e2648546aabb06bc26885c2aab7127429654a5888e112ca524faba95e3eac11555598492547aaabc28b21d1444e9d7911328d555560d594a8aa0b18fca825245834e4912aa9c063014d55460d0935aa343045c8d051bd8bc6154c8de554f86a237e2aa6c4790459489e08c9226aa970e04866410f822a043aaa4c26502e20f02aa3cf59276e3f42aa2c61329b9550e6a084131cc95506132917c8aef15dc1df553f8b9e3b1aa9ec16502ee008aa9dc35d1b49532e38194caaa73399420a8bb0aa6f06a4a5454e78e06539a8cac45f232954d697682e0aa671c4c18a553186a20da46fb552f8dca091434a952d85e21132a95c44b088a03eaa94c44b088a0ef2087c10f0045549e0b08022a887125ca21552587061e2aa91c3bd077e5486024826c903f207c43a471b8a3e1c6aa8fc38100455476a2583c2aa370a0408a833aaa3318542a15517808e145207dd0dd01f61132a8ac46f08d632aaa89c35106ba354aa88c0452571543e02291a69b7f11b46df43d9831609cc1ec550d80860392a85c2230442010c3de5509897614526dfc46b1b7d541e1c1844caa0b03cc1165503989610e475647bb8cfa19e43dd550187060f0aa7fd4d1078553f622690dd05e21a52a30c49728c153be22e94eea9f7519489e54f9808e12eaa7bc36306a2341aa7ac067051d53ce05c82f6a9e3099418b54ef862a53b61d1844ca9d311741a8836929d237dc12d9354a9d705ec11254e986c60da469f54b38c5e52caa73c27f01420b7aa72c8770911538e4118438a9c3120422654df84b64cfc1dd54dd85e21c6a995c45f2655536e0ce863d0455536622e825b267e0f0aa6bc26305c1535617690aea9a74aa4136803f0a295346225831aa99f1d2c3a78694a99b117c11054cb8142532612d82e0a98f191c2a454c588ba099c9aac2ed06291d363a687510d294bf6a519354a59f00cc97e511589da44528b7c2a522dd020e02a8082a2bf139c8af443d88ae10f2163c2c7259d530e35d84b2a6f311ec9bc54898c6a522255bc351156d4a9e16492a6a7ab02349ea53c98aa64f22a60c10527c950ee31e943aa67318fc99c535388be4d4a998c45926614d3622e934ca56f0acc95b50f3806e43ca1f0c14107c149be02d926e86fb09041be42eb847e0baa28ec48f0a390e5e0e88396a97f116ca1c54af8c7e52ba994c4772651129e01b84a6a8eb1b84a3a530d80c24c32989c06526254c6e231931aa65718bc99552fb8d664bea958c0452561475e15391d6a953192ca5443db8d720f6aa41c3ab29054a1e35d9286a553013495453e38c624f8a988c2d32621230603a88c0a35701348d554bd88fa42cc47b863f295e08ac3d3818b0b8152ee30e8656a8731894a1c54b98c4a122486c9438a96f446c2db8312a96b088ca1580e4a967088411180b3220552c60bc8224a95f11f43eb54ad88c205d43d083bea33f09fc8cf53298c764ca2a55c63f216623dc11583cf0fad10e63128438a953120c08d8238a94f1f8c31b8654a6cf118c9b354a587024cb2a51c0dd275152860c890a2a93f18d430f8654a93b06f49345139a27208aaa4dc4492933110418a549788be429aa4ac63d032608aaa49c10b025952462e98658a1c711dc871548f8c96042c11b548d8caa522e89887d6a913172c8684f0b88fe3c2aa43c5330cad52160d4848107fd4cfe225844304b60c52996c339067a) (q (ReplayFast.packedGroup 6 0x1bfcae350f188b243c4b4956e78036005408e43d788220f5ab45c45902a25a2c99856e5808605fa3c4c7890ab60e2ab71c7352d0a1f32b5bce912d6e3992b2ac47d2ca95b861c38400a16309fc23f90b0873b0ddc1ce52418c164902b6fc27f08fe43a2b23c4712c8d5b762ae878aadb715740a35677acee3992b6cc38908995b5e00c800b01c55b5600c80e2ada742cc47b9112accb5994b1b56d185da046c78556cf8992144ab66c62d0aa6178c91185bead971c0c3b856c98bc6162ab63c7350629312e0aa8c4aad8b106cb069330ad87097404b82e0ad83090c12282d8a1e3056c87856bf8306054c7be56bd8076038ab5dc19523155ae61c28402ad6f103471a56b588d611c473356b38326079ab55d0b311ee51ac9d780ed2d555ac63818778a7b70b649ed82dead5f3a4420d8bb0ad5b062c3d3873b21c15aae39d834087b352a41ec95ecad2b1e34b4a47818f02505c3db56a984fe4382b53c47d0c7e51ac11580ed03165a8eb518f0aad4b0ce421396a38896467ab50c75327d95876b0e8824865f0e148cf40b9865e02e29edc03f27b5462e23b87ad23164ca217dc2fb087d5a6635c9698ad3f0e14226569d808a5a6e359826ead3300fc1375697a16623dc7d5844b22255a56125839cad271164311815b04255a462358488a22711f4889568f807a05faa6dc47529b55a364118212a5570134955568b904a216c1cd5365833a18f41eb936504555a2642d8830ad0f5a1c70384191c855a1e20784131c2143c6878839e8147002c00980a2ad0b0c6418a804525895a0e00d800d01c55a0602183c2acff12642498586acfb011402183baacf73994b3ccedd2cef1eb47685675a3e652fa03dc07b2a763a42b01d60310dd59ce2188fe4ace30bcca5a566f8c96434ab36c007030159ae23095230fa559a6230800f283a0efc02483bcaccf00f416b56658aaa185ab31c011000e0392a55c47729562082b30c63f08fa08aab2fc4610f4218b43e9565d88fa52aaa35c47d28d5596e37b84cb0a1d5966b1d803f0775129e26e84a6ab27564c5d85539aa723a42b2bd10b0441595624490b52b21594ea838694aca30394112564f8d661abc1e0564d89925636323958cabdb046caf6564b8e7603b419d53b3a7660ceab24c0710675591ea7287d8ac8b0bcc9d55643848e091419c562da44e58b2b20c51f232158fe9b283d4ac7b4ebc23e863f266d58ee1dd961504d958e6141833aac6f1d543ab8694ac6b1cec9d75633837206cc0115631823652a4b17d56300e20cdab16c33b28420a2401143d188ee18fca5783d1045558ae02180450781558eab1833cac531b9490056278c1e536629094b48e3353649f140b981721c62b12c7030eed588e2a9858f0b1617842db5513aa26151ab10c55b0c2d55ae22f81772ad51c9e32590d30e4d46563d09194ac3f20c4b0ec81d03cd586e1218249077958663c6814927c14d1e2a485470a3e4d1ab0bc63b0f5a4ca42e78551032a4e027d5c63f08fa42cc47b8faaac2b0eec35e83beac271e9c2e347298c961ca2a89c073038d4dae240936aa9c30dfca704d81aa2636046e7561183ce05249de55e38c7a173caf1560f906610faa91c3bd0d72548ab05c5db093a15a430385289b030d441a38d80ac0723dca57556982e255a2a74c1bd2bb53c46a988e909e13464c00391a69e0311cc23d8e669df3192c8604ce38ffe23fa05dc0bb0a3e4baa15bcf091e020adc7884b9d9df23bc47e882ad1fd101ee22e8b9d0c6201ec3e987350fd24f8a03dcb9d29b2117403d825b29d24d543e08735219e3a4467195392c1554c6abf8edca9d3553c74854d9876a4ef25cecb9d1d221cd4866c3691db13b6e3f49140973b047c03d8b9d04b61174a6c95bb2aed2e7662d953129d2433c3e087350f42580c74895392c160e9c86684691db62e72b05cfef1db755fc76d5531a9d21cd4a988e90a9d301ec12d845d26aa3a44a748e9100f6582c2118dbf08161e7c3cc87a1023e580c12d845d2aee0c548c1824705e2003c01d941d0df20b6c8b887710fba316c5cec455173a583686c8488ac173a4408f807b29d2096c22e957d2aee0eecaddc043230544e62a8863d2271540e31195ba973b11545ce86232a0549f68c9800722f901eea7b960324fa01eaad0d5cd00765682b04c631277a0ed43e95607834e494aad8c6f70ee52e7622a9503042610e40a98b9c968b2d14ad88d28abbb188c22a95bb82a6084a03dd4f7219e047ca7b807b2c065774add8b451fc956ee6948b8b2b76390aaeec2ed2bba58160318067066d558e3ab9201066d01eea7b8447090611fcb019563023e34a45c58e4300f632e2b01cce31d214e2e0d6938a8753112c1d48314a20f441c74854f7a9ee34a41a68dceac0311741dc8311044957fe8bb910eabaf11741d195d6abfb11741329596abf7117413295aaabf3003c0108180ab6356c473255f78dca1d62afac45d0f3e1cdc3e655f380220a3a8e2c7a703164712ad9c6db2b661eda5bec0c9042101ee03d8191082e3e645be8ef0abe3184caf7c0d7017957b63a9833aabd7468492955e98996151aaf3c72d2bcb1c6c34a55e38aa244e28e1c47d0c7e470c9d755e19dea04947af55dd88ba5734aee55df89c23c72858c47d216157760f080a2abb70dfc1ff55d9893a4182aebc3090899575611a806b046d) (ReplayFast.packedGroup 6 0x14f429b876d08be4f34318816529995ece32691db02ee117cbd987730a2a5e7410e57b38016117c264853d0a6e1db49e6d5c70c624f343e955c78c62185aab4c3b12f650b76121824505b91e8e21497a704c255a417087a30f36571abe2c261078a0b6c21190f8852f1ba48c78296af4f090cbd357c3a2360f02536cab914da52fc54857c181922ee2bdfc5dd14d15ef6130804e92135ef4484834512095ef61ae8351134d59f6b3e80e8af7713fc099497592ea5d444cb57b999665ede63e94bf17815ece88d97b2aa8f10c4a22cc672ea63bc47f69547054a5112938c38124e15ed6a1994ed2ea211e46815755884a430a9fec6b9261d4aee1c092ba86875d541a182298c724ff411457b38766163abd8c317062a460c225967c9b93196445c8823116e42cc0768a8b0c7208b421a846f08f237246008439157d5ebe54483572edd4a2e3cd917a9b8f0d7467f4d25ae9e174c2ee8e9e823b0024003811c9a0b4a2c5344ac1862e2ab254fca9f15820d8c1a68dc695832b941a58ac0953f2a7c68283511a49020e43d8082a9fb1174a7e4eed9dda3bc41588fbeadb7068cb6d57ad8caa5eae45c8823146339e46c294bf1869283e50785d714615ea60748130aeaf027c09955279a16374c1ab8d56a03f010ca934ca5ae3e517c0744085aeae07148008ff520363e8480f8ef709c2329404257a7848a0b5abd2c0e902695e8e8ed81352f3a143abd0c823297d5de638197790a2a144c87c92ed08460b82bbdd075210e13a4791532f88ba4cba903d2070a85593e35786b30d02593cbbd979b02695e7e09f9222ad035a04074579d8d6e53e2bcdc03d2a4e02a2bccc38107855e5e01e83c2aef758ac8ff80e8aed304d4a7c850caea732f4bb48c72aaa7319cbbd54edaea60d0aa19d4492ef540c6818976aa06b1174abb825b26aa49f2818d74b286650d41a58aa2a05f3d7c815cf4702423bd278bc069007e029a783c82d04553c0e0739143075b5e0c80642b98c724ff411542b7807e554a156c3ad29d90aa66b58ad728123072150c2030762082214ec29d055a0aa415082b9056d0ab614e82c105560ada154cf03055a40aa14ec2a91e0e0a7415a82b69e0f40e414f8f16855340c481782a91e0d40b60b8816123413c1681a8f0505420ae47874f059e0a0ab48165035a06a3cbc14f9044af2b2d242ee8d32a9ff1174023804b29fd5d0eba18bad0b962e9aba6d7752e995e4e7a381271de95e4621482c90bee1452bc7c44b088a0f0abafd75f1d155e3626d86850abd4ade809900f1e8e4adc7e2578b82c205c49135583a3060c5c18a80432b055e262ec85dd1d395db60d585e90b7d5d06ba8976c98cb0d746324aad955a5d02a8fd0dd2a3e1132bc3c32906463f72bc2c86d0cad5e0ebb084c92f0350d458157618c9a4a6aba6cc7d19120d1c5475741ae9a5d04bb08cf2ae9b352c6818359157d2ab6ba68aacaeff2ce42ec8cd898cf319ca24577d99be172c66c545f84b6517a633d75108f211d46dc4a8b95165df41a8836318cd2a2e5458a8f06962a1abbecc89069a31b2bbdd755068731b4644834318f95de638182db25da1452bbbc34506ba50cabbad77518ee0d445445775868a0d7454557738c7211bcbb8c657105a08b2bb7d76718d95db65448357150d5dae74185d71cd95da62098caeaecf31f41ac8a8eaecb2e3c2ec8e82aec711e4a24576186860d1c54e4ab3a86a2acabafc5cb1d055d76ba8835d150d2bae575975f1ad635fcbae8c7caebf5d441b18a8895d70d5c1ac8ad715d62a3cbaec63d08ea4ffabadc0dd02695d663068146aeaf5d0cba75755aea25d4eba98c67068a3192ba9c34b06ae31daba8c63908de4ffa54dc41f082a2a6aba7cbad0ba22e52ba1c5d30bb23b02556d743155a0d5c54c574d86ba0d441b18ceeae970d8ca3f574986a25d1e1ae8d568b4718d42d157458ba63a2aba1c34506962a5aac2c25b2b095d061a68343155d444e47b90b305da11fc889573f8c5e4c6ab9ec10b281d5cee0859410accb59942a45739813604cab9bc481291d339e238846f19cd47f69f191fd272d5cd6a0b8758ae6718b430087ceae63064cb0f9494ae5f09fc9c2572d86ee5be2b95c1ad05121012b92c16f04494f2631793c8ad0f18bc1114d21adce5c9434a4d15ad0e348468a840d1a51565e12e9596ae5318bc2c443f581be05ac10e414187ea050279dcee31eaa077479d57278032004c08e5725a2ee007408e572382a638a2b90c53f0a1505060a0971cae3f10a4130809705ad5c763c3838aa6cb11d49b2571b82320ceab82d3bd02be5c14a0857198c5a161a197c1a3065d56563259594ae2f06748c557158f4e03b439d9401a802531ab89c4191d2152c6317846301be52c2b88c22525e60c4aa82c47b2a09312e0a88c4aad2f11fcb4b570f817e43b2b86cf4123723efa878c37721e15c2e3458738ae1343ec67256afad5e38d2866d0cd1d210e7e228839eae0f191ca5e5705a856043ab81c6a704a95c06876942b296a1ef4a1053db85064f6ab7fc62f2321581e8d09607004557b613f95ecadfb05549f056fb88ea11f473356f985ca115c3fa56f78a3e1ce2b7ac00900320612b79d60f28d55bc69de942b03095ab607696aca38b11fc13f847d0c7e467c8e28400ad93154cb6456ef88ca1132b76c6bb0f495bae12f82d8add3)))) (q (q (ReplayFast.packedGroup 6 0x172428991a6952f243405c853f0ea61dac3b487dd0c9a1184b0494e101ce0cd4bc997af25da143c54b84290bfa5efebaa900caf5f039c16d8ac0aeef11c489a52b7ac5645f2486c90d2a324adaa7fcb9d15510e5e1cb8f7ea56f243499580e72eee5e4c53e97af256e03b43ee94390b9253fabd7c90d0eda597abc5c64728c15dde486811b0c964adc230965f0f4218b4a8c872b21a653cc55697a7078a5ddaa7fc7a12a3253fcbc990c32f164032a75c45f29d55d56bdf8af8a4e3155c93852b7921a4adc99580ed0fba597c3d0862d2a321db4073979314fa50e42e4978b2eaa05d4ab0858b0406154c2ab81caaf171724ba0d7bf2e822be253ec61f0c3a29f295bc90d02364adc214951915594ade4869519256d4a2e1c1928aa56f192ca30890d2656046c230965f0f421db439580e729e65e4ca708431122a5ddcbe282611dea403c7ff84e9256d5dde08b81112342547c2ab822f24e152e622d94b8ae83144c26495499a0a4032a8cc7352cbd50d624c86910d0e1edc2de5145aa7a0882816c6370cad2bd621284852a312436a1a87350fba2bd49ec890d206a40b41508dc98b923722816c45d02260bb4aa492be854311748a2811d00d60a848c1490d8c9a2bd49ec94350e6a11744868111205a17cca0684490632552618a804501c540b6326890d15ea40b408d9776a2531174132954907520eea88ac455042940c6ba0906f09c6420a57ad4350c9a1cd448685fd222a44a481a87730c9a17f457a900d022640c2894c73508ba18c49de96090fa60ee418a82ed22520b5cbbbd03120194456a1a87350c96044408b911508ba18c49de87d321a654f41dc9205848e0c5288ac90d0ee62bd632685fd225e3bd48068ff315ea4454bc992051efd5dbe2708f1eae8313a4277905e9bbb187430d8e7098cb187430d8ddc950f5dbc54383632f5d2a1e6328a86a9ff58ac3de54358c9a2434bf19435205a4f6421487dd2f4e039c61f80ed2f26469ca1c85c92e82082c24b978aa8735f6c31b8655116e22e485988232871469e8d3935308fa5124559d76b2eee2aca816c4292f4e192ca30902d29fe08040d585f2a577156c95d57e994f229c41a28a72aecf5d9c5f8835117d55d9e1ae834718015d06bc195c32ec12bee30e861b15f550e6536944928d610d45808abb28722a12a1ac90d2fc61f749ec80e72f262a5e61f80ed155a046ca1a97db2e822a5cbb3847d289154662308631089a0e9c3e95435aed62acca1a8357154540b632594612059415ea8c85c68fe3446c25987f10d760f0278acf1505760af47974f159e2a0afc82b57e788be18c4a8557e58d5e1acc1de57e38c9a24342fe8d212fc3039c806979315e9411615282bf20892bd6a1a97bf15e95f662fe900cafa35dacbb9977eaf231184b0457759a4a4032690d0ed28561ef2486c90d0e065f7c69043dd88ee0f728c4c7ad1d150f768c483dcacdf11542298bfaa9ff40b41054b87a9fe2e1c2e98e7ca9ff17642e58b889a4324343818d210a26172428784930ee61f7432684612f8e1f0400682612fa2011c02582e105b60f0c2058423085209cc1ba83830bee507c32395c52f260a0c37486150b8e062c9a98c3f0c6e2a0c32a88b71176217440e94ff08ee0f52a7fca6315b6054c0f3535395762b341a28af29a43193448687030ee614dc29e84c91a42125407687dd08c25f1c3e387c10a2a1ef4ada85c923b610a4bd382df26a60efc816978b22525e4c2268469234e18e49ff8c3f8c3e187430d8c3ea34f5dd45474d2184c20b8416d9791009611843e387c12b6a0f0a575c04d29fd243e686976318e9243648697d915d64634487845d0e6a46343e987990f3e1bdc1d491a722fa117418c92bf08920bc4a7e966f1a41469e22e918d0fa60ea43cc879f0c9a12ec28694cd21960ee42fb83150c8e11248d343a988ba0ea250cc61d0c3628628d3d46129f92436bec8aeb231a2434487c50f08c25f1c3e9879f09752436bec97e115d61db437b86fd234e5e4c8c684bb0a1a172495c80ed0fba11843e997e3158255cc48a941d123a240c487890d0c6e11f431093feafc7046c56057e188be5f64575918d0f7a088abeeced70b963b32becd7dd2fb25f7e39a8772afbb2bacbe8800d000e003cbec850f008e012c02697dd07821f043b957dd88c2144c2e480ed0fba1dccbc987c10786111c225837f070610c4a0f85e90f721bb4147811b1506187cbed86370caa22dc45c96d3104629b2bedca952ea22bcabeccaeb231a1db437b97d92ae65f5abecd18d023a192c85097d7801a003cbeac4612fa750743e957d1a31a05dca6657cf962617645ef4923924617644cd575d889208d288ec63729192bae57597cb223a132429e853708c25d743b987350e621f1c3e0826d2b6a548c25d83c303fa1452baec4fd22fa534ebc983ac95d75f2c0b8911d099214f429b80ed0fba1184be787730e6a1cc43e387c101ce56d4a9183c3084a534c2e48aad02365e4c54b8aeb0c3e186c53f4a9795422a5c54e861d2eb95f3ebe5817100161324265806f092a1db427e820b040610940e5811b045e2ab4be6c00d04ca53bc178941d265d56d61c095b4af97132432691db2f935d0c80657c78e6212eaadac3832b6944769ec864d23b64472bd9c45f2ab20efc1de82432a794476bd997c70ee6447428a57c78992) (q (ReplayFast.packedGroup 6 0x43d22dfd5010b7e0eb43b4874f28a2551428a4f619ec23f647879462aa8b5464be65501a8a25f7c1d654d388524724bf75451875a11743b68dc905422b063b592410dba1db424a94d32a8a5f52559c5130f371dac2a345bf875a117439a960887db191c2df43ad95820a841d6879b07da57843a990c315664032560c79b07da0eb43a5874f0ea61da4a2890c30a2614ec29a8ac0875b0a841d6545185421dac1d6c5470f360fb486195e107594f3603984daa6d33c1c32b53178c72500a95bc8b90cad133612484cc8f371e6c98b82a10f364cac9b4900d256e5d529b4c5470992403468292b781ce40ba3cdc2a10f3643d2767c631277a0ee4bf7479b9d9e1dac3cd85129d9f3b3c8065233976e3c0e2ee8ea89d9f0a84ba185472f061354264902f01ce117c92082230a8e589cb318577a98e136a266c44b070657921fec3fd0b790fb62bb82a108c2597c3d0862d0ed21cc4b3f83ed256e4034308864726d234921f6d32b01ce40bc2a384c907da10a4aa443ed8a8e1334af48aad06764ecc23f83ed06fe45ec07d4577854215dc76792370ea61dac3b484612fde58241d9879f0f325ebc55684232bfd3b3e2bb876908c258247674ac1899214549e680e72ef24bb45604577854215dc2a3479b89925f222bbc5770eda125415087c10f363c0c21490f5a01a5784baa4f039e0610949d98aac9e074034bca900f057e3bd23cdd5e92a0214522bbc2a108c2582478144ad8c165fba17bc2f72a3248cc3b582f70c9a0a84256857729921d2c3a787690c961e6c91b97e28f3711743b48dc90e961d3c24a91db0f362a5ea0e845d1b9247fc1df82672fcd1e6e0f892528aef11743b48dc90e961d3c32595752ada183431892372b0612548ed8267299e1094a3e9524895b12b491982f708ba1da46e4874b0e9e192c15095752ada183431892372b06125413394cf2fe65492256d23305ee11743b48dc90e961d3c3b5864b0542145428994510a6a43d454b84ad299e0e0c3cd8576952f48cc3b582a105ee1da43a7874b0a2a144c29a90f50c9611746e4956d152d43d622e8dc90c965f1487a97cc95d72bac25a55698d2a0bc4af3504588ba5ec2818d0312089534e39a845d0dba15246e4860f0a3e55d2919c2a12466151a822cf1b2ede3cba787d0451e5e0a9c787523385ee1cd4150864b0a92183c28f97ef0e6a11743b98dc90dba55b217bc2f724664c5e3b4965ea4670a84325931724660bdc326965f0f4218b43b685490a8e1854a69956902ea5946be1858eaad3192c2fd85b50465534e32585490c2a151c316956921f65efc16d8aaca88719e426d53178542192c17b9233256f597c3d0862d0ed2152430a9317231d48ce17b82a121e9463e30a860f0b1543d6325965f0f4218b43b485490a8e185426484cd21ea162c27b858ea1eb05d40b488c724a50bde150864d231e5f1c95b864d0542463cbe387690c96152430a94430a8e1f0417b82450dd601d4919941f0b76549217bc2f7231e1db416f97da85ef0a84325918f0ed21934be385490a42147c30785470eda1f0417b8ecf81ce534a17bc4610c96510c9ec82f71d9e0ceca5484832862112c87a80752a7a0f0a17bd7bf05ee538421882db07620984b2857c78ed2192ca21876d2bd25f1cbfa85150ed2151c8ed87690a8e5044a3e864b0a921854a2187c12a4a507c11b82432fd55fd63e09500af8f192c3b495e92886151c3b687c12a0214548ed81f724a5540623097c725da00340259501283d5fce2dd8232afe3116c10957ef88c21f4abc2d78511fd522ea458656abff1dcc91f874f0e9657fabf6c5210a895fae223844107795f9e1c194ceafc305b410557bfa1f25274460518faf7e0a84bf097a72fce1dac3a9874f0e960b7ca6b864b2ada55d43069237092a01d48b89233231e5492bf3d7bf2fc25e9c32582a10a92151c3b9860f0a3e1b74abac4612ae95f86bf0875315595f8e23090d30fa61e7c3cc956d22e22e744cf53cd88c25f1400f93ccafc3192c15085490a8e1dcc307851f0dba192c23087d32ada091c7678aacaf7f1934bc882a12fb610a4bdf92b72fc15efebc882a10c965f6c214864d08c25efc3a5874f21f6039cbbc979323b6245491b9574afb743ec55657bfaf22039c32582a1046e112438d84610a92151c3b997930c1e1b7448a9575aada1f4a95bc5fd281e17ca486c01900160392150c90d0ed2597c15052058a4e3d1a81ac13f0301269614d82b11e1926664cc977713492a5e97691fe85432434150876b152e53244658b9d0ed211746e485410e961d3c29c87530e761f74be2956d29924adc61f979315322aac23d91349b93090c90242a1952e117448685410e961d3c29f87530ed61da43ee96092f9a143caba90351b9249f4bc982a12f7d55d622e864d2c12550422482352aea07dc2fe554188ba0c54aa08318aaeb1174b0494ef21ba55b4ac18265060e5e4cbed89192ae9560e22e9582afb70c1cbc997beaf9b124c22e92ed062a460c224804b2f995f4e31887d2952f24343b4965f152d469e289850f0afe15f424984af2ab20efa54bca97121a14fc3a9876b01da1f74be997e7234d5f4e23080b929c20cd416f8aacaf8b571c31884992fa52a5e48687692cbe2a5aa1cd2ed0a1d2a5e54b890d0a7e1d4c3b5876901da1f742309609234f3c2461f97932872) (ReplayFast.packedGroup 6 0x556205dc267141a043408580ed0b920b743ee864d0ee60a44230965f231a17f42fb97ef0e061bdc37e86472b8a1e64a3090a1099a1a5405d84692866187430d8a148687116c10a42dd84ce1f741a1873b0ed21dac3a9874f0e960b748a98429084a4d84230965f0d82528c6e481330216041c080853f0a82121428994ef187e55b4507943514163c3c4cc4a0f826a407c183932e8d830d0c3b491530ea60b743a5874f0ed6099c3ee8a0d01da042c08381010a7e150405c8af52cbe30fc2898425090a10a420595531602283c3d1943500461b0409a515386861dac50691532992232c5ce845d0ed2372413382dd2fc20404083873b0fba597c61f8999275a2a5a8a9c2dd2fc2099c16e8a0d020243d4105817101d143d609a8266952f11846e4874b0e9e2a5a82bc6370c7231d25eec4612cfa03a422386c085bb0d0c3a5874f0ed61da41338a0d020214e42a08bdd08520b74a6482e104c21184be297a497bb0d0c506854104ce0404085874b0e9e1d4c3b48bdd03fa109409a93bd090a118482b8dc929de112c183956d0785415e3b48753090a1d2c3a7876b0172411607486c188c2003c0068047008a5074360965297bb28341a188cb04ce0404083810b0ea61dac3b4873b208a11746e4965f29462e7407685c90fba04d461f80db17ba1e8c4cc8022a08b0d0c50688cb0ed62e74133810b0ea61da439d965f0b921f749ec8c3f29da18e432a88b7117223dc41193af1a6e2fa4a5f8d009457328c9948cbe941b04cc1334a0b945628342e58a0a9ec3004400380e8945717442eb8a2a98cf09149244bdd8542195445b90b3173a243ca358c728687099c0998107026a118463386470f4651841a187351b924dda1a1cc6727b20d0c1338135026602cc5ee8c3f021a042c07687dd01d2010c023820b085255bc806976b2ee653b2652d60d0429319e1a18267026a4f6409980b317ba04cc9ec810b187e03b43ee900d2ebe5dccbbe4bdd82ea1e84a8c947b0b192c0661f95532ebe5f74bbe847d28d642cc437848908aa549c3e1c34b17cd1e8e0b092ba868719342308267026a4f6409980b301da042c08681070f4630fc1a1837f084a59f439a8dc90ee62c0437c870326a24d342f982f10f86191caba4b01884a11841bf97e511ea17a40d88c670e1123d6326846106fe5f9439a85c90fba17cc27e86f7231a0a4cbf7879924be55a4892846905424ffc4c443438f464f641338c3f0266043408580ed026a02cc2e487dd06861f0439a80e92c5610a4aa9434384ce04cc085810d090a1e8c9ec8c3f020e03b409a80b30b921f743b98bdd068607f447a864725765184580955298cf191c36e86db20ad2c0606d915d29dd23d63b9864d187e17cc27e918d2fde1e641d386fd0dee12142e487dd18ce2c044c494fc8687099c09a93d9026602cc08681070f461dcc5ee8c3f021617243ee88f50c8e17a4a30834297bb1be48878ca4868704cc07681350166593c3848689203e080495d818b26ee0d0a47ac2670ee604cc085810d0f4619349ec8c3f01da047c2f987030b921f743ad944505f22c023d1c2670266043408580ed026a02cc9ec85c90fba05d4b2f87a10bde5464316876d0e5616dc074858f001e011430886150f46150c965914f11ea5ed2580c5c90fba1c0c27e879b01da554a47ac61f0c3a2f72150c6370c7218d46704291acbe476a133c26711ea0a44150864d0e961d3c3b587692cbe476c2fe92370a1e5fbcbeb8a8b8d7612ea133d3d904cd0bde079976284cf23d43a9876b0ed21cec14885c905ee0a843ee95e12cbe2bec29d8655116e22e447b88231602099c7b0842503625324100814915164ebc54290a515e53d8687a84291dea403c15f8aa884cf1f7417b88f50e761d4c150864d2bc21da4b2f8afb0522172429d8655116e23dc45c882316021d3c3b585f304ce1094a64904515524bb45ce850f00ea0a4a580ca6d2fd24ebc58094bf157514ee31b86391529099e326829111ea1da4b2f85f305420bdcaf0874b0e9e1d4c3b585c90fba12143dc90f5122a3d84214954529de4d84554850f0896453c24a853b2aea0ecc133860d0f1653f287acf6129924d84a7f4ac188de525247acac111ea0a442e482f705421f7432685470ee657848ed873526563d8653e8a931ec218e4a034ac191ea0a845608429084a1dcc9d9873515593f662379152958323d414885c905ee0a843ee8ac105ba532416f93d90a8e03e43b995e1092a1bac3e08a7d283e0e0c3c587a728fa4fb4ba693530c7211f4a464f6195722a0c78ad4bf15fd2b0647a82a108c2151c3b995e10f821cd4a91837f0b2253fa559c0f32a9923d614882a10c9a1e6c36e91d109fa2b04559820102e205d40b085f311ea1a04bd3870895830a44150879b09fa1b74920876d29a62ace14882a10f3613f43b6864d2cbe17f247ac495298e135c47a43adaf2a5464264974285230a441d682a115661dac3a9874f29922b0486182092bc23c54bc097830a253c567b0807125ed2b0614883ad15661daca6482a12bc25d04af08f1515512ace1d682a10b7f5f7c22e876d0f3637245604291a1ea1d3c3a982a10b7e1e6c55983ad2bc23f64214842505225464bc08f609fb30a842df8ab31fb143d615085470b7f0eb415094512a021d4c2df842925965784a8c97831ec116fe2df8fd98542))) (q (ReplayFast.packedGroup 6 0x19c0fc4fa78d3e1bd2633c7a118cd3e767d38f9d0b3240227d3c5970b2a3e9a9fdc6270cc54fbe15982af20994f3601b84a8a44301541529220a79707fc05453ad80ca51ca96ec04925b908f6425823ca5cf012497352218ebe48829b0ce4f082a39b29a8d3cb1cd94d0e09d81f1038d1a6634c944ea65b36a46fe83451d294bde36b829b24de4b4e85e947884ab0c0412a52bb80ce00fc16280a6a5071aec78752818fc64e1a924c6d90dca0b6a3c9c5630d4a1e4a921c05f0b42131a90cc7e3294e14ccb48514782a65874a8151338e8644d2848c433080542063549132a0db451c8f54995932a4202421c32905461b4413c921925110db6030832522b6210c1b64995a12212f48364993932a265c2068992a453018c0525207805651b2836d06d09be420212cc03704b1469ebc29386a2af18e43ef8657226252ba8a9c637291544ce8ab84aaa21b019c14950f5802659b285bc211208b229c32950318c3618d49f0922d0ca53dde0c8847505713c3e31385df216d34968f9822a994b0ddcb5d4c6786fe10949a14bdd870658dca5247c78a6619622bbc24d1f890eb637c877285bb1164109406d80da511a133c5770a8d02e623d911c810b021422f80b904ce1db4b044267810a117c05c82670ed25822133c0850c62099c22f80b905ba1dcc3e090f5075a034c211822102660ec4083810d05b61f1c8874b7d8c4a2df2580c7e32afd2bd621394e6865f109c1974a9782c65542507c6af28ad283622c942c9347044cb22438987125b723aac7552ae525d60158fc4921f19e49f746fdac864cb22dfc63f27f5150622e935087d301ac92143ad81b2034c3b9845f0c9a10c4a25837f078604cc9958165021a041ca0a8c67075a14548a7979520190eb68ed850f0bf9021605c82dd04ce1f740428135075a108ca8c8735187e15043b587530e9e1d2c2df813301da042c29f851307d116fe39d845d1b9219342e491db0bfa143c24992ed2faa0c5491b844901da042c46589a3141e243a2a0c267010a117432687351b92546416e87dd0b7e1dcc076810b12ea150437e97cb2ed125d62fb91db0bfa191c850918d0dee5184bea43ad8c9a099c16e80b9010a28341d6810d021603b43ee84312a325de42a0cc3f07d35f4480643ad8862546439a825b0bfa1c0c3b9833505b50216133892301090a4622a8ca4810b0a4413382dd0266040408680ed026a02e420587dd010a0dfc2118af52cbe5d94bbf863908de08b4859886f0912115422997cf06962faa042c29104ce0b7409980ed0fba02143b6965f2eca5dfc61f97728523099c16e864d02660404086813501721f7454b837f08462bd4b2f83e90ed6403414885fd0bee463437b864701d20eb4beb43e99602597c211837f01da19343b9874f0e9614fc2a088cb250648a41f483e7229e40342fe85f70a1e171c249860d2faa253430f8974960301140744af588c21f04a259680952f193416e80b9086202143b687032cbe5f62042c267026604342428101026a02143b9874f0e964a0c822408581720b74218829904ce1934099810d090a11840808135023e1cac3e08731250203a4a8390dd055a003c0218047239e1a5416d965b0dd61ba404286472849021632685fb0b1a021250ac63719d9268e8a788f5860e0ab21d6c67b25a6428205cc26701725d6c47a876904ce02e416e9519026a036c1d680170026060454b43ad817223d43b594c90e9e1d4c16e8293173a268c2e49795075a144a4d1c0b911ea1dac3a994c90e9e0a4c5ce9519187e1cec3ee8a0f1a91248e085813291eb099c05c975b0172117416e95190e6a1dcc6e480bb11ea1be4abe934d04b61e641dd95f92ad123d605c82670e6a1dcc05d82dd026a546406d84bb08ba37242df810711ea1724ba1956f124523d613380b90e6a1dcc32685bf020e043416e9519187e042c22e8dc901da0be408f87dd0eb6551c80688f5052217f4323918d0dee4284aba499b8926125428649238b921c2469286870dba1b6c323957126ee050c2de40bb8d5e569a05cc2dd04ce1f7405d873b0ed21dac3a7874b08c2597c05c81330a721504be282452f4e43745ce84691346266c491861b141502e605d87690e961d3c3b58267141a040405c8bdd0269283e505847108f6340a505c637226619524ccc5b52799155632392068a7b155407444cd88e211b42358dc48177099c05d8999092a04d40998107020214dc29e8461099a18c4995942b277a571c8a294152f661f1c0b287830abe1a04bd387c12ade1c243b944cd899a1f04b1580e8899b12543b986dd08c203a4b3e962b0f3e13324ccc0bb05ba099c2a3918d020e040409a846113321db43e085132c56586c2db80e9228a51843238d252062284a4ccc773231a5fbc357965f08c204d42a38101020e042cbb48999299a1f1c38497a72a7a51843239774933303a4b3e804306fe44347bb95712e9e40323e3c6870d1254f2360cb570ba6368a2aac019030102ee16e864d141a02ec2aa864d04ce0b7450680bb0f8e1db4170876d08c21f0436094390bf91b0608081070d8204d4995967c8f8f02ec50682dd0c9a26642aac537092a476c23087c10f8e488c8c8961b0aaa15c42fd965b283d266605d8267141a040408382dd0c9a1db423087c12a461b04bd185fc8d8346348d385fb0c8e154ca30965102fa) (q (ReplayFast.packedGroup 6 0x292c4e689a104b64d5249ac0171232250c49a8a350c36529c461887708e212241a8835d005a10544e689bb219e27b249ac00f12da11c44cd802d13c61144244887510da529c48ec61d1449003e1068efd001e3bcc45c891d104628147e190a5005a0524a7f4021a28254643f4400f8b920084007946d29da1e840bf491d9f963bf445c8823123a24d450689d529fe05245be89f4923b187c00b88b91046083422a891d04293bce30f801d092a125c7794fcb802e24627e1c61f294e14cc33f4efd92863bf40a98a349dfb2814afc861f003a125424b90a5104622e4779d6270ca93bbe93c88b893fb042424190fc933705eca7f498d88a226324cad0b311ee428c8389280931b106c244498188a650f24bdc483264125deba8895f8652282a4a5c99526f11a1e32494a486db18ac9e14017802e284c00b8a2906da17ec00e978a8cff1154a1940179452005c52195e70cfe257c04f801d092e59b407694352b8a04344a59609131a25ec4c0834b12ed19fe87681292cd9005e5148a432bce406400b8a291fca00b45218493810a1fa2016c943140a106c4f14017803a005c219802d092651840428a428927007424b95c5002e10cc24984950a1a0074a3091410bed00b600b86870cfe571a00bd435133650fc14c867f092a008400b84931de600b452185e50a1e070c777402d89ba047c00e8495092627f48138ffd201600b477f4ef3933650fc01080171de6070c2f287e89ddf515c7738eee9de73bcc16595a69de7125477395a71ddf0a6426e811f003a125424982d11de63f4c7778fd51fba00b601694589de7007424a8fc31f963bcc94e8efc9f97007424a802b240e200c85d91f722b6401a7e1c01d092a3f2c94e8fc2a2671f7c89956818c6e4de2899c47b226559fe076966d803a12542a3565381ba0c4ab28c19126d1121e52184872a9a176452a898914264fdc51a564f803a125424b864b0a85525622d9502a073191c2e3480d88fa5252157c80d055e0acc14d9038ac8b043419d562b892a124c38180a10a1d589e3198542ac3b0abc78955f99286176451a4a3b813a04d24c6c655289222dc23e90b3131a2512514c01d28c126364c6943b147526964d28fc48ccf1f7433349738fba4ed200ed5f9148600743f395f9276a290a48eca2912e6032448e55f9abce57e2b0dc7e32eed58262e486c52a9957fe30585c6abf31cec5128a0514aa1874bbb50b7a16e2832527c5d9149d579e50287e314a9529608494a4abcb4f8caefc5812779571e38395a6a40b3fcc9029010a1a70274099423d847a222200ec01d0c86290c4fe868d8fd2406200ec6870d1a1d6424a84970a8a50b408690d30c52290c4fe801ca9c7054c5be4983a80652fa4a5c6370c722632481c4950926571a00ec01d001e038c34686870eb243ec39d890312e628a4a27891c9207257c31b91350cae10d423e88b91206252ca718982ab8f1434343867f092a124c28580a10e0d569e24a84930a1d554e30f9552a16b2b0485a943ca8f73fcca3d8ffeab074114b4945238a464a424b1c61f0c36258aabfc4e91e3155f644888bcaaeb174c4168ac0aae714cc244556daf4222e2aa9c653114e2832416c82d0ca555461bb968a92bf187c30e895eaa9b250c2e98a38aa474d24a9155498c62119caa29396aa8f119439a87cca67b119499e55458e6a52d244fd693113e15b2a93c49d1fe54d5639a9354aa471ce49cb551789261264b94550188c20efaa7fc49309321e84316858ea9df3f8c77884e91fd1534e324976ca8db124c24c94458c5a1622a16c63121a54cfe99f934ca1b3436410950b7914e1962838c18b0f4e170a825c18b214540f631b9280949f054c85b4995a2621942362c49509265112137c2d304dd1a8e7ce8fa08d230db45094487948617744a143cd91b6203c07b42558d4609521b6c36d079a125426f8ffe879b124c7f9436da85a125424994d3053253bc52782cd05aa412c1b6903d0d8a0f344ca848714090f363ad8a4f0ed61db4845921b20e10db624994ef149e1374343867f0e0a53bc1e69089285a534c2498a4f059a410436b806105a63f1416a904b05321254007801d0eb61db43b389952116121c192836d06e20be417f811f01ca3d521e6d4ef285a534c2498a4f059a410403082d520960b4c7e282990d0e1a44a368837217647ac1e683c70f6e423aa36c30128f14bde18092f6a487182c11046c58d8a51b480d46c5a9de124c92146998d8a1a62a77c4952001534e24a900109ba1a1c33f87090926293a921c4e11fe9293e83084e1210d282641e88e70f211b4e369924293fb28244fe87e3149d28263f28a08a85b50b4a695081806e4202a76c49309325c62504c7df1411539e1dc8316a9a73c8c24a849320c2138c83a53698c7211d49b454a5890608daa51c129246d51863219460a91b190c30b547b89c2403aa36c4dd0d0e19fc382542da85a1254249946c9087016c421547389de577aa36cf1909be3c72a16c4ed2859518e1bf845d26f9514611f82410fe9513e0648f46a88b0274286531d81924c72a1fc495092650faa1ac495092e192ca1a5439904a226c2b5543582161512a19c471091150b624a849309ce4172a0ac56709554ffe01d9516a2230f9488850098cf21a0c39c4d1389ba1ab48734bd782aa05445ef4b3d9a262f5c0a98b3c83f3) (ReplayFast.packedGroup 6 0x47cb73844107261a04122800d002a1a4c00d87a501425e9c052816d1213038479f89091e690286122824301420b5a1dbc7030a021d647eb89091eca4a747ae40a18036047c006801f0142060407290ec8727047cb73800d0492090c00d83bb277a038479e8f411e6a3cdc1c9894e810725f44929633053258b408f8681048a003412386930492090c00d83c708020ffc4d580e11e7a3cfc7a0930b0ac2020c2c0857d1e6e3d0c79c86a9258e20dc41f90bb10fa47ac2548f4509ba16ea041d62d023e003400d897d1356038412386930d020f1cb1989250492091420083ff089a4c2c7a08f3f04863cf414c8f4901063cdc1c981df127e06c432d820b080e41b47a240838ac20edc2c291b51e8607b401b86a91dc213b404191fa9357091c1248467089925f608f800d003658b40728f4e929f25f407989be9213242419189c0924b047c006801b2c5a58cc211842701ca43b4006801f02fe3cdc49289ab129e0d7449949ab86ba274a4a7c15106ba2562492c9ab124a05444a75633ac6e58cc4c7563786b2267a7e4c30305fe3f22b19c363135d58b605f90ed2c5725a406389b687af0ddc1eb50f1881a43c2b13c09704ba0b5a95ec7a12579587e13f9124ac1701ac03992369d0f0cf47438336ac1311d47354af780f62bdab03c33d2c86043aaffc011000e038aa32d465045554ae00880072a5557e61bf8425077d57ae31280c90521579e29586070ad5579624191a2abc7064c2e982b8ab97042c92955c78906042411855a78e76151aa30c48328c155a6310960aaab356342a3954d83161cec8e1553d814a3bc2a97c56b02925332a95c6452342040c119551f8ba61952a8bc63526ed53fe2ad81b50b8153f62e9949ea9db02fc86b54cf8c3e529aa59c639156552663f1898ca8af1f8ca2b547189920fb2916c5cb0aa2194c2b6d22d0ad9240e1768902a8ab0bb487e8903866e436c4818312a7570bb406b811327550f361e68748a1b3115486c867e8b0f162ca2a8586903f07ac40f8488a8db42cc85154618c8a468c0078234a8b311bcb0f822aa8af11c488e489f8c46056c44f54538326578aa1fd12d063a142aa1ac3eb29e90a7e015829f00aa51c413d430f86120c3c22654338132023c011542d854a456aa14c0b30086003aa0fc237283b110411153cd8c52191423382211dd250ac8d182350166003a9e5c6e10fa21c4c0c4537d85da52648745379806643dc88c947727991b8e38986e30d294dde30d8654a48f19049234f078c723c1c32953678fca0ae29a3c0472f3a12ec85cc6bb0fa5003e00790b897bb003c5ee5145801e4512990c00f29f94bf60079568a503003cbea5279801e556292ec00f2a3d49160079732a03f003c80f5227801e5e6a90cc00f2a79481e0079664a3ef003cb1951cd801e581a8d0c00f248945c600795eaa2bb003cb825105801e58b2881c00f2c6d42d60079346a0e3003ca675039801e572a394c00f0e51401e00792269fbb003c8d0410f801e043a7e5c00f2a5d03ee00780fa9dfb003ca954ef3801e52ca37ec00f0df93a1e007945297af003c9b3472d801e1cb23a6c00f0e992e2e007942882e7003c0b94b87801e507a5bec00f28392cf6007910294ab003c9bb4a4b801e4bf21f4c00f07d1290e007925c9473003c8ae4a35801e45c2300c00f0c01062600781888d2b003c34a4023801e008a137c03f04dd28a63f395e50cd1289602084b4851f4a34201828e94331034b484a139abe304c0688e1e940b003cbd396e893eb1054b2a49ed807a019409d81c7237e0612166c067059a487a4f1c2c92795275601e806503da02924e6c6790f6926ee22a861f262e08524d0c41b2169266e2a985df0b0d26260a9821092db003c18c8315016644124b1c2ed08fe11324a2c4d527f1250e2258445077523ce00780d911e524d67cc8ef1039e3df2496cb491a32106c696491d97ae2cf248cd79d2dda1f4a24acb870929240e00786b928a51a4600591cc89333afc3f18e78892f42247aa852720c1125673f8e870b9e2e2a00ec16d26f9003e24b800f0b921a42007c01d1232247449687a71336240c5028a5508e228a452187e3001e125424c8a350c360ae40c595ff2195007648c892d0f4e266c4818a0514aa11c45148a430fc6007424a89632ea20ae4076818b27f124b64818497125a003a48cc99b140a29545148a430fc6246248ec903092e003c48e892d8bc61a4248ec7a7123a29545148a43140a27b451a89e30c362486228840d24312476481800f092a12640d890389207593c4818988923359fc99c49039472125c5148a43140a29543f18a130ba259fc48e97508d8b102cb4b4497940a003c481962b092e24641b189a0892f125400e854701da125cae28a0514aa28a452187e3001e1b14b0485ef14325d444cd4903924228a4521861b001e240c2f78a349243281452a8a2914861f8cb27800f12061724b3f97511311224e2d090008ccf12040d4842525b1121e39c87d2805b0424a0840179136224a007c00f002e579c52140178c8618a4333800f801e28a4521400f801e25b400b85c9005a57e40bd9516805b005c326954d005a50b43198649090e281400b85c9092a2514496892108a250f44ca886e802f281452a800f002e25b448c8467126a114422989e3128626ea4cdd64f1311250e1b4835106c6))))) (q (q (q (ReplayFast.packedGroup 6 0x11323f5c13900b21faa3f9c059015e1fca7b2d24304693cde1c293b880eb01d495646bf8d7e4b7277ec25506025132770c13925410fce23397d2876708cc118860b28390c361d992c4860f0c3418383f29b93002c00381c69a8704e41e781d1033d346e01f92c887bf0fac1ef814695d711fca188aea9697346c5f48d431a7a2d2c661ca0d114e53f2652c46f1319319e9f78fc495d711fc176833705121194575969f14a92bae232847f05da29368939454948f115443788712166208c85181d30425263e23f898e943f178c95e49a188a226824c4c623131127ee01a941493bf104465249dd88fe5cba4e1c7df2d0126fe02a942c937b00f49d649b78bbe491a4d9c64929fd269e4d593cc9337189c4cd42cd8a120b324cec46118cd07e616481f883df07bc97342598d5209624cbc4491df909be359826e9327191cb66499188c65c424c7d6432209262e32390b4930b05c48944979a23e2baa4b7c45f2289259e83892fc92b30034b344955890658c205dc6ad01751ca612487288f170e1c3c549538aa61784a3849518c3a34d24a6d69717a924feab98654848f091c232962a848f091c124893e928f1104a47493f81425bba49ec9b7131626dc49e8735014124f612382492ddd24ae4ef841b127d24a62328962923f18ac9a248af88c6594a423cee128791a3ea358329275d1a262f8917e8a830ddcb8b40a19e6e291c48a80a112ba211c3448541041a11a422082470486269c18980bf19862612344c68f0d1224544ae8759048a2704a74978702163d92423c91512ba22bc4238958915f24544ae88af12a20d4c4b348af922a2574423d349134d15064cf840b149902864238f3708d2110452389150d1e1a2412282470492090c050831f136626443ac934906265e1c05f88af19860d4c2058967143e24ac2a08625127a03944ee48af93f625fc503863f266e4ec2050cf37148e245412280a112fe27044cb8a0708fe04344f2833b0e76470c0c89739126502864238f37088224543478681001a007c0508631277a4d2439c87d3123e29343f488af2295247e4ce835f131d02864238f3708d2291c48a82470492247c20580a1134e26444a889c312561504312892901ca26fa050c40b108e3cdc22089150492090c23f89471b921f041de8993125602824a3c10d001a006cbd4491f9e6e11a42208a47122a1a3c3408245048e090c48f8455091221bc85988f7128e02fc1898739134e3f244bc89d11379251e2348a4722de288248fc469048a25344a8894712de11fc086895506761cec9d791c31202064443b891f091224ac214845112a5330e1a9896722de287a4c8c997133a0d4c4c84985a2de270a423cf37148e245448289852016267c5268847198609147ef868f0d12003400f8759090a409c2119365064a05fc4df892902a23e0a423c2451fbe1a2434982270902042c3db8f6720521b54423516f8c4a0a42661ca47048a3f7c8058689002a007c349847f0f6e07048148cc31f51402e4828915148e3cdc0e686890d0209141218fdf1f9e267c04d82db1dfe1c1402a802b00fe13748b78803204e49cc8b3900a9e6f090c12282991e6e453a526c6890d025b04bd3809f0e09291e523964f12e628fa4c2c9150d1e1a04a914915920a24524a7c7e9272d241600d811f28b2241487689850fba59544a789c588ce18c4aa2498594022614b32439f881a0ddc1cf4985920a26ac234824506a20da4b3689c50906287c52689850c3a5dccb259134acdb0d744828467136e58ae39a8dc8920b047cb158904accb516451f535588ca4d52b15c11f2d065994b158f46accb091c12184650e6a0c6ab2ad3972d05253e866964f129e27eab27c7e50fbe281ab19c4590871484e12482432425516608f801b0c525164233963326b252d2b1bc5e5229558ce5008369148d58b61da842eac3f1184a7049cf88e211b44e74905801a006c0718904a8b3047ca2c938d120953a64fd89c10e86281a482c247048624142328312a8b3047cb415385af0e3d7a9b2c95112ce1d0c4b752c788aa1894109529d8e86470a8fdc5cb0571462e314917ea0db1744a4f49e9927e10544f44f7b890253a27a7c551113d3d36211961e9e93091412389a7270a2412770c86f216623dc4e848c78216231a181cfc91e9a0c0c1808f3c94a31f8c52849d788aa5834aee49d1a8d6592c9d749af8c72187c244829110de02fc859822d01da04ba4aec245048e120c770493792ba24dc50689d6929f1f8c52649318bb24dda488c631043d2416498894f120a0d7c4884931921627ec1b089ae814302844e889e5083624c24d3c9b3134e27041af89c493673d244d7835313653d261a2834913f50c8647b886706421f62414c82926493ce632a88a706853cde34486810e0d3cd61808f7a9dc3042419b49d381c25e4a4c5c4651b9125f60c5918a929f0d741b489b29257026cbd349258f5a4d921ebc7ad07ad2426237847113150ede31e819328b10e4e7728f8909c63e1a072c4592d8902860508411081a24ca050c92b082a274a041c24904862494041878d014211841de40a193be020c492962d023e0034121801b01ca3cf41ca8f4081072494b19962d12fa020c240847f023e5b9c22080a107265e9cb6084dd0532047c3478689048a0eda1c9c11f2f4e091400680150036029485389088143) (q (ReplayFast.packedGroup 6 0x210c4608fd2927745c449d496193962784312862112c127864e5863f08e21724248848f109a3d248fb882110de225c47d94af091612444b58a33258e52fc33f96930ad205244dc840b079e27843c6845d26e227aa95ec9cb0b92073497e92bd12d54bf64e5863f08e214a4248848f25fa28bc426886f131a2782517c8a90916188451787e7272e447c7fe52fd93964bfc4e5863f1466123c248884d112e18ac2e4848b2a5d272e2e485ed122f177c4e589408a53245c29486212406172498e85df25fa272e4e58a36a63b14a497fc62114654bf64a091718bda28ca294ca53091e124448b863f109a223c3f08f4911f614a49d7513780d202924e5c63d22e244dc5604917922e25ac4c389a70906272a909c15f1265245e4c39213122e4c8c4e5c35313954b9e3149636a43348644c352dd899222d2964d391044148669398a48a31718ac2319109001a0882454d2192316280c2e485eb0be222a495eca331282122c248862302a650e4aee48a994a617944548987146e25ac4d3848113d64a063dc87ad202d12c626483ed2ae256342ac855b0ed65c8448284b10e5949de26494d2a48b1834a3848a39e92228c2d25227912214c290cc8a9130d484e245848f2aca189498e52078e3a0fca8c7c1490f42463a294c48b091e1d7c29448a98c5222a28fbc491091e182441a822aa3db45d48e6c0ed045a4ce441987a711fe58d48ddc4c922c657128d0c62b0cc545d626495589153452c2f889410bca172451b8a530c7a45c44548835101945c6248848d032616928aec6492695440e1e9829ea1bf097c37f82e0a1bb043c11c50b5acbe1e84a8e507186fe4dc41e1842325fd40e61768443070a0c5486d80450045409e23f827f0672211c225840b2389407e31783e90b1d401e8dd892c8d1f42cc47b868e9fc30dfca804fdd94523d6e45396329e93123c24887fa9de711fc9e3420f88a20544b06820e9dc3119c31897009c371e5c1f4890b1f9138667f08fe909c23f8a68dcd1b0822105470a4d1b96e610345c74c399d3e175c7604c119fce0f3c7d04bdd80de22fa5ebc6290fa52e4ebf595da971723cc93b80bc970f057c4794b7d80865b540c04b6b8c8a24dc11a4b3d8c6e18e466d4af78cae295631b863919d928fe0d49411040203f40818172945318748164a2195ee386a503c02302fe061406b9686940303b4bb949f9888e437a4fbd34920124e5a11ec061047a45d24f9cf7d04eb09d44f98b1f02b62e4a4f9c15102aa30e213acc1116d6054c70c405b8646016c13a430785da11fc18386fd027a100a3cac3990f2a095a4f8c1292b9927be1628d1a93d30acc12b400d801a50a24f2c00d2a55273e00694328dc7003437149c9801a4f2a4e0c00d28c125b6006896c91e70034479400f801a003a4d5c00d17b925be006896e92cf00344b3499f801a4a024c5c00d248925fe006901e92d30034913495d801a486249ec00d240d24de00691f6926700348e6492b801a468248dc00d22e12456006915c921700348814909801a262a482c00d20e11d9e00690388e4f0034393474d801a401a396c00d1fb9043e006810e8da300347794695801a1cb2349c00d0e991a060068b8a82e700340b94601801a2e1a1fcc00d16f90fa60068b3c86e3003452a42ff801a2f5a136c00d07d109260068600831300340c44247801a1a52011c00d00450916187826c80bb01748f6424387f21f3a050c04d061900360068a008107087410f84410c1608d2006c00d06ae24f200fc5cf03cd006e0198ee0802b48942fc400d801a020c4d58483048d0036041800d014226aa006c083133e007c121800d0036007c99596c1085e09244d5400d933e020c00d890521da1d6c122800d002a1c0c0528a29025228fc340876d0ece3d9c7ef90270676016cbc386d105fe0dc2340c4670c6209143e8876b0676091a121c01f2656006c4d5824504860b5c217824988fe091e17f8a00803f006c122801f04865bc412382d705b65e443b68718848f007c00d96f1277a43b423389ab048a003400a82490486091c16c83bd0e0642fc05281290d024e5c3b3833b05fe09144fb89f313e2270424e97871eb51a06122824305b2241448487dd0fce1dac19d848505fe25fc503893313ee27e431f90b5116e24c217fc90b1391091e87689ab048e0914bc8871908461da424291d30675006e2338631048e1a0412286930486006c9ca93d90f4a0fcc9f1876d296a026c16d408392d228044cf8083122a246c4ae893d1256118486e80a105fe24dca5c8a20926f0914121840b13d20b643b69212925724ac49e8455091252e44388823126d257651f891b92e6246c3f382fe9237091c0508f48922b267c48d93dd1229246e123800d003603a217fc247001a090c00d8fcf127a0bfc0748f5092170d1449e4083848e020c485846b08e227ba485c9e508ee281a041c0831213242c2388909139e257448d490b9216281c23e847b12fe25744e052738c8a46c2528c18b28c928fe5008a51147d484e006801f2cbe108c0c09212943704e401787f2926f24dc50d52478d960a7a85ac8f7216618fc85a822aa487189c32285ed0cc545160c59612a25317c48a55105a16623dcb3090b5a6da52ba814c5530bbe1702805c4832ddd3f26140971a87fb16441fe47138eee1c4c3bc4f8384ca49e21f8c3f707e2) (ReplayFast.packedGroup 6 0x3f4a1fac46307e943fe3fb886aa17f543cbc950858f7245ea14ec0ab0539398620d8e2e99c311c42358e608fd711c42378ce08a5318ac294444f889e1faa3f9c44f0fe50016227800490d7113c43548c5889e231233bc44f0ced1fde22787f68fdf113c3f75083882a397a839c46316d541be89e8c22a0bf117c5b54fd388da37d27d5c2ed08c6120c39995072bfa1a4caa596069e931484af741c7aa96433c0e34f3386a237ca3b3c9370ecd3cc62fb900c9e5f1054a7d4f21867635c413f8cf89e3f26ec09197729cc754146f94b6b8c563ba4110804314a712045b580b3234529269de800d21d9290634a9038946f035c9094a338bee4082517c48321fd28b6aa387352bea1e6448289670dee1dba1e8c47d216623dc1e88866944f0dfc21191c4943751ac50d9114944755b4a5d4a1b889e286c8524a178c4a11f48b794ab222928462248faa9407026c09749eb93921b8c2de496b8136081a248c4650966447c35d87cc889f113c529448f8b925002227ca270c6e25ac227861f0922123ca1392b6930f18b412487ca92d7289c50187e314a52586913882692af154cb8349418cea08da48cc455033a18f4a32472388de0a42245c5592a49113e227848b148113ee23180dd0449133e04b832f011a008a246c6490d0208e2245c96b09f6133c4f584fb099e285c267872309f6133c52989191272122c24693bd21da50ac0af8941281e02cc011806f1fe1250631b85c9130e11f48fb8f4912ae062c47d882f0fba52bc9d7971528d5246627d84cf14a6119c31885c90916123487693d9099225043ee8961130e534c2ac89191fe1258631b847d23ee3d240c588fb1cc6170a4abd0ed272e5e742458ff292834e5c245848d21da5e747f849399272530c4ab891091cb1abc35683f28b0b135c1f644cf89f6239452993951282177450885c9277a25844c393f7277a122c24687dd0fbe4f8c9cb8a490f2e161430084cf1fe1239651b85d311c927ae4f58940943b011c8c34a17946e172c5194947928e429a041c083281e05ac0af867493d7176451949d98fae1f643d3873b23752586324855302ce05e4337942f0d02008c268915c8cdf19242a9862f0466507c90e8680810706aca06940f0106111c220810304425d6447944fb89f619bc51b46718cea08ca337c67114a6289c4b589610cde280a49cc04b217e4dbc1f9466f88e21f8c0a486370922123c337861d252119be49c866f0cb2285c46185e110ee26344ec4965a3224fac29083e892c34ef44b5467192d64ef45298a270c6e05244b5816f0ce228ca337c48b092219ba4adc649119d17862a9862f0bc21e84b2f817b29d616dc2c74957af3a0fca4a4c9110c62588c1f948e5a72a25022f0c6310aa61e840bd85e10b15233e318810b0466507ca1580d30d01228e2ad81b502ca498a378c7c7131913ee4b58a2709f6228c9de8635091612440a4816f0e46285c2b586f1112d228e27d93bd029205bc87680bf145e28ca44ec1a3035a23ca421d3bd21da034ca1592128e47113c3918a1d14590ece33a83b28e47186c30e8a168de31244247884c8ceb040c07e80228ce7120c08782308ce3122c248848f0c36210a337c61b0ad622648aa44fb89f625022fac5c5090218bc11882370366184c4798b8b0a011716081940a89f717140c984fb129206544ab84812b2913ee2e2819309f628cc4c38195031627ac9348467277a1b44037848b091a3fc42bf90008b8b17144b5942b0fba4f8c233848b230e3fca2e2ca270c6a123424885a50ffa22ec32a861d144514061f4920a89f7113c27d89650a021584295c4670c624d1c488804b250e12ec35b83f28a0315842c9844f091617dc7fa44fb913a14ac30d863b0ac2164c33a848b092219c43378673091a123c7e989611146225c2b5856902aa073c94887df0faa1e4447288e311aa233c39185010b8a137437885f509ee13ec27c8f2e8beb17d478f85031e4117d6282850721051716227848d0bea17148428f1f00824dba2e2c5c51e663cc48cc800726dd171603494430b891406227848b091a14042fa907320be3c6c03491988a03122c338866f091a1374378895b20be3c6c280906e92b7113c2fb452b913a186c31d848b091e256c05f852b111a47a24add21922e2256a90cc61b0c76124424787e3252145c630d863b0916124432988b9113244262b58a45829224424b8c7e30911227644e8970944f113c520489d891612443188467148a18d430d92c9113a226444888b90caa1f749cb871d144e122c247970f0a6129162278a44943b188450e4a2f891612442478a2ea05317342b54fd38922123c31d884c92c312442468960945f188400bc52b002e15aa227c44f1405228e248848d1145278603e881e93971904814444f889e288a4e0c599295d26e634092588a53118c88480d70442037c4e0444f8a5219a42278a5292c33d2497845298a52292249dc18b2b95245e1e3928091531ee480b4869896a12cc0039442908721a42b5444f889e14a490c444f8b9218fc22787dd108645c448b8a3290871724294848b0922123c310884d1042225c2b4878d14924d649f189b9297e25aa227c63f08e2172429488a909161244339848d091e272c95e89610c5628bc4268f4910de225c47d882f275e51ac49d856b029225042f388ef04424bbc2278ff10912))) (q (ReplayFast.packedGroup 6 0x230cb2e887712e146f68de93c8a6c721dc5788a9314d23294569499588c605b43d18994a587183496151bda6c646f2288c6790db612ec28854e9a9d22c0aa7dc37f081153a62ec8a68a2ef1ecc3d89176a93311c4a4c547385da0c4a1d5c3ab12214fc69f894732afe4172a61c1bb0d0228e405e43ab82ee4eb451c83ab2ddd52ae396855b24460fb286ec48321b9518620a841b1c15516630780bca83b0bb4a0e545591f250c2a26c03d1221510e9119430a8730bc418d5433a3b65002a18c3ed0b8e17243d39456a85f135cac6542da446171aa14c735284b037c12e8316a83b118cacb53d7945233429e3c42904b602349eb4a1988a22862490cc9f124232ba9b5c1af26d5498ebb584c92799265611287c781ae498a3c0c46305da11fc89387810fd24f8c9cb87370f491e0639a935507e61af43d244938e6a436a183c7810926265418387c7265627849b6975101e62edc7008f77219e39aa9b6cbb70bb23b323e3c7c7268f187475f47c788de18e43e390a78caa230c43b8a51976e263471d47c788de118c2e487c70c5e4614a588221140e11bc31c8bb71c76191c26b8451083629449a547c78f8e2eda183c49308c6429c4f093d9060d278630d936c860f1e044ca849313c211bc15c818b2ea203cc076863907ea38ec700845106d224fc76f840b081a4ef487693550ea60cec1838e6a93c3118c8538ecd0bae3aa4bb9835106d213240768e011dbe4eacaa487350f3648fa4cace9909271e049a3849313c24caca0595d3265611f431c864d278e5d4432a911d14160ae407688b70f4e1cec0c593f923b626529e3c2270b9226549e349e188fa118ca0e86190c361874855822101ae0524757855327ee0fa426b91c70b922e847128e9b083611444f0541d88fa118c323941d0aa618bc8c294b10442281c26b91c70b9244748a282b8a83b191c23e86390c9a24cca0e8655223a0ae445b87a7031652f48ed85c6a83b191c11385c9297a4f1e45b8af6a4270e14b774493a68e1e0423e864d24264cacae997651bba447450582b928921e9c39d818b01da4fe48ed84d709924f1c0528492a427484ca0ac61d1cf1484e23e84630c9a484c2a9862f230a52c41108a0727ee191c26b91c70b92447415c87a7031650928e3c64707da471c2de521388fa1934bb289332426447450582b9289222dc3d3873b031603b432393f923b652f29a3c463214e4d1ca05c61b0c3a3aba9a3c781282a0fd423e93bd21da057c06b8023035e135c9e685c92ea24474a058a0a932b191c31c94bd132a18342ad84d7268d50561fa8463214e11f46ee93bd21da057c06b8023035e135c9e685c9223a282ca24940b8f4e1cec07693f8a79b170c3d3933901da56329e3d02122ea5daa499c4630c1a156c855822101be06123c0c78119da1e044998cbd279a4f1a9eec35119254f361b4836306a233a46398c932797096c9aa53c7997a11c4668853327632ce44c68c9e8f034cdc3c047c79c763b344c685d90f8d1e064998f492836192432686312de2156c0da82332446171c3c093ada7c60fcc39a87e8a66f118c8c294b10e5a4cda909c6371452195473885d9170924ce1fa921312664e461b48cbca6df186c30e8ccaa6db1874758521387ea118c9098cbd19d233b466884710c3a40b489a88b90e7621641a88c9305da18c49de90ed27b21cd43e9814902be1bf464f878d08fe0e7c657536b834a008a9b2c4d10a194d3e8d681af2ae14d1e01180d721554cdea58866e9e93228cae9891b0e5a06ec3408a391e91484e1fa8933a81a111ca0781ab022224cc90993b8803b118c00e4a97a81a111c0d58a9712354c7629f8772900318e440094b2a60f250c9a783c0a5ff096c86b83170f8254a297ed483260e0fcc978c67d2e154bae009800703094b5e00c813d25d54b26ba18ed08e4f192c96b8726a57b09fc21396e0a43b1a4c3ba49ab93564e3490e52818eaa267a934d0e1051603ea90eced3160e0da474551e98906269a4d5c9ab1da145c69f183f30ed23b82799c7dd267926ae79989aa9ecb4ab419d4f339d161f8c76b4e638c3a175c24e86531c3755f42964c11ae8628ca4d5ce8b1e6647a47458c111dae386c5838e63243a1d4c232873521b6035c1f993550d7a011417686730c6e195c45b90b311ee337cbb996d321462744076844708fe062c4d592c51f920a0c011896702be1e0c0a349ab8ea626ac9d94e639cc618741a88dde9cc728dc31b8657116e42cc7318cde982330447458f339eca2c1a767c61b0c3a3aaa608ce8b23d2304470dc73508ca2c1c799959921b602fc62a89bb19bd30468f4873507e63a2c5839171277a43b4a15912b01ae3ccc9aa87531d9e4b1435e96df1c360714b1687b92e86405c7f38c1121062dea8b8d59922e1498e06f8022a3d347a47685227a1f637328f4d1e90d19487630e8eb4946f4ef40b58a3721d947a68f48e8a89371c7424d852ca433067c40ac8150009482e8959020838f01c40e351f78e6e1cbc12351bb8846096c1bf91bb29c147a63f287e31da914ce2998a28a38b187489951bb92864dacad782ef02ca008a8bdd1b51ef93d961ae8da29357118c176816d0e6610a412d95fd21ae26ac1dd467389060bb423183f51eca19cc087892b2be208da7b2c1a102be3d928b8cf331d15457622c8214a2ab17b49fd4fd388e2) (q (ReplayFast.packedGroup 6 0x3c7c9aa849304b602fc86792632ea60a4295dcddb1bae187c78f927786d233a2931c47108d632c28e3c3fb0909402e6eb861f1e3e4f746edd00b2b32402c6eb84550c3e061c1a883631bca10e441188b91bb628a48e351a78d024ee26edc6570cb218dc2ec85d716ca376ca658d0ca01743ec3db4e6f9d62054c5d14dd7851a402c6eb88b72166061c5d48e6f06c64f2c5f34e6f9cde302ca828bcea0170a3487d94ee9cdf2f44a598c0c9baf0a3461f828d0cae18dc6314db19876175c6274daf8c3e3c7a6d6c61f0c3630b2660c15b21b132d671d8dd71d992f0e31b91a69647505c96d453b8d661c12258c2ed2015061e258818717520a3429d4993a2fa0cea29dc6470e6a119431687d30f3a1e5c482896709aa154c484853b0b8e264c3d990aa9377187c30e8c448a77259c26a89050c8e2424591806b235912c60c38ba90e6a18b423287d30f3a1e5c4b3890509aa151cab981ab1325061e5d4828d187e12c40c389bb09922c8c29d8a2f0caa22e44118cb5160528be32385c929d22a4c58795012a9a4f324ddccc1030f0a342588c3f1752061c2648b23137628bc9f995230caa22dc45c90b310462f0a517c4c9187e191cab6847114161cecae291ad231a151c30a806b288526ee1468ba9030e132459184b108ca1cd461f89bb145d2c8e23287350ea64d5486d8547008a45f2517d765197a17243239523145e553493149bb8b9236b459190db18c633b405f89ba9b5b132431b847113b223fc419886d27ae5564076946a964730fc7378af6932b1724264977f26da18e423791cd2ab1061e14684b108ca2ea439a8c3f0c8e2c8c4ca976b0cb222dc45c90b3104654bc0c38bc3978655145e0950518012f0e64c95051b592656591828d08ca2ea439a8647178626540c3c2ed0ea64d5486d804522fa038c19d833d0032148495d847f030e153480685b50b220b0c1004bc396460a34258846517521cd432385c91b5e1d4c9aa90db008a45f4071833b0032148495d81870a9a2f0c10144b197520a346d88cc1099249dc0d585e929a612c4306933ca4ef060c53a941b085e13447be4fe796065a4c5414db197523f9c99e860d2aba49dc6d8555da836486e21784d11fdd3f9e5d4959908ca1cd41468db1243655747f385e92ae7506c8554fe7896206f40d58fe6aabb1724bb281ab0961486e2648c3f0eb6191caae956d0c6e11c4a538a0b116e1cec47b918d0a8e57144ec87d3022e18542f49417288606f421784d1221e3fac7f1836324363f42ab6ce6f0cb155762e484b1037a06ac8554db1851a30fc6d8976b0cb222e44118e15186a5516b1982dd02b639c2a97ce7b1c2e58cc61b4db1975256641468daf132b196445c8823132a36c432c88b910465a4ca77c351181536c660c956506a236c2737c8b91046471ca778dd7ad26318a6d7cc3f2a5e39bc31b86571172208c1a88dd7181658cc6d74a2f8bd228baa97c5d7132954ae2688fe4aa4732fc4008dd4a9df0d446db4bc3831606c42dc8bc2a9173ffc80784e109d23fcc0208ef49ca3132432384b10d020444bf64cc98082431a660d7810cb22c0c45c8823051a32d2567c53525c529e653c9693159d32d6541969315a52f0e61f8bc30bae2cf432b88b7117242cc4118c9b297a332c65a9565178d326e66d90a31d092f0e5e18cc926d239425e1c6370cae22dca5e8bc319363f7466050eba1d639be73783511bb5471e74283511bdd43ae31b90eb29152ea6326868c964719342fe828d16452db621784d12b012c8e0c1900d1efe09d42eb85dd16462db45cc8fdd17512b46a7780411c3129fe32391c694eb29d453f8a6702a22b42a65c42929955476289850d0d6212eaa87c2f1063154062e48a2f2f0152ae23180230f8e05ac11254319e260a9481b5429849225227f3c42f09a23f9a9b1c319062e012451c534f8c624cde2318220a5d318e4bb851c791f2171a1d5c1af034a0eaa855c4d1085e3f9268dd2e907e513462688d1b1c8d28be264934e932b0d446f6492186d20d4464847b786d20d446fe44d19a3613420dfc1bf036e008a3c0c25b215d14460928ef089a32e0420d8e08860f370c20a8b62851b0c1c5878631060e1934146855329624eb426885c92322147c290824909aa0fb48e386811525134614685e12962154ca808631060e19349d684d10c8e464428f852104921354288861d1522577c8e34511a94e50c4461936b26c5134699b828c87571f1c876428d8a560c1c32693ad051a1724bc094e9075628dc54997810b9213248e385590f4a239428543ab8c621e640b68995000e06bcaae84d1011e081c28884250f6d0a361838afb2a021934a5388b707560a344908ae10f022b2c3478a929243529c1e3892115a61144a7f428da7b219349d68799075654041838afb28ae1e9c3188463044242ac0b283b507721f1c5178ae1037e101496c828d089247dc8574a2f94d23ddc54943ab946e54041838afb294e230c43b83ab145e506c5704a2f88e2346c4b8845115a50eaea80830715f6529c4618877116e2174a2b8471141619349d687990f3e228c5178ae1293a1204396811701be0eaa517c73b0f4e11c4318864d14d210544b88437145e2b2c1a58743064a543c5548b0b07aa17f4a148967031652ac4a2550f8e760d2c3a18aa916161c0cbef5501860e2bc2a7fc471116e) (ReplayFast.packedGroup 6 0x196482a85c90bba394473645898c92233c2c48c349cef187cadb8e77297e0d244118e97117240b22c4c649119e29941938d910cb217242ee97650b1239b232cd7ab0cb1364630f95ae94cb0c9c5c28b9116a6187431b86571172208ca5f8b1d12b651645324327823a574c085949d1b2230d421784d10c3e3dac1938329226a3a6273bce7b226639da6c8cb8f1cf20474085949d2ba630d4afe95192eca196445d881d2b96062c0dd8d912b4157f630e95aeabe752fc9988d5aab43568472355f188a65622af7cbb718c63b7c99e862d26da3b3432988a72bb9577e22a9690aba74d2408e4a4f81a2293aaddcc33226630daadbcd832266361aad7ce952b5744cc74c55a1aeca3a0c0a981e703ca102c20b807726e634b22c4c5892281565e3408234ab2b04c409a8107015156361b890d69aab0dc409843b38c92228c1d980d901a619d4340823287671924451958d07661a0433a8d54ab1f0dc418c482988b60ddc414558d88be05dc10e4e518992042c728879b257d516608e94592b073614ac0c3471ba555fe0738f46a8b30474ba452399cee1f7c73d4d4ba47237441b08d4aa4730d541a38d829aab08dc2249459283d2ade1b48ab706ba355289bd239226d51364ae8910a79b049c778404984e201240228910a66b4644b785239807651328cdc64723224cd26c8d0f9221e1d3c2a346e3a3361b8a3b5cf4728b65d9c06380c91b220da46bd43e385da0f8a2c4c553010a48e472884c90ed616229dbd3b7279955f639d955eaa5f00fc01e89432bf52a9e80782a71fad16268c6858895432a9c54c8aa1238a2aaa9e6d49d2be654ba967c053039e4b3a370c6e1279955ce3d896e0aa1f091c8fb950ea96f446ca5b8314a2071b548815533a72e18c4a99556d976e1f7c5d94f5f81e63d7a8efc6cf098e477c4df555d8eee1dd42a386ad0992135438455598bba37620c3c7b10f66061a875d36b21d554ce12191f6a98717647574a4185e254ca3fbc0f101de1fda1f1c289089a0e1c1458a40830f0f8c0c351918c5a4642246c231036a123429094c2aa9b112c0a38a38aa8b4bcc18b51598a26143435891588e1b19f438655418ec2404aa97d49d2b1e1232a91d1850f8d540612e95aaa9df250c86b4589808200f42c454e98c8e0fb42e084d50f62259a3c5c5590f15534e12d9306a967132491b54318a1a144c023870109753cde0db8f368f171ec43c5453b85be14ec16b50f389da43ca151d43105760a8aa38ca39089a1e24b8e85c0a12b0974a3942aba01e3f941558fd6814f0bb4b0280a7007e56aa849d09521261d8484d50958ebe1d9484a53ddaf3a1452416c639105a52ca151c2a31e193ed67c58f23039e3ed29e6c7170eb14bee36c86851211264e18c86b9062524ce2a989328f131e2422640bd80461f1c05e4187aa5a091a08ec64d030e0474a3448858dfe5baa08ec1870fba0474442933d2bea551c3cc890512ce13548c6411d910a061c3ee84650e6a551c99e93970c5a264c08e82ed2d0a4a7c3a996caa4fb39e470a9633186904764c98885030e1f7499e862d0c1e182c30695470e6a4e5c24c929f0992151497d811d24fa2a2c90252fba9a655ca94fce15186a3a0c74c8e6d0c6e3b6a875c5e928e1264e0c387dd110a1cd49cb846521d61d4c9aa84930ee2011497d8992a1d7061c3f18f6586a2380276dc61f0bae560a517c4f109d63c62468c5dd1e0d22164428187110f3a643ef8e94910b061c37ac7e307171f9476f42b7836a0e2a146c6931ec9061e80c94e9253e061ca8c8a2f15e24a7c0c3828d0dea1cd404281cd08ba30fc44385e903fe07d40fd897920163b6c15b95b70f363dfc7cf8fe51fe63ffc807813909c222148754887a53e1bd451793dd2ed6403237ad29f030e54641468187253e28bcbb293cd0eb60be42c9808509921cd426e900d20223ffc28285091fe6403c34e86c9097e220c443854b11a219b437a92050532568250fc62d143d4afe28580410a253d96176845d257e0c54aa087712bfe09947b24a2f945e406212cc2f91f9e0c4c12c979d1ff928be51794e9830e0a3494f845d09264d5412d826522fa433ca2a54df86764ab43b954558ea64ecaa21c45514e528be51790189baf117412d84232aee56ec8054a2f830e28bc5d48647051a375c53e845d010a1cd4a2185e903ea07fc0fd900b056e3b6cadb9455161d3b6e26b8eda856f5034a078447056e0eeaa21c7352a3202142e48a7d0c9a17f4587850908e2282c39d8772a7af0e3417c829904b63f3c12994790d3e3ff42819024a577473c89f4a2f945e1e9c1468dd714fa2f0c5874a2f945e4f5c8a08186945f4f5c81092bb1bae5e0426485c3035628ba9ebd2bb17524f5c9eec1870f460a343238085099202644e7808f0e6a28e429095410a894f5e5d48dd7030e5464bc0900ca577061c95d951917514aee1468dd714fa53a495d87a728ae2c3a95dcdd729d2408495d93d7030e191c26491c122c618342ac87350a865fbc3cf8904a7af0a340c393cd88ba0214055873504b655dc01d9182a577375ca74929f204148e6264808524723942805c45d29bd338e671903c9e2f1b9c36d851292f312cc35d89789db7029c78b803b29a1375e0c38dd72a323b6a78fc36906a20d8c6844edb9bae061c6edc64d1db5375e805818708ba376c95d8dd70c3e)))) (q (q (ReplayFast.packedGroup 6 0x477e02b91de817b28e405e4bc38fc62f0a8ddc463237525c62388970923311d448c420f8836083a85ac4612169091635c8244948f187c523522d8d524de26a5c63524592ade6a5811f156d1b8e2d886e2aa2f118ca9152bd88fe4af29bfc45d26fd0076214801c93d3172ca8b423d8dae08f234fc69f13d1245e2c9891693c7019c4f143d788ee0f5a7e1c7e31f85498e2379262aafb18ac894449388ca124aabac11d135527c603189f0a8cb0bb47855435859250d27a6c47f1e9927ee35289faa45b186c91649ed88de51920f6c1ed13d940c62e9903087af06541eb52a180664a829b3c46f26cd24760e6891caad318f4aba55598c3e194aa73c4650e6a1f4a522c7970f3a2912645c46d08de322a3f2c7e51d75505620a8e54a7f3115461d532788da11c42378c94a53f11b42378c90932b11b42388acc8b0f11c42c393f713292ac608e8ab0a1f30b7c87c8512949f187c22a893e93d71054aef448f8c7223ec41788b9295e4ebcb30946b0caa1e9c39d818b01da123a4b2c47d13d51b4623386312c824a7c23393eb0da225924f5c4c90c8e42cc47b822d045603b40c5955f11f21cecad485c68b0f5124505852381da55f2248c46107f21f3a183c52309221f8c1838e008923374c183c523060e12443f18ced0fca1f8c3ee84991dbe161c316933d1ca1161e30e87e3176e18e423687dd1d9a4db47838653031622dc45c90b31046223444c822d2bba03b4631863108ce4f8c9cb8a4f0f1a1c74ab48ea88923148c2488b8f1d3211e43ee864d0932221c323854f0c62119c9f19397267a1ad43958d85068e51a42c385c90bba5d94736855304921e5c4f591c18dee1dda2c3d3970e561c749f1878d08ce18c430e86391e0e194c0c588b7117242cc446889928d603b45278e6d2ad24c9c741454f8932187431c87dd0a9e194c2e485dd2eca39b42a9862d2282254c8e090ab0b0e1eccb2082488a9f22dc45c90b3104651ac51880ed0a9d4c9e124874f12c9293e32384c92abe23e44e485c68de352fc6c345238de2148c2ecc61d1bc9148ead78a4f282a11bc31c86f10cae230c43b898d1b6a1bc46f294e727f24c9c2f094150c7256bc32b88b7216644f452786f11aae370c6f6835d0bb2148c56553f9a9ce56bca0a8a4f08de18e432b88b7216608acbb9818b2b422f0c3d3961b0e7603b4378864d0fd2178432693f90992476caac9020ab5f1bc45b153278c9a047406e93ad0e6a4c9aad0c6f11c01539e37894e71807187c30e8c02a9cf164c3788a4f282a11bc70094e70c72195c45b88b9118642cc41188770456234c60554e788de18e45ae8927162e18745e186572ee622dc45c88c32166208c43b822b214a445433f813900b2350c01780c31029505637883071925293e3788dd292930fa44a448d388aa42940e8943c8de3293c183941511a64d1c30e861f08da539ca058c4527ee178474d8e250bba1bc2a73c61d19a1234ea0a846d149e234c31b865706960d1445b830729ce1a3c18395a1023a3212ad0c6370cae230c43b88b910464ec46428c732a321cd4abb8cd901ba57745e754e78c6e195c45b91330d1e33a2469c307149e5054236945919da18e432b88b7216644f411583450696062c32b88c310ee39ac5288dab11a63522a2cc3531dbd5056a0a8491060e4fcc32b88b70d1e3a6287fc4a3094243faa14d3ad01ba4c9ea738910a53f1d3c4c582490ed20fca4b2c6312c82151c4b284d52851148e31885230e9e1d2c4cf83f90ed24f8a522c905121106de0c581b703ce23cc5224523a7d618c432385e10a56148c30b8521289a25748ffcf3711e5293e527861d1741293e1838b390c72195c45b868f176d234e39a837f0f02096c211844905e247fc20187b307f1233e06781390fe520464698b948e2b20440024491860e32f20c6c6390c3a195c45c8823116e42cc4c49503019e10d4974822b031a1fca193cbc126623262183c32709220c1c327c7e31c010c1e2488327060e516456543078c92042c467949d1c0218dc60583070c3e521c33f4491864e293c32684990e2a1f8c324810b119e394430e87e30fca3b7c3ee864d267a57bc31692372966193c76691db092257647544a4f949e4a7c193530b8c3a186c5cc529f823a51647b450558c3a2bfa7b4c3451571299620a867e949f042ca4e8649119e0c9c5278a651cef0d145fd4a658c3e2994728c3451b55293e085949d0c92233c1938e51149e318c622861d14c9293e236861f01ca293c5328e3b1cd6546420a89d71d99293e236861f01ca19343f48a4f02a639dc8a08e37226638ea73bcecb22663b32728cb2b0c3e2edc532d61b0e760c94194854721f23da2527c455214a208c1a98e6910e25622193c3271ba5162630e8a4e864f0c9c2c4864d0e2b5164a3445898b120c9c324810b119e527438a482985ca20a238ac7dd093218745c78c350e2a4504af988211ca211ec7238d8514ca3852728ce491b0e385c2398a6585ca116c993471589321874bb28e990c6e16aebd586528b130c9c08e95d30216153e3ee88870e6a551c99e8775296618b43a7874b07f24a7a193cdd3064e1622291c5590c2a153cae184d50b56180483085232111196631887e9272e4f8c35a87390d161c54b20930a8b135164578432794ca0c9c32488cf0b1230d432488cf1cee042ca4e84d1085e) (q (ReplayFast.packedGroup 6 0x6de19582590f66230c43b8401036e0cac00083070c9a1fa4931898d193e19349cb93e30bc21ad43cc977f121659b49de85fd07720ed482d88af082a39a41af8c7a915f0bb445747b3880206dc1958001060e230c43b9263131a327c08686470ea64e4c92093eb0a4225ba0dbc1b7065609623d8ca150cad1a564208a068ab311fc23182ed01ba436c4c991270d2a1a4caab41b78802230c43b88bb103a0cac00083070c9a10242ac93490bc25dfc0db4559a76211c46764401865632f20dbc4670c6211fc1bf8f6723e206dc4cf86010ab21ec4a9241b786fe11fc3a887b3067653ec2008105081606da0bcc17902ce196607f810500450cae31c94bb0656000432c8639116e42cc89e8e6917e20d7c6bb88b7118621dc183864d08c60bb406e88af21b618c468b96012759345e237898d0c7242cc89e8e0897e3196431c88b7216644f47234a5186ae345a526c27f24aa3c2a4c0c47f08c60bb406e8a4c8cb30cac00083070c9a102623f810d15d61962195c001060e0cac58086390c3a10244c092330caa24c452885c908de18e4a4c886f11ee2764ad4498188de18e445b88c3216621dc89e898d13021784735864d17e1260626889811ab1102623786390c3a193420492330caa24c4523886f131a294652885e1228a5e22528c6d11c55102623f8b0108ce18c423786390c9a22dc46190b3148e21dc851822d031603b4528837f23e23d9c19d84090ea21ec4300899e9ecf119c23f837f089a0bcc8f8863105160a244cf83f9289a2574652c73120e129462378a509867264c743432b8656000260bc47f0676508414483e897e323dca5787a7275e1cec8599661031651ac07694330b7d2c0606e8492948f23dca5787a7275e1cec8599661031651ac07689d108fe291cb4b828904fe5b4ca108433088a257479b88f3044a183430592c30b8e17f427f812e948f11fc31790b311ee5b4c4e8844505e60a241f491ff04490cae1838e990c721874326847d0da25d947bb865528920ae4505911d116e03b40c5873b0f4e391cb4b96a9065610ca443c35f17dd0e2e22a838b148e50f441081d928d9161e88988208717429422a8a4703be50f2000c58700020636326888716020e2a000c587000206345f894a12c9d06360008587031a2fc612c88b910465684bdb89dd86be32124d6c46f131a063e5f6835f182d063618380010c9a161c08f861d0fd2593c45b88b9118642cc47b882310ee063c8a088c310ee22e4411831f2d16102c211818d135a50f42298bf906ca2f4a4d6cbf117b60d6c619418da97e5a1c33f89ad031a35f20c7cca5236d00062c3830713ba063c000436b94322efa000c64d0fd22db48a0977f204217f400084312ea63fba000c11f063e4f5c41b8809000204347b34259942a52ea0c7c63905da193408f861d063e1fa45b6964f116e22e4859888d227a45040c784311fde0744735418f88ba0e3417c861d0532096c86b8315017e1c7412c88371076202442a836b21465dcc297818f0a3603da0e8c8b7216651ac9f381d093bb0c1c32685870fd2433c8db82ed13b9161e18396832aba161c3ee969f0c7258c4b1195fd18c5588e31c87e31c8e588c5185631a6aa1cd4aa386bd1fca134490ec7992439161e2c38307021a191c9c9813102661484b184587aaba5a0c18385872cca4f2cba98fe4accb5a0caae952a8b0f18e4b41861d060e124c05f8587246622dc45c90b3104644f461491151c91161e18396832aba124c05f86390c3a42aca8c8fe503a21954bb285872f11074645b88b921665974411966103a20844613555dad060c1c218842f021a1d4caae808505920ceaa50c639116e59948598c352942309ab41d683060d5a7e67687e319795a2e45b88b9118642ccb4b882310ee1bc485188d318c51bc63788c36ad0f52fc6c395dd1b395a0e0868753026604c4b3693ed27d65a0601d80a8acff11bc4eb432b91ee42cc23f96d32cc252bc4e882f503161e9c195828b07f2122c300899f2cbe183430592c30bfa5eec2e3564b918621dc45c8823116e23dc8598433194b09fc4e8964b186e329460d5675821a5a828dbc4331fde1076496841d236d59b6086955eacd316442df5455821a5152aaec10d0ea6557419d82cb0eed599645b88b92166208c89e94bf1aed557608687532ab9595699894bf1acd569639d95a4aca70434575564f8c7252ea919c61d0caa48cc08687532abd592e99894bf1ad1382e9988e0aac8704343a993ed2ab958d609881332c6300ec07454c7902e1ce280ec62f2a16531a3eac7d5203952ce82294be8fbf37f43ef8e009393132423c822d045603b40c585472966272453f519b8a2e466ab15c8b9104652fc5ab55fd9cd657f46d55623a3e644f2b09d5f52c1b1e644828774ac0f208c65a560581260b6aafed675227957be23d972cabbf032c0648bfaabb324148e055d39292476aae1cfbd1d7556de30f8c44ab5f032cbe050b7899216fa59dd0b7167556a691988110b92255aa6cd013064a3f5aa5ec6470b7e52f426a85590c012526b7f85210c5a590426a84d70492252285bcbd1216e32828e6cc29297e35e28a2c5c926da5dfc8ba847d239916fe47b90b30c8e16fcb3094af0c2a4512a63d4d9298d568664194bf179954961fc9524aa47422c1948f7290235e244084eef83a23bba9bcc415228d) (ReplayFast.packedGroup 6 0x3a246178a230cae44cc6bf88b91b9a208c24181092b8e0bb49988337038e383a531c61d00020a845318e8d0ba6195445b88b9197e06dc859882328763ddc37880ed15d63922531c0010542102430e8d170ba6291c5318cbb0caa288c89988b718fa322447b810d26522bac6514d17854218745318e89196e288ca5d91331afe22dc6e690b3222644f47204a919522315264dd0ed285630dc06989372b8d08de8c48e46843f120411b82310c16087a600d0fb180123ce084962f2b8d087e2e285f5036623cc864812b007a087a112d42b044931ee01e8134844b465c9de4167a96208940b38b6d07d228e49ba4b6d820e022c0974409881243ec0008e8b1d32187446944099d320004204974516da4d2430e8e8b2832195445b88f72652391c61bd0ed01a64ef423386310902171447983e912de4b5c3958d1a96db187400081b716b33a2c469ca4719791cce08388d2881330d4204800116b21874a0c97450caa22e441193310212120c51882ed21fa3854399845d2a0e1a4a5acc4090c3a000415097450caa22dc45c90b310464cc45ac8cbf1d1a1bc470b95e30326546421a950319352d66411861d1d16245c5238ca31932433cbdb4a91a97e368a536ca4726522efa531cc37185e2f04523c47d2bc506de65f8dd5036e3a32204cc350c3a000420494192e8a195445c8823266219345188dd31d32385439a847b2cbe282c2fb873b0216548a4d6d329195d102630e84091d1653f445b90b30fcb203465e448d8d1e2082204cced1c023b5c0dbc4792bc500060008ba1000212640db4307a3a60b6a0dbca63081204742468001135a102408e81b7060e18c423390ed296a243417980b70f664cd2204c3070d0e12340db8001060e10245238ebb0fca26b422882ed01ba38941b290d71a69291e000848d081206dc1838b01135b364c22987e599a2395431c846f1e5d10260db83070c9a10240db8001060e156475f8d93091a06dc00083070c9a3344523886f293238941ab8a271a6912360008e78836f00046228001093200040db848d060e0e2c87d811d15220d7463f448d836e0474000830715ce35ec246800109311236615861f27ea208c45c90fb16b232ca1c5c4550c3e18e4237838b0caa24fc77782b884b34cc470641b7800212640db41d18fca39e20dbc307000206dc5368109293a19242468c7a836f29b432681b700021fa4668825916da450461f94c316b23ddc4618e3d183e21dc0e8867e84b306dc32687e9060e000468b825910de22dc5ac861f187e30ac8a089ac84b30c1c32681b70fd2345c23f847d0c6e42cc47b822d045652bc3ec80ed03161e9c39d96a904b20bccb1a4d1788fe0bb4858825896b318e45ac865498f756dc31b8c7b0caa1724a618c451cf2154c316941508e2039486c8617231e389263dc8c310ee22e44118a31188a505433f4075821a1d4c2a3923f00ea0cea5accc45071639e2536c0011d7d255662293311c491236241810901d606ec0da949d05da0dc4246846522022552532c26105c1298e87d830680030c1c87d800094bb2fec5328d7685eb0dc4249400180020bd459c48d3811604ca17ac001176e0bd43f18001171d2046205969716a10bd617a8ba88da35884b78458996ae52fc595454f82ae052c3f942f580020bd408e854f172229ac1ae8b588a9f000417a811d060e11f431c861d0cae44d439d854f0b122d5c5c7845306ba53fc531458988fe3b822a7c8b91046153ca5f8a5706ba2c722a7ca5d162a36bc5a942f580022edc31c861d0c9a06dc17a8307116e19543a986d12cda20420dbc307036e5a0c08686470ea64e4c9d981330262148404980e8836f4d542498735008a04343a993eb29bd0006000969f036d00060db818d0002234c0db811d0a9e264c1ae8e988a9f0c1c00081b711a629b408e89930c721f7430e87e308fa153c8a097651d063c1c2c4818b032230d47238d210e325a8a2a7c307000206dc4698a6d0fba04742a78467272e43b4690942b277a1cac486818513162fc63a896388a9f06dc3f1854e94db04744c98a15942a0d646a44a158fc60d6469649939b561f8c6c248d3836e0004a3348af8f82405217ac8f7295e1e9c9d7873b216651ac0769661031616fcae99400836f2ea430e82f5000204740db87b19526100665e835d190906de00088b7216618e489e81b7023a0c1c318846721da50ac9de94b5121a02d405b84010f6239ac3d9c47f22e51ec68c88184880322dc85988f7295e1e9c9d7873b2cc2062c318811d1a420c1c32687b10bc210044a292808f630474876890d277a50ac233901d03091006a5e91db0b7d06de30e81b705eb52ec31c87b0836f000408e88b9104606dc53697b72aca2f3a0dbc8c310ee22e441188b72166000408e830705ea428c4698c63036e528217ac0011172208c08e8a3084b34c248db41b7916e23dc9d7873b295e1e9c8599661031651ac07690e1051611fc30e864d2d165b4cb2582f507f2122c30097ef2cbe183430592c30b8e17f427e8772800306dc0c68259036e0004b4f83070c721ecc3f187dd0c3a119c9cb872b0ca64db42008f028f670c1c31c87dd0c3a119c9cb872b0ca61774bb28e6d0803262c195c751238109660db818d036e5a7c45b90b3060e18e489e82590fc61f74b218e6a84b322dc8598639227a391c3ee9643060d))) (q (ReplayFast.packedGroup 6 0x187408f9133069636e439a8dd717cd0c1620181b70c3a0e2c18285d328ae1eb41938ae10c3a174ca2b87a715720d141ab8acb1e9a2aa2193c1b70c3a0c142e9847114161ceca2b87ad148e0e2c2018327138628cc1a283570c62370c6578d2309060424a8d942112dd28ce30e85d328ae27f63d68d769387100c0db838b060a0c9c30e85d3294e230c43b94570f4e291c4e1834508a60d7c4b88357081627f46fe8f4d1a8927f64fe847f1ece44924fecc371925270e1c583050c3a291cb9b8c84864f18742e994a71172208ca2b87ad064e270ca5f8c2693871874a5388c310ee297221dc44b088a0efa193c61d0ba6529c45c882328ae1e9c1938345297e0d5c5f38f4d18150c9e30e85d3294e230c43b8bfb064e107c33f432788c218742e994a71172208c5fd8cff087642942118a631b350c161c58403036e000458383051386117c23886370c3a19344fe886f10ea42cc47b886d0fb2529c39d8e5f259244f41938cde93fb27f46d149c3938621c44118a909387270c4fec453210625c24e1cd7113d62fda182c403036e000418281b70002368c204c35f1da50c16182845f0c3a1934204887510da529c964817b29d6597c3d08ca488130c141bf864d0a6610246d1845312e2102c8ca92c8881311c430e945714161e9c39d8df31ece11fc19d8a4929f50c16238861d0a66270c437887110ea23dc411886d207a0c14a5387a70812107c62a94b90d81270e4e18df318aa19fc20f81df08124b1c3d38ce293871874a2b94a70f4e22e441183051e9a270c5fb835717c1270e33f94bf083e33e2299c3451b4510267a68d3a8717100c0db861d000228cc1c585d328ae1eb4204934915c1102630e838b0ba6529c45c94570f5a291c29989c308122a324e1c61d0ba6515c3d694a7117214cc41188b711ee11c4505873b148e270c4fe83651b860bb44bd8a6d18d61154a76821493fb32b44fe8dc0938718742e994570f5a529c45c8533116e23dc4e18ba88a675464613843b1cb10e2e5838aa1269214cc31b861d16b252ecb0d9133116e1cec70990b313fa0e2c8378bc887170e2c33f84151951384e6de89eb18092d6672e89eb18a52a8632695190e6a420c9648fc328523152519c403036e18740008a330ba6291ca5388b711ee2d6470990cf1c8a4d248dd8aa106960d945644e4599d2270c6494e138c3a28cc2e994a7117222dc47b8db9138619343f49141219e302c21d8dec9b7318742e994a711722ea632687e918be450421d8eca96b318745238b59219e4d245498acb23760d2c5544b59aa3218742e994a71172208c5ac8b032bba2a0a5acc7352a3218742e994a71172515c3d38b59219e2ea45f3843b1a712ea61a5841f1f86302a519cb070c3a2ea4519837f08ba258c6f94a338c6e36e451988fe9b73270c7694ba98c9a546439a92c928ae1e9c86794290c9a4b245ac8d3b0696107c7e18c0496b3096c21195772016526c06d913f25b128ce43694ba91a74bb49024525817e14948844403836e100c51488c310ee5264000811f135618745e187ad1c1228a44618877293222e441195650c3a000408f89ab2ad230646008c9e880706dc00088d314662b4c201861d0ba6515c3d6847114161cec30e8e371c1244cc1af83651b6a359cb6f8d18880718742e994570f5a291c30e94a71172208c7048c9f0806359cb2a83451832087c6da4403993e1204a5388b91046515c3d384650e6a4d2460c84551f8608542059007017e100a519ce2f11a7187431b948729310c9eb9b810b24a64614a8941678c5e03742318166836f3a6400081b71356174c32688d3064e1fa48a08a32864f234c5ac8001036e26ac2e9861d0c9a1fa451488b9104657cc55e88230c3a291c5d483269a2f0dfc211956b126e467a469c001036e26ac68b8b5911a6560c51488b711ee4ca47238d879b0a0d64af68d2c91a7187400088d29ab3465cb5c81849a5f21040c2411585da120423190db01ae0f8c2268337022a40e25acc001036e26ac51488b711ee4ca45ac8e470002187460088d29a2f06dc5784c0189021c9a5d4c61d2b7630025accba9000206dc4d5861d2832174c32686551172208c578927d2a323cc2469c8d313551c9e318942b0e4e4ef256fd32b19b52af69f1920b277926263d69380909f4ca45704495a6563cc2204d0fb081110ee44c88230ba618742a881531312509c292856a886b1e847f0440995be44cc55e440386320c5c22582ef04ba24dc20143059aa252fc60241c7ab5e3d1a0dbc409038e125474b81b721f637549a483491b0d06de0008409038e1254a0c8e8d0ba6187474b86511176207445c884f116e42cc0db8cbf2bc63ddca1d843b086a392407689811b0e1c840c985d321da4ef405f8149060a2d640f2835b0496102c03b93df1a5d2d662e996b2892b071c204861d000218dc5ac8d591b7212542e98651116e23dc4e193291a2d125691386370c3a19344e188ff10da0d243288d7f2e7e12526dcce691d124ca43d689df032a23f470987fd265643447404d598c6e18746ac85d3148e194465195cf116d356665b96511c812d6600097370c3a2d6210fc109043d346e3d6911c92bf257cbb14a6382921e849b841c79d32071c53184090ba618d430e8655116e23dc99497371c8a270c68bd0fb1b71071e0008e8d14c6102430e80010c6e) (q (ReplayFast.packedGroup 6 0x395ca8c87a11b2a3f8421183571a6d10d645c8823214a052422a88c310ee5624aee8fc30816255472a84351d5d1f5608784988deb043c73c43d785e6008a12cc25918550c160008eb5021f043c1eb83050de9181e0ca90d0860b043c3ee88d1272e1c74318933d0faa0f5c3f180011dae264c2e9970f0c6a1f8c30e8653116e22e4450888d068a14bc70085170c0e192ca5487530236062c182854c91a3043c1eb87e30fba18740008c631dae18d42e988d08a7b010c29e4aa19e9e3b32468c6532aa622e471d88232282577476647d58002043c1eb87e30c3a3b5cab48cec87af0f5c0c6810e8bbb13442178f988b5706540c98ca287af2a8408780010b56177474c89931d165d143ee93970e3a4f8c318861d0c9a18dc3ea94690196194c45b88b910ba223429785170c96185c8a483d72282157c00c8013121a51321ebce1507ae391c6c395808fab43b4a15891701a6391c49b95c7186d177674c8001021e1f742d593e30f1a4e5c398861d0c9a5a7cba28e8b032611f440688d1105e39b444c8aab0bee17747418799227224143ea4aaba72e1cac3988aab27c516ae74c80011542187431b8e8b0ba616aa55bd1f314612aae3cb95d904912a86000810f1d161f7499e862d2a8e1e3439a9397186a3a0c0a99030952318d4a8f4a6d86a62c2a531cab728b5297621195da949332441af8c7694670d4c5fc4981868a321237ec0450df922ee1b08d848bbb3854b7e8e8282f70dfc0bd94eb232a108c85a4403832a064c546438b8c9a3042182c4bd0b4906de0008e8a82cf0bcc3d9410f836e0c140b3810f06ba36aa193c3451c01045668683451a01043e0db81670002047c4d583630c3a55a41938305022a3d941c5840308c60bb424195071f560da46a3941d04b642bcaa58737021e3a1a201c11f1356174c32681c51962065499585f71f410e2e1769491118621dc45c88590c3a55a4a3083690716120cb7783751c7618c42288a191cd24d54b4a94e68717498c4c68ca0822b06dc0b38001023e26ac1b1861d2ad20c9c182838b08065b441b481151a8d100e63a96df06d21d4c675438b864e06dc0b38001023e26aca4883631172226430e9569060a0e2c20191bb1a91100e23184030ab22b7a1c5c1b7060a00040b3811f13561874ab49491118621dc1c58c01064d0e2e65093271319059e1938305036e1874000816707163b5c31a85d30caa22dc46190b310ee2b042ee90fb190e57c465845dd899a184c20a85dc8c2735e41a28dc48bbb18d42e986551176207449f84531af20654b08438ba6922c3a0b3c327060a06dc30e800102ce177422f838b1dae18d42e98655116e42cc5608613152a2aeca7082f31a2e0d5c555461399da0424a5285c52b8e182c30981b3171625ba1c5c1670c3a3b5c31a85d30caa22dc8598ac1071626044cacabb068a2b324c0c5c5126318c42fad0ed01a625ba2eec001036e0c1419381670c3a3b5c31a85d30caa22dc8598ac1161e177467681092b8e17d40d996f08bbb5cdc1c5cc87068a32520b3c61d08c6059c31a85d30caa22dc45c90b311322b041c59349152a4cac582855915560d2c1b28acd1f562c322acc37f0846096c1dd96192699100e64a834b18e90e2e0b3861d0c6a174c32a88b721662b041c5847f05da4d2454a96ef070a04545868365155650740879464822b1cd408a438b82ce187431a85d30caa230c43b934915aa26544c64167960e0e2c20181671c62125469e834b06ca37d42ac8ed4892b0374211825b21ae250c177895d01120a149b944039fa61fac084898087175cdc1504167931a21d443684510836187449f89310bba3b0c0b38ea0864f0c140db861d0002100c08f89ab292222e4411956506c62fa424a838b064e28cc60683692796318224ac35d17f90e2e08f89ab292222e441195650c3a55a45e885d30c6a43ec60684950715100e182840318c5270e5f896a312b224da201c305036e00042018ed70c3a18d42e986551172208c18294bf1b55100e30e8403064e3b5c31a85d30caa22dc46190b310ba21dc5608a3313862a145e88c0d18520bb42418109082a11ac0ca83372d2209cc9d049c38caa22e4411845d08aa0854a8180bf138611a423584cd24c62b8c72d82ed0212597ca838c329387115432a88c310ee270a519c6350ba628cc22a8c6294671954461887708da270e24484151cd50c9ea3083270c6a174c32a88b91046270c2358e0b1851270e32a88c310ee263449f845518350c9e670832688071874201837f1dae18d42e98655116e22e48598823158212544e18bd1298a30324e1c37f0c9a1154a8189c3298a00846f749c3a19e325224ac46d0696318c32a88b910460dfc22e8455214a24fc0a4840b0776096c6a444038716187420186350ba6195445c882314660e2c30e86350ba6195445c8823092a22dc8598ac10c9a2cec084946516960d94acc89c294672b545068a84938738e45068c60892b36dc5068c0c8807187458383271bea1fac0848aea8717187423683270c6a174c85343279c62039462b43058002100c1828327023e26ac2e9864d09290c9e0db8305145222e4411956506ba2fec0db8305023e28a445c88232aca00044d5861d17861eb461381b7060a047c51488b91046559400089ab0c3a55a4201837f064e2f3ca628c0a864f28a445c88232aca) (ReplayFast.packedGroup 6 0xbee229815105f5293623f8a4c8093119c3189399009124969ea82ef1a6d08ae1cd843d045634f405d89251bf238d476e848d258e1ecc1a58149017e32c46a04a05820e04ba501d4c905e21e6450249258e6a1f74aa387750e9e1d2c1fc8e348adf37140488db8873b584caa3422b887a0e6c115839d1a7a551c3c6933d0c5a39948788ec6873b0e3411596b7017610f49a4839b073a37e46728e3114050e763ee8dbf08a2119439a822718b645bc64380bf10de21c418b83191046216412582e32d260e741e88e64873b399c764839d0c5a1e34a73422b873610f405d8d3d124a4cf430590c119ca4cf431695470f1a183439a8edd1c1618fc2378625071a026c21396b121be31d47638ea3258e127441088252166226c115856f031617242e694e91da1249605d839b087a34f46e087dd08ca1cd476e89251c1737e4501c34b1a81249623784510136109c4928df9091a1ecc96380bf071e0c6409782e301da5bca492c46f044e45bc64380bf10de280c18c485b88960e0c743443d9b4a02ec6fa8e45087a5c2405d8e0b297e20848598edd28d603b41ab97391a8110f66d2838d2d6e38e476e90fb19ca11c4228838d297e2084412885b1cca0ddc49282fb10ce3b440a48c751cae10f271cce6f1c720d5c5f14e6f98b618c4233822121da53045c34e45817637d476e8da51c8a00b467294bf06ae20846a090b3084e5a9a72bc78d0c5a5b22722cc5b1c7318c4233822121da2e1c0438105026537d66fa8df89c63026c4914e1381fa026c69b8200947f026c2138a3e9c17316c9ec8e349beb0d146d2439b87363ae2479c2ed11e52196083802282570bb486d83132d3204aa1cdc39b1d210016432800487373b741cd8ed919c632a46fa96532a8537d687d831f2692047c62d884719c9375e08690d29b8b523cae584490342069c495837126e93706b9d8ce49a1b0ddc2069716947b1fa4686439b9dba02ec67c8ce32e123b6423293490fd2316c51e839a99c7338c76c4db9ab96042c0d081a71b6f0dc40954cf994223b62423c4550fc211c433f887128a2211a671c35f1b49233e3d988cf258d28461a98df8908f18fc22a862508e219fc14889ed21b221bc067813921661fcc11647ff8f46338a1cdc6250fc20e6c22a847108160a4442380bf058651ca1cdc10d1a8e0c7c08f839b19f25adc223825b278e338c1dd80191a6d0e6e31f84550c4a11c41488f6d21b2233c4f642fb8c4a03441a1882510b61ffc206837705f60e6a501c44b1421196e214865a91e7571c0168483021206840d388f306e2280a6a3c27f065e51942138d469b0f021c0114d79ae2635026a3c10501fe589c0114ce385da338a3abc09d0bd213248b187569a7b4d2462d4d3782c205c40114d178c62432c9ca8d0da72e4c049f14cf985da5adcaa1954b19c74f1cac64ce1884e5a8a658c25b085253ba654c36506a6341a652c2ef26e9328e2f4964c99230f043e094d0990f50f4244846d191d31d671a815b1d8d090611f824110cd31ae3d68b80986f1d0c24e9066986713248c6963686fb0df40024c2bab96042cb059241233248da614c371255e04d260bd1a3234a496422481bb036a563a608d5470e6a57d41d487990f02112499086f90ef12fde32495969753041c9f24b139626106458c4b3f967e104c88b4b3f967e10645b34b9788262e025c5c4452ce12e0ea5f882108e21b14a5c492586ee24925bbc4610f9e1f443cf87990d2618043bb86df067502ee5d8938d01751246314849096b303b4ad34b4b8d1e21ba59dd4e5270d0e8686a83a0817702ec5d8479586fe0f0a05dc0bb17661e545c74b33881a24623d9c62522291e561af8b568eaf4564ae240bb81762eca2c3c10b026102ee3ca8bb3171e161c5d9935717424ed43ab80bb25ce18a459987b30e6e1f04086873315d604c43dc93b306e20e2448547b385da11943e983152d0a1af43d98799021a242c9d94b33813e47d258fc4650fa6597cb42431ba5da0c6a55ec3a92d092a4623287370d5e1f4a05dc0bb0f292556831908709da3c923cac795171d02ee05d8757971e161e1b48a688177119417694b70fba4c8c901810d15d604cc09880bf01b603542c390ab0eae2554385870505aa02ea4aad52728f62664034802324e22e9a3abc75712aa151a2c3cb83163e2e5c5998a910c4a161c88a4aab88661ecc2184a9197062c7c5cb8b33142e2dda523c2ed08fe484a4aac6eb0675234628a86dd0a1921d68038b8e87970f2c7d4479586a62d8a37ad465283a1d3221ad4b107d24d7401143058d4e1e5212cc90d2cc6070a0e8c8d1060a174c087843504b20744000864d0fd22af212cc7e3247107461828435021e000432681d10fd209648a08c3f152222e44118e79188a57747574259ab6e2a444aa88a704b1156631687a12cd510d60878ebf0ab2502c21a810f0932000475a86f526563894a4c887510da52424c4cc1727791f569948195131115663ea810f1d7e10d4233810f0dea2aac18285d3148e2a44a2b88b90f4e1eb444c8cd11caa05ec757821f15fe0d8c69a8f4d0ab22c366f28adf868a364a10fd349043e30da555c6f5021e00044aaceb51522230c43b94991c4923460878ebe886b043cadb810f0932043c6228001021e1bd422a8eb50ba62a4445c88c3104621dc85293312b12052421a8e271cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aec7cc43cb820a03ac86783ca91a7004c946449591a632a46fb834b1a7d0f2e08280eb092a57d41e587198e6a5834aa3466d8e6a29743c043cb8456073424a82fb020a45040758f110796441c38c88d319ce275c3364a1199ce275c86c8ec891a7373c747834f1a511c666188a1118b10f2e8a095f506fe119417c829904b6108c7e7928f1fde0ef43cc92871ffa51e441b90bb07961124990828724961b6c16c43cb8532119418a831323ee036c3618287227e0f2c7ef44958456073407581050fd212543ee8c8b14ba152e115810501d654640e691070e6a1c6462d80bf0a96234c18b4a5d85e21124a8c87352aee096c21180db201654a489f83f9050e2972645c22b020a03aca8c873508ca1e0418c80bf0e31214e65c8bcb19aa339c4eb4719839a441c62d854b1d22339c8b744958e6a037448884952a8a4eb2336cca91d89152e73a8c8b1b890e8631f89648497001c0bf41058742152c73a82fb1862189470882fb186208ac0e680eb2d5e04149aa82f504965544721454b81d60e84176831f0456073417c811f1c661d6c39a8b0109260bd4b5780bf085e5ad464d8feb0c5a1c6499e82990fba0dbc429854b0cda45bc62d4e338742041611581cd020a1fa4788921a820b03ac11581cd08ca2bac07f81050fd23c448db8a4706e242540114b4b821a242c19d431ba23e0c6a1d0ce911c6a08ac20d83a1039a03ac2178e3326922d2c3ee933d0c5a3a5a5a5cea11c6603ac31694e70f3a270c11583a11b7e4d2439a8b4b1d12042c4b389050ee637d636e8546969708ac07583a11b7e38cc9a48df516963b72750c3a104560734217841b01d64d2464d4e97993608aa72bd53f259138cea98822b05f60e846df8e3306a637d267cc7370f3a0fca1d0ccf9074203ac39a846519ca06e6240810b1cae06e40d98371062e0c64097803f14713a26666839b17950e867488cf91dba0e846fc8e35169708ac0e680eb0e6a0d2c5a587dd267a1de462d8d410c5a05443818e96969711bc5a5898c874311bc11581cd2d5e03ac39a80dd12224eb49cb831702921e343ee824b1c6a11441d0898c9beb37d46f04e339d6e38cc1cd8c589beb301c1cd8db299f333e47484dc593ae3ab264dc1cd030637d47be972318290e6e31280e4845703ac1cd8735193608aa671c087113717a49b2422b84563a423a7c89b14710e7639a839c8e971cd43d18371020e135c9f592370e961d3c4cf422b81d602ec115856f19c908c618b831904ca1124177892b046a08c430881031a6e5532501c7350f02026c2148a03267d326e9aa8493008a01d258fcc2522de394a17acaeb020a291c17a43ad8e6a18b44e194e70f3a0eb2502c703263a143a4e1c62d0f2e539a1d6c967120a0eb24bfcca50046226e0438a048e3318b458f460781365a62095c10d025510f6a0787a30ce90e7e495860d0c1608d41198447020619d44bf8146845708ac75c42fba69203aa10fcc5b13ae3b1a0f1c091125503ae6d28e91073e0bec6718453043e450421e81cd1dba226ca9c8ec70e32316c6e2835702a6208441283451a82228440e8df90212120c30380eb0316451c0f185c92b2601dc381812f27ba1de2303ce652cee3b4431d86068e33450476381cd12b61ee4b3b8ed10bee1c642e7905891373b7421e821f073e0bec2308ce31936538475c8c5b297e0344a0d88251136208417d91411d8e054c31281cd08c2338c76885f70c7615442e793e1109a1e3428b87cd0c964e4c9498f5481fb0dfca0881a90b8a109407e8d371d11087e3ee839f1d42073410f8edd08e2270ca9c8eb92972316a4e1c39f1d423b742388ce3039a087c3ee82fb08c20dfc24094e1068a37e408491f105e63ae462d94b90816270c883421f85f6338c10f83b31c153a861cf80bb2e765cf47054b77a4822dda1cfc39f1d213a26100809b2cb10e7e78182fb01763a247508edd1cca3bbc3ee9141073d3bbe2298eee9d433a2405d8fa91dba18c417d8ce31bf23a845bb495d92ba4ef25bbc10d16ed3ea617d8461063e3b742428ea127c64e5c9de90ed29064a52750c4530fba3bba744c3451f523b746fc8e891d413ea61a282fb19c637e47b38f778ea659127b6c0ff2841058e1c2816326b53cc62f189569e0f580c33f42fb9d220bec781c1cd08793b0e23f809b084e09fca1b90272ae61bfc349443d887a3ae2743c48d2d250e7e62d8dc5104242cc76142fb9b4a38d4748839f1d0e2ec4732846b18b60bec75c485988ae21649d187f49d8756446724df58306312c7be439f9b4a0e7c7508e90873f38d46718e87085e3b0c6fa8bb1073e3c0c3ee93e3272e1e743cb872b048e1be49ed4f0388ae3b0c781439f9e0e1f749f1878d1dba3a446728ec71cca0554ac89689073d3c1e22b8f039dba3a44777cce513ea3992761c95b1c153a1e7438e909a0f0d5c1a28d069d0f3a1c6d28ea186ae3502526c47d14993a5eac985fd03063e02744c4711b4a316c6728eb90c7e52fc4108a4da16623dca35966101da062c9f6957914993a1e67196751be939beac9900c9caf042c1184df59bea3a42722c09d0bde082a71cd00924fd38c604d90c49c173b743dc9677202d3716a4a94bf1d59370605f813099c7338c7484db985fa219a468c8d1049135e609c81590fe534f604d93d089171e642454c87829a486263acd791c69) (q (ReplayFast.packedGroup 6 0x148e08e97471595030622d83430182084c0178c8681871f3405c87df0a46324c06188639be6172c6f6899d1bca233c6e140c38172148c6498dfd0f9a4f6431c87df039a374c2378c030caa5d449b388b9104637cc0ce89c71bca302c96387b30186293c017844f06ca218c21048cf8c3a2612291c0b919261f7c3e68a1f119e374c6328ded1c02175c6ec97730a46586a467c7cd0fbe28bc9ec811f0c72287c63286551172208c45b90b3138e374c6f28c0b2ea2233c8514a2f823a298a4c8c02f0fe526160ce93688b472fac1af8c08817302e42d18dd2926f3be434648a7914e504a2d1c5a301723852450c2af254a2e723edd14102ea117421494d28eff22e44f447478ba62e3a2e2d2b91dd9168e05c89370b46171474c4335866a1dca333ce8b0ba239b22e2c5c52e7a26122d1c9370172168c6c889908b472bc474c89910c3e18dc23d8a2f023a55d43338a330fba551ca8c89ff0f1a1264741975f0aa255646a588b71172053447b88a1109a208c44c87db2912168c28d8519087215a43a3805f086e1dfc87f46678f4e199c11b4a338c3e4474a8c975e945f28bc1a38992945f264431b94051b0928462e58c4e93234f6461a49858f7208dc80b497b8f5a2b8249bc0b910a707445c7471983a255b221ec7ad178502e605c8db50e3210f405c810b2b965ce40d081a71aaa0d141a58cf083c7523c22495cb29264dd40f1443d8e4a02e605c8719087a1f342e2868d9be6370c48b8e00887b0ecc000843d0356214c04881710b923804605868d0401240ea5f8b5491ab024c09a45c589020dfca088425035252142e28e128d1b102c7e1466d868a28ca1cfc1b324e102e638c80b9031a193405c868c846307441a98bb481fb5cf476940b981fa118439a849501721f743f1933d0cda08c406a839e817303f405c866d0373280c1a58d48817315bca8c9349187e1cd423081d100022eb4ba180b90f5a06e45c040fd91a6394423080fd068a35dc48b973d1b45234e0e888a5868a2d5a429c43d02e210f40d5809104051c6638c8db50e32193c38c8acb0e32214a42fd4032ac9214e7008de5145222e4411956518164f643e6c1d116c51e062e58dec8ee31f8c71d47198e320d44569472583a22dca38cc64d06a251a41a887191ed229b408e95192ec24f6439a89ab0c6a29f4230846d0e4a11541a5893f081626148c1825b15511c969ec8a828e330d44387c1d114d119c66cd85d71b1519b60e88bb68bff0744595454b8f5a4ca44529488895b1eb48a94473960a4ca456d43dd8c7e06743d683dc87970ddc23996f910bd0c360d196b885f721940964239843e3c8a115c00b000e072a10fca2f12a90416792977b09ca3c72081c073038503ae04a808b004501d60758465020a01d408182ed12f6042424184b12a0e240c19b954b01b60dc4372828100e247dc86e8abd0959061ea4095ca82070f2c07580752692041411581cd08ca441c0c3914105f61cd4aa3933d075218343058495020610c4186821f0472112418c80d50d02051c3384239adde08e41778680843f087c7324239828e19d411c430da5e644fcbae831482071254a7082ef061a040a24ac0db29e1040e17784810c16183449b954d020608e2186c48125e60c5c06d89370bfd0bee1e58494843f07343dc96790bee0bec82c4187845603ac9a487dd0796073488381050fd25464387821f00ea041411581cd01d611941bf848129c254b4177854b07f2061c132830d126e4b6437483fe830f041403a848101d611941bf952d045607342a583f90f3e1e64a7082ef2a321cd49a4831701b624dc2ff866d251e53ec0c388ed24be1dca387cdcf180e37ec6f4847113ad19b636f87248bff0dfc1da818125b2234c1ff454b88ca5384177848106fe546439a934929ce1834305854b04ca24dc11c81032a9a0ec414783fe8a970c5c99780db0bfd0f2e07581050796304408283cb228203ac03a934904560734788866d2a72152c10fcf01043d19b612d846506fe1204a7084232a5a4d341fc82871ef6492c92f82d8879703ac082825b00ea08ac0e683cb0fd21cd43c0957729360bbc06d8bf71c1517fe89f8234843f087c748454b9b9e301c6f48dbf13ad0f2e9a4866d0fd10bee0e68e5680eb0f2c11581cd2a7203ac08282fb00ea1c3c1e582ed0a9608ac0e691410bfe3c44ac3470fabea1cd490e95468bff0bb49e590d71e2202fc4298b1f14225bec7488c5b0bfe1154797454b81ba18c49f190d7132101d608282fb01d61fa439a935504ca01d217dc22b039a0f2c3878b45020a03ac21882fb2bea3fbc38c8f1085f71c3c3ee82fb0a961fa2387cce5045603ac08283cb0e1e4d248a095f504b6119446a87d10f9a55dc18a86190f3202fc178824714221be43b88a3518612846b7d81cd2a723c44748829118b52356075870f0e6a3c4480c470f879608ac0e6953901d6041412d8299071a047c3ee82fb17961fa439a95190f0255dc17880bf163e064452e870f265e0fe437c8c310e4b1b943b9470f8e6a1d6c0e6953905f20524b1692bb29ce3e947d18f970c321a9c129883b11aa215439283730e1e28448e18c5c9797096c2328cb917963334655951513d6275c8b7887119aa02fc41187a121ae4b1c225959e963f390ca8a8b1e986303ac082825b0456073416d809f0bfa39ba52ec46529a6) (ReplayFast.packedGroup 6 0x3fba090d05702424ddc45c88230581069e50f81752cbe1e8410083c104564e9a07dc085071619341bf938b08c226740b38d371fc21e6410081b10be6137407d412195462f7ca048cf681f70dfc1c5938b02ce34dcb1d80252c2a11fc18f81cd0c9a03ec361828b0fd23bfc7f788b11fbd02162e490fb0716069c9ec82b5031602148a08eff1fde039c61f97531ea20ae4114847d08ea048457142b5871643ec2e481a727b208040ba8171010a3bfc7f78c3f2ea618e432a88b910460ad4160c5e919fd0ad616082b5204a4ae47e749c986ba2a0a0d3c64d07160dfc9c58461133a059c69b82011fc24a3cb0a81b10f324aa42f9847f2cb603ea0d0cfc7173a01c40e5920100164b02016d5c7034e068401681090906024404d83d6906717442e58e9c8bd32f9ca098aa8813317a404c82068de31bc473d451d8c3627a42a8922e879f26ac326975f0b964a6c1ae8d9a871714741c6874f219e14741c6874f0fbe07444e4864d00020e2c58095190bee5d0c1e747df871a1d3c28e90cf0a3a55d40e88ab08b43405c7cf85a11ffd147628e86c183a2234c5c7451d800228cc360883303a227241c6874f171e14740bd8b3917422edc5c18b2a8a3b07444198001171e27249958ab10fbe2e6c28e8bae94672994419817b146529964e488332656299252ecb79163652fc5a8451d964a2d5428e8b7a906707445db838b03a20e343a789c900025d0c5c78a33261611c459c88331ece282c88e94492d5a0ae2419c0011066187488e8a5d175928ce00089c90542074459086551172208c51943cf838a1ee45588fa1202e2ebc5bd83cf15b52e666138c63144e2f9a597c61f186920ce0e880011066193a46dc63511b50e2e000838a96232ac45d64a6583a22c8400082a10caa074445b88b9216623dc4118a651206297441994db295e4732481c0010c9e240c5924a65966a2c44a5f8b2e932f0b7c1408a6505be008c93c925d050647c44cb855d2a492d162e98ab0966f17145ce48ab91563f5a453c8a72ab12c8630f861d16412c7eb4688b8857f0aec15f8fe8960b13bc7fa4af786ba33f256fc03f2f2d29960498a6495b72c947e18b889563164c3dc901714bb31ac5db4a338b122e821ebc3d72ac50ace159900e945f116c30f82128df71bec3808246945b18c445983f2942f0984b33894283c30bb422e81e093930e3487d874e91ff172c5cc48dba9762e823a7c1d110a61d3c469c7e3176d1d3e42981d10e9e043c2ec80b91672236ca8c88d291b7164cba1846d174e2edc30d897690672de4ace8ba28e9f043c2c9838b8c9a06343f4914107151d2641188b915ed12562eb8ea6884302446c3410f892a26ac21085d90e921d3c087853314060d2c69d410f821e2eb23a7c4951d151d2624a8eb48c9f07445cd44958842176446d84950fba0e741a28992892b1d2446d85d90002108424a864f0f461184419874f2ae920ce50f861d10023da450b85c910660d14338483388c211e431c809d010a272441988ff068a27646d54a17869618e430e8655068a22e44118479289203b44bb8bfd1a0234f43d949918c72195445b868f26a5125646d85d9092a10824b2ceaf0bae3a6a24ac0010f46259424a8ade92ff11e44bb83451b2925961a883451561236e3a480010842236c50f864f12ca1f741ce49659bba18e45188e991042208c4b288b92ed6194a46dc001143e17643a484210c9e377400087a308c2200474c8af1091e208c3a78a30919f02145164863817e398c736474b8fc633b23a4c0b90bb210843a4800110c61e8c4c084958e6a12543a5897e8e9f1cd43a584950e9e0c62431c11d1301134e26986f70a25205676685d71d51203e30f861b178d1f7e0e88b36884306342108ed30bb210841a98e8a8eaf42cc11690a301da062c65147079172208c6e091148d4304042a244218fbe176421086a1101e205443185c90002287c76583450bae36a475384c9013a144c28686b10976011c0258cb10eae3c5c383486388f2000450f8c3f12ee3b7a40ac3530bb1203e74a85d90d42000450f8dad2b551f7e05c85d90e921e061a98ce88e9302e465e46a18c9e4f6435081d106a62eaa350d3d903a22e22327d3d900010d261a48353068a320a1a4ccbb069231f2210ca2f1355001622a861f08de18e4a5d88b71172230cbb990b3104621dc1b290a329b61ecc24480590332108405780cf000917660588db48183016406045238c3e11bc31c88b7117242cc41190a3045a42946bc91148a3b034450b40c381da328a058c7cd0172030c0588c930a3a218c3ee91410f0237ca28ecdd30c9e287c31c85c91bda38042eb8dd90a464f6404e8c0b0a3a370c21281b1040e0524852856992ca208228ed3d91816027408f8ded0c3638044e39327078e065c4378fd90a3a104c6ab8a031a15065e31c90b32cba428c116829121b2065c4c8451d9fb20d5c2058d0b0e0643e2058c0c301721f7c64980b1018b193c6e940b18f9a374c6f985d9138e11bc31c875b0caa5d4415c88b900b206640ce888d1132370c4ce8e011bda447450585510f561ea494880b10e221d2446b88db0a3a1fbc462880f21fe03dc2b480c50d4214b23efc0b9192618e42c987cd143e271c6e98ded1c0211bc30d87e3223a1954ba882b91172016441193d91816293c85291150272350c0ac80af1029))) (q (ReplayFast.packedGroup 6 0x572c0c5854b1c7a35aca03932486870684631433dab96062c631854b17de2ffc1a28c1c856b35f4af78e3e85530d141a58bd2845319b42d141a18f5a309a066d0fb017102c645c8823068a5ee2042c0cd0716525c058838d010a043c31a80b903422f3c5118cd083430e341e280b1871a021405880cd021e0e2ca4b81a1068a0e2c4ce8e47156e536a0d0c38d010a043c1c580cd133a35dcace8daa819b0e3404280cd07164f6405881a1068a30d20d0c0cd07164f645fd41158b260aa461f82b9033a309a066c38d010a02e406680b108c20d1465e40cd871a0214058810f0b26045406683452ebd033611483c7022a116c1c6808501620b9423c861f041a043ca24949f057203d445c819910460d0c1a280cd0de244743d481a084530e34042810f0b2602e41148115071a021405884790c3e043ca4f82b91172067441194bf068a38f208ac38d010a02c423c833d0c3e083408785930716072c15a9449117203b44118d85222a25dc1a580bf025e026c08a433d871a021408786350b2602e41e7977d067a32121e7c61f071a02140878593016210041e789908803187c106840105ed11861c683c5810a02e4642433da8122a4a07fc82301334f4488a4085871602644ce80ff010a51541e240ff81320e2c04283c5067a03fc04d842908c24504b2f94ad0ed21db439887b9088e3db44cb442586be0d5c5f243c59bb6026207fc42906fe09fc197938b2e3e008c07f82f31e150cf61c58a1f013105d6a6d8e6a810b02643d0838b02ea021421483c5295a55ec21d844707060e04131890b0e9a0cf20d3ce4908ea56740ce91fb1d0905c623784530c72195449f81710d8a22da0b8c4530c721954a7f835f1cd102661c593d921f605c464281710a462fec0e581710a4619c4230838b0f4615a41bf84252716069c0b381b10132008a2b4c1710c7235dc2b485e92976364a291c17117f618e430f86550ad205c418f8daf1b3626d429145e988aa53fc6d545699b0a05c60b8856921f605c440790fb19a21d24a5f4569a1f62f3a24ad4bf06be208c67588b9299d0f061af8ce882e305c461a84530ad2313c1548db108c20e2c1e08b99184e0a641bf8425034e06c424a43c198c6186c1e08c348ad305c46278171186a11bc22986390c364ddc49f88b70816318ca7f9697184d05c60b885e91d9a15a472c8a2706ae34e22b4c45b0bd205c430f8ecd078318e4103d4ff0cad05c62f483c1063e1adc3ab85c90b96175c32d81711cbe289c1ab8d3a82e336bc3d8845b08c20e2c2b4842503623b0c0d38171040d15a631c8e4f0ad239523d8c085144e2b8232dcdaf08de116c30f838b063e08fc410886f06865fc4a5f943d017e0bf40a484130cb61ec4076933928d60f24b0747b1825e026c69a465b8716021432d8af88eaf36bc237845b0c3e18e432a88b928a2148a35bcdaf08de116c1c586b70b922054587809d135e102c1ab8d490e0654d428a46b78c3e18e432a88b9104652fc75f45698ad252fa2f4ce990bd25dacbaf86390ad228c22f4c61f0c725eb22e2cc57194630f211fc61f1b5e11bc0cb823f07a1125604c963a87830f0424a858d86be317a24acc350783082c1e0835f1d950f06105846f0c720e2c1e085cb06be12547698ebb297e1d5c41043c18c3e18e432a88b906be208c1bed4bf1d75082e31c8a231cf106be45b94ff2d2e2fba0d0c6390caa22e445b82b928925144433805906f9056623e89d8829b1724bb591751d3102161c5808508c205c40a681752cbe1e849fe83c12f1e0f0c0ff844707021634ad180410e990536042838b0c9a06849ec814d2f02082c94d414d83420e2c042846102e243ec18f8a7d152618e432a88b910462c0c541891315722b84517834308ea05340ac81ae858359843f9946a83430e2c9ec81a08553284462a41cb8552368a0d0c38b03420b0420087a3010a17140e5976a8b8b0e2c04281a1058210043d18daf039636c2200d75f135636bc50842c1a1f610020d0c38b27b20b0431c838b010a11840b885c5281230fc6138be7186a11d420981a08b8b0b045fd8daf1b090b0687d8a86856b527c4f48bf482e30dfc21281708553172c6cd420b8f46072e16089ce835f0ae43f9944882e3069cb2c416186c60d745e94085835e2bc40b8838b010a10940b08a1f035e391c23a93d91b5a039c81780ed25d106be0b88639071605849ec8085081611bc0d785c903962ae4229848913da21c40c58823040605248528a82839705c46d7838b27b20d745fd41af88de18e452781af14e20d5c53741af8c7211bc1c58a1f187e068649f845306c633fa0b8d0fb0f6105861c58085084a102c87d89ab08c24f640b085c90f6205c40ba965f0f4218b4101858d0b164aa435b85570786072c223956110b505c62e58a112ebe246472c416187164f644d58635084a102c5438161055211d40ce8b2f0571058631a846f149e309c31a819d2cde27b2090c19d13d9021687d838b010a0824105816102e2048423081a7034206bc59b92010cf21b7ca908fc682430e2c042820b2186082423081a7071605b40b890fb024231cc15a936b0583039c4d142b5afba34ec2e5959d1a3d08a6bee977d0b96567472c41a786fe4e2c0b38d368343072c0d080710b8903ee0359648810b43ec1c5864d0b92021407d93d9034e04843f48eff0576) (q (ReplayFast.packedGroup 6 0x3812060c1cd0552172c17380c10c3e152a173c0851c75030622a861f08de18e445b88b9079242cc12088232146030411642a9868a1d5a048cbfb0122313a090c40d024102461a2809108a630fc31c82a9216621bc45b943d06ae286432a89e90bae302c04882e905ce06c41e742a9812230fc31c90a303160aa443788b706ae286432a89e90bae302c174c2e72c9a30ea173cbe12cea308a154cc0b2146062c31c846f045a02442298c3f0eb6047c0e682a90caa27a42eb85c5033f23dc02c87d90fae1b341738867033e0f441bd87ae85cf0b9c17483cc8553428c0c58453118621dca1e83571432102c1548ce1079d067e1e8886706f2067a22bc2290c72080c61f845708ea153c2918d992d26208441190b31172428c4f4913b03163684b268d888a47115431c811f0ad236344d894bb116e22e4bb983532166208c29190a28ad318e4b498821104642cc43888b906a60d948518a192976353467a818b19c235b22a7c20304520d7c7658457187e11d498b969288eb18e423a865688af18e4299845717e62fe4102d4bb116e230c859887706ca428c50c820488af14cc22b8c3f0a9718e432b4533810a063a291c2130a9e0852001c8091026000a23ac4550c3e021445b88b9118642cc41188772146084ca1e818b0292102c4b584751aca0d94678447586be294222bc8b7118642cc43b90a314320d5c102c18b040908a60168349084a08a422b802d08ea32046658cdb068a11c464694b906ae10346379675194d11d60168c850bae0d1464987532efa557c6634229901e08a423a8522869300b41e08c8485fb0d245244203805a02142e48c3f04060bf465e86390caa22e4411843f1afa11deb498d5a887f52fc5178e7102b6383217ecc350407080c23b42e59cee302a101c2e508de30fc31c85c908a224fc32a88b9104621b41019693042608541c78d9b05fa10fa101c2e5187e172410144778b9200b41148c3f0b9200b421284770a472cf46658655118620aca5f8c8088ef172423ad693104622e4a678cec88c34eccb1a847f1ed9115e0168085193d080e237863908a2021432a893f116e22e4461840d104621dc6318977184e080c6054425805a2f3a172c5c9005a08a431c82e50c3e1092172c46f0c7202146098bed1836186c9bb845329fe25dc49f82e5116d08a60428bbd101e31e465094a708e20d141e48229141510b6237863908a20ae449f818b081a106410244258e0e1952154cbe9055225345ec42e58bb2102cb4b8c0e84530d5c2ec8c970e764fb463442058452081467088871cd108162128bd284071144a1e840b2d2e32d2066d123215100b606682e5005a26ac2f1855303561614042940f022205cca0d8203040a2a5c04b842c867b0ddc206897c85cb0b949ca80cc85cb0cf41728635005a021422b8d6715723f746c944578c3e021455d8d951ad210067ad8656867b2fec172c63505ca501430f802d13062bfa172c02d15060d7461a427d88b6309a096c45708e245a44b841098ba22be2048c085183100b601680912e6e391a048c02d019a43ec04897371aed0246b9e8357068a342c51f868c805b0334b9e8947021202440968e8b2e7a0214717802d1b4504b6096827d185d0246084973d01223a3213ec533180904b63438c54821304240968477265223ec13e90fb01720ddc22c87f51ba60b946c2427d821203344a38c34825b3a64084c0910f5a4ca447e886121f602e449d827c812311ac04280911d7e38ec19e8daa812303344a38c62805b187c23b840d01220d1414894b9017e377c084802d02590bce1af94bf1c45086e24193bd0c622454233815f296a0bcc22692f922e24bf2066c0cd08023484a0790ed08ce18c4a5a80b7277a057ca1580850c9a192c48d88b3145a086c51e93e30ed203e2200c843019906a67b48aca819b033420090fb0352118431b8475280a35f223ac35d06a2353a230ce851b3a0d146f741a9819a06a45814401989e03360d4840108c23a6431b80cd2d26208441188f7117227a49bb85c921f611d4bb589d908f6374a23acb071fba3ad2230c4010c3606a487d80b92d26208c45c902d1eca26521e4c47108aa22dc45c88c311ee208c43b903d042a19fc1e48db8880330d432590c121f602e40d4976708c211d44d5861b150a29dc31b8a19080221bc2e485d711ee276453d44758c3618d42e5840088c311b42388c0c8803114449f9767081a29da15ac427279d06a6b9b840121f606a415a43c5922e396215ad73d0569024631b940d08d2111c0d5940f0c3e436452781490b924ee40488202856b02e415a8d971bce0d1473e42b5878a0ad474243c5878a116c6b783451b75116e99490ad1431100687d80b903523144b9b8c2108025cf46244401a652240443b8a1918590f166ce8e5b1d6211ac19ec40d297106a630d90fb01720cf4b4984591042208c47b887111720f144f480b90c3611847e98401091243040d4840b083218cc32a85c90bae116a230d40d08d206aca07941b017228642448613081618dc9c394a70f4e17244d982090123024433a445b9c62082404e8d30880328646de83451ae10cf687d973d2e6e0cf462a43cf881a309a15ad0fb2e6e372c71f82b52b710f1604283c5079e43eca47973d2e6e11a47398d7f1b9a20a472043cf8172555470743c58c6a172c74c80cd2e6e) (ReplayFast.packedGroup 6 0x4ef4a1590ed029202fc0698b8726d608fc10a826705d218e432b8357118621dc50c8e5927aa34e2174c46f0c72187400b82e9287a24fc43785c9216608b4076942e85d310649a893d51a65099e71580171c3908fe04893bd21da026405f8149272a0814016821519b2005c66340af8c6e02ba10ad3bd21da2e1c04393950a56226a00bc61d093a175c10a88b90ca218143018016842b223444c95e6840b08141ae8afe840b02449de90ed170e021c0af93950a5650ac11f809919c62594102940b12fe3792102c6590265058e2e58eae81330d7401682a1040a26ac04c816329762bfa102c091272a02440168453040a099c7678091005a0a8429593bd21da2e1c04382150b9230e4172d0ed277a2e1c043850d00de434a133d40b005a024410282a1277a50ac876815f170e021c22982150b9617441a28ded1d3a1964869421588de1934ba882b9127e03b40c5840b21a617cc10442058542114c9b7977d0caa230c43b93bd21da0d145c38cdf19da245ca2b8971195e324c3d3840b2e55071e23789e90aa2172c45b884d12ee5d4450594570572146428d80590d9a0f320d4c08515a62aa450c8ae12d4606a20b1c453116e230c43b834511ee50f42058b0f109e5a5c56540af88e224fa048c1c7012203b40b180af1d3251ac41788231cf252fc6c241c7815e0ba20d7c47d08f237520d1c61d1001058e61a80af812203b40578163034618e42378daf045a20bc4118f15015e068c6d781631571068e0168163015e039c0d18c7f289e2a220d1c02d02c6067e1ae8a9282c702bc30f809101da5dcc0ae802d012204340a641618346058a058c87706d502be05789c917f502be048810d05c902460168085012202bc058861f02c231f45578d7b1ab618e42004161805a024405780b102c218e4a028af082c3021464c8a8f19663f7465f40c191f620bc45c80c10ca902c661a80af815e00b4058835d1b5e3212057c09102c218e4058861f015e195a0b0c02d01222a4a058c091005a02c4073819f08de02141ae8bed17e62ff4228861d100228a4b0d92e917d60584815873b06760b240d7419f838e2f12058c091150502be30f88b91046033488a4099805a2a4a048c091040a0ba461a8e991cf23614a5f8821216623dca3593af0652374a048c205012202bc04e80b1161a1874172819f068a36ac2468098833f067c6ab40b1805a260464940af840a02c45868267015e0d146d5861d025902be6ab8e010c3a52fc4108823216623dc45c848f2146533c0578df2833f176422a8639005a4c9c3ad811f039a52fc10a8821216623dc0cf8e0084cf302c1a2861d17fa04b6bb983292c3502c6102802d031e02c44c085d9192a31dc31b812c8163063c5dc8bbb17a202c4816412d8cae22e446188771046445485294bf025a334a102c09121a6055e7bb87532c6a151c00885210dd6099a057d06d0b3240f47544091815e18e404881570409082e07c86e311f1055e10581571af50b06308893c848342cc23e8241058108160488c3482af5eaca5d40af805a32f4048c2051b5202440ab8349015e081462f85c9068a37fc6f194bf104242cc47b8957214640f42cc8df0840b02bc17e40ff8c5a162a057c34902ae02bc07f8da9040a17241bc831f06f639a41be81b119c20d5c6a2437d9d662e0c76a437b88de103415494b91d790de630f8474840b021471b8ebb040a52fc1ab88211a8a42cc8258ce086df11541b74205966639a207fcc5f015f0d240ab80910ac20734102861f06be02bc07f835f063e17246d582a90c3e11bc31c8657226a0d9445b873b12ae3c8207fc35f0ba2362c04e80ff1b250dbe4f685991e0d03fe30f8639297603fc45c40af8c7202146ae94bb2ee622dc45c90b3104602bc85142058c7202141af8bf3040a2fb211fc02d19a105760168c8482af055c0ae82fd047e187c30e8c42847f18e411f86551172208c1be8da885fb0d7c179c3531aad057601682fc82af02440ab861f0c3a310c1af8bf282af057423786390caa0ae445c88c30316208c43b8157047e3f641798a1908320df46ba8ce119f90bce04282f31ac908fe216853282af057431c86551172208c23782b92ea20c7c2b0811f039a0d7c057842d214a44540ab814b136a1fca0aec02d084a05746418495199d063e30f861d1789057601689dc829b0d1464940af80b202140c789a9214a4454017813902ba02bc38a4091810a02446d682e90c7205346168d7d280610fa0a6c23f01220ba42e5814d1d1508fe04882e90c7236b404286551172208c11f8c2d087e35f211fc091010a0ba431c8dad0caa22e4411823e85d300b465e42e7ad26385211fcc35087e11da114c821040742cc47b80c193825982048c2030452115c04880c1032e36ac0e6811f0eb6366c001c4550c3e11bc31c969302b62084411848d21b242cc11f88b90832428c11689e906de01640018850832f02146b340c1812203040cb8ecd068a37b41738eaf170639620cfd0a3045a067c3eb42e7868a0aa20cfc599033d0aa622a8a19047e21ba10ac4550c3e11bc31c8a4f0caa22dc45c8823042608541c78db8832f11543ad846f0c72047c0e696931042208c859887111720d141ab90a3045a28644f4819f1c023524b3a8e6a8183024430f846f023e021406089db1426387c3d983451042176471681971706)))) (q (q (ReplayFast.packedGroup 6 0x5cc23c836b0832102c22a81b91a923b3438190df02de5b0c25d85c92ade5f720dcc0b101fa0274087801702e611e41b5841908161d6c30f83c9039a047c1bc80030b9234e438190df2d8654220b9c0fd021e18e4058861f0bb23794a5d88b91046457405f8a3a821f005c2b78c93197a043c3c0801701fa0274467410f802e043c2b78c93002e15bc65e846d19da18dc0dc801701fa15bc06a80b10c3e12543998a3b001602fc103829102e65df20dcc0b101fa027430f86551172208c8fc915c822b1cd431689c329ce1e744b389052b61043e1748c9e81fb045400b80fd11e6043c058861f1d323b7c67686390cae0d9445c88c31a92208c43b8d47222a42947ec8e6b017e05242068cb11c75045631b801701fa0c7c08780b10c3e047c08a8657116e22e446190b3104621dc0dc91572226087cb2e8fd911ee02c400b90b313a2444c8c485bf1e62164474187ff05cd087eb30861f1c8e279c50d41b98c6e02c430f801711e6195c46188771172208c65e9115214a19fc1b280bf0292594c6398caf1962103464f41158162005c47986370c3e3a5467484550cae22dc18291131cd103f608780fd1d32516470040fd821e02c430f811f01fa04542ec91331d2a13cc67441158c6e187c32b88b9104622dc22c811522ba0b74017814b043e3a540968dfc822b33a465e8353192503f6087801705d20454b9b81b906a639a422d80fc83735cf434641158c6e02c430f8dd31d2a04544a5410f802e0bec0878ea9021e06e400b80b1198e3764736834b1a66123450183ad214a38740ad8e9c837315bc00b4115ae7a199a087c01705f6005c2b78735022a176408782e3037238ea171c0b109e60b8a087c64d1c2a39e41bd810f2cbe20cc4bc823f0be64182279c5d90c3e04b2171c5d9002e32f464f8a03069631ca08ac0170ade02c408a8ced1d32380431c8edb1d9a0d2c1d68d48822b005c2b780b10c3e18dc08a81af256e02c422c80170e6a119430f882322ba0b7405f8319062e0b8c88d87f5071e13cc9028e7889e718dc0588459071a005cb23836b0e7609bcbef41158c6e32f46498edb19b20d2c1d68c728163005c08a80b082e705cc2058e44879f10a469b937e8163311430e80170ade02c4b9c80ed179e5dcc61a40b1802e02c417d83cf18690c8623d8320879f1f0c60542fb85da1d4c08693d32e7211fc9d9421d81aa2192103c55b21d502c60588017022b0374231821d02be0fd452580d505f502c661a8c5f022a02c44dd820707770d4c6054207802e18e42289653040e52ec4618877079e50f21c8c0590b3a06643d487fb0a3603dc40582eb118a1fbc3fa84a5049e0e4435542078c7211446238207183d02c608a80b1002e0d4c2b78bba8163005c4798bd1178a18dca5d88c32ca602c208acc5f188a04542ec91c518c504562798c451832005c30e977301da2bac232846f0c9a07843f49141022a035427a8429278e096c69b9279077513d631c94bb116e23dc85984f513a259a462a44f586ca2fa2279c01705d22f3a24aca3b0e660dc2247c5cb0a3911de14c88a086374bbc18d447588fe4f1222bc44b1579114e31d87d4889f164c11b443f88c654ca216c0010c9d10960c68f10835f11bc0d741e181b607821e8d30b0175043e2c9810e879b17646d943c985f2005a1bec38d0e9d0dee1c6810e81ab035465241d1839a07421bcc46d12ed0dae22a89ae86af191ca16434988ca5b8a19fc45d29a50ca62329306860b1f8ca7f42fd80660c12174c8f30171099e1928cee843f44cc12042058b92087a0e5c45902dd06c61ad8aa882df186c0ad816e83535a4c41090b3031606c40d496612c1106a631c8d252d25069e5e485cb178d067e099800d026905be31c8b1f0ca9056647b809999da26b466f40918c7218740688f38802f02646c281a70c7206a430e8657116e024404c81cb002e05bc016891102b226ac9e480471d324fdc8de4159a16632f431c8af10c3a20046e994db1c8e0d6474c8a4d1a59005e04c802d002e32f431c976b2ebe17246ee8657116e23dc0ac8e98802f005c0d480991bba072c01693f30caa22f444588b9111a22dc8598cbd15e227fc74180cb1d3211f4505966128d603bc2df84bd099239b411f820506b2556c27984f50052113c4668698802f02646ee802d033e195445b90b3039626ac0d48091010a012400b8267197a2bc470a94db1002391c6e98af50aee34b2133c0850122193451e40178a5626ac32685f315e238547418e6d047e032c00b851d073240ca11fce83093a39b20e5c091272a072a102ce83002e39b20e5c091277a43b45c381a9013243b405f93bd02923a0c00b87331cd906a604c8e78834f00b404c8cbc833f18d431c8cb6832f386ca5d415d834e3a3204cc0991b26067c0ae8639013218740cb81a90cae114430e846f0c7222dc46190b310ee428c116943d031603b455c8d77081610644008cff2d46355a0d4c61d0c72521c50c419f812205742378639013202140249395277a43b45c380871b2618740cb8451033e0854338893f081610642068cff067e35da0cfc08703965d440768132832f02640cb415d82ba02660cf8639040a187404c823f06ba0214133948708a650f41ab8a1908162b840d88a010351099e1ae8ad2833f08fc016819e847f0244102861d0132114c0428049272a) (q (ReplayFast.packedGroup 6 0x8c6baf87e32fb908a604194670412229c31c863721f633b210fc083142a519a10ac6350c6e2eba062c083018a55d408e87dd042a1f8caa38735267a1e349cb862d2fba2a84104421581060314aba811d0fba551c39a933d0f1a4e5c316816faebe05bc61a40c5818a264c1a381c6841330d43f18c62840f25ec58741c78106519a0dbc62f2e4906a603281c2825b449c30040c3853634ea041c1b70fc604b476b864d084a1f7424c80010106318c0d480c32e7a18b4676933d08de264ca5f88212166428c10f822c818706dc3f1812d1dae00040d487dd0c9a109406181c71c7506a631c973d19d9030e0db87e30fba04b476b84990002020c6318ecd2d2620848598edb1d52081c676846f0352030c1164207836e1f8c0968ed72e7a0002041c00101064e5c9ca821521da33b438e8ecd1d5202fc31c8e62836f04b432684250fba06dc70a81c786f604343a98b76836f04b40db8e8b0c9a10943ee8e990c6e071c1038cbd041218b499e8a31104242cca359661043f03b40c585e30aa618b46518a4526321f2a104c207197a3a6431b81c7186a04b40db8e8b1d0606a4b498821216651ac0768edb194639b2103c12d036e5cf474541c7825a06dc24c8e8b0fba4e5c9ca821521da1c744318e8282e74dac9dd8022825b04b40c641718b963d3a096c7dd02e2450409686350b26071c3f18c632fba05ca0e3c7dd02e2450409686350b265d7c61a8173840e0e744c9417182e605c409687e318c618b424c82090f2e1f7499e89930c6a071c2e8821f1d5108263ee933d13261f8c10441c78fba18b499e81c71325087e10f8601068a0cac700421f8f3a1e5c482862d0fa21dbc22286f70e360922104c7cf088211149e9832682e705c409687e318c6187c31a85932fba411465a417190a604b43ee81710c5a4cf461a8993041202742f7849901a252fc413889102e61c0c3bc849b0a2908260b8812d186a18d42c986670fba18b499e8993040f12640e3c61f296506e62278e9882e738544c987dd1a5a09347e2826b273a19e433d898682e304b42c987dd2ebe3a0c2a88c3502e2264caa3878d113e38520b8c12d186a3a0c2c9975f093236b431a8e15208a4c920b7cf4f1d0504b60968719025a1f749a48d16825b074409688d310a604b60b882270fba4e5c318933d27c61ad4233812d0b2619349ca93d921da4ef450e804909321e94a0b9293170e090c0438485113a4f5439985f30e1208241f2816f10663c143f18d4882df164c32685f32ebe05ba0b8c1d102e2234c429817182e21f8c4218cec82e3210c65e416f847e4182096c64d084a04b40e8859311a63ddc08687530a8e434c460412d83a2164c0c687dd1eee04343a985470eee230427e84f905ca2e3a048c1d117422edc5958b5701221622001c12d016207440018b8e82af080cb4b840b015d000e05881d1174205cc00180b1071618e400081d10c3a055c0b78b6f2b3a52ec5b388b72ca6080c0b88b4e82df05cc31c80b100020744228816f175652ec1af88b7060a2d548898b7a82df114430e817303a202c40b793490372074405888b711b506e6ace8203015e05c4408416f816207440b78231162a0d7c594416f82e65674228861d08fa0c7c31c81d10162047c17c965316362dfc497822882af000c0ab80b1000207445d6875b0c3a05cc31c81d10162047cace81c7021a1d4c5c08989174d055e001817301620e2c00081d102ae2c645b7959d16ce05bc5c18b4e82af05cc18f80b1000207440ab8b2505522dec0b78b8316a9055e0b981d1016256740b7810d0ea6055cbab846082df0bd45c04003800604b60e880b1176d000e0b981af01620744001821f025a2d741a98b9e825b05cc30e812d0c3a02c410381730c72074408f85d9124e2d8422894bb06be4ba489a9153116e22e445e875f0e7a1d043b090b30406428c1c880ae800702c40e88b8f016207445d08003016207440b7834516ae18c4000864d01ba1cd49d684fb062e4a1c89592f3092e0eb4ba1416f81621f32001c0b103a2000c0b7821f016207440dc4229a976211c974913522a622dc45c88bd0ec21d7c39e874121660e4485141b996c60d4c5d94003816207445db80b1000207440dc8b5f17120d140018b54837302c40b981d1000606e45c28b1d16a652fc048c229012106e6058800303a222945b140038eb605cc058838b03a2047c17c8b8f16c62cac5b9800306962e9c1d68b4882e702c40b980b103a200040dc423181620744b1588da843f2e145ad91c51719081e00081d116be2eac8e2842c82df07440b78b6483735cdc588417383a22ce20b7c1d104622e4208ac47d216623dc882822d275e23045ac40fd871e0c82058c0fd1bae02c2087c019079d02c60588e99022a02c474a8173238a39e2058c1150c9a1fa40b780b1022a05cc087811f03720d4c75d41b98c3e516431c91c51c6e0dec8a081c71d9505be08a864d0fd205cc1a9801708ca02c407e809d021e05cc23c836b081a045406a861f0792073408f8edf1cd20de424680030b92445476580bf02c218b45b680230fa21f3c257872f11a1045600b80fd013a06e408a88cf1c2904560dc801701fa043c0588e99022a1164741816f2d265d7c1d08820837306e400b817301fa02c4087809d0c3e233c0968e3a837303f400b8115016203f404e810f002e) (ReplayFast.packedGroup 6 0x26140168049002e118c24980d726aa18c4a7386bd1cd605d6176847f224e1a4c0ba4197a7561d4c0bac47f07c643a20b8c059005a05d445b90b329b639ac0b7c049002e0bb4326847f02ae19e43f4843e82af4eac31882ed08c611fc52391272dde52ac4858289023227e205cc0490006055c0b780490c9a005c02c8b0f017222dc0b8802115a505c602489e925322beca538ae8817300b447b80b9219e2b4a0abc04900062c3c10489ab0c6a00b4024870f05c62a4c5788aff2b3a114430e94bb15c2055c45b41618e6a539c17696df2d0902e6024884e80b3012400b80b12ae900b60e8802d0172164c5b180b9126e0162016c0b900b2058408f9575009200b45a6835d16b505860248003017201240b88a5e8173074405c41099fba2e8207ecfdd1ca9030648b87b9202e06840a78e58817303040cb8351023e016414680b88183065c060804900061c3a060c19b009202c400b95750182016405c8a7d03462bc422d863715062b8439a89c308ca18b4a0881610fa61cb43ce896701fa533c2e481090dee132c95f40fd88a211ec45b88b91186208c43b82dd01fa12220d1c0490162005c13595748337012405882e8829f01240a7419780b20b8c0cb8351171d065e02c808305c629a20c6d607117103060e880c0829f0934b4940c180b202e4060814f03130624024800304122cb45d18a6b042a10020a7c0490006062402c8b0f1df2053a0c4c61f0c3a311a0a7c0590092000c00b9575041202e43dc8175202e22e41a188230247116421c8ebe81830124001805901820aa41a88a6a818301241548b9080b3020c02c80c1192503d602481d1166a3f7459840f3809212b45df40cf8092069c68d8bbe818303cc02c8a92811f18e402480c080b3023c02c8acb031a374a02cc059012308244d54059811e012402c8017012101660478059019e03cc02495752a3203d431c8a7d15062b4c578837906de0eb415040f5961e0d4474c408f80b2119c04787cd0092005c0db9575035e2b2c700959d1ba637946e1861d02c2454c1b187c70f4e51fc0d6842727d1023e04780f386a20622047c059019e2c3c38784670092005c0db8cf91386415402480172aea5674570818912ce05841bc87c70b92042404784d280b301240e8820900b2048c1be80f3029e065c0d180f50859065e02481d10bb22d747ee8b16829f299c5838a610396295a091c0590092005caba8123029e176460581cb1bd9053e02480172aea30fc0d1816305ed048e02480172aea016409185d9158a072c53941238092005caba8c3f161e11e4024929912bd016610481d1135601643878b6301eb01240e883d1034623fc17b40f3809207445d18b65034629aa02cc209135618c431c80cf0092005ca7381af0f1a048c02c80f30bb231946f68de5138e374c2e58551091e0b94ba88bc314164a4425084a3029e1eac3d487110fee21aa079c049034603cc0b1940b289101660d7820900922becbb09449057244745058acb15fe2c0c489805903321eac3d4874501ea065a091c20900922784bee8b0f05ee3802067c0cf19d2048c067835506d23222091c0cf152503deb7f89aa819f033c07b8e011bca08244d58049145222dc859966108fa1874974913522a61b340e887a90b3a048c5b14197a1fe123a091c0490c3a18e451488b704064a4428c90b32cc206642ec83c91ba600e607780f1009228a445c861d08fa1144057836928a2048c092928911ae1fbc46282eb094a093c3fa838f007103de02481a32b8601240d183551d79033e1048b070092074431c82e9159a297c4838ac9158611f400b8465297618749749153226a22dc45c87a90f561cf48598203113259840cd81990b3a4a4428d80f710161fbc462871f094a065c05f80cf005e29cc2b581b715890ba65878b0b238a2bfa173c049010a55d431a838b15c2067415c89ed0212104ca658aa8831301240c48af0839701242e581ca85cb01244f485510b9615b2171c049055328dc00b42a188322aa2146c209135618d44dd8049186a2bc42008e7884d701245818fe7049b208c3bf4249809230d465e8e832ebe072a121c7b7159508c63c692070a5908a6213830d0f8e06b49f4421f963a58cc5c242098092000408e8016838f29e4574418d8092324c6d78c0a831339e40d18cbc82eb18d4024865682e355d400b4083800601260c68171038e05d40c487dd0092020c104835d132506263ee81710092020c104818913250826aa38735075212c20c4c7dd02e245040418853009208a4aaa82308107020cb4f40498106012405c874b009202e465e80838c9a10943ee81712282071c0248083093218740c48993023a551c39a95f504621e649cb882d051a17620c4c24302eb05c404193d90fbd05c602487711c2905be3ef8a60809319340248424818b02dc45940498d82020c3ee804913260474aba95470e6a4cf43c693970c5a08240b781710fc63b32024c08328ce03141c687dd05f21264065821f048618c423393e3272e012410d86b50e3a1cac12494170f4a062495e81750ea6589440a87e32ed505d652a80c50c3a0e343ee865311721d4cb12888d02ea466c29741758c3a020c4d582a10ca622dc45c90b3111a14b40ba87e3047d05d60ba8cec84934e5c3958467036e262c5f882830df20c1a121c08328ce126406582f92afd))) (q (ReplayFast.packedGroup 6 0xe2c0ab8058800b0124000838b00060164ace80171cd20084017861f00020e2c02c847d011e0124ace80b103a20e3422a836928a2001456c402f80020e2c02c80030092567400b8e468043000c0248001010a0e2c058811d00b200b401c8021005e2f04867951908e2203c067402f809200041c580592b3a02140168039219e309a010c00300020e2c02c8049010a00b401c80211782433c238818f01e5008601c800100920e2c00180592b3a005c60f8e690c3a0d0c8ab40178002012404290cf0059000e05c861f00020e2c02c8635009202c40018cd3152a217c65f4003817200b40008049010a0e2c867861f0c9a02c408e8021005e0572000c0830182012404880010006208c45c8a291c49000e0018001002d030600087248123016431a80490006187c000940315aa385cab28e26802f389470a956515a5000e01c8c190003020c00180c10002005c048845109a225c44388823168a03ba048c0590092116c01c80f504f9005e00088530092005c02c811d037222a2000c08301fa03c406080030122000430f804908e203942c981091a0902463a3809081fb000c02c8049002e119407880c1005a03f4091862d0296539c4e181610f3a1a4a0a5c62d08e200b417684650c3e11fc024864d0fd21f3c3e891350f2e56948fb412380924a647ee816281fb00e414640f1810603c40484001800226aa078c0030072174c5958049002e119400180c1007200b461a8a11150618b44dd836918be066cb0d40c18106030405c80491cd63a64587846b081a57ac75f40c1809202e40788cc31356506c0608cec81e303c40168ced2a6e2eda078c0b90183012474c802f9b5e2c3a001c049000600ba057c5f71f0100be02480c10c6e00bc07880fd0c3e195445b88b911ee208c5068a6928123f740578b5681fb048c078c04900b203c4a4f88b711ee4ca407ac0fd15c103c60248017023a1ee402c80390342405a057c0492aea4ca45bc402f818218dc02480af029e187c22c86551172208c506915d05ba00bc0a580f10c6e0124a04861f0caa22dc5ab802d08fe012417696d321f603d2078c6370092195445b802d063e09040788a58829f02bc091c0390bfd02be06080af024600b402480170c3e0164a4f88b91046457405f8493116e19340a78fdd0fd2012400b802d05da119423f862d0f9e1f443cb91f705165aaca9b81711965053e0248017005a187c02c949f1172208c8ae80bf092622dc176846508fe18b432687e90f9e1f443cb91f705165aaca9b8a928247048c0248017018202bc316814f08e2119401c802d009226ec1b48a0b0336317a0a7c0391869048e01c8a82818302e4060804900b2527c45c882302462c3a060c1d10072062205cc03918c502be01c8c3f0092074401680b90c6e195445b88b911ee208c0779329018211442389457015e282c3d3840b08321cec0a7816f031a005c52e418d892602fc8ae827c82df1064205804903a200e40168ef302de2c4c5a18fdd14b5053e02480ef265200e40c68e6906d211cc0a78a76831b07440168ef302de066452d416f88ea0a2c23f8049002e0c3423282ed224e47dc18c86fd0629030601c8c3f009202e431b86551172208c06080ef83a200e402c95751205030605c80ef0072082406040ef817200e461f80490c6e195445c88230412074401681c7043e54dc12440b9807230fc02481d10312016431a818d0ca900e60e8816f01de00e41c580b9023e012410489ab032e2dcc22d8b80832f00e4077816f0172065c233863108e20e2c0168049174218741ae913516ae066e39d816083330da41b18b46832f19343f493e3005a00e41c5819708fe06643cb93970d6a119ca1591851216263a0ccc64d0fd24f8c51e941705da10fa0cbc0b9023e082401c8b1082df00e45c740f1a1f600b2077cbb7007302e401c80ef02de065c0788471005a012400b86730c9a066430e936f004232720ccc02d0092005c339805922a61eb4657416f832e18c40788471005a012400b867308c6433c64e861d226a1cec0b0816e832f03c402c802d0092005c339845b195e0e343188049002e118c08f811d005a11fc0d3935529ce124c0b08045258a392c114417188e200b40248369226a1cec1b196df18e1056648b8cae82af01246598a2b226228a2078c02d0092005c33981570c62118c08f811d02b24d54a7384930d7a035c0ba80f082b300b402480170ce6055c08f811d034e03c20abc61d196503c602c8635005a012400b86730cae056445b40ef807200b402480170ce633b201cc0b901e2016402480ef2b3a00e430e8e5481e302e40778039005a012400b90b112a20d8c0168049002e02e401c8ddd19f2055a077d3470073066c0cb805902e2023c44c888d0092567431a83c9005a0c7c72a8a292c362f0cbb988b70d9a1ea407880ef2166080cb3081990b3a213438880390345066e0cb804900b205c4ace8e46832f012400b802d032e01640b880492b3a066c0d381ad86d239a20d1c0590092005c32693ad1caa279c70487a1034639620d3c16f0059066e02c81710092567408f8017023a066c734823722ad068e02490ff0a4a08c4247419b805a012400b817108fa4ba407682ed08fe016431a8657116e5aac1449153216659842ce884d0a2e18c452394ab001202f20cbc463032d05c60b8804900b2) (q (ReplayFast.packedGroup 6 0x4ee4aa6844306290f3e22195c08793073410696be8003000462543c1800231d21ddc0011a0d01d600080748177000405d43ab800228821d0c0011a290e760008ce687230004b7d438f80025ad21c5c0012d6d01ee000807a86fb0004a7b437b800254521bcc00115b90dbe0008ac686d700046a9435b8002323a1a7c00115d90d1e0008eb8868b000457e434380023092197c0011c0d0cae0008e52864f000472643218002390a186c0011ccd0c1e0008eac860b00045d242ff800239fa17dc0011bd10bde0008cc485eb000465c42f38002358a175c0011c410ba60008b7085cf000471442e580023842171c001164d0b760008bb0857300046c742a9800233ea150c00118810a360008c1485130004540427d80022f8a135c0011549097e0008de0849f0004603424d8002373a124c0011db1090e0008e92848300046fd42398002369a118c0011d4908b638690e6845318fc8f6421f8c7e11bc20a819113ea44f421b963e843710cc496891d1ef9085628982030a1d08267c38f8d09c23e22102d01510fe3dfa101c5eb25d9074605981292d79072e3ee88c8838f054c7bf41b79536105c56b41b1869e0d2c57741a78a761c2a0d1c25b08ba435c492928e83434f347a0419d80d2136a0cdd1932bc105b60008c5a803b047c042808f085200740b689ab07024ea41fa80d70f8e4dac0468200833323040cbc53725c5063e31594cc831b00046b987ad1b3d045600080750133026408a814da71a102208ac099022a49cc991834506be37f208ac099031a04540a6938d078105369c68197122e4ed43ee835f1cd22e0c75d41158132053404c818d271a063c08a819786be3b7a08ac62912e6190c8949155022a37f47438eca831f36d41a98e36831b4e342c641899f3a224c80b40998312063404c8e3b013238bc71b891706a63824b298db48133000403a862901324d0476b8edf0ade33b4237863d196a2084859822d06ca03b4b9c8d488133000403a86290ade4d0404c8ed318aa3b043f0818f06a610642068df31a76351c72f4099800201d431481970fc244a48a585c901320664176810d2ca648f4b9c81332766021c0fd81f52b4646641b8844711f2051a0ccc3bb022b1f8431d819906a637b4b49840b0d1a0454410409999b22f3c6688cc702b61544311849d0ad6225c47b80992b36594c64941998fc2063c1a98dec832f000431d847100ea18a47658ce918be5a4c48b88211cd242cc11680ed15d637f49e1848c831f188c660418d9ace00040c48075031a4c8c1798da8831b06246d5800100ea18a40c79341000201d43148c85225206320c7c7e11b51063631f8d9b17f65a4c4108d930c423304205840d022a35da0c4c001271a01d2067c08f1356503c067940c82e7023c4d5891f023905860b088bb1d290476042811c82e308e41028b0512a90476000811c82df0004a9d416382c600046c0416380022bb455a8345158d0576000954e823300047514085810a03d6315808f268a26aa042c0390002021404789ab07560bb423193ab219a4eb439a93550ea65a14a1286bd1f9203d43d2878502e503f600080fc81eb254c8de408f811e4efc077408f82ba023c07a862b0b26119c9ca93bd21da3484a5a815f2cc602dc32186172f1a1512047c11901ea2b4c0478163274a03d20b1c2ff00260fd43a6862b08c608840fd95e082bb55f407a411982321f749cd80f4823303d49c6811882431e1c3a887b48233046407a8163011e47a40ae84510c7a05bc09081ac82df2b846868b0e82c7046407a808f063e06e47238e9923d24e541bb863b265232f4741971707ba23f40ce8551081e1ff42d485a70b9a237a0b0c36902c504669ca816101ea4cec08c815da4ee2a4a08cc161011e04645858edf02ba058e1ae8da882bb42c41b18d448233058407a811921da058407a815d06d206c455c4119811e0bfc08c836906ca2aa20b0d395011e03d474a8467277a43b40a4815f02c236140ae835b1a59058699d8cbd1d06154431e847f0c56164c17691271cf2157c3108161112e55f411f90291cd90586426851729190576047832f08ce11fc3158593171652d489380b70abe523208cc11928c903d600080f51c6905660008e0a82af00046a0414f800239920a5c0011b49048eb6f827f084e221434940fda67a433207ac08f01ea008400080fd023b005ca9d8038821309fcb5240fd800218c431d859301fa5adc058810908a2339c01c90cd267a1f7459d41098002390c5768cb90a823ccc86640fd8002118c047847f05da449c31896ef275a03f48668b0881fb1cd49aa816108ae097c34940f58ce6086a079c00119c903c607280ef800201ec58440e5800238d2067c4412a150306978855e8173000486640b1800259ea047c08f010b00046fc8085011f4e34017c02f011e090a048c0011bf1023e017835114d90216017808386a200e202cc7830abd01260008ec680730004584402f805e4e3400b402f95e200b674a83551ba500860008edc802f00047484005888208d2001c52124f1000601690fb000600041c5805900420014017801702b100be30f80010716016402480b1010a00b423e959d219e391c22a8daf05cd0016010800500020e2c00b861f00060164017803906d210f47344039809200041c580b1002e00bc0018059087a2a32017c0030002) (ReplayFast.packedGroup 6 0x45e58583a315e1044608d8447037a045c08841bd82ba19242a685211371045e08d84810906020c0ae86490b26042c08b822f0e5a30cc2ad80a50b8e0a5c0de88a3085e13447f68fe31fa2477c77841bd8c92046c117872d0ab6171c240815d07da1c3408b848318664b84041810b014a45f40ddd38d21ce4fc4bc98b0b21de2b92088c111234e1cb208dc11b03760572066c0e7019a3d1a0ddd48f21f6111422196ef271a298a0dace3702a20f2a0a0c4b3223e42e208dd305037606d40de81410106057405d86490b26151c8c685432142042c088811b02f253cc1958c33069e46fc12381e701564edc18d8a9f27e24b849728979053a24747bf431b810610c20f3c593010605740a09305037a06d40dd86492142151c2a18179186646341a791bf048e046ca79810b02220cac396837d072619248508547023653cc0ae844b271a05742a391bf186646340de8083085e25e40da872d04ba0d3c3ee86490a8605e42e4810b02220cac08d81bb06361f041e18adf03cd0c6e1b793f106350e4e12e82e113aa54bc56889f286fb097420582e12a5e1342123c247271a1c2a123c5c9271a151c08d94f30e5a09740858111065646341be87050d0a1b7c12382d5142e54aa123d12f0fba02ec16b840b085e079c123831a83cf062c05d814916fa079cbc9881d161621cc24c84cd09120d4ca21437d84ba44bc05d86af0d5a0df41b7978f074a0e4c53a807d1de90e9613a8f7e87471f84587437d96fa4d8a1b7d5bf255d0d3e0e4815c8687039c902432b8c56462ca5a4205a31a07220a0d0fb02ba11340a08c33040a480c2ef87f1223e0e9c5eb431b95f239b41b48ea6840b0504226872902ba4e3461986492baa523ca7089a70c52020c2c991bf271e428418d844d06563f947f9843107460e941d38299040a3f12195d50701760cac12395bf007e0c4c3b54247804a0e349f8870b05325ef413080e71f8a0be45488251048e20dc36186df22a20d0c78e95671e190d0e03c84c71ffd0cae1d2920f208e41242718f12863702ec15b831b16fa483cbc9431b81760adc9b0807d08163bd4adf803f19221daa14ec29905390ade578841515c10506226814102ba18a4324941b046a4e340da82b725f219f4345848682830cac0ae89a70106192418c818326b24c140de8141056e134421787890cfa16f42f2831b0e0a38644f9432b8c921a1411a82b7837a0ada18cc5df136e05049a542e782a60b9a12fc0b907c9057600b83e521f6057208ec123068611c408e95eb069e024208ec35104bd020eaaa973d0106179c1b7940d08921104a07832b07c60df40b1811d04ba1cd48be831886fb5554b9e80830bce5034220844906de5b1c0b1436f817200e2195c0830bce0caa041c0830c921022041c0172aaa020c048434f86a251a2041d73d01050d0e1a8824086575cf40774307aaca0d1a175c32b0685084e22a956504260bac0ad830684d70df41a7836f069609aa24ccae515ce2bcc55f8c3715d10caeab2832a892b0354085948f2b9611240da81bb0d0257ec6db448f8846518a246c01726ae30d2239d1410f4211ca23dc353108d11d65ed835317a911ce648846b086111be20f8e94820b0414bbd84f109ce41da0f1c1e31d4d11b630692b488d711743ca4461967e2dd45b4445b8c522a4210dc1830435113e6688e79188a59fc757443f8afa2a2a21ec75d202510e621c8fcd0d4a3f0221cc6a90d4e3fea216d3b500e910962fc80a909ae4fac47c86e114fd1066ade920887d30fa4696440f883e105c72342038406446a1f4c41f082a348a1bac62926890db635d8bd6846f352469d89171a450796232872f287105e6307925a81f70fc49cf401f84920db407d8e69082a0e2c0e68593038a317c6748ac11062177440e818f2656052400f8eca81f70db462f8ce9158220bc2378b0b26ae36a42c9846721da4ef475d80d302923b7c0f28ecb02f60fa471b841b13421f74996885927c627dc8fe817906ea1e5c3ce921701f608da0f2cac110621ff440e882f1132064c31e85510b9e4344310856b0b4a0edc0f287ab093a128c20f9160879738dc0aa8c4c86db2c2cb9b8b0b04920db47348c5f032a1054585932326ae37f47658edf1b524cac3d683cb1c6d0db676f85cf0aa2317c12497371cd20db4229423788fe49a20dcc23703723a3204cc11901320d4c73644098c52198a0f1c7e11d5105ae4f286450c562e1c0b58675283d026604c93232e6e1a32062c6452365026604c9323237e37b204cc09926462d8c06281e3081e1064ae5818b28364c8c31496370812302a20cc1e312b6103e9918df2881311546ec8dc30bb64de20f1c0c503c6026405d87e10b9e154422993232e6e370a0f1d3231c0103169918dd281334c8c322933b13ca103c2b0948f2b965cf42b781e31086111c22084091856452c9a181f7018a02646e940c5acfa03141df440fa646490c6f644098c521a22200c5cf080108a62f282288803106c0aa83b687833bb4a238fc681473df477880a32d1d0e2e0c9819519590e1e20082dc8247048c077838a8247100416e801701de00e41e0816f01720d440488123070e24a2200c017083603941fac07b07cb01d401c43e3802e02441a5815687bb1174226925d1f06036c1e7410f82662ea4087821c81f323e48cc80f887a3138c81f43158ab6))))) (q (q (q (ReplayFast.packedGroup 6 0xb02179c2f31c6d0c0e3e0846508d60f0c1948383086247dc04484d92492151a17bc0bb059e01d49ac8ebb06220b0c9ab81bb08ca10b43ee87c12f3238dc17382f3836a317c3128e950836436476f42eb87125b6494b83fb0f710ba62fc866285cf155c2c742e3a5f64b6a105c93d04150b3e03a81bb26b20b0c39b83110e3a08b405d82cf02923aec05f864301aa4d5c232914b276a17243e08c5f0c4a0844413882511222074173807703a207ac23782e90bf20b8c91242e988165d5c075892d027a0ef2173c1490c4a084441388910c8604cc10e813f0c2e0b8e28b852e845b44a48a581fd03f608b4099870b043a5e7c1354187ae6e061c49142cf82920c2c16180750c8603549ab81bb268a0b140c1913f030243d41c083dd2c4211a428b8075058a4d6475d8311017e4d5c23282cf00ea06ecb1b93b512e602643e0849d077a3134740840b22dd0b3e03a82c503764d1405d93591d761c7405f9357059e31343108531092a25cc7cd888f179a31840c8868f1cd2594c60442c593361f0433242c380ea190c23282c3058a1cdc8d984ba859f18944b0821085830b0410542c588ca01d4161864317ae46cc54542c3a18e0db425b42b9800e002c46381c2854306ec31480ee853b01ec0724297840e2c1a148c9fd1b550a3683e906909c63caa145d07d20d2138484b427d84fa103c5cb8b8e84fb0fa45a44277856e29a2139cf6f1ee213847ba41058a26041404c412d851604b2135c50f04674fc404c42318eb630040084225893a026207bccf9296218bc4d580f70aa62524b2086470a4206fc2e391770869078e2c7901f28dd0706b6b96e4835722bc808416782ce5bd20accb6b08563bc208cc471131a21bc47b841b0c7e2684a5789ed03161e9c4e589aa813339b404c8d8b03820d7c75340999cda046404c8dd906a64d64753409983562be408c93570132331c7548e6d03c6043457586291c9e0564ace8b95268a3a7a04cc1ab15f2046404c92731d4d06ae0d58e6c843f110c2209090836f06dc54e4213882e380a000c00105c60ba40ad830480030004173828c83e73edc7d884e11f65078e08c938d03c507069c68118835704641b4835d1d4e4d646c541a5a6ae06369df80848223190c3148f49044a1b4449992230a7204420acd3f913e9038e038912d02b207cc07181a5031a04d409980b300464ffc023817102ba04620c6c15901c606940d581f3225a0fac03882730316102c0c6802302ba00e4bc993ff008e05c417b83ab04620c9c1c8966106ee58fa0c6c15903e606340f9815901665e4c0ae8038831b06340aec6410811038e0f98159225a5b3c10983eb00e2443c0f98159225a087c08281710b7208cc0ae91cf2216070400c84b7096a1aec2c5862f23ea00e40719792846707cc896821f02b205c41f580710466473c885824f896e4a0c25a421f84260fac038910f21f6062c13983eb042644b475481190816438c727821f198e5984418886107aa0ddc70e421f998e39b45ca821f0fba078c3898490846701c410983eb044f43ec887421382b21bac37486e50aa907ce0ac83eb059207cc1fe86410c9201d495341f387d601c41648159286a07cc0a181c1042605642a982c925ea19e418e912d257e12eca1f42138d0e02aa0c6c1332bc200e20acd20307d60562084c47f021105be9948b06823b0cf458340e7878e1d6c18f84dd05321c0c13f8f4b1e7e1b2c13b90bb119a3e9c8e58f3d23563d0a065c7a12f1d004600882dd07ca047c12480b100f6032c042873508ca0e84135849326aa0bb405f95ff2dae01141a4968522fa0f5c3ee94e708d2186400b829106c609f2065c14b06b2055a058c0b107ca0924065811f085205cc0ac864701ce119408e95ff2dae0634242816f03fe07cc04b9470831b1cd4232875326aa0bb4161896d067505be08f842902e604740a7d5ff0335047639a8317059e5e4a073c16f002d032e1f28249023e048c03d81730196047400b835101cd047608f875326aa124c12e917d06763d64162851081cf047c08e824e8197047c07380cb1e8102c61f2811f0492020c4d5808f002e05b403d8083031a012431182131042217408f8123016204741ec814e831b0e3c119807b0c5a4cf40c682268467047c3ee81232bd60d1a0c6c62d01064cf41a3814f2aca103408f882110ba0d740b18239031a0f62113c2e506ba0bca008c01102ba03ca112d42b0c9219bc11282328197577c06582b8802301d414b814f0322089c12480ef024607342ee842f239e039414e816d2a924ef4008910a853b0734106815122f50a5e11381cd0fba01d414b832106f20dec03d84d1085e0cbc0ac830d131a21bc43888230b7e42dc08c82eb00fa44dc77842978fba005c01c807b01ca11444fa802085130b5438542758ebe4042134cedf266639a2130c0932605091e90283031b2508b6170937b05ad079e33e89cc837b4fbc7df41bb8c5201d208dc2692372034601f81348197032c1a280d10511032e06580c705410446088811b09021104041815d017619242c9822f186606ec0de85df231a150c11086150b8e1c3425981e726c23dfc7ff90131fe63f9413a86cf097e10c41308883053248b47e241e7a71a08b4a4541bd823608bcab841bb82ba046c0888043009600f4619822f0216120424186490a8618542e3870d0375) (q (ReplayFast.packedGroup 6 0x4d6423295f9070a236430396db0c2a0c4c8fb854308921b949c1414780ea00cc09a81bb22960b0c9ac8317028e043c0adc2d30e15051e09a8509021f481475d901101f31d948074033858601d43219359037611940ad8bd70fa20604019810b021a087409480f909ba44a4b1b91b3021e09ac54881470db248342d887590f4a096c520414784d602ec03a81bb08ca1f443ee8bd70c864d5c9ac90a10a8618540e381f307520fe40a386df038a0f1c7ff8fd729b208f20e3c2752025043e0dd8075225202ec32191b3229611943e887dd26ae4d6426584fd0a6e14fca6e899f212607ca07cc075037600cc8a5812908ca056c5eb82c301f2043c91181970ae617e2087c075037611943e88bd726b2047c17c826b20222a4493092db0dbe404c77a92211fad03e603a81bb006604a410e8107030211940ad8bd7017e0b0c3219359268a455407c810f282e136c96d826a81f306ec03a864322aa452c086810b08ca1f443ee935726b21c2c13592230a7e15748b682010816424c75d8c5f1d2a4c9c8b74033830201d4232815b17ae03540dd914b026600cc894934505ee108404d81f508ae03e40a34033826601d40dd914b030211940ad8bd70c864d5c9ac803303d25a1417682f1038e13fc8d997350a8d071e05d870b038d07a601980bb0266060403a81bb08ca056c3e8935726b2027c0f481c7838e403a0f4c07526b206ec54882ce838f40443b28f7f1c6e054462f4033817604cc03a81bb22960604232815b0fa22f5c161864301aa4d6417c838d0f420ea43cc879f038e58dc60b890905c60264485821105322ea412d833f091e008ca4d840b13c62b3c18a93211f8a08240c586c30066094441b90bb04e604cc03b80750376452c2e484650fa21f740f49011041e206440e885d10e608b4246823f82a63a0a116d359264e12243b2926f086e0f547344211a3aa10920e3c1bb00ea452c099846517ae1e842fc84ff11f2190c2a387170f321e7c51a8509013e02ec03a846517ae1e849ab8aa71a72071c5f3420fa0463fdc7b18fdb25ee400a0f9c2f31d75060603a81bb08ca056c5eb818103e6083c9ab914b0266061c2c081fb2626060c2fc83b5077242bc04f8509055e1124aed8236841f01d40dd846502b62f5c16180d526b2041c10e8129027e452c911858104d6083c8948d371645083e0c08075037611940ad8bd7058604a4083821d027e488c135925f0c86185c28f914b0b02003408681f326ae060c2fc8799076a0ee437d8405078208da0f9c07508ca056c5eb82c30c864d5c9ac81bb03e6041c10e8129027e452c30b92230b02147c1358a91255a1b7c11683f9030507ce0c08075037611940ad8bd726ae452c09981870b0207ec0339313030617e443c83b5077242bc04f844905da0a3a0c0c075037611940ad8bd726ae4d1443c81f3030206ec03a934508ca2f5c9ab81332c6e46fc4f7818329361e643cf8fcb121107ce0dd8075268a056c161864326ae08740068129027e58848df922306ae147c0c1826b0db6267a0c0c07501aa4d5c9ac81bb00ea4d140999637237e060c87a8969076a1e7c1dc82e305b1056e05f82c300ea03549ab93590376119417c872f0e6e0c4418582c102b608fc21687c1051a07448a581f3058a58dc0c1818121ea0264167838d07020f744b48495077a0a6421181f9090a0cec5a58acf0ef60a2c7e286a71412094a0f9c0750376452c3ee80d526ae4d64232818704220b3c0f982e9055e083a174c8c100ce151c01195f706662102107d31305b2487c11b8013172605fa0f9c0750c8606ec8a5846526b24d5c06a82110bf248942b08099030e4c4c05d82c3112a07e4b778439229e083c29a828b03e60bac174900e85d7242c5558f0b21090ba62428583078e405c3be878f11c242ec8a888e90da63f52107c46903f2151c19d938500d2121490f84231b6a374c1078c0a8423061c2e48077029202ec32180eb013e13fc28491b3027a151c0c183bd08160a5455581eb229e206c23a844f10461894108428d885a1f0403a823f06220b040ad830b0e6e0b0c06a935726b206ec232828d12461f7405d80bf0c861ccc8d981330046060c086813d10820ef423484850816444421189a508ea113c8b78d2c851b248c17c80990266043410e800d027e21049118485051a09ac1e3870b0e0a1b7c14c86c31dce3f1435382e920760f4478642e9853e09ec9698f18847f01d40dd81c90622056c06a84650f8208fc1e1979924f20874181423f837601d49ac864305861cdc3e0820b0622056c05d823f26ae08741b88733059e04cc044806705cf10cc157821a859f49846fa8704847f01d43e0830b06221cbc32181bb08ca004c11f82eb23ee0ba403a80bb26ae06ec265914b059e594c173826b0df610cc1e0821a85cf02ec7e2809f0a1210cc9f7821a859f02ec21784d11efa0b3c0e8809f0a1257a4b1482af12390b3e49181c5126908fe79b90aa8417163c1738615043a082a0adc737058601d432180d526ae4d640dd846522524d148aa822d276a0bdc3e080232f32045470a848d1d0639e411f815b1f0d0b06188807501aa4d5c9ac81bb08ca0b3c1609345276a1f0417b80232f32045474a42f7810e2202160c0750376072417b8371043a02ec167807526b23aec188873705864d5c0dd87dd0f820c0c179858f0c2a) (ReplayFast.packedGroup 6 0x114bc941098df2109c08f85e701ea0c140cd81a302123d3413f81f1242e0b5c21d90bf1e15068e08f97931e1257820cdc11f28be433c0d18285033500b60468113056a179c01682f1084e09fca1b81a70db61b6477941bb85be0b8446081ba856b02e408f81130eb6048c7f28427002104867ae822d1ec5045603d817282270a3c053c0a71a5a0da46e393591a89029e1b1836706b236149ac8e94812f0894835408d812e023408f80a7022a4d6455640a7812e179c04680a7271a0ba2053c11f08ca029c23f82e6812f0a3c046c11f011a048c04b40b1802e0da4058409783fe3f92046c113023e179c07a8097011a450c32181212332499a090d26522d5044e2f3830b271a044c26782f08213042415a8121233d0c2e9c6802c859b48ec1664309a1f65d2c87d8dd321f60d34a3f430586064cec87d808303731ee4346901706a206e2016c7b70059045608f8f1f02290c0e87d82f381220d4400b42f18f72405c175c1b906d209a2174c2e906c60d9c1ac8d8285d30ba41b0836919e50ba657b8d2a85cf047c4d587b9202e06e41b182e39a461eb46a44291823e26ac3dc901703720d7414842d99e8a08b47a5415782ae00e41b18016859f45e414342c985920202166c8c108090b263f68802858b4b2c98f94f504d50b0e776931f1f8d0b068bc827484cb0994585421b8436400c80d820b1fed09467f98251201909961328aa885530104127421b8552086c1288ff0855340041078ff4854349148a541b18c861a8208ac2a1022a2a740d88abe822b04541aa8d02854334ac08a8b0a851f005c1b18156851b079c935408189ba0202145c4dd09510a1e26e84c484eb1374261427389ba130204cc4ed01310996377809884a713bc04c425189d60262125c49f013101e603c8098847b175404c42378b9a0262116c4e90131087627380988437139404c421189c60262107c4e10131082e26f809881f703ec82641a38852068a0bec50302f90826320831882d7073420e415f82be05aa0d8c34d036103d608f80f482e7047c0b941f9a36201d20f9c2a1133d07ae334807483d30a84bf741e58c7e29320f0c41b082a343a0eecb3f08c22d020e3c62b11de00f486440138026092a0dec3bb06d60d2c15441bba5ca09aa0ccc5db013106263ad801083030624351417d817617b4897407d80fa026200ec11f01761ef400e917c82e30c4439c41698dba051e0cb84da827b2bc420d8ad2822b0d8c08a412b883a10cc7f2411586ce0d346e840db8126022401140d580ca56b447881c281a301ac51c40cb83ae0ac48798fb080973ed402581d303ba3baa025cf8b1ef2075c77240338066036c46a804a809f05f4065404b81aa013c205803301b64e2405d846501a2013402583131286107206ac04f0066036c9c480bb083a00cc003846501aa511c027840b00ea036c9c4935904ca0c4c1e7827d0832492a068c03301b60344097804f08164e2405d81bb04d610741328115079e0794265895881a3013c205803301b64e2405d952f0839016691181970ae60162027c03301b631ec01980db009e010409a404f80ea119401980db2712034418b83cf0376013c7f2843315be1f040e440d181b6034208ac465022a012c2398140822b0264003800b009e09ac0b8817d020f488c0cb978c81ab036c0f0812a806700cc06a813081f71d8482840d5843a01d4019864301aa4d5c9ac81bb22964ed409a85c90fba01dc0a387c101f60524007813f027a07ec30b80bb0a7205a4083840b03d6206c411811503320516aa0900e822b14241444107826a161c7f2914b03f602ec086810701da04540a28181243e4d340d7ce3708363a520c0c09f1a890516076810d229607ec05d8115028a027c9a680992a8213448078d13080905a603a80330376087407d813f244604d48a581fb276a051c3e08737020e0b0c23282f9059a06042f581690132487c0fc89ef1fca0a2c7e2829908720e542688253050e20f4a8788e70ef61e420c0c033026a01d40dd914b01f607ec05d8149276a01dc3ee85c9021a161c9ab93590306060420589e3059207acb1b881b1046066422781bd06ca32f474581af2e6106f623a92c71a59066675d8c5f258e3a520c0c033026a01d40dd914b01f607ec05d93b50fba0434076858726b24bfc7f281151a8a051668583531a590456237841f197a374c74c87432c7903ee03a93b5028e1f0439b872f006604d40dd914b043a043408385870586190c06a935726b2119410581150176051479b85f9013e142427f81812bee150c30a88d907be03ec1fb81c70612086c20e81bc830301d40dd914b006604d49da821d028e04549ac864305861cdc3e0820b08ca4d5c06a8587020e04340a28f370bf213fc284809f070a02ec0c094750a86185446c83af238e071c12282e6830301d40dd914b006604d49da821d028e04549ac864305861cdc3e0820b08ca03542c38107021a051479b85f909fe142426e872f071247dc37685390c2e45b42a18583146a405c7cf8fff154e22aa0a2c485028a10c421795d72f1e435a0a2c1c72a55045603a93b50f8204d40dd914b021a041c2c380d526ae4d642329129268a026c0fa81ff0e1604540c084852b1608dc8a7830907ba181a08ac1ff03ea44a491d92230332405c0a2840503720efc08a41c7887649720c0c0750c86))) (q (ReplayFast.packedGroup 6 0x3f9204cc6ff0d5a1abc04c86af0d663f14065c395202902660f48e3680ff09747f9407984663ca202dc2e91e190146823904904223c4a00ec1f50d22453200dc2990e021ac416a82cb0d663f14028807900361abc10981f10d5a080412a88372176454414e8f19207641747c3805523d60f1c13885930f7600b43be83d31f620bf40fb92148037014403c86b31f8a0b2c16a86b10d5a1abc38086970532474400d90651e3240ec8348f871f620c0409c9103259e073c950906b003a15842d985f88037014425e80790b921acc7e286ad0d5e1c0433c829900b601fc84e81a700363e3a03fc2cb00a2474402d80cb00f21acc16a86b103e23f1435787010d2e0a6412a8301107e201c43e809900fe073407884ab0ac217e42d981690ace092a0b4cf851ef2440c7ca40f182d20a4401c40cb80aa014c7d64099803a01f405d405b80a201e435982d51f8a1ab43578f271e563b9418083990ace42040b4829101e1014635982d50d6207c47e282cb0d5a1abc37f87010cfa1a5c14c81fd00a2090402d8f271e4609542b1883f10fa12ac0b48291049200e43af8f290a7e578202dc05103fa0264820908904aa20dc85d89bf211614fc7b9805b24de0f1c36a90e5211d01460fe906120ca3c6481d8255060220dc41f90bb100e26fc833853f1ede49bc02886d5033241ac2dd80ca83fb07f48308f19043a41720fec1fd0132084483a41fd9e3a082c79140798d660b5435881f11f8a0b2c35686ff0e021a5c14c81fd05ae02ec1008255106e20fc85d887d05e2158417982490bf6164c03c84ab02d200e403e835505c501e61008255106e454478c905d00f209c2179c1fd05ae0bc43598fc505320b5435881f10e021ab41008255106e42ec165829d1e3240ec82e89bf115a08cc7b786430a724892178c6b31f8a0a6416a86b103e21c04356820104aa20dc8a880bb0bf2164c16582d50d621c041788f1d1e1a018413842f18b261c0416a86b1059601e41388ffe85d340ec108903e846708cc83342e39e3a4c3478642d78e020b8c38081fd05ae16bc8f342e383fa15ec31485fc85af07f416a86b105961ab437f8701029e00549c2833b02664044af082d716161d7c83342d785aa04ccaf0803905222b0a00ac535159e005200dc567039e006a148c1690d621ab4472845b0685092e0e78fba84833cac04c908c8397072c78e8f0d25663ca20e5c211046626fc81f416982d21abc35681e882d301d43598fc50496072c380822505aa1ac435686af133605a416b82130a4e1c8414882e304820b9e01991ef17ad0b8e0198d5e848309041cc82111dc905a60e5870105aa1ab40b481330a7e0b663af901282d30b540b4876322ce426a0b4c2d51e4e0b5c04c816885af41e41088f2684971c04125829d8e020b5412e42919dc608447a9425d9dea08447ff424b975222fa0e5c24b0e0208940e586ff084e2ecc2118e37053a0a44b9b8e950492047c94f839b003e0972148c29104910a7616a91f485231ac435782908397072c37f82490e02089416a86b10d5e1c34016829104d10a161928efc84971bfc142824883971bfc380822504963b2c37f81cb0491092e37f8701044a092c16a840b0d661ac43578299053a149c7e2813304922f74085810d1336335c6f584790492047c18082551b3220ec9ab8855189a45bc1b9429d8e020b54356829d01323c9a14ec6ad0e021bfc124816985aa427c844865f02662ea40b4429193363b2a142c6ad0d5e1f7493d4271898e1b5c7868211207508ae8d593c1244609aa0a6ce8b04e202ec142825d277a061c3f5814904e24e942e489730c564c6c0a683531aa204340998077103e11446b0932b0456022c2fc42859cc2107c1158ba91a7509c69de90ed05ee2e1a12ed38d1da50946219970c84833e241cc907c847f411c7898253209908e61128ff28467084483d422b8c5617d2109d07d1e560844834420f8e16055a102c7c12631080677d8ff9042240120f8cfc512ea00dc78c41dd85c634ea0ddc22d1de906e627b92e1049e136a092c1251de9069e844907913323ee20d1c23f1869066e9778a25026905d6128900e8213182c30691810b79023e0a8829c810b0214048808f0eb6004423f87531dc1023e042808f007102169cb87dd07e6119c1fa8039010a253c3ad8011070e43b4a1593bd230e035c05d834702ea0f341ad824d04821144a1e89a110de26ac07b90b705f64bac2fe95bf021105d69aa86bd02e9055e7ff8ff3041e403a0a7c06f02d1049e176847f219e34ba090c24306ba08e2084c07d0211029e09080a72ce50486053827c82130664084411383ba044c68e84111a21044e5ba8212814f029c15a4109844a3c6a058c2ed28ca119439a896c803b00742f8811f05e6005c1b4824902ae2bd4058408f84920d840a5408d811e26aa016d06b20fe0844796401d821200b415a85e70226023409080f5060a0734bc995e1029e049c115801c824f047caf08bdd01ea5e4c1488753040a45f43b6825d00864df416582008243042401682b50bce17b4089808d037610a409088c105b606e4bc983db247d049680782531fe5048611992e505b63bd4093812505b204842db833482130ad42f385ed0226023421381bb056a0234089802d02120c140cd80f5029f047c0a7979283371bfc213827f05ae066c9ac82708337) (q (ReplayFast.packedGroup 6 0x6740ca8fd7248e3bd2125c5b309161e2c855414780de051a102d11f024901d610280750496006c36e80de849708140ba424981c202e203ac075040b447c08a81f7040902a603690c680471174a9780a92b0a008a123d0871ee6475c82042438eda037400d4241a4ae2f7409940df81be403211fc15f01e607dc285816d0e1a16f2119ca93272233a20fec317048d06e628681fc802f048400b400183720002118c2e7000105360a6800084530aa400042238542000210ed2dd000106c60d8800082fb05f400041c7838e000208cc1190001086e1278000822304440004215923e0002108d16b0001080e1018000841708a40004209a71e0002103d05f000108068d0800083ef11b4000417982f20002062c0c5000107b6204800083cb25cc00041e1842a000207ac0f5000107266198000838344a400041bd94a600020dbcb6b0001069e8c58000834b2f5c00041a1939600020ccd6370001063e4648000831b4e340004189a7f600020c3cf0f000105fe774800082ef22d40004173a49a00020b8d1bf000105b6335800082d345fc0004165a36200020b1d1b30001057e320800082bb197400041598bbe00020a5c5ed000104b62f580008257179c00041238bca0002090c643000104563138000822717c400040fd8fce000207bc645000103ce331800081df198400040e78cbe0002072c62b000103863148000802f403400b809d000245540cd80df9ffe082c7f9401781be005c92b40df800202748aa819b02e90376019900881b310cc23b40d7811e10cc07d40d5894e21ec07840cfa0d63cb41299098818f01b413540bd8002010c006813b01aa46fcb1b862b227d023e0b58874801f00049ab818d0122023c00740b9a2960002047d3590001003e000800f05060a0413f941d26ae063423182ed0a52134421780b9018e033c30a844d066202f42ad81430aba1efc04740cf800214a40639357031a003c13f82830502507406787b90e1a035ca3e85df0bca12e4052801b04d5035e000800f04fe14a4a0e82810506031c0678001001e09fc0ae87b8819f00049ab818d085e1344231862b2cae000404786410b821794052801b05c2080c11f40c780024d5c0c680ba817300049ab818d001e0a04a0e846305da111c34a934e811f023c4d540b1a6be0002057c1c90001023e04787b9038a0bac7d785ab06d20e2a048c12b0175003e0009357031a003c855408f840e100c7d7400f801e291c37a400fa85600049ab818d277a10cc0074085806e4b52007c00108c618ac11180d705da11fc8939357031a0ce419b800f080a0ffc1c28127140e01bc10488ec80371c2c00d870480f70abcb4c8b9c800300041f2406d8082024201cc0930121004e965806d0a8d0046004800700761402000c28f0026047c18180b900020eb400840138026578400982b500f6021405c82dd0606047c047803908663dfc0bf8019085e5c9c3a996df13a5004e15a807b010a02e416e8303023e023c01c84331efe05fc00c8013085e05b490780af2e4e1d4cb6f80e10296031c07340af856a0b7408f808f00f63dfc0e09142810b0ad416e808f1efe00f4021979280730ad416e808f023e048c7be8039008600f40d04039856a01ec08f830302460b740478f7d002646d47cc8085015e00e44d540af8172047c4a98000810b047c03e953c8073064c079401188ce00048c290ed0c6252d4b3180b70eb60044000803900f605cc04296ff0385021605790ed0c62119c69094b502c602d418f875308fe02140968340815f43b49de863108ce02bca738001143a1e742c087970af2545c07b896729d213640c0925f0a16086a057c0390c621fa407e401786ea005a03ac76d02e9005e03a8016814f1c2c00d90e68123011c09a40498f720a5c80b402180c20b02000c0ef01ca005c16e80490312005c077800102aa00840c1941b1356173c05740218462000200bc2b5007100060778017014e26ac01c8123056a1d6c008816d0002060c79b8f7d0866008407983070eb6004441083510122079409087531f9202c2010c2e505fe0bd412196930c7e208485981e51566093200bc017007205cc9de81232dea55243ee89c5010a03941ce8451091221bc85980f32a0a0082053c0170072039402480f308020ad416e406591ba006c930400580ca029c0d286450c56033c0af88ef04420364069892b0009029e0328115108600e2032c06507ea0372032c0dd031e037c06e818f02ee059482f845f1dd202ec08981590f8e246c2948065001a01c405381691eb23f441918a99054a3bc20b4ca9b036d056606e818f02ee117c0ac8ee88227037482f843081bf0ecc0c340dd861243b406e81130072037c5544159955a1ef4af240df817e0ac415d815901be09420acc2bb0562294c21582bf2d363efa089c0dd00ee248a06ed0ed0176056406e90fb022606f400b411381ba46e406c90fb0c56294c0b4842b1de20b0c0f0811282b302ec01c80652fb6118c83981591536044a0b4c9f1234a49640f6822080cb05a403289bd2b9a23ba0b4c64524b208d403184412ba104e635c8170811f023c0b6410f8ee6043a078c02b0562020200dc01b0d5a1abc93d86ff04bd032e75d8099844a3b2a00dc6ad2022006c35986ad0d5e1bfc04c8fc50fd2116c0f480f101963f92078cd670e42389204cc0990036) (ReplayFast.packedGroup 6 0x48c02994f90cf2098ca6b82db084601c411381c481e317e42da92ef04d5036609680b881572bc42098ae0812304ac4d581f50b41023610a808c80bb1b1c379916500b901e67ff81bb201d01d6975921080cf0e2c72e819119b9018e2408063046901960d98ef480b704842a140518bf2001e0c780fd025a052c00380ab01763bd4385807d04ca403a003c14b02b204b40c78009000e0904460803f0a7e043484987732cbe00cc06c94d91a1100fe099813100d25a02003c12d000e1c2c0488156800f0244096818f0012052c00381350027565401f81fc800f0244003801301e209aa009c12d031e04f400380650a85001e0c78091025a00240a580bb0356001c028969d086605ac094803b00ce3f14823904f206e3dac97b9048800f0564096811503560a340c78065016e185404880092516004c0038075007601140f1901100f23f1435791c906021b7c5a5805b134a099a009d32b031e019405b875b0012047c07481b51f8a53543cd8013025240440f8807900b6269414241b5816e4cac07482f9031e0194004811f0d661c2436f879b0252404403c805b24423bd20d5c091025a055a048c12d031e00240a5806d2b2a15f42bf911b022a04f42b88617016e0244995932f01d10146219816b00a1069685e869e832b349c0c98c6c827f052c0898a2481e304a4108405580d22b3c8cc40538226404400f809f0a12014c219808f0eca4132029c01f0a1203c409685c90226048c00f809f02ea0016219808f00a63b2c00283c918bd014e7658e951c6e055467483b7029a0f24629401f803e044c048401f9dea044c096801f04c200ac0ca8132805704cc0c18185027e03949a4822a803f074414c8133026a072c80881230226047c02a804304da007c3b28fc50056014c02b8fb709fa3eca00fc113025a060c9a48219003e069202ac135017e044c0e580bb202204b402a81f91c6e4ef40198c5f1d9606bc31184591b52085c180931480ab06d4099811f0eca06ac7e2901505b2403c0158a0f0a7e015402b8fd483a30a640998113039602ec808812d023e07440ed81b51f8a0b64015853f224106d69de81b483b707e401981da83f304cc08f8fc505b200ac29f80571f11076e79a8da883a31e341f981828397072c28180f181fa1de2015c02b04aa20e407841cb82260244502813283673dfc0d5c1db1fc906569de81350166062601980e882eb044c05d415b80da48aa0a3c0bb029604ac43441458a0a2892000c0690082000209ec15d031d041e3f28e9881bf048406f81890335037e0ba80df03d6033e36e801a80cf019c93640998db2006a037c03301c204d409980b30132033c97085750b0209ac03781e2819f02640ac814b026a04cc059803301c24ef40748f61001601b4063804509b614fc46086790d061b9cb02818d00b20ae439c80cf03d2424c0d2821f04d1026609a8133016600cc070819b04d601bc04c93bd01d2002c083409980de02cc019804301d22e1c0a285f8802b034c01991e501c216040fd85f902be08240fc8009028e056c00a80990279056e9438156828f006c3859417011225720a2c0e1032d04f63b990931b51007e2c08113024602ec0c196f501c24e5c3e2820d296a047c0a6801f1d29026684987730b023aec09e8099250e3fe209ec3011f8900069288000819b051c26a92230aae17e203ac00b1851002601680fd019a090c00490c700ea03740ad413983ea185c2d681430195033600490c7005a01d48a680cd23a20492066c009005a01d48a680fd218e09ac032942300361c2c36f82f90d060a643e08213032a211488c80cd02720b4412d979300a204f40a280ba832b016c03c81cb137e3c62004c0fd005a01d400480a901ba090c0adc99902ad002600580fd005a01d40a280090b6a040c011d0fb005d002603a802d01fa0514003800902b6332405581570d5a439ca11801b0dbe0a247f280230f921344925950082b73ffc0a28ef504ba08b47f9900f0406447c2be942300361b7c7e28159202a0be43618fd70d4e37241e3829e828b052c0fa911f024a3fcc8e8825c8197493c33a81a8807b4c4ca40803d00c712040d989408093006406981c6805b03f403a8049005a33240658f9e805b0124016824302ad00b6024802d2846055a016c049005a151c0328156805b0124107804900ea057403186b906220514135979321ce019400d86df05a200b4202854324620a5a0a2c15b02ad018e3e482f90532051403a80e700c6484499b81d1009205740ab947300ca46b4bae8312828b01d47e2823b0092057413586ad21ce019400d86df005a150c03c86c31dce016c3e086150426171c3be80cd0d4e20dc3fc8677217609e413d873f078e09a2066c1f12e063f12065cfff04ba3bd47f9822d25c2403c7bf81cf02f9012603a815d0196037437384d5019a43ec11a8481202e0124346835504d1033606580dd09aa26ac03a86dd0dd603340a580bb1f3e064c11940cd80ea1c7488f85f9201e06ac7cf81251fae07fc0fd83971fc9032e03a815d01ce006c0ca87c9019a051c099819d02b22b3c0548ff3028a032a066c205019a088469094b5002a4782102c01b0409065600d8075032a0816095814b033a08120cac0bb00660be400d80750e3a1f048fb824b032a06747e28203024906560d5900f1f3e1a6c12589ab1182)))) (q (q (ReplayFast.packedGroup 6 0x142404a809f0032048c0318013201e0af40124013800204b400c809f003a0104045803d0025010600c80011fca0f1c284803f9ffe00047cf82b3201e2a9c02f8fc50d9248d405685a1202e405414388eb23c500f60008509013e024401e803f00a610ccb4c8c66807f3f94000850907620acc7e2403d800202bc04a815d00c6007404f8123004b00cc07e8d4519fe3e7c1af81948033000400c803f024602bc0ae803d003a022c04f8025025a004a01fc01d033e0192012c019002a00040128fc518ce1424b0e40258032009480782bd1fc9009e87d809b0589009614c80010246024428482a300e20b1ca2390fb0d21006600080151ffe024400c8509225a009c9668025007e2692012c0910002009c9668509004a00fe09a8029807e5a72012c0010a1244b478680610dae140c78c8fc503e204d40128174804f0004284813500020b4414c8509225a3c3404880bb0002142428181f11f8a018436b8f19004b04cc0068ee5003e220c13a401f8d5243dc88c947705150066000812d0122007c0008fff00323f140918091259a0094282948f038a0f1c1f5914f08663fcc7eb900f071a00dc0d291ea804b005477a4019800204b40488019003f027c135813500e603c200cc001024602449668019026a04c4057808b012a14140ae80e707c2091409c8539021d00660488001259a04b40f792b101620004a258053008a23d415680b501d1004e0098f7e802b3ffc000809100ee00a400d8025025a04cc09a8015004e09ac00c8073045e007c078804711ea4aa2013c077026a0244896802705a2011495c969d259a23d2013c0771fae1b5c02b8001023e25d44d282c8802b00547cf4025802a3e7c0148077020a06e400d8fff000200940208027022a50c409a4027800202440134041805201dc08281b91ffe006c0128040804f05a40cc81c4804b038c03b83c707ce0fbc021802512ea009c16892df1e7600fc955404387ce038c3588299134a4aac02692df01424aa40218143007e0ab4068812e808703fc25d4025823e0094820915f208501060488430804b015c000811f004900fe47a951080330004096979d003e048c00c80468053024405d801500523e7a015c0332dee07a2014c077026604d400681b2802b005400d81d51fc9009642491ea802b01dc00a82b11f8a4c0c0008025025a00541588fc500ee00740e7802a804b00541588fc5031601dc0488040802b062c03b8091002a00944ba8029007e010608292df009602ea01fc077000204b4015c0911efe0ec4015401d82ea000200ac0150037024405d401583ae403403b8135039e3ffc7bf80bf000204b40918057023e0204402911921ee0244021801500a6060c0c2871d2f3a0f6c08181371fe63f142cf859b0d52035411d828b0c421fbc28d8856802b00041c683b507623f1434f82570d521a9c84b850320d1004e69c815502a634644988be6800f1df43c940018122037c0038001003602bc049808901ce007406d80cd001200540ce8033002658d200ac01b015e001c00e80db0122037c0738001019a04c404981590312006c05780152779007600d80af01be039c000809d0202148402a854880370104000813301be053c07380ae802703842fa90ed08ce0fcc069890e8003004c00e801b01ba026400380010a8e0144169812903f9005606f80910092001c04480e712de43b400a80090461004e000815700a202bc03f8051000e0b4c057876d000207f2003c0070e1600fc03780af002601fe094879a8027001c385806f015e1db40488001002501be01f8051800201fa01fc0df000e1c2c04886dd007e4b4429f86ad0eea039c0a7401d8002055a003c0df015e039c02880010122055c0cb803e8003037c003801d0002037c970806d043612dc0f39016803b063406f92e102b601b4054821b096e424c33c867b0eb243eca6084db003900060ad8001008301bc06f4001831a037c970815b008208a4000826901360072003c0070335027606f809102be04f4059406781ca118c09393368077010c0b381272a1900e6005803b038d007604e801d02ae014401c80170bf202ec2bf90c7202203e462f8067014e38dc0a88f7e814f15fc2be84231fc1019e0e280671f3d02760ab80170bf201e62bf93bc803b005c0ab89ab00f200740209229096e168433e88ed0a8d026e07b806280f70a64219807a80a3005c028409781c203ba048c01702fa037a00bc113029602440c6912f002e033a048c1130356005e0fa801680bb04840f681cd0296044c0a3811300ba021e0c680ce80bb092400bc0170296021c0a2805c810f044c095818d24ae029c048405d8226055c05781ff022604ac0048ff31f3e4044807869d00b9005e057818d002e027404d80870256052c0ff870b027e00b40da840723320b348498ecb1d7609a404b41b5813a005c0c6809b0e1604fc0ab417d81c20702057c0e1015d0496053815680bb039c92b88c1080e01548078fd70556405c21e805c819f01fc0678124828f05f40a2814700f106ae0e68079028e04920c7ce550f5a3afa0a6c115029602e2081c14d135502ce2fc80de808f011c039d79d025a16da023c047026602cc035800d126203a421f932e803307340e28019025a001c21182df1182080c1354019826a07342fc81e1039a1a440398103126200640c440f181e2) (q (ReplayFast.packedGroup 6 0xc07a80bb031a000c000847d0c7a154407a8193101a514c8e18831106a1cec3fe85a5097a016c28b86090c423aec0c78fbd277a43b4233803b1bc9000e0008af10002000c5818009029a02ea004c18d000200240018b0300162b4cb2f8b0b06be2ae40068ae10902587c1bf839f061e0bbc0278766801b063400080031606002c569932b15062bfc31287a1022e2c3c20a89eb21b221bc0a488f7030e05ba005c18d00022c3c08b80031606002c570800d0176277c0b889aa801b06340008009001a120c017400d831a0484000800900162b8408b8b0f281a047411a400b831a00040048b0f08e2045c57f8ef9090202ec393839b150500260c68001022e2c3c57f8b0b15260024541835f08f60d4c55c8acb00162b4c942840d155242c4570400b831a0004585835315960d7c55c90cf031a0004549800915fe2c2c541835f15722c3c23d8003160609dc05587db155100260c68001022e2c3c0018b03001a02ec00f8ad30bc205ec583959d15c1000e0008b0f031a00040018b0b06be2ae2001c18d00022c2c3f0856115fe0024295800b1526005c4d580030471005e0c680010012003405d8b0b0fc2002c54996170802064c5708ad3253a433c565400b8002003405d8561001600945834009831a000458587e1150611942388aff001202ec1cd89d715a60adc1bf8963005d00260c6800116161f84232856101c22bfc00b80270382006400482251fea3fe411b89ab010608cc02e818b0ebe470a013c121002e025a012c18d0002119c5878117036e585c57040218242005c079401f8002114408c401d8002096200dc0e5235d00660708140802b0034b784013802200e2006c0010119002e51b8110800f000403495be800b4504b2f80d90011000e23e820a800304840b280030002048c26481c9044608740fb8179001a4a8c0d8810d012a06fc8ee4003885a0484000809103da00cc00180050532001c0298433023638e47e34007853204cc08081350066038400087331262004c07481e9001601143cf8059018e51744d24005800604cc0868101026a00cc070812103da00043998005126203a4005801303d201640034013800204840b1813500661ccc4988133020203a400580e10f82004c29b802b0d5a031a002c0330242000402990090f920f6c8d49293000a005435684fd298d005604882e105b644442174005812238e406b8d44800700cc000809f0006351467f835f1a59000e000812103da141428484ff012a027c01980e10e66000c3e087c500a624c43cf930f000a148407481fc800b00043998931012a027c048812102c6185cada805b206a58ec14a914e800704840f68001000607a40294003800204840f6850909fe025404f85c9006603840b1873320124ff43e488170e72079c0028015000656d200ac0010e6624c480480910242058c1e1853d247a0a4c8a740058002025404f8091017604840b1873302d610cc002807b01f644349008333065a232c91e8d5907e2084447c80b71485004e0608616801b009408281b90d620034036816c801b04cc006819900010036035810503721ac4000800d01221a440e1919d02da54740a1925f0b1500360dc8001018a01b4a8e40078036004c7ff8001000e017c006850b020a027c00a81d90b2e3f940e98f7f201e09cc35f88831f8a44640188f47294602e200ac01320190036009900d1ffe001c02f818b0036005400081d90b2e3f940e98ef51efe09cc00c850725be220c7f98fc521ee0074354803705163f5c2b18a0f2029001e01e8f9f002600547ff800101c6001c7919041013e025400c86d700c2003413a88891096007c8438247054e008200fc0070026024400080151e46025404f8019001a032c09d8f8b1ffe038c82080610dae09d4444884b110643dc00d8507259a418401a80290252009c7e2829b003d009e83080ad004e09bcaeb908d092e27ea014c1311ee600a4a20926e800f004c0bb8fff000e004c00080151dea027c04a80190082405c2ca800d01c63f5c0a481f7012204a40108aa70536141c7e292cd288a3fcc013826f2bae15949028eaa80431b5c0008021078e00fa020d275001b07dc000819925460424ad9823e800f00540038133026a0034772400780020244003813b017a476407540078032000404f801301c63ffc7c286d700c209d444188e300820a6c1538fc51f1a1acc056850704de48247c98f87071a001c7ca404180023ffc00980e31f0a018436b82751112212c00c81f700424c34937915b078e0c7c7ab8f9123ba4a8c01fc0910216071201ecf9f1fca004c8068013003600540ef8ef51efe000404a8091007a03140b9913e807b04ec00080950116027c04895c9233a057c10091b5227e0dfc0198558804f4c4495481b8803b009c7ff80610002027c00e80130b86030a00ec03d078e0a6c00e403d8002027cad940278002141c04f801b00263ffc2e78597004e06047d8920905361ab404283011f71009e2e785930002027c048843100020254045809f0122026c8ce81a90536050ca228d38804b07dc951401d8dae0b3a00cc1eb0027005477a8001013e004c01280190002048c04887b903ba10c482940198032004c0128001003a14142848095013e048c3dc8fe51f3e1684553803f004e064466f40258002024404f827c80270004057815d003a) (ReplayFast.packedGroup 3 0x2940349229017201e40ab80990a8d002600180f50176001c0b88103047a01f477b8079010d001e09080f3000600040048199127203d4003817f1222117c03a8086800f000c000818d127203d4043801324524534003812514fd00260018009020603d405d800b19b2064c7cf81c50d22006c00e8067034e3d7c6f6400b820643b4a158ecd037a0f12004c0030012002c1b48e988017063476f40098002000c0c681030172172400480f50176154422990ed00160054486800f005d002e0c68003001606b4723400b80020634001846721da4ef407a82070076248465e40098b92040c004818d00063a641b48ede8013))) (q (ReplayFast.packedGroup 2 0x5644b3093af28d652bc4d58e4703161cec07687a7033202bc016894503425aa403e875503e6068c0478433014500360c68003019218941a89565104621c493b818d000627ac3918369035e37f473490cf02c1002e0c680031d760da473c4009800206340114007800e036400480010006063407a80070022) (q (ReplayFast.packedGroup 1 0x6001800b004202ec004800d0002208ca7196331d06001470a4001831a000c0008009000e008405d800b001a3a5465e88fb105e0d546e98e99020e) (ReplayFast.packedGroup 0 0x3ca03840c68003000e000462f83691869)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39318 : (runProg 6 (evenMask 217) (s39318,get4 s39318 0) p39318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s39318 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R (R Z7454 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,(R Z5104 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z164,Z3642,(R (R Z7775 u40 40) u104 104),Z164⟩,⟨Z968,Z4763,Z968,Z968⟩,⟨(R u93 Z1591 93),Z5215,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R Z5734 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3886,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1108 24),(R (R Z4875 u102 102) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R Z5326 u127 127),Z1854,Z1854⟩,⟨Z2670,Z6793,Z2670,Z2670⟩⟩,⟨⟨Z507,(R Z4212 u96 96),Z507,Z507⟩,⟨(R u93 Z1286 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z5459 u96 96),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R (R Z7473 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R (R Z4610 u60 60) u102 102) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1437 u60 60),Z5131,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2334 45),(R Z5620 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z993,(R Z4790 u102 102),Z993,Z993⟩,⟨Z1729,(R Z5246 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z5778 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨(R u24 Z1152 24),(R Z4912 u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5358,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6850,Z2750,Z2750⟩⟩,⟨⟨Z539,(R (R Z4304 u60 60) u124 124),Z539,Z539⟩,⟨Z1333,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1333,Z1333⟩,⟨Z2209,Z5495,Z2209,Z2209⟩,⟨(R u126 Z2991 126),(R (R Z7300 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7605 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4699 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5160 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z5657 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z255,Z3763,Z255,Z255⟩,⟨Z1009,Z4816,Z1009,Z1009⟩,⟨(R Z1787 u39 39),(R Z5268 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,(R (R Z5840 u60 60) u124 124),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4111 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,(R Z4941 u96 96),Z1200,Z1200⟩,⟨(R u103 Z2023 103),(R (R Z5409 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2792,(R (R Z6935 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z559,(R Z4378 u96 96),Z559,Z559⟩,⟨Z1357,(R Z5062 u96 96),Z1357,Z1357⟩,⟨Z2238,Z5528,Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R (R Z7401 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7741 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z923,Z4738,Z923,Z923⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5189 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2482 u104 104),(R Z5697 u127 127),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z294,Z3842,Z294,Z294⟩,⟨(R Z1041 u88 88),(R (R Z4846 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,(R Z5302 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,⟨(R u24 Z1217 24),Z4975,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2136,Z5437,Z2136,Z2136⟩,⟨(R u24 Z2847 24),(R (R Z7075 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z585,(R (R Z4459 u60 60) u124 124),Z585,Z585⟩,⟨Z1389,Z5082,Z1389,Z1389⟩,⟨Z2270,(R Z5554 u102 102),Z2270,Z2270⟩,⟨Z3273,(R (R Z7434 u16 16) u80 80),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R (R Z7459 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R (R Z4552 u96 96) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1412,Z5111,Z1412,Z1412⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5595 u60 60) u124 124),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z173,Z3651,(R (R Z7798 u40 40) u104 104),Z173⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨(R Z1629 u16 16),(R Z5224 u96 96),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2514 113),(R Z5739 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,⟨Z1128,(R (R Z4895 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1864,Z5336,Z1864,Z1864⟩,⟨(R Z2678 u124 124),Z6807,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z511,(R (R Z4244 u60 60) u124 124),Z511,Z511⟩,⟨(R u93 Z1299 93),(R Z5006 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z5469,Z2184,Z2184⟩,⟨(R u113 Z2939 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7488 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4620 u102 102) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1453,(R Z5137 u127 127),Z1453,Z1453⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5633,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z191,Z3724,Z191,Z191⟩,⟨Z997,(R (R Z4796 u60 60) u124 124),Z997,Z997⟩,⟨Z1736,Z5252,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z380,Z4066,Z380,Z380⟩,⟨(R u24 Z1158 24),Z4917,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1945 u40 40),(R Z5368 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2760 u62 62),(R (R Z6859 u40 40) u104 104),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z544,Z4317,Z544,Z544⟩,⟨Z1342,(R Z5041 u127 127),Z1342,Z1342⟩,⟨Z2215,(R (R Z5503 u60 60) u124 124),Z2215,Z2215⟩,⟨Z3011,(R (R Z7306 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R Z7697 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4711 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),Z5172,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z5662 u96 96) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,Z3774,Z262,Z262⟩,⟨Z1023,Z4822,Z1023,Z1023⟩,⟨(R u103 Z1796 103),(R Z5276 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R Z5846 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,⟨(R u24 Z1205 24),(R (R Z4949 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5416 u60 60) u124 124) u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6939 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z563,(R (R Z4410 u60 60) u124 124),Z563,Z563⟩,⟨Z1364,Z5067,Z1364,Z1364⟩,⟨Z2242,(R (R Z5533 u96 96) u102 102),Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R (R Z7406 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7745 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4748 u60 60) u124 124),Z930,Z930⟩,⟨Z1553,Z5195,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5702 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z298 u102 102),Z3854,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1051 29),(R Z4852 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R (R Z5307 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,(R (R Z4178 u60 60) u124 124),Z495,Z495⟩,⟨(R u24 Z1221 24),(R Z4980 u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2157,(R Z5442 u127 127),Z2157,Z2157⟩,⟨Z2868,(R (R Z7099 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4502 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1393,(R Z5087 u127 127),Z1393,Z1393⟩,⟨Z2277,Z5567,Z2277,Z2277⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z4579 u60 60) u124 124),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1416,Z5117,Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R Z5603 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z178,Z3672,(R (R Z7802 u40 40) u104 104),Z178⟩,⟨Z984,(R Z4775 u102 102),Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5231,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4034,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1140,Z4904,Z1140,Z1140⟩,⟨Z1868,(R Z5341 u96 96),Z1868,Z1868⟩,⟨(R u49 Z2693 49),Z6812,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z518,Z4258,Z518,Z518⟩,⟨Z1311,(R (R Z5011 u96 96) u127 127),Z1311,Z1311⟩,⟨Z2188,(R Z5477 u102 102),Z2188,Z2188⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7268 u40 40) u104 104),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z7516,(R u1 Z41 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z4662 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5143 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z5642 u127 127),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u1 Z207 1),Z3738,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1001 24),(R Z4804 u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1754,(R Z5257 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R (R Z5801 u102 102) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4074,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1191,Z4924,Z1191,Z1191⟩,⟨Z1949,Z5376,Z1949,Z1949⟩,⟨(R u126 Z2771 126),Z6864,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z548,Z4341,Z548,Z548⟩,⟨Z1347,(R (R Z5048 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2222,(R Z5512 u102 102),Z2222,Z2222⟩,⟨Z3041,(R (R Z7354 u40 40) u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R (R Z7708 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z904,(R (R (R Z4726 u60 60) u124 124) u127 127),Z904,Z904⟩,⟨(R u29 Z1501 29),(R Z5177 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u40 40),(R Z5671 u127 127),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1030,Z4831,Z1030,Z1030⟩,⟨Z1800,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,⟨(R u24 Z1209 24),Z4954,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2084 45),Z5425,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,(R (R Z6945 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z568,Z4422,Z568,Z568⟩,⟨Z1376,(R Z5072 u127 127),Z1376,Z1376⟩,⟨Z2247,(R Z5538 u96 96),Z2247,Z2247⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7412 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7749,(R u65 Z128 65)⟩,⟨Z934,Z4753,Z934,Z934⟩,⟨(R u29 Z1557 29),Z5204,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R (R Z5718 u96 96) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨(R u93 Z1077 93),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5314,Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z499,(R Z4187 u127 127),Z499,Z499⟩,⟨(R u24 Z1226 24),Z4986,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2164,Z5448,Z2164,Z2164⟩,⟨(R Z2888 u88 88),(R (R Z7137 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z595,(R Z4514 u96 96),Z595,Z595⟩,⟨Z1400,(R Z5091 u96 96),Z1400,Z1400⟩,⟨Z2286,Z5573,Z2286,Z2286⟩,⟨Z3320,(R (R Z7444 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R u65 Z28 65)⟩,⟨Z714,(R Z4596 u102 102),Z714,Z714⟩,⟨Z1424,(R (R Z5124 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2329,Z5610,Z2329,Z2329⟩⟩,⟨⟨Z182,Z3708,(R (R Z7806 u40 40) u104 104),Z182⟩,⟨Z989,Z4785,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4040 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1145 u88 88),Z4908,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5349 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R (R Z6840 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,(R Z4272 u96 96),Z525,Z525⟩,⟨Z1327,(R Z5022 u102 102),Z1327,Z1327⟩,⟨Z2199,Z5490,Z2199,Z2199⟩,⟨(R u126 Z2979 126),(R (R Z7296 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z61,Z3489,Z7582,Z61⟩,⟨(R Z776 u77 77),(R (R Z4684 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1473 29),Z5150,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z5649 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z4810 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1762,(R Z5263 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4087 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1196 u88 88),(R (R Z4934 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2019 103),(R (R Z5400 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u102 102),Z6907,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z555,(R (R Z4359 u60 60) u124 124),Z555,Z555⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨Z2230,(R Z5521 u96 96),Z2230,Z2230⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7372 u40 40) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,Z7716,(R u1 Z99 1)⟩,⟨Z908,Z4734,Z908,Z908⟩,⟨(R u29 Z1506 29),Z5183,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z5690 u60 60) u124 124),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨(R Z1037 u88 88),(R Z4840 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1810 103),(R (R Z5295 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z477,(R Z4146 u96 96),Z477,Z477⟩,⟨(R u24 Z1213 24),(R Z4965 u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),Z5431,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),(R (R Z7071 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z575,(R Z4435 u102 102),Z575,Z575⟩,⟨Z1384,Z5076,Z1384,Z1384⟩,⟨Z2255,(R (R Z5548 u60 60) u124 124),Z2255,Z2255⟩,⟨(R Z3235 u61 61),(R (R Z7416 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z150,Z3620,(R (R Z7771 u40 40) u104 104),Z150⟩,⟨Z959,(R Z4757 u96 96),Z959,Z959⟩,⟨(R u29 Z1567 29),Z5209,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z5722 u60 60) u96 96) u102 102) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3881,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1095,(R (R Z4865 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1847,Z5321,Z1847,Z1847⟩,⟨Z2661,(R (R Z6787 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z503,Z4194,Z503,Z503⟩,⟨(R u29 Z1260 29),(R Z4993 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2172,(R Z5453 u127 127),Z2172,Z2172⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7180 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z605,(R Z4534 u96 96),Z605,Z605⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨(R Z2292 u124 124),(R (R Z5578 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3328,(R (R Z7448 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R (R Z7455 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1409,(R Z5106 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z5587 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z165,Z3644,Z7776,Z165⟩,⟨Z969,(R (R Z4765 u60 60) u124 124),Z969,Z969⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,⟨(R u24 Z1111 24),(R (R Z4886 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R Z5329 u96 96),Z1858,Z1858⟩,⟨Z2673,Z6795,Z2673,Z2673⟩⟩,⟨⟨Z508,(R Z4220 u102 102),Z508,Z508⟩,⟨(R u93 Z1287 93),(R Z5002 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z5460 u96 96),Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R (R Z4611 u60 60) u102 102) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1441,Z5132,Z1441,Z1441⟩,⟨(R u45 Z2336 45),(R Z5621 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z188,Z3718,Z188,Z188⟩,⟨(R u24 Z994 24),Z4792,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1730,(R Z5247 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4058,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1154 24),Z4914,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1930,(R (R Z5360 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2755 u62 62),(R (R Z6856 u40 40) u104 104),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z541,(R Z4310 u127 127),Z541,Z541⟩,⟨Z1335,(R (R Z5028 u102 102) u127 127),Z1335,Z1335⟩,⟨Z2210,(R (R Z5496 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2992,(R (R Z7302 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R (R Z7610 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),(R Z5161 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5658 u96 96),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z256,Z3764,Z256,Z256⟩,⟨Z1017,(R Z4817 u102 102),Z1017,Z1017⟩,⟨(R Z1788 u39 39),Z5271,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z5842 u127 127),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4112 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),(R Z4943 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5411 u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2796,(R (R Z6936 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z560,(R Z4386 u102 102),Z560,Z560⟩,⟨Z1358,Z5063,Z1358,Z1358⟩,⟨Z2239,(R (R Z5529 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u126 Z3196 126),(R (R Z7402 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R (R Z7742 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z924,Z4739,Z924,Z924⟩,⟨(R u93 Z1534 93),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5698,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3843,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1042,(R Z4848 u127 127),Z1042,Z1042⟩,⟨Z1822,Z5303,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z4164,Z489,Z489⟩,⟨(R u24 Z1218 24),(R (R Z4976 u60 60) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2150,Z5438,Z2150,Z2150⟩,⟨(R u24 Z2849 24),(R (R Z7076 u16 16) u80 80),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4460 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1390,Z5083,Z1390,Z1390⟩,⟨Z2272,(R Z5555 u102 102),Z2272,Z2272⟩,⟨Z3274,(R (R Z7435 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z7460 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4564,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1413,(R (R Z5112 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z5597 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3656,(R (R Z7799 u40 40) u104 104),Z174⟩,⟨Z980,Z4770,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5226 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4006 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1131,(R (R Z4898 u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z1865 u104 104),(R (R Z5337 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2679 u124 124),Z6809,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z512,(R Z4250 u127 127),Z512,Z512⟩,⟨Z1304,(R Z5007 u96 96),Z1304,Z1304⟩,⟨Z2185,(R (R Z5470 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2942 u125 125),(R (R Z7265 u40 40) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7490,(R u1 Z38 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4652,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1460 u96 96),(R (R Z5139 u96 96) u102 102),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2359 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z192,Z3733,Z192,Z192⟩,⟨Z998,(R Z4798 u127 127),Z998,Z998⟩,⟨Z1737,Z5253,Z1737,Z1737⟩,⟨Z2548,(R Z5796 u102 102),Z2548,Z2548⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4070,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1186,(R (R Z4918 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1946 u40 40),(R Z5369 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2762 126),(R (R Z6860 u40 40) u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z545,Z4318,Z545,Z545⟩,⟨Z1343,Z5043,Z1343,Z1343⟩,⟨Z2217,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2217,Z2217⟩,⟨Z3016,Z7323,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R Z7705 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4712 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1493 93),Z5173,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5666,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z263,Z3780,Z263,Z263⟩,⟨Z1024,(R (R Z4823 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u103 Z1797 103),(R Z5278 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,⟨(R u24 Z1206 24),(R Z4951 u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5420 u96 96),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z564,(R (R Z4411 u60 60) u124 124),Z564,Z564⟩,⟨Z1368,Z5068,Z1368,Z1368⟩,⟨Z2243,(R Z5535 u96 96),Z2243,Z2243⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R (R Z7746 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z931,(R Z4750 u127 127),Z931,Z931⟩,⟨(R u29 Z1554 29),Z5196,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z5706 u60 60) u124 124) u127 127),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z299 u102 102),Z3856,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1065,(R Z4853 u96 96),Z1065,Z1065⟩,⟨Z1832,(R Z5309 u127 127),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,(R (R Z4179 u60 60) u124 124),Z496,Z496⟩,⟨(R u24 Z1222 24),Z4981,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2158,(R Z5443 u96 96),Z2158,Z2158⟩,⟨Z2871,(R (R Z7120 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4503 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨Z2279,Z5568,Z2279,Z2279⟩,⟨Z3317,(R (R Z7439 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z4580 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1418,Z5120,Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R Z5604 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z179,Z3674,(R (R Z7803 u40 40) u104 104),Z179⟩,⟨Z985,(R (R Z4781 u60 60) u124 124),Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5232 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z5746 u96 96) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4037 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1142 u88 88),Z4905,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u104 104),Z5345,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6831 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z4262,Z519,Z519⟩,⟨Z1321,Z5014,Z1321,Z1321⟩,⟨Z2189,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2189,Z2189⟩,⟨(R Z2970 u60 60),(R (R Z7269 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7524,(R u1 Z43 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4663 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5144 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2382,Z5643,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1002 24),Z4806,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1759 u102 102),(R (R Z5259 u96 96) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2552 113),(R Z5803 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4078 u96 96),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1192,Z4927,Z1192,Z1192⟩,⟨(R Z1950 u40 40),(R (R Z5379 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2773,Z6865,Z2773,Z2773⟩⟩,⟨⟨Z550,Z4354,Z550,Z550⟩,⟨Z1348,(R (R Z5051 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2223,Z5516,Z2223,Z2223⟩,⟨Z3045,(R (R Z7362 u40 40) u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R (R Z7710 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z905,(R (R (R Z4727 u60 60) u124 124) u127 127),Z905,Z905⟩,⟨(R u29 Z1502 29),Z5179,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5675 u102 102),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z275,Z3811,Z275,Z275⟩,⟨Z1031,(R (R Z4835 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1801,(R (R Z5284 u102 102) u127 127),Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨(R u24 Z1210 24),(R Z4955 u96 96),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2110 109),Z5426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),(R (R Z7001 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z569,(R Z4426 u96 96),Z569,Z569⟩,⟨Z1380,Z5073,Z1380,Z1380⟩,⟨Z2249,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2249,Z2249⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7413 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7750,(R u65 Z129 65)⟩,⟨Z936,Z4754,Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2500 49),(R (R Z5719 u96 96) u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u93 Z1082 93),(R (R Z4858 u96 96) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u40 40),(R Z5316 u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2650 u60 60),(R (R Z6784 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z500,(R Z4188 u127 127),Z500,Z500⟩,⟨(R u24 Z1227 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2165,Z5449,Z2165,Z2165⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7145 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z599,(R (R Z4518 u96 96) u102 102),Z599,Z599⟩,⟨Z1401,(R Z5093 u102 102),Z1401,Z1401⟩,⟨(R Z2289 u124 124),(R (R Z5574 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3321,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R (R Z7468 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z715,(R Z4602 u102 102),Z715,Z715⟩,⟨Z1425,(R Z5126 u127 127),Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z5612,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z184,Z3710,(R (R Z7808 u40 40) u104 104),Z184⟩,⟨(R u24 Z990 24),Z4787,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4046 u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1146,Z4909,Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R Z5351 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2731 u125 125),Z6841,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,Z4286,Z530,Z530⟩,⟨Z1328,(R Z5023 u102 102),Z1328,Z1328⟩,⟨Z2204,(R (R Z5491 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2982,(R (R Z7297 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R (R Z7589 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4692 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1006 24),(R Z4812 u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1763 u102 102),(R Z5264 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1197 u88 88),(R Z4936 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2020 103),(R (R Z5405 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,(R (R Z6909 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z556,(R (R Z4360 u60 60) u124 124),Z556,Z556⟩,⟨Z1354,Z5059,Z1354,Z1354⟩,⟨Z2235,Z5525,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R (R Z7374 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z7717,(R u1 Z100 1)⟩,⟨Z920,Z4735,Z920,Z920⟩,⟨(R u29 Z1508 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z5692 u127 127),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨(R Z1038 u88 88),Z4842,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1815,(R Z5297 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z5865 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,(R Z4147 u96 96),Z478,Z478⟩,⟨(R u24 Z1214 24),(R Z4968 u96 96),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),(R Z5432 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R Z7072 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z579,Z4441,Z579,Z579⟩,⟨Z1385,(R Z5077 u96 96),Z1385,Z1385⟩,⟨Z2257,(R Z5550 u127 127),Z2257,Z2257⟩,⟨(R Z3237 u61 61),(R (R Z7417 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R (R Z7772 u40 40) u104 104),Z158⟩,⟨Z960,Z4758,Z960,Z960⟩,⟨(R u29 Z1568 29),Z5210,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z5724 u96 96) u102 102) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3882,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1096 24),(R Z4869 u102 102),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1848,Z5322,Z1848,Z1848⟩,⟨Z2664,(R (R Z6788 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z504,Z4200,Z504,Z504⟩,⟨(R u29 Z1261 29),Z4996,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2175,(R (R Z5455 u96 96) u102 102),Z2175,Z2175⟩,⟨Z2893,(R (R Z7188 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z606,(R Z4538 u96 96),Z606,Z606⟩,⟨Z1405,(R (R Z5099 u60 60) u124 124),Z1405,Z1405⟩,⟨(R Z2293 u124 124),(R Z5580 u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3330,(R (R Z7450 u16 16) u80 80),Z3330,Z3330⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R (R Z7456 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z5591,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z166,Z3647,Z7777,Z166⟩,⟨Z970,(R Z4767 u127 127),Z970,Z970⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5219 u60 60) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2512 113),(R (R Z5737 u96 96) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z3990,Z332,Z332⟩,⟨Z1120,(R Z4888 u127 127),Z1120,Z1120⟩,⟨Z1859,Z5330,Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6799,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z509,Z4238,Z509,Z509⟩,⟨(R u93 Z1292 93),(R (R Z5003 u96 96) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R (R (R Z5461 u60 60) u96 96) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R (R Z7219 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R (R Z7478 u16 16) u80 80),Z35⟩,⟨(R Z722 u77 77),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨(R u45 Z2338 45),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u24 Z995 24),Z4794,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1731,Z5248,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R Z5782 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4062,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1155 24),Z4915,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1931,(R Z5363 u96 96),Z1931,Z1931⟩,⟨(R Z2756 u62 62),(R (R Z6857 u40 40) u104 104),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z542,(R Z4312 u127 127),Z542,Z542⟩,⟨Z1336,Z5037,Z1336,Z1336⟩,⟨Z2211,(R (R Z5500 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z2996 u124 124),(R (R Z7304 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7612,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4707 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z5659 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z260,Z3767,Z260,Z260⟩,⟨Z1018,Z4819,Z1018,Z1018⟩,⟨Z1789,Z5272,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1203 24),Z4947,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5412 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2802,(R (R Z6937 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z561,Z4406,Z561,Z561⟩,⟨Z1359,(R Z5064 u102 102),Z1359,Z1359⟩,⟨Z2240,(R Z5531 u127 127),Z2240,Z2240⟩,⟨(R u126 Z3197 126),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R Z7743 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z926,(R Z4740 u96 96),Z926,Z926⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5193,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2484 u80 80),(R (R Z5699 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z296 u102 102),Z3845,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1044 29),(R Z4849 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z5304 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z6756 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z4171,Z491,Z491⟩,⟨(R u24 Z1219 24),(R Z4978 u127 127),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2151,Z5439,Z2151,Z2151⟩,⟨(R u24 Z2853 24),(R (R Z7078 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4470 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1391,Z5084,Z1391,Z1391⟩,⟨Z2273,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2273,Z2273⟩,⟨Z3284,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u65 Z22 65)⟩,⟨Z671,Z4568,Z671,Z671⟩,⟨Z1414,(R Z5114 u127 127),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5599 u96 96) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3663,(R (R Z7800 u40 40) u104 104),Z175⟩,⟨Z982,Z4772,Z982,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z5742 u96 96) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4016 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1138,(R Z4900 u127 127),Z1138,Z1138⟩,⟨(R Z1866 u104 104),(R Z5339 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2680 u124 124),(R (R Z6810 u40 40) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z513,(R Z4252 u127 127),Z513,Z513⟩,⟨Z1307,(R Z5008 u96 96),Z1307,Z1307⟩,⟨Z2186,(R Z5474 u102 102),Z2186,Z2186⟩,⟨Z2946,(R (R Z7266 u40 40) u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7494,(R u1 Z39 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4655,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5141 u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5637 u127 127),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z193,Z3735,Z193,Z193⟩,⟨Z999,Z4799,Z999,Z999⟩,⟨Z1752,Z5254,Z1752,Z1752⟩,⟨(R u113 Z2549 113),(R Z5797 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4072,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1187,(R Z4920 u127 127),Z1187,Z1187⟩,⟨(R Z1947 u40 40),(R (R (R Z5370 u60 60) u96 96) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2764,(R (R Z6861 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z546,(R Z4325 u96 96),Z546,Z546⟩,⟨Z1344,(R (R Z5044 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2219,(R Z5510 u96 96),Z2219,Z2219⟩,⟨Z3018,(R (R Z7324 u40 40) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R (R Z7706 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z894,(R Z4718 u127 127),Z894,Z894⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5174,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2435,Z5667,Z2435,Z2435⟩⟩,⟨⟨Z264,Z3793,Z264,Z264⟩,⟨Z1025,(R Z4825 u127 127),Z1025,Z1025⟩,⟨(R u103 Z1798 103),(R Z5280 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z466,Z4126,Z466,Z466⟩,⟨(R u24 Z1207 24),Z4952,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2029 103),(R Z5422 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R (R Z6941 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z565,(R (R Z4412 u60 60) u124 124),Z565,Z565⟩,⟨Z1369,Z5069,Z1369,Z1369⟩,⟨Z2244,(R Z5536 u96 96),Z2244,Z2244⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7408 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7747 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z932,Z4751,Z932,Z932⟩,⟨(R u29 Z1555 29),(R Z5197 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3857,Z300,Z300⟩,⟨(R u93 Z1070 93),(R Z4854 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1833,Z1833⟩,⟨Z2626,(R (R Z6779 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z497,(R (R Z4180 u60 60) u124 124),Z497,Z497⟩,⟨(R u24 Z1223 24),Z4984,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2159,(R Z5445 u102 102),Z2159,Z2159⟩,⟨Z2877,Z7127,Z2877,Z2877⟩⟩,⟨⟨Z593,(R (R Z4504 u60 60) u124 124),Z593,Z593⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨Z2281,(R (R Z5569 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3318,(R (R Z7440 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4594 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1419,Z5122,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3675,(R (R Z7804 u40 40) u104 104),Z180⟩,⟨Z986,(R Z4783 u127 127),Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5234 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,(R (R Z4038 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1143 u88 88),Z4906,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u104 104),Z5347,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2714 113),Z6832,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z522,Z4266,Z522,Z522⟩,⟨Z1322,(R (R Z5018 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2197,(R (R Z5480 u102 102) u127 127),Z2197,Z2197⟩,⟨(R Z2971 u62 62),(R (R Z7270 u40 40) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7546,(R u1 Z44 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4664 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨(R Z1760 u102 102),(R Z5261 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4080 u96 96),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1193,(R Z4928 u102 102),Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2775 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z551,(R (R Z4357 u60 60) u124 124),Z551,Z551⟩,⟨Z1349,(R Z5053 u127 127),Z1349,Z1349⟩,⟨Z2224,(R (R Z5518 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7370 u40 40) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R (R Z7711 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z906,(R (R (R Z4728 u60 60) u124 124) u127 127),Z906,Z906⟩,⟨(R u29 Z1503 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2458 u16 16),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z276,Z3813,Z276,Z276⟩,⟨Z1035,(R Z4837 u127 127),Z1035,Z1035⟩,⟨(R u103 Z1808 103),Z5293,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R Z5859 u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,⟨(R u24 Z1211 24),Z4960,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2115 109),Z5427,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R (R Z7009 u40 40) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z573,(R Z4428 u96 96),Z573,Z573⟩,⟨Z1381,Z5074,Z1381,Z1381⟩,⟨Z2251,(R (R Z5541 u96 96) u127 127),Z2251,Z2251⟩,⟨Z3216,(R (R Z7414 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R (R Z7769 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z957,Z4755,Z957,Z957⟩,⟨(R u29 Z1565 29),(R Z5207 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R (R Z5720 u96 96) u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z314,Z3875,Z314,Z314⟩,⟨(R u93 Z1083 93),Z4861,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u40 40),(R Z5318 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2651,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z501,Z4190,Z501,Z501⟩,⟨Z1254,(R Z4991 u96 96),Z1254,Z1254⟩,⟨Z2166,Z5450,Z2166,Z2166⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7146 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z600,(R (R Z4520 u96 96) u102 102),Z600,Z600⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨Z2290,(R Z5576 u127 127),Z2290,Z2290⟩,⟨Z3323,(R (R Z7446 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z7470 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4603 u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1427,(R Z5127 u96 96),Z1427,Z1427⟩,⟨(R u45 Z2331 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3712,(R (R Z7809 u40 40) u104 104),Z185⟩,⟨Z991,(R Z4788 u96 96),Z991,Z991⟩,⟨Z1723,(R Z5238 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z347,(R Z4048 u127 127),Z347,Z347⟩,⟨(R Z1147 u88 88),(R Z4910 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1894 u39 39),(R Z5352 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,(R (R Z6848 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4298,Z531,Z531⟩,⟨Z1329,(R Z5024 u102 102),Z1329,Z1329⟩,⟨Z2205,(R Z5493 u127 127),Z2205,Z2205⟩,⟨(R u126 Z2989 126),(R (R Z7298 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z7590,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4697 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),(R Z5156 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R (R Z5654 u96 96) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3761,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1007 24),Z4814,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1765,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z5813 u102 102) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1198 u88 88),Z4939,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5407 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2789,(R (R Z6932 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z557,(R Z4366 u127 127),Z557,Z557⟩,⟨Z1355,Z5060,Z1355,Z1355⟩,⟨Z2236,Z5526,Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R (R Z7733 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z921,Z4736,Z921,Z921⟩,⟨(R u93 Z1531 93),(R Z5186 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z5694,Z2467,Z2467⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1039,Z4844,Z1039,Z1039⟩,⟨Z1818,Z5299,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,(R Z4154 u102 102),Z483,Z483⟩,⟨(R u24 Z1215 24),(R Z4970 u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2128 109),(R Z5434 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R (R Z7073 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z580,Z4454,Z580,Z580⟩,⟨Z1386,(R Z5079 u102 102),Z1386,Z1386⟩,⟨Z2260,(R Z5552 u102 102),Z2260,Z2260⟩,⟨Z3264,(R (R Z7419 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3639,(R (R Z7773 u40 40) u104 104),Z159⟩,⟨Z962,(R Z4759 u102 102),Z962,Z962⟩,⟨(R u29 Z1569 29),(R Z5211 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z5732 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨(R u24 Z1098 24),(R Z4871 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1852,Z5323,Z1852,Z1852⟩,⟨Z2666,(R (R Z6789 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z505,Z4202,Z505,Z505⟩,⟨Z1278,Z4997,Z1278,Z1278⟩,⟨Z2176,(R Z5457 u96 96),Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z607,(R Z4540 u96 96),Z607,Z607⟩,⟨Z1406,(R Z5101 u127 127),Z1406,Z1406⟩,⟨(R Z2294 u124 124),(R (R Z5581 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3333,(R (R Z7452 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R (R Z7457 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z615,(R (R Z4550 u96 96) u127 127),Z615,Z615⟩,⟨Z1411,Z5110,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z5593,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z172,Z3649,(R (R Z7797 u40 40) u104 104),Z172⟩,⟨Z971,Z4768,Z971,Z971⟩,⟨(R u24 Z1624 24),(R Z5221 u127 127),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2513 113),(R Z5738 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3993,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1127,(R (R Z4891 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1860,Z5335,Z1860,Z1860⟩,⟨(R Z2676 u124 124),Z6800,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z510,(R (R Z4243 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1293 93),(R Z5005 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,(R (R Z5463 u96 96) u127 127),Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R (R Z7249 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R (R Z7485 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,(R (R Z4619 u102 102) u127 127),Z724,Z724⟩,⟨Z1447,(R (R Z5135 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u109 Z2356 109),(R (R Z5624 u102 102) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z190,Z3722,Z190,Z190⟩,⟨(R u24 Z996 24),Z4795,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1735,Z5251,Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4065,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1156 24),Z4916,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1943,(R Z5367 u96 96),Z1943,Z1943⟩,⟨(R Z2758 u62 62),(R (R Z6858 u40 40) u104 104),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z543,Z4314,Z543,Z543⟩,⟨Z1337,(R (R Z5039 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2212,(R Z5502 u127 127),Z2212,Z2212⟩,⟨Z2999,(R (R Z7305 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R (R Z7689 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4710 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z5164 u102 102) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z261,Z3773,Z261,Z261⟩,⟨Z1019,Z4821,Z1019,Z1019⟩,⟨(R Z1791 u39 39),(R (R Z5274 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z455 u77 77),Z4122,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u24 Z1204 24),Z4948,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5414 u127 127),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2805,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z562,(R (R Z4409 u60 60) u124 124),Z562,Z562⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨Z2241,(R Z5532 u96 96),Z2241,Z2241⟩,⟨(R u126 Z3198 126),(R (R Z7405 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z7744 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z927,Z4744,Z927,Z927⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5194,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5701 u127 127),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z297 u102 102),Z3847,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1050 29),(R (R Z4850 u96 96) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,(R Z5306 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z6766,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z4174,Z492,Z492⟩,⟨(R u24 Z1220 24),Z4979,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2156,(R (R Z5440 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2867,(R (R Z7081 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4501 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1392,(R (R Z5085 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2275,Z5566,Z2275,Z2275⟩,⟨(R u126 Z3304 126),(R (R Z7437 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4578 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1415,Z5115,Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z5602 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3671,(R (R Z7801 u40 40) u104 104),Z176⟩,⟨Z983,(R Z4773 u96 96),Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5743 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z4024,Z340,Z340⟩,⟨Z1139,(R (R (R Z4902 u60 60) u124 124) u127 127),Z1139,Z1139⟩,⟨(R Z1867 u104 104),Z5340,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2682 49),Z6811,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z517,Z4254,Z517,Z517⟩,⟨Z1310,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1310,Z1310⟩,⟨Z2187,(R Z5476 u102 102),Z2187,Z2187⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7267 u40 40) u104 104),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7495,(R u1 Z40 1)⟩,⟨Z767,Z4659,Z767,Z767⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5142 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2362 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),(R Z4802 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1753,(R (R Z5255 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4073,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1190,Z4922,Z1190,Z1190⟩,⟨(R Z1948 u40 40),(R (R Z5372 u96 96) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2769 126),Z6863,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z547,(R Z4326 u96 96),Z547,Z547⟩,⟨Z1345,(R Z5046 u127 127),Z1345,Z1345⟩,⟨Z2220,Z5511,Z2220,Z2220⟩,⟨(R Z3023 u60 60),Z7351,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R (R Z7707 u40 40) u104 104),Z87⟩,⟨Z903,(R Z4720 u127 127),Z903,Z903⟩,⟨Z1500,(R (R Z5175 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2441,(R (R Z5669 u60 60) u124 124),Z2441,Z2441⟩⟩,⟨⟨Z265,Z3794,Z265,Z265⟩,⟨Z1029,(R Z4827 u96 96),Z1029,Z1029⟩,⟨Z1799,(R Z5281 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z5853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z469,Z4130,Z469,Z469⟩,⟨(R u24 Z1208 24),Z4953,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2083,Z5424,Z2083,Z2083⟩,⟨(R u103 Z2819 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z567,(R Z4418 u127 127),Z567,Z567⟩,⟨Z1370,(R (R Z5070 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2246,(R Z5537 u96 96),Z2246,Z2246⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7410 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7748,(R u65 Z127 65)⟩,⟨Z933,Z4752,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5201,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R (R Z5716 u96 96) u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨(R u93 Z1076 93),(R Z4855 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5313,Z1834,Z1834⟩,⟨Z2647,(R (R Z6780 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z498,(R Z4186 u127 127),Z498,Z498⟩,⟨(R u24 Z1224 24),Z4985,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2162,Z5447,Z2162,Z2162⟩,⟨(R Z2887 u104 104),(R (R Z7129 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z594,(R Z4510 u127 127),Z594,Z594⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨Z2283,(R Z5571 u127 127),Z2283,Z2283⟩,⟨Z3319,(R (R Z7443 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R Z696 u13 13),(R Z4595 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1421,Z5123,Z1421,Z1421⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5607 u96 96) u127 127),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z181,Z3707,(R (R Z7805 u40 40) u104 104),Z181⟩,⟨Z988,Z4784,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5235,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R (R Z5749 u96 96) u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4039 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1144 u88 88),Z4907,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z5348,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z524,(R Z4270 u96 96),Z524,Z524⟩,⟨Z1323,(R Z5020 u127 127),Z1323,Z1323⟩,⟨Z2198,Z5488,Z2198,Z2198⟩,⟨(R u126 Z2978 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7580 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4683 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5147 u96 96) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,Z4809,Z1004,Z1004⟩,⟨(R Z1761 u102 102),(R Z5262 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),(R Z5807 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,(R Z4086 u102 102),Z406,Z406⟩,⟨(R Z1195 u88 88),Z4931,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z5389 u102 102) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2778 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z554,(R (R Z4358 u60 60) u124 124),Z554,Z554⟩,⟨Z1352,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1352,Z1352⟩,⟨Z2225,(R Z5520 u127 127),Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7371 u40 40) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,Z7712,(R u1 Z92 1)⟩,⟨Z907,Z4733,Z907,Z907⟩,⟨(R u29 Z1505 29),(R Z5182 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z5679 u102 102) u127 127),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z281,Z3820,Z281,Z281⟩,⟨(R Z1036 u88 88),(R Z4838 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1809 103),Z5294,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z476,Z4143,Z476,Z476⟩,⟨(R u24 Z1212 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),(R (R Z5428 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),(R (R Z7045 u40 40) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z574,(R Z4434 u102 102),Z574,Z574⟩,⟨Z1383,Z5075,Z1383,Z1383⟩,⟨Z2253,(R Z5542 u102 102),Z2253,Z2253⟩,⟨(R Z3234 u61 61),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7770 u40 40) u104 104),Z141⟩,⟨Z958,Z4756,Z958,Z958⟩,⟨(R u29 Z1566 29),Z5208,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R (R Z5721 u96 96) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3880,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1091,Z4863,Z1091,Z1091⟩,⟨Z1846,Z5320,Z1846,Z1846⟩,⟨Z2660,(R (R Z6786 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z502,Z4192,Z502,Z502⟩,⟨(R u29 Z1255 29),Z4992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R (R Z5451 u60 60) u124 124),Z2171,Z2171⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7173 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z601,(R Z4526 u96 96),Z601,Z601⟩,⟨Z1403,Z5096,Z1403,Z1403⟩,⟨(R Z2291 u124 124),Z5577,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,(R (R Z7447 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3437,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R Z4606 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1430,(R Z5129 u102 102),Z1430,Z1430⟩,⟨(R u45 Z2333 45),(R Z5618 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z186,Z3715,(R (R Z7811 u40 40) u104 104),Z186⟩,⟨Z992,Z4789,Z992,Z992⟩,⟨Z1725,(R (R Z5244 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2526 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5356,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2746,Z6849,Z2746,Z2746⟩⟩,⟨⟨Z536,(R (R Z4302 u60 60) u124 124),Z536,Z536⟩,⟨Z1330,(R Z5025 u102 102),Z1330,Z1330⟩,⟨Z2207,Z5494,Z2207,Z2207⟩,⟨(R u126 Z2990 126),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R (R Z7597 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4698 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5158 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2398 45),(R Z5656 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u24 Z1008 24),(R Z4815 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1786 u39 39),(R (R Z5267 u96 96) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4110 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1199 u88 88),Z4940,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2022 103),Z5408,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,(R (R Z6933 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z558,Z4370,Z558,Z558⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨Z2237,Z5527,Z2237,Z2237⟩,⟨(R Z3051 u127 127),(R (R Z7400 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z7734,(R u1 Z103 1)⟩,⟨Z922,Z4737,Z922,Z922⟩,⟨(R u93 Z1532 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,(R (R Z5695 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨(R Z1040 u88 88),Z4845,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1820,(R (R Z5300 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,(R Z4156 u102 102),Z486,Z486⟩,⟨(R u24 Z1216 24),Z4973,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2133,Z5436,Z2133,Z2133⟩,⟨(R u24 Z2844 24),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z581,(R (R Z4458 u60 60) u124 124),Z581,Z581⟩,⟨Z1388,Z5081,Z1388,Z1388⟩,⟨Z2269,(R Z5553 u102 102),Z2269,Z2269⟩,⟨Z3272,(R (R Z7422 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z162,Z3641,(R (R Z7774 u40 40) u104 104),Z162⟩,⟨Z967,Z4761,Z967,Z967⟩,⟨(R u93 Z1590 93),(R Z5213 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z5733 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3885,Z329,Z329⟩,⟨(R u24 Z1107 24),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R (R Z5324 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2667,(R (R Z6792 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z506,(R Z4210 u96 96),Z506,Z506⟩,⟨(R u93 Z1281 93),Z4998,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R Z5458 u96 96),Z2177,Z2177⟩,⟨(R Z2916 u61 61),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z611,(R (R (R Z4541 u60 60) u96 96) u124 124),Z611,Z611⟩,⟨Z1407,Z5103,Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z5583 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39318 ok39318)
