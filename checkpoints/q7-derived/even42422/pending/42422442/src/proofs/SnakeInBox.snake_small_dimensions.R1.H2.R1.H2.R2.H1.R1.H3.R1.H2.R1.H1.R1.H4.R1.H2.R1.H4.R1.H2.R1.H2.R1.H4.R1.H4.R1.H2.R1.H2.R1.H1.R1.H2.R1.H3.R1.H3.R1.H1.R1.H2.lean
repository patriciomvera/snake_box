import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35345 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7852679253) (lf 1130512367516958732) (lf 155653)) (node (lf 2214846489) (lf 878307490654584856) (lf 8707691942095406694412) (lf 2214846489)) (node (lf 105565532897432) (lf 8264925054926368129048) (lf 8707800042780114944038) (lf 105565532897432)) (node (lf 1777753) (lf 8322138152) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 1040497) (lf 101165472088096) (lf 11476770955)) (node (lf 3154468875) (lf 94568939094056) (lf 7674674275065304383502) (lf 3154468875)) (node (lf 106115557171377) (lf 85766739132444) (lf 7969930296323065118788) (lf 106115557171377)) (node (lf 15101304989) (lf 810743598894448686) (lf 15101304989) (lf 15101304989))) (node (node (lf 12013723795) (lf 3309863) (lf 1071953478740197424) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 105557948653632) (lf 6494001593950499291158) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 1008892086894460956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443613413) (lf 1080962874937835572) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551489900690) (lf 3359063) (lf 1130538761970434152) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 123156242088032) (lf 1071971067906097184) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 954849990877544478) (lf 16309215443) (lf 16309215443)) (node (lf 1080994218401956012) (lf 1080980466318344264) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1597587) (lf 8523800663) (lf 137998239006734) (lf 1597587)) (node (lf 1466531) (lf 89620666974236) (lf 8781695091172493295628) (lf 1466531)) (node (lf 1564827) (lf 8265006119719660945432) (lf 7674728336952530599984) (lf 1564827)) (node (lf 5973286937) (lf 8456732712) (lf 5973286937) (lf 5973286937))) (node (node (lf 774704907278172292) (lf 3195139) (lf 135247849324571) (lf 774704907278172292)) (node (lf 59927477723173) (lf 13087244328) (lf 9076734911060837531662) (lf 59927477723173)) (node (lf 46734412161093) (lf 774704906270769180) (lf 9002947965552190685254) (lf 46734412161093)) (node (lf 14967038111) (lf 954858784151896110) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321931657363) (lf 3391797) (lf 891820488761327684) (lf 86321931657363)) (node (lf 7583703085) (lf 112155286896675) (lf 828752495148040224) (lf 7583703085)) (node (lf 130306155323533) (lf 774706002158518302) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577798375) (lf 918834387863830582) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462613) (lf 3490145) (lf 6051171644292049518604) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 6715317487938654404632) (lf 7674593222366639472676) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 810743593928343592) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913796782) (lf 1008918475039309900) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 13221666949) (lf 7986913337) (lf 1130533258372415502) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 963877533110681628) (lf 882783596853854222) (lf 88859811084653856798556166)) (node (lf 8389107765) (lf 954846689524039704) (lf 8781623053369664536624) (lf 8389107765)) (node (lf 778323) (lf 8265006130714777223212) (lf 778323) (lf 778323))) (node (node (lf 86871016292486) (lf 3490065) (lf 1062939682415673380) (lf 86871016292486)) (node (lf 130304812884133) (lf 94568939765804) (lf 828743699054985236) (lf 130304812884133)) (node (lf 127008023044231) (lf 7896026204447548293148) (lf 8707908152260916215888) (lf 127008023044231)) (node (lf 876645) (lf 963865986091106350) (lf 876645) (lf 876645))) (node (node (lf 7822230220957885309074) (lf 3375425) (lf 1130522267014070342) (lf 7822230220957885309074)) (node (lf 7717953587) (lf 954875276826345539) (lf 828759092217905184) (lf 7717953587)) (node (lf 61028197556295) (lf 810734799177547806) (lf 61028197556295) (lf 61028197556295)) (node (lf 108807456308923179341512744) (lf 105561438355520) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 3285391) (lf 747674506507845644) (lf 1269899)) (node (lf 135801968418967) (lf 8264852997332330070040) (lf 9076626836764408348708) (lf 135801968418967)) (node (lf 9003002018649834291348) (lf 1008905279020367912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722499121) (lf 963886876812034132) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13355901063) (lf 7047159865) (lf 85222217744406) (lf 13355901063)) (node (lf 3288670247) (lf 819741998096760862) (lf 9002749776382260445198) (lf 3288670247)) (node (lf 4228309023) (lf 1080947481775046680) (lf 8560262128882793775160) (lf 4228309023)) (node (lf 2056395) (lf 918828890439909420) (lf 2056395) (lf 2056395))) (node (node (lf 401421) (lf 3522845) (lf 1130534359494672422) (lf 401421)) (node (lf 61026049777679) (lf 98960878886964) (lf 9002947938064399990804) (lf 61026049777679)) (node (lf 5436416069) (lf 85770363273244) (lf 9076861061328427384936) (lf 5436416069)) (node (lf 8929278100447367282850) (lf 98961281581108) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118207768879251) (lf 3391821) (lf 1130534362313244752) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 1080980466318344259) (lf 891820483057057824) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 918821190503039006) (lf 6510223437) (lf 6510223437)) (node (lf 68727060930605) (lf 963875881829974080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 18144022421519) (lf 3441023) (lf 9002749775282748817420) (lf 18144022421519)) (node (lf 3825655833) (lf 6420241640352802766872) (lf 9076843009546522525732) (lf 3825655833)) (node (lf 135804653084887) (lf 112155286896680) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 138005084799003) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1138821) (lf 8389566517) (lf 1130522263121756172) (lf 1138821)) (node (lf 53328528777241) (lf 918817891968114712) (lf 8560172032700990390284) (lf 53328528777241)) (node (lf 499755) (lf 7084360455804573614104) (lf 8781623047872106397734) (lf 499755)) (node (lf 48934106603545) (lf 1080980466318344232) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7453250302387237781643) (lf 8523751489) (lf 138001863180320) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 98966985670696) (lf 7969876223440722624526) (lf 15772000427)) (node (lf 106115624304816) (lf 963856087935942684) (lf 9076734940747651481668) (lf 106115624304816)) (node (lf 1826911) (lf 7896026214343152943150) (lf 1826911) (lf 1826911))) (node (node (lf 1220629) (lf 3391789) (lf 1107982275759226928) (lf 1220629)) (node (lf 8781505959783715618958) (lf 105558351306816) (lf 9076590800270807924758) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 774706000279437342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547813) (lf 864791189248278582) (lf 16443547813) (lf 16443547813))) (node (node (lf 1253401) (lf 3490135) (lf 1130537662727225452) (lf 1253401)) (node (lf 9002857884217955877012) (lf 131949717749827) (lf 1062968266563715104) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 1008893186406088734) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826572574799) (lf 117656066375752) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 172037) (lf 65428660084791) (lf 1130494775464869902) (lf 172037)) (node (lf 88255274414891845003001860) (lf 783715955829489692) (lf 9076861010750892507148) (lf 88255274414891845003001860)) (node (lf 2056371) (lf 918817891968155672) (lf 9002893910262034235440) (lf 2056371)) (node (lf 123709622509721) (lf 783720898397323308) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 747687708499165220) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 810742501865848876) (lf 9002983963562884136974) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 7895990175650529263644) (lf 9002983994349209714758) (lf 125908377247941)) (node (lf 6510288929) (lf 95665967923246) (lf 6510288929) (lf 6510288929))) (node (node (lf 117108525670547) (lf 3359031) (lf 972885282054144068) (lf 117108525670547)) (node (lf 91882494649641645491191848) (lf 13086867528) (lf 1062939679260966944) (lf 91882494649641645491191848)) (node (lf 8707854109071898132676) (lf 774706005648179230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911047) (lf 100064014483510) (lf 16040911047) (lf 16040911047))) (node (node (lf 101165338640532) (lf 3228003) (lf 7305550241306580729868) (lf 101165338640532)) (node (lf 93696104730989123407757334) (lf 702645109988229144) (lf 9002758795676143108132) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 918829986595848232) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 112158642765900) (lf 1974385) (lf 1974385)))) (node (node (node (lf 188423) (lf 7986815065) (lf 1130537656418992142) (lf 188423)) (node (lf 127005875364007) (lf 85770229014556) (lf 1044913185855111182) (lf 127005875364007)) (node (lf 12953559221) (lf 83571205849112) (lf 9076843016143592292400) (lf 12953559221)) (node (lf 1827037) (lf 918828887084433452) (lf 1827037) (lf 1827037))) (node (node (lf 783713206178758790) (lf 3277077) (lf 1130500274633703462) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 107214061240366) (lf 1107966880112705556) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 864776895597117468) (lf 9003074071839315427408) (lf 1035945575395639430)) (node (lf 1990885) (lf 1080959576402952238) (lf 1990885) (lf 1990885))) (node (node (lf 1237015) (lf 3195205) (lf 1130533262130511942) (lf 1237015)) (node (lf 12282388627) (lf 112163273277516) (lf 972874282441244704) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 810734802801426462) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638249700) (lf 918839885556187200) (lf 15638249700) (lf 15638249700))) (node (node (lf 85837127537679366701088780) (lf 3539315) (lf 936825693675978764) (lf 85837127537679366701088780)) (node (lf 9076653869361651925142) (lf 774702701744554008) (lf 8781541981979301953572) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 100060390408232) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 116556689277012) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 335879) (lf 1007731) (lf 1130531059885998102) (lf 335879)) (node (lf 3288670245) (lf 918821190502998046) (lf 7969741115451901263886) (lf 3288670245)) (node (lf 8523341855) (lf 6346391615862070296604) (lf 9003056044246666379320) (lf 8523341855)) (node (lf 6510321749) (lf 8265096202707324796972) (lf 6510321749) (lf 6510321749))) (node (node (lf 5436219405) (lf 3473695) (lf 1130504673351368752) (lf 5436219405)) (node (lf 91277957943850287122137102) (lf 1080962877555081268) (lf 9076861015148939018260) (lf 91277957943850287122137102)) (node (lf 5973352521) (lf 8855355975473992138780) (lf 9076870070726705397868) (lf 5973352521)) (node (lf 7047258181) (lf 1080962874132201524) (lf 7047258181) (lf 7047258181))) (node (node (lf 100615582834823) (lf 3539277) (lf 1130531064315183192) (lf 100615582834823)) (node (lf 101716973740181) (lf 116556688949315) (lf 1062957271447273504) (lf 101716973740181)) (node (lf 7584096337) (lf 86869874901022) (lf 7584096337) (lf 7584096337)) (node (lf 110016824881924623630630956) (lf 1080969472141819968) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86441664369572614550798350) (lf 116561319460899) (lf 8560036924712169029644) (lf 86441664369572614550798350)) (node (lf 3825639449) (lf 774702704026288152) (lf 7305703377987562766374) (lf 3825639449)) (node (lf 135804250415255) (lf 123151745351720) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 1130484879725854732) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138823) (lf 134706416615636) (lf 1130534357749841932) (lf 1138823)) (node (lf 6509830169) (lf 83571205759000) (lf 7969930265536739541004) (lf 6509830169)) (node (lf 94905178124558540946620442) (lf 810731504266543128) (lf 9076861025044543668262) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 1080981565829988392) (lf 5973401673) (lf 5973401673))) (node (node (lf 5167751181) (lf 1024065) (lf 138002668584992) (lf 5167751181)) (node (lf 1417261) (lf 10939334696) (lf 7969885230639977381902) (lf 1417261)) (node (lf 581699) (lf 85770363011100) (lf 9076770969544670511172) (lf 581699)) (node (lf 6376054863) (lf 864786791201767470) (lf 6376054863) (lf 6376054863))) (node (node (lf 46732801155093) (lf 3359023) (lf 1130517868027969592) (lf 46732801155093)) (node (lf 35737416622125) (lf 963877535526600768) (lf 8781587010278994346006) (lf 35737416622125)) (node (lf 130306155323595) (lf 918821190502776862) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274567) (lf 864791192469504054) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893719) (lf 3391835) (lf 1130538762238869612) (lf 5972893719)) (node (lf 34638441930791) (lf 10939777148) (lf 1071984262045827104) (lf 34638441930791)) (node (lf 48933972254741) (lf 783720896249823272) (lf 48933972254741) (lf 48933972254741)) (node (lf 61030076637231) (lf 123153758814280) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 4630618117) (lf 135805928259766) (lf 891797947900542990) (lf 4630618117)) (node (lf 1026919682631049378) (lf 878307490923020316) (lf 7674521152677973508110) (lf 1026919682631049378)) (node (lf 9224227824150015983770) (lf 1008889885857742872) (lf 8560181059691454447664) (lf 9224227824150015983770)) (node (lf 1008925627905638552) (lf 783720901618548780) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 3154370575) (lf 3178761) (lf 828752501791981604) (lf 3154370575)) (node (lf 130304007577771) (lf 107213927022636) (lf 9076861011850404134926) (lf 130304007577771)) (node (lf 1026932878448541828) (lf 783712105525526556) (lf 9076843028238220197958) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1008901980485697582) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516071190661) (lf 3506487) (lf 1062957274601717828) (lf 99516071190661)) (node (lf 132504104607917) (lf 131954482479176) (lf 792724797103849504) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 7527055295275178770462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15503777959) (lf 8855401025763917086774) (lf 15503777959) (lf 15503777959))) (node (node (lf 118759605084308) (lf 3211625) (lf 8707502790911056789516) (lf 118759605084308)) (node (lf 135802102669491) (lf 702645113209454616) (lf 7674638258362913259556) (lf 135802102669491)) (node (lf 134705007206597) (lf 1008901980485435432) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 117656066375758) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4764852231) (lf 958553) (lf 792718756500865044) (lf 4764852231)) (node (lf 1035923583015338118) (lf 107212853723164) (lf 1107963581577822222) (lf 1035923583015338118)) (node (lf 12685058205) (lf 954846692208443416) (lf 9076897059339120836656) (lf 12685058205)) (node (lf 1810587) (lf 1008900880974020652) (lf 1810587) (lf 1810587))) (node (node (lf 5435940877) (lf 3408153) (lf 1130512369261789222) (lf 5435940877)) (node (lf 1433647) (lf 1080959579020197934) (lf 9002803822876323872788) (lf 1433647)) (node (lf 57729259987013) (lf 864776898684125212) (lf 8707908156658962727000) (lf 57729259987013)) (node (lf 1990887) (lf 8264961099116549947444) (lf 1990887) (lf 1990887))) (node (node (lf 47832446984211) (lf 3342661) (lf 1130537660177088582) (lf 47832446984211)) (node (lf 31339638579237) (lf 123156241842254) (lf 1107982273275625504) (lf 31339638579237)) (node (lf 44535523156041) (lf 819742002056183838) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742763) (lf 105561438404672) (lf 7315742763) (lf 7315742763))) (node (node (lf 103914386137229) (lf 3219847) (lf 1098955282677235724) (lf 103914386137229)) (node (lf 1515577) (lf 864774695634141208) (lf 8781587017975575740452) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 105557948629032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 1080981566769725526) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 335897) (lf 8389566573) (lf 90170355646496) (lf 335897)) (node (lf 7046766629) (lf 963857187447791646) (lf 6789194530728616263694) (lf 7046766629)) (node (lf 12819292335) (lf 7822131141761518780444) (lf 9076870042139403075640) (lf 12819292335)) (node (lf 6241820749) (lf 963864886713696300) (lf 6241820749) (lf 6241820749))) (node (node (lf 5436219425) (lf 3195173) (lf 1130512369932877872) (lf 5436219425)) (node (lf 105015240155303) (lf 100066497462326) (lf 891795194289324054) (lf 105015240155303)) (node (lf 5302231115) (lf 85770229104668) (lf 5302231115) (lf 5302231115)) (node (lf 7315693605) (lf 1008905279020580916) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532435) (lf 3457359) (lf 1130537661385048152) (lf 118208171532435)) (node (lf 103916265447573) (lf 117660831416406) (lf 972886377069330464) (lf 103916265447573)) (node (lf 131956429430988) (lf 954849988058923038) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307900154029) (lf 1008918473160097864) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 855771350710796430) (lf 734173610880778264) (lf 7305703363693911605260) (lf 855771350710796430)) (node (lf 106115288719541) (lf 774702707113295896) (lf 9002803832771928522790) (lf 106115288719541)) (node (lf 135804653068487) (lf 112155421147176) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 738675560435449868) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204363) (lf 1103514964915290292) (lf 1130538755796418572) (lf 1204363)) (node (lf 417827) (lf 107212585287704) (lf 9076734909961325903884) (lf 417827)) (node (lf 1548443) (lf 819738703387082776) (lf 8560118009296671146032) (lf 1548443)) (node (lf 53332287332377) (lf 123153624596520) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95118293049477) (lf 925793) (lf 138004547862560) (lf 95118293049477)) (node (lf 33538393350181) (lf 112163272884264) (lf 7969930266636251168782) (lf 33538393350181)) (node (lf 1630403) (lf 7895981168451274506268) (lf 9076861041537218084932) (lf 1630403)) (node (lf 6375989279) (lf 864786794288775214) (lf 6375989279) (lf 6375989279))) (node (node (lf 83418980732527781374738436) (lf 3506479) (lf 1130533261190987832) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 107215269625920) (lf 9076861016248450646038) (lf 4362477615)) (node (lf 121510062301381) (lf 1080950779504033822) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798663) (lf 100063880216630) (lf 7986798663) (lf 7986798663))) (node (node (lf 3825475609) (lf 3539291) (lf 1108019659154571380) (lf 3825475609)) (node (lf 30239992635415) (lf 702645107438092312) (lf 1108016358136594464) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 918828887084204072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 1008918473160114252) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 10000375941) (lf 1112522164304265398) (lf 972862741193359374) (lf 10000375941)) (node (lf 1368103) (lf 918820090991370268) (lf 738668406630514702) (lf 1368103)) (node (lf 4362575901) (lf 918817892102406168) (lf 8707800048277673082928) (lf 4362575901)) (node (lf 778333) (lf 8264961094718503436332) (lf 778333) (lf 778333))) (node (node (lf 43433863667727) (lf 3391755) (lf 936838892849070116) (lf 43433863667727)) (node (lf 130304007577765) (lf 1080958479508570156) (lf 6789077440436839301140) (lf 130304007577765)) (node (lf 47834058006599) (lf 8264952078723155656732) (lf 9076897071433748742214) (lf 47834058006599)) (node (lf 123709958095056) (lf 8265096203806836424750) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108525670533) (lf 3473723) (lf 1107993270875504708) (lf 117108525670533)) (node (lf 131954281685166) (lf 8456306755) (lf 972868784883023904) (lf 131954281685166)) (node (lf 52232238784583) (lf 8264925058224903012382) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584161865) (lf 1080963974449463350) (lf 7584161865) (lf 7584161865))) (node (node (lf 221203) (lf 3244397) (lf 8559955859918876213260) (lf 221203)) (node (lf 101717107859607) (lf 7084261376612771282968) (lf 9076590807967389319204) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 864790088797028392) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 131949717749838) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 10134610055) (lf 7852466233) (lf 1130531059751780372) (lf 10134610055)) (node (lf 31338833174565) (lf 878297595452440606) (lf 7305649321597894688782) (lf 31338833174565)) (node (lf 4362592303) (lf 963853891597418520) (lf 7969885253729721565240) (lf 4362592303)) (node (lf 1826971) (lf 7822338316140471222316) (lf 1826971) (lf 1826971))) (node (node (lf 3288604687) (lf 3391773) (lf 1044926383417786406) (lf 3288604687)) (node (lf 61026184060943) (lf 95668451393582) (lf 8560181044298291658772) (lf 61026184060943)) (node (lf 57730333745223) (lf 954848888547246108) (lf 9076861052532334362712) (lf 57730333745223)) (node (lf 1925315) (lf 8265006135112823734324) (lf 1925315) (lf 1925315))) (node (node (lf 84023517546404981246148614) (lf 3293511) (lf 1130531063778312272) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 8322138179) (lf 1044936275599491104) (lf 64325255864357)) (node (lf 5436465225) (lf 8265006123018195828766) (lf 5436465225) (lf 5436465225)) (node (lf 16040943787) (lf 8855392024062220468288) (lf 16040943787) (lf 16040943787))) (node (node (lf 990895282651873428) (lf 3539325) (lf 7674584201973245181964) (lf 990895282651873428)) (node (lf 35737953558553) (lf 1008889885857480728) (lf 8707836070477622345764) (lf 35737953558553)) (node (lf 103367511432038389123694614) (lf 1008911876090232872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057660081) (lf 123153759043680) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1138699) (lf 1040509) (lf 96760244731931) (lf 1138699)) (node (lf 7046897705) (lf 107212987924510) (lf 7969786151448175050766) (lf 7046897705)) (node (lf 4362543153) (lf 774704900767809564) (lf 8560181070686570725444) (lf 4362543153)) (node (lf 6241755165) (lf 94566456721452) (lf 6241755165) (lf 6241755165))) (node (node (lf 82814444134824463330082835) (lf 3326245) (lf 1044931880975925296) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 100066497888310) (lf 1098960780235374614) (lf 131404458762415)) (node (lf 13758980235) (lf 8855401011470265925660) (lf 13758980235) (lf 13758980235)) (node (lf 15906709733) (lf 954862085505450036) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782210711) (lf 3391829) (lf 1071984265065775208) (lf 118209782210711)) (node (lf 134702591025301) (lf 123153624596515) (lf 1098987168514752544) (lf 134702591025301)) (node (lf 5704933395) (lf 86869740732446) (lf 5704933395) (lf 5704933395)) (node (lf 130307497500845) (lf 131948912164936) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8191210140077751713934) (lf 774708756306296856) (lf 8707655913298387664908) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 783709902878392344) (lf 9076626837863919976486) (lf 864792845495992472)) (node (lf 9076798002144061571222) (lf 112158642372648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 828747552983023628) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 286739) (lf 7852679221) (lf 936833944040112140) (lf 286739)) (node (lf 4362346527) (lf 83567716098072) (lf 9002839847275296391180) (lf 4362346527)) (node (lf 105565532881048) (lf 8855220865286147522584) (lf 8781587019075087368230) (lf 105565532881048)) (node (lf 53332287348821) (lf 8456355880) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13624254603) (lf 1040481) (lf 101163324604448) (lf 13624254603)) (node (lf 7181033515) (lf 107213926793256) (lf 9002839848374808018958) (lf 7181033515)) (node (lf 869299194305118384) (lf 918820090991149084) (lf 8560226106682844512324) (lf 869299194305118384)) (node (lf 14832804045) (lf 7084369475098456277038) (lf 14832804045) (lf 14832804045))) (node (node (lf 14161207443) (lf 3326247) (lf 1130534360165761072) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 107215269199936) (lf 9076545764274534137878) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1080949680798302236) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 1080962875072053300) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026202252887867526) (lf 3408215) (lf 1071986464089030764) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 123153758814275) (lf 1098992666072973344) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 963857189998084126) (lf 14430134419) (lf 14430134419)) (node (lf 1067481769849749676) (lf 116556554731592) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 7158066364012550996100) (lf 8523800631) (lf 738675560569667598) (lf 7158066364012550996100)) (node (lf 1351717) (lf 107212853018652) (lf 9003056020057410568204) (lf 1351717)) (node (lf 2056383) (lf 8855301930079440338968) (lf 7969876242132420296752) (lf 2056383)) (node (lf 103971162662587912732344344) (lf 7084333445201925619756) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 918820095354028164) (lf 3219847) (lf 135250333057056) (lf 918820095354028164)) (node (lf 59926403915789) (lf 10939777064) (lf 8560262105793049591822) (lf 59926403915789)) (node (lf 55531042086981) (lf 6641611578635998052380) (lf 9076734941847163109446) (lf 55531042086981)) (node (lf 1843297) (lf 963865983540854830) (lf 1843297) (lf 1843297))) (node (node (lf 99516071190675) (lf 3424565) (lf 1130512371275055172) (lf 99516071190675)) (node (lf 4362477609) (lf 112155286896707) (lf 936838887815544864) (lf 4362477609)) (node (lf 130306960629957) (lf 7527046288075924013086) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257863) (lf 963870381587415094) (lf 15638257863) (lf 15638257863))) (node (node (lf 119307280507029) (lf 3514795) (lf 6124958620587021942796) (lf 119307280507029)) (node (lf 93696104730989123407855654) (lf 7084252369413516525592) (lf 7969741127546529169444) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 819750793317302312) (lf 119311307530437) (lf 119311307530437)) (node (lf 131957436268718) (lf 1008918475173527628) (lf 131957436268718) (lf 131957436268718)))) (node (node (node (lf 13221798021) (lf 974953) (lf 1071934784021946382) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1008895937198424092) (lf 891790796242812942) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 963853888912998424) (lf 9002983982254581809200) (lf 4094009373)) (node (lf 1007711) (lf 8855301941074556616748) (lf 1007711) (lf 1007711))) (node (node (lf 95667109314694) (lf 3522835) (lf 1071946881670430756) (lf 95667109314694)) (node (lf 130303739076749) (lf 810743601377476654) (lf 972858889278324756) (lf 130303739076749)) (node (lf 126458200121538) (lf 8264961085922410414108) (lf 9003056057440805912656) (lf 126458200121538)) (node (lf 106994141370981130044981282) (lf 963865986225324078) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822230218758660702340) (lf 3408193) (lf 1044943975603830854) (lf 7822230218758660702340)) (node (lf 7717969971) (lf 954875284275494988) (lf 882802288551657504) (lf 7717969971)) (node (lf 61029271330887) (lf 7822230222052832739358) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957033582820) (lf 105561572573248) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1286173) (lf 3309935) (lf 792710503452639244) (lf 1286173)) (node (lf 135801968320663) (lf 8855148807692109463576) (lf 7674728330355460833316) (lf 135801968320663)) (node (lf 1761367) (lf 98964368425000) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 1008922873085821012) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 13356032135) (lf 2056315) (lf 738675561106538518) (lf 13356032135)) (node (lf 57727649128487) (lf 864777994370547742) (lf 9076536752677232869390) (lf 57727649128487)) (node (lf 8523341879) (lf 1080947481909264408) (lf 9002983986652628320312) (lf 8523341879)) (node (lf 1663131) (lf 1008900880974069804) (lf 1663131) (lf 1663131))) (node (node (lf 663565) (lf 3359007) (lf 1130537658029604902) (lf 663565)) (node (lf 91276186993368266130636814) (lf 918833290969448500) (lf 8707836061681529323540) (lf 91276186993368266130636814)) (node (lf 57730333745221) (lf 7822338307344378200092) (lf 9003083092232709718120) (lf 57730333745221)) (node (lf 1876069) (lf 954862082686779444) (lf 1876069) (lf 1876069))) (node (node (lf 87421443301511) (lf 3440973) (lf 1130537660848177232) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 116559172304980) (lf 936856480001851424) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 86866653675550) (lf 7583965261) (lf 7583965261)) (node (lf 62129722466349) (lf 1008911877969543232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86440483642843358226989070) (lf 3473791) (lf 6494001588452941152268) (lf 86440483642843358226989070)) (node (lf 4362543157) (lf 6641602569237720039448) (lf 9076861023945032040484) (lf 4362543157)) (node (lf 122610110881943) (lf 5235081256) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 698136016963354636) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 1204357) (lf 7852564533) (lf 1130531059214909452) (lf 1204357)) (node (lf 4362346525) (lf 83568118751256) (lf 9076680866765797359628) (lf 4362346525)) (node (lf 516147) (lf 810731500642664472) (lf 8707908129171172032550) (lf 516147)) (node (lf 53332287348809) (lf 116556554731560) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1155085) (lf 8523620417) (lf 108862053597216) (lf 1155085)) (node (lf 11745452171) (lf 100066497314856) (lf 8560172033800502018062) (lf 11745452171)) (node (lf 106115624272048) (lf 1008892084880736284) (lf 8560262135479863541828) (lf 106115624272048)) (node (lf 6510338135) (lf 8264961095818015064110) (lf 6510338135) (lf 6510338135))) (node (node (lf 29139004465171) (lf 3440941) (lf 1130538758212337712) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 954868679756505152) (lf 8707745990788493377558) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 783713199668396062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369543845) (lf 7822284278442500816950) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677910037) (lf 3539287) (lf 1108015258624950299) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 131954482577520) (lf 1098997064119549984) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1080950780309930014) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574767) (lf 117656200593480) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 303109) (lf 69826975031351) (lf 792718756098211854) (lf 303109)) (node (lf 99517413499013) (lf 810737553593761820) (lf 9076897039547911536652) (lf 99517413499013)) (node (lf 1400987) (lf 83568118792216) (lf 9076680886557006659632) (lf 1400987)) (node (lf 123709622493337) (lf 8264925065921484406828) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 918828892453707908) (lf 3482023) (lf 1130494776941264932) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 819749701120606252) (lf 8707908115977032499214) (lf 90673421238059478307602444)) (node (lf 117111747289221) (lf 8264925057125391384604) (lf 9076770970644182138950) (lf 117111747289221)) (node (lf 6510223393) (lf 7822338317239982850094) (lf 6510223393) (lf 6510223393))) (node (node (lf 86321931657349) (lf 3408183) (lf 1130522266879852612) (lf 86321931657349)) (node (lf 106114751783085) (lf 116553870278723) (lf 1071946878649925664) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 774706005782396958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911015) (lf 8265096208204882935862) (lf 16040911015) (lf 16040911015))) (node (node (lf 118757524684948) (lf 3309923) (lf 7674485122781442850828) (lf 118757524684948)) (node (lf 93696104730988573316399126) (lf 8264843990133075312664) (lf 9076545771971115532324) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 95662746484776) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 116556554731598) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 319495) (lf 7986815033) (lf 85222083526676) (lf 319495)) (node (lf 127005875298439) (lf 107212853706780) (lf 1062927584633028622) (lf 127005875298439)) (node (lf 12953559213) (lf 83571340066840) (lf 9003074054247129382960) (lf 12953559213)) (node (lf 1810643) (lf 94563235069996) (lf 1810643) (lf 1810643))) (node (node (lf 122893) (lf 3162391) (lf 1130504672680280102) (lf 122893)) (node (lf 8707709976289488486540) (lf 95668451000366) (lf 6125057704176870785044) (lf 8707709976289488486540)) (node (lf 1035945575395639430) (lf 7822284264148849655836) (lf 9076861048134287851600) (lf 1035945575395639430)) (node (lf 1876163) (lf 1080959576537169966) (lf 1876163) (lf 1876163))) (node (node (lf 30238650343447) (lf 3227973) (lf 1071965573368102982) (lf 30238650343447)) (node (lf 16308953267) (lf 112158642372675) (lf 1044931877552914464) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 7896026205547059920926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16108036326) (lf 954868679756595264) (lf 16108036326) (lf 16108036326))) (node (node (lf 85837127663781805736280084) (lf 3252619) (lf 972854491231813644) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 783709901133512728) (lf 7969930278730879074340) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 963870381587218472) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107217) (lf 1008923972597448790) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 598023) (lf 1007723) (lf 1062934734277804054) (lf 598023)) (node (lf 57727649128485) (lf 89620801503262) (lf 8560036925811680657422) (lf 57727649128485)) (node (lf 12953575607) (lf 7084261378811794538524) (lf 9076843020541638803512) (lf 12953575607)) (node (lf 6510321741) (lf 954857687324721196) (lf 6510321741) (lf 6510321741))) (node (node (lf 401441) (lf 3490079) (lf 882802294390292528) (lf 401441)) (node (lf 97318524510375) (lf 98966986260532) (lf 747680004065984534) (lf 97318524510375)) (node (lf 7047094345) (lf 918820094212669468) (lf 9076897092324469669996) (lf 7047094345)) (node (lf 7047258149) (lf 98964368588852) (lf 7047258149) (lf 7047258149))) (node (node (lf 118207768879239) (lf 3359055) (lf 1062968269717995608) (lf 118207768879239)) (node (lf 134702591025331) (lf 116561319805012) (lf 1098986069003108384) (lf 134702591025331)) (node (lf 132506252353741) (lf 8265060166213724373022) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016382146554406048989228) (lf 105561572999232) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86441664369572064459407374) (lf 734172511369134104) (lf 8707610877302113878028) (lf 86441664369572064459407374)) (node (lf 4362543145) (lf 7822194189957278826520) (lf 7674638259462424887334) (lf 4362543145)) (node (lf 135804116164807) (lf 131948912115752) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 1130485979237498892) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204359) (lf 134706416615604) (lf 1098963530625744908) (lf 1204359)) (node (lf 6510092321) (lf 107212585271320) (lf 8560226075896518934540) (lf 6510092321)) (node (lf 1564861) (lf 7084369463003828371480) (lf 9076897053841562697766) (lf 1564861)) (node (lf 48934106505241) (lf 117656066375720) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 42334217805837) (lf 8389533793) (lf 127553751547936) (lf 42334217805837)) (node (lf 26941055131685) (lf 4832387112) (lf 8560181040999756775438) (lf 26941055131685)) (node (lf 614467) (lf 6420241642551826022428) (lf 8707908145663846449220) (lf 614467)) (node (lf 8523604055) (lf 7822284274044454305838) (lf 8523604055) (lf 8523604055))) (node (node (lf 29139004465157) (lf 3408175) (lf 1130522266074546232) (lf 29139004465157)) (node (lf 3288719405) (lf 1008911876090257472) (lf 9076734915458884042774) (lf 3288719405)) (node (lf 114912724082829) (lf 86866653413406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 100060793208886) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214797333) (lf 3440987) (lf 1130537662861443182) (lf 2214797333)) (node (lf 31339772698647) (lf 8456732739) (lf 1099005860212703264) (lf 31339772698647)) (node (lf 51132995510293) (lf 819749693805658152) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291503) (lf 131949717749832) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2483200005) (lf 135805928128694) (lf 1130512367651176462) (lf 2483200005)) (node (lf 1026915284114751620) (lf 85766739353628) (lf 8781325797102559870990) (lf 1026915284114751620)) (node (lf 1548349) (lf 1080947480969412632) (lf 8707755012281399296048) (lf 1548349)) (node (lf 119311374647448) (lf 810742495758942252) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 5301854223) (lf 3211529) (lf 882795697320525860) (lf 5301854223)) (node (lf 130303739125925) (lf 918841537910636588) (lf 9003083042754686468110) (lf 130303739125925)) (node (lf 1026937276495052932) (lf 810733699665920028) (lf 8781713137456840015942) (lf 1026937276495052932)) (node (lf 1013431976714764496) (lf 1080959575597367342) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108257235077) (lf 3359035) (lf 1130533261996294212) (lf 117108257235077)) (node (lf 105564995961004) (lf 8322089027) (lf 828753594659684384) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 783713201815928862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266164902) (lf 963870384137617462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269787) (lf 3228009) (lf 8781289767206029213708) (lf 1269787)) (node (lf 105015777091751) (lf 711652306692849688) (lf 7969786163542802956324) (lf 105015777091751)) (node (lf 121510330671253) (lf 1080959575597105192) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 117656200593486) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 2617434119) (lf 958521) (lf 1130504671472320532) (lf 2617434119)) (node (lf 1035927981061849222) (lf 89620801191966) (lf 6125057700878335901710) (lf 1035927981061849222)) (node (lf 12684992669) (lf 954846692342661144) (lf 7305793459875714990136) (lf 12684992669)) (node (lf 1827027) (lf 1080958476085690412) (lf 1827027) (lf 1827027))) (node (node (lf 270351) (lf 3424537) (lf 936839992360697894) (lf 270351)) (node (lf 26941189349415) (lf 1080971124630487086) (lf 7969822183543728963604) (lf 26941189349415)) (node (lf 4899528773) (lf 864776898818342940) (lf 9003056061838852423768) (lf 4899528773)) (node (lf 1892547) (lf 819754096549871668) (lf 1892547) (lf 1892547))) (node (node (lf 47832447049751) (lf 3162439) (lf 1130538759688732742) (lf 47832447049751)) (node (lf 29140480991253) (lf 131948912164931) (lf 891813885987192864) (lf 29140480991253)) (node (lf 62127843434573) (lf 7527136360068471586846) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 105561572622400) (lf 16040960235) (lf 16040960235))) (node (node (lf 121506572181645) (lf 3416479) (lf 1107962482066194444) (lf 121506572181645)) (node (lf 31339772813353) (lf 83567715876888) (lf 9002947946860493013028) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 918839882200645672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507191877809) (lf 117656200904790) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 598041) (lf 114852565098911132447113276) (lf 137999715434528) (lf 598041)) (node (lf 3825606697) (lf 1080971123556745246) (lf 7231916388498450808846) (lf 3825606697)) (node (lf 12819292319) (lf 8264852999531353325596) (lf 9076897063737167347768) (lf 12819292319)) (node (lf 8389369941) (lf 1008900882853265452) (lf 8389369941) (lf 8389369941))) (node (node (lf 10035389090458612383756) (lf 3227941) (lf 936845489918836784) (lf 10035389090458612383756)) (node (lf 97318524477583) (lf 100060390514742) (lf 936831191234117654) (lf 97318524477583)) (node (lf 7181295691) (lf 85770363322396) (lf 7181295691) (lf 7181295691)) (node (lf 7852564549) (lf 7896161325630509187124) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782145171) (lf 3490127) (lf 1130538760896692312) (lf 118209782145171)) (node (lf 134702859493557) (lf 117658683949142) (lf 1044943972181000224) (lf 134702859493557)) (node (lf 16107962577) (lf 963857187447881758) (lf 16107962577) (lf 16107962577)) (node (lf 132507057823949) (lf 1080976068271767624) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 999886538786652302) (lf 711652308504789016) (lf 7674638245168773726220) (lf 999886538786652302)) (node (lf 101717107974297) (lf 774702707247513624) (lf 9076590809066900946982) (lf 101717107974297)) (node (lf 135804116066455) (lf 954875276826345512) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1130494775330652172) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1335435) (lf 134705476960436) (lf 698139315632504846) (lf 1335435)) (node (lf 1351843) (lf 734173611149213724) (lf 8707836057283482812428) (lf 1351843)) (node (lf 2056381) (lf 819738703521300504) (lf 9002839867066505691184) (lf 2056381)) (node (lf 5973385289) (lf 123153758814248) (lf 5973385289) (lf 5973385289))) (node (node (lf 112710479093893) (lf 925761) (lf 130852286480416) (lf 112710479093893)) (node (lf 26941055082509) (lf 123156241842216) (lf 8560226076996030562318) (lf 26941055082509)) (node (lf 1663171) (lf 8264916049926136627228) (lf 7969930297422576746566) (lf 1663171)) (node (lf 8523603999) (lf 864786794422992942) (lf 8523603999) (lf 8523603999))) (node (node (lf 83418980840616371656237074) (lf 3522863) (lf 1130534360702631992) (lf 83418980840616371656237074)) (node (lf 7583703087) (lf 105564056043584) (lf 9076897045045469675542) (lf 7583703087)) (node (lf 130306155323589) (lf 86869740421150) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798631) (lf 100064014434358) (lf 7986798631) (lf 7986798631))) (node (node (lf 5972959257) (lf 3318163) (lf 1108019657007087732) (lf 5972959257)) (node (lf 65424633258007) (lf 6346382606463792283672) (lf 1108019656671526944) (lf 65424633258007)) (node (lf 102762089264516544363790356) (lf 94563234840616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058031) (lf 1080976068271784012) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 11074117765) (lf 974965) (lf 1044920335231418382) (lf 11074117765)) (node (lf 30239724216359) (lf 918841536836894748) (lf 747675606019473422) (lf 30239724216359)) (node (lf 8389140541) (lf 8855355973274968883224) (lf 9076734929752535203888) (lf 8389140541)) (node (lf 761939) (lf 819749698503360556) (lf 761939) (lf 761939))) (node (node (lf 96217938911371) (lf 3457291) (lf 1130517866685792292) (lf 96217938911371)) (node (lf 103915728511117) (lf 94568939749420) (lf 8707538824106122330132) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 810733703155580956) (lf 8560262142076933308496) (lf 98530627489893313900199942)) (node (lf 123709958062288) (lf 954858786836348974) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 117110136348821) (lf 3506491) (lf 1130538759554515012) (lf 117110136348821)) (node (lf 131954281685164) (lf 13087260744) (lf 1044926379994693664) (lf 131954281685164)) (node (lf 61028331806791) (lf 8855220868584682405918) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584161833) (lf 1080963974583681078) (lf 7584161833) (lf 7584161833))) (node (node (lf 1286299) (lf 3309933) (lf 8707529812508821061644) (lf 1286299)) (node (lf 135802102669479) (lf 711652308840333336) (lf 7674674287159932289060) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 98960878764072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 131949851967566) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11208351879) (lf 860249) (lf 1062934734143586324) (lf 11208351879)) (node (lf 2751782949) (lf 810737553727979550) (lf 7674584203072756809742) (lf 2751782949)) (node (lf 4362592287) (lf 8855446045267516456984) (lf 9076689898154307928120) (lf 4362592287)) (node (lf 1728715) (lf 7896125292435443646508) (lf 1728715) (lf 1728715))) (node (node (lf 5436088335) (lf 3440925) (lf 1130531060959739942) (lf 5436088335)) (node (lf 61026049810471) (lf 107214061682734) (lf 8707754996888236507156) (lf 61026049810471)) (node (lf 5973286983) (lf 963856087936204828) (lf 9076897081329353392216) (lf 5973286983)) (node (lf 1925283) (lf 864790092823658548) (lf 1925283) (lf 1925283))) (node (node (lf 84023517546408279848181766) (lf 3342663) (lf 1062963871671484496) (lf 84023517546408279848181766)) (node (lf 64325255864341) (lf 13087244366) (lf 1062950674377408544) (lf 64325255864341)) (node (lf 6510223439) (lf 8855301933377975222302) (lf 6510223439) (lf 6510223439)) (node (lf 1941613) (lf 954868682440998976) (lf 1941613) (lf 1941613))) (node (node (lf 990895282651873420) (lf 3359103) (lf 7969732107153134878732) (lf 990895282651873420)) (node (lf 4362543159) (lf 1080947480969150488) (lf 9002983975657512042532) (lf 4362543159)) (node (lf 119311441748167) (lf 1080969471201902632) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 131949852065904) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1006739467) (lf 8523849841) (lf 96767425511456) (lf 1006739467)) (node (lf 89464347826477860678582308) (lf 89620801896478) (lf 8560081961807954444302) (lf 89464347826477860678582308)) (node (lf 4362543137) (lf 783712100156768284) (lf 8707755023276515573828) (lf 4362543137)) (node (lf 8389369885) (lf 810743595270570030) (lf 8389369885) (lf 8389369885))) (node (node (lf 10134659219) (lf 3162407) (lf 1130531061630828592) (lf 10134659219)) (node (lf 131403519221903) (lf 100066497904694) (lf 1107967979624333334) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 963856090486456348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443580645) (lf 963869284625989684) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782145159) (lf 3424597) (lf 1130534363923857512) (lf 118209782145159)) (node (lf 103915996881045) (lf 123156242071648) (lf 1107994367903711264) (lf 103915996881045)) (node (lf 14430150867) (lf 86869874950174) (lf 14430150867) (lf 14430150867)) (node (lf 1080994218402152652) (lf 8322138184) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 18144022470681) (lf 783715955561054232) (lf 9002803818478277361676) (lf 18144022470681)) (node (lf 105565532897460) (lf 7527055291976643887128) (lf 7674728331454972461094) (lf 105565532897460)) (node (lf 9076770979996205891734) (lf 117653516173352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1130504670935449612) (lf 16309182643) (lf 16309182643)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 68727329415221) (lf 1130517865075179532) (lf 77978150488493595035746308)) (node (lf 6509830175) (lf 107212584845336) (lf 7305793435686459179020) (lf 6509830175)) (node (lf 516157) (lf 783709906368053272) (lf 8560262118987189125158) (lf 516157)) (node (lf 48934106603593) (lf 963886874261880872) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 11476787339) (lf 1040449) (lf 138001057775648) (lf 11476787339)) (node (lf 11745468587) (lf 95668450738216) (lf 7305793436785970806798) (lf 11745468587)) (node (lf 869299194305118384) (lf 85767141785628) (lf 8707800059272789360708) (lf 869299194305118384)) (node (lf 14832803997) (lf 819750794525327406) (lf 14832803997) (lf 14832803997))) (node (node (lf 14161436819) (lf 3457321) (lf 1098975076504469552) (lf 14161436819)) (node (lf 8781442908838841073806) (lf 918839882200670272) (lf 6789194535126662774806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 1080949680932519964) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676901) (lf 98964503232564) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551489900678) (lf 3424599) (lf 1130534364192292972) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 123158389571680) (lf 1107999865461932064) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 963857190132301854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080994217999302828) (lf 116556688949320) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1089541) (lf 7986667575) (lf 738668412469018638) (lf 1089541)) (node (lf 29140078370853) (lf 774708756574732316) (lf 8781713105571002810380) (lf 29140078370853)) (node (lf 1466539) (lf 864774699660869656) (lf 8560172052492199690288) (lf 1466539)) (node (lf 123709622509781) (lf 783720897994670124) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 918828891447050372) (lf 3326211) (lf 135248185573408) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 13087260712) (lf 8707836058382994440206) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 783712101901647900) (lf 8560262136579375169606) (lf 97926681079912863791333380)) (node (lf 6510321745) (lf 1080959575597318190) (lf 6510321745) (lf 6510321745))) (node (node (lf 117108257235091) (lf 3506485) (lf 936856485035114564) (lf 117108257235091)) (node (lf 7583703081) (lf 112163272884296) (lf 972867685371379744) (lf 7583703081)) (node (lf 121509793800333) (lf 8264916051025648255006) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257831) (lf 1008906378532208694) (lf 15638257831) (lf 15638257831))) (node (node (lf 119309428007063) (lf 3162467) (lf 6493893502061884063756) (lf 119309428007063)) (node (lf 93696104730989123407855638) (lf 702645109585575960) (lf 8560036937906308562980) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 864786790262095912) (lf 134704470319301) (lf 134704470319301)) (node (lf 131957436235950) (lf 1080976069077368908) (lf 131957436235950) (lf 131957436235950)))) (node (node (node (lf 1105927) (lf 974937) (lf 1071941932995690510) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1080949679992627228) (lf 936826793187606542) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 1008889885857792024) (lf 9076770958549554233392) (lf 8389107757)) (node (lf 680011) (lf 864785694777147436) (lf 680011) (lf 680011))) (node (node (lf 95668115988618) (lf 3195157) (lf 1107975678689460260) (lf 95668115988618)) (node (lf 6936768500368374268044) (lf 819750800632234030) (lf 1062930883167911956) (lf 6936768500368374268044)) (node (lf 117661100425350) (lf 819740902544556060) (lf 9076843033735778336848) (lf 117661100425350)) (node (lf 1892581) (lf 1008901982364893230) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 1130531063107223622) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1080976073842098252) (lf 891809487940616224) (lf 12282405043)) (node (lf 61028197523471) (lf 8264952079822667284510) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033582820) (lf 918839882334961728) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 18143888187405) (lf 3482023) (lf 828739301008474124) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 711652312329994264) (lf 8707745998485074772004) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 98964502642728) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 1080980467123880020) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 891803995751956615) (lf 1024123) (lf 1130500273559961622) (lf 891803995751956615)) (node (lf 3825541159) (lf 86866250981406) (lf 6494001589552452780046) (lf 3825541159)) (node (lf 4228243487) (lf 83571340443672) (lf 8707908139066776682552) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 1080958476085739564) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 3288604685) (lf 3408159) (lf 1130538757541249062) (lf 3288604685)) (node (lf 91277957943850287122169894) (lf 954862087988478004) (lf 9002983966861419020308) (lf 91277957943850287122169894)) (node (lf 5973286981) (lf 7896125283639350624284) (lf 9076870068527682142312) (lf 5973286981)) (node (lf 7315726437) (lf 963869282075738164) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615985504407) (lf 3457357) (lf 1130538760359821392) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 116556554731587) (lf 972885277557686304) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 1080950779504295966) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 1008911878103760960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86441664234464075638292494) (lf 3506559) (lf 7231871351402665394188) (lf 86441664234464075638292494)) (node (lf 31339638497305) (lf 6715389545532692463640) (lf 9076897052742051069988) (lf 31339638497305)) (node (lf 135804250415303) (lf 116553870278696) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367650955440) (lf 1130481581190922252) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1335429) (lf 7852433461) (lf 1062934733606715404) (lf 1335429)) (node (lf 6509830173) (lf 954846689523949592) (lf 7969885229540465754124) (lf 6509830173)) (node (lf 1007679) (lf 8264952076524132401176) (lf 9003056034351061729318) (lf 1007679)) (node (lf 6510288983) (lf 116556688949288) (lf 6510288983) (lf 6510288983))) (node (node (lf 3020136461) (lf 1024113) (lf 138001997414432) (lf 3020136461)) (node (lf 15772016811) (lf 105564055535656) (lf 8707745986390446866446) (lf 15772016811)) (node (lf 106115490054320) (lf 1080949679992406044) (lf 8707836088069808390212) (lf 106115490054320)) (node (lf 6510338127) (lf 819750798014988334) (lf 6510338127) (lf 6510338127))) (node (node (lf 29139004497941) (lf 3457325) (lf 1130511270958104632) (lf 29139004497941)) (node (lf 1450033) (lf 954870336271843392) (lf 8560226081394077073430) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 864777994169024542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 7896071254737473241142) (lf 1892455) (lf 1892455))) (node (node (lf 2214797335) (lf 3178841) (lf 1108015261108060268) (lf 2214797335)) (node (lf 1499191) (lf 131952335110256) (lf 1108004263508508704) (lf 1499191)) (node (lf 64327135158293) (lf 1080950780444147742) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856700463) (lf 1080987063388209224) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 565253) (lf 135805189939383) (lf 882790748645785614) (lf 565253)) (node (lf 125906229502117) (lf 819744752848519196) (lf 675618011578810382) (lf 125906229502117)) (node (lf 2056363) (lf 954846689523990552) (lf 7674737344151785357360) (lf 2056363)) (node (lf 123159866687700) (lf 8855220876281263800364) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 1171471) (lf 3514795) (lf 792723704772952100) (lf 1171471)) (node (lf 97318390292645) (lf 864785697394393132) (lf 8781695092272004923406) (lf 97318390292645)) (node (lf 1026937276964839618) (lf 8855220867485170778140) (lf 8707908146763358076998) (lf 1026937276964839618)) (node (lf 106389051217826615441096736) (lf 954858784151945262) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516339658901) (lf 3424567) (lf 1044942876092203076) (lf 99516339658901)) (node (lf 132503030849709) (lf 116561319460936) (lf 1098968476816801824) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 7084333437505344225310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781959) (lf 954863184882860086) (lf 16577781959) (lf 16577781959))) (node (node (lf 972878684850667668) (lf 3342691) (lf 7969633027961332547596) (lf 972878684850667668)) (node (lf 101717107957927) (lf 8855139800492854706200) (lf 7231916400593078714404) (lf 101717107957927)) (node (lf 119311307415701) (lf 954858784151683112) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211053) (lf 116556688949326) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 581639) (lf 7986683961) (lf 137998641659924) (lf 581639)) (node (lf 819750800901554310) (lf 89620667678748) (lf 1071934784021987342) (lf 819750800901554310)) (node (lf 12953559197) (lf 7896161310237346398232) (lf 9076861030542101807152) (lf 12953559197)) (node (lf 1810635) (lf 954857684640268332) (lf 1810635) (lf 1810635))) (node (node (lf 2214715405) (lf 3211543) (lf 1130511269750145062) (lf 2214715405)) (node (lf 8707709974640019669132) (lf 107214061289518) (lf 6493992585651732906004) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 8265006121918684200988) (lf 9076870055333542608976) (lf 44535120453701)) (node (lf 1876131) (lf 95665968349230) (lf 1876131) (lf 1876131))) (node (node (lf 47830836387863) (lf 3260741) (lf 1130534361642156102) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 112163273293900) (lf 1062946276330831904) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 8264961087021922041886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16108036324) (lf 1008911876090347584) (lf 16108036324) (lf 16108036324))) (node (node (lf 85837127663781805736280076) (lf 3449251) (lf 1044912086343483404) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 810731499300388888) (lf 8560226089090658467876) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1008906378532012072) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107185) (lf 1008923972731666518) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 335877) (lf 2056435) (lf 1130533258909286422) (lf 335877)) (node (lf 3825541157) (lf 86866653634590) (lf 8781397854696597929998) (lf 3825541157)) (node (lf 12953575599) (lf 7526983236581629083676) (lf 9076861034940148318264) (lf 12953575599)) (node (lf 8389402717) (lf 8265105209906579554348) (lf 8389402717) (lf 8389402717))) (node (node (lf 663585) (lf 3522847) (lf 1130511270421233712) (lf 663585)) (node (lf 97318524510351) (lf 98966986276916) (lf 792716001010778134) (lf 97318524510351)) (node (lf 7047159881) (lf 1008892084881047580) (lf 9076897093423981297774) (lf 7047159881)) (node (lf 7852630117) (lf 98964502806580) (lf 7852630117) (lf 7852630117))) (node (node (lf 118209782161559) (lf 3408207) (lf 1130533263338471512) (lf 118209782161559)) (node (lf 99517816152213) (lf 117658683932758) (lf 1107993268392067104) (lf 99517816152213)) (node (lf 15034097868) (lf 8855355976573503766558) (lf 15034097868) (lf 15034097868)) (node (lf 110016824868412175078228012) (lf 112155421147208) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 105014031999119) (lf 702645109250031640) (lf 6789194529629104635916) (lf 105014031999119)) (node (lf 4362543129) (lf 8264916047727113371672) (lf 7969786164642314584102) (lf 4362543129)) (node (lf 118211661586583) (lf 8322089000) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679219) (lf 85221546655756) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335431) (lf 134706416484532) (lf 1098955283147685900) (lf 1335431)) (node (lf 303139) (lf 89620399243288) (lf 8707800028486463782924) (lf 303139)) (node (lf 1548467) (lf 819738699897421848) (lf 7674674293757002055728) (lf 1548467)) (node (lf 5973401625) (lf 117656200593448) (lf 5973401625) (lf 5973401625))) (node (node (lf 95118293049483) (lf 8389533761) (lf 138004279394336) (lf 95118293049483)) (node (lf 59926672416811) (lf 13086818344) (lf 9002902898769591320590) (lf 59926672416811)) (node (lf 680003) (lf 774704902646890524) (lf 9003056050843736145988) (lf 680003)) (node (lf 6376054815) (lf 8265006131814288850990) (lf 6376054815) (lf 6376054815))) (node (node (lf 46732801187861) (lf 3440943) (lf 1044936279022436408) (lf 46732801187861)) (node (lf 62125695688749) (lf 105564056027200) (lf 8707836062781040951318) (lf 62125695688749)) (node (lf 130305886871749) (lf 963857187447570462) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927751) (lf 963870381587365942) (lf 7449927751) (lf 7449927751))) (node (node (lf 3825410069) (lf 3473755) (lf 1130538762373087342) (lf 3825410069)) (node (lf 65424767508519) (lf 13087260796) (lf 1108013059601661984) (lf 65424767508519)) (node (lf 64327672045589) (lf 864785690750451752) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826438094895) (lf 131949851967560) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4630683653) (lf 1112522164304265398) (lf 936833944174329870) (lf 4630683653)) (node (lf 1026919682161262724) (lf 107212853280796) (lf 9002686725987477143566) (lf 1026919682161262724)) (node (lf 4362575925) (lf 83571205799960) (lf 9002902917461288992816) (lf 4362575925)) (node (lf 123159866687640) (lf 8264952087519248678956) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 5301985295) (lf 3293449) (lf 891802896575283236) (lf 5301985295)) (node (lf 103915728511141) (lf 94568939372588) (lf 9076870019049658892302) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 810733700068573212) (lf 9076861042636729712710) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 95665833754670) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136316053) (lf 3391803) (lf 1130534361507938372) (lf 117110136316053)) (node (lf 131953275027628) (lf 13087244360) (lf 891803990382395424) (lf 131953275027628)) (node (lf 44535523139655) (lf 7822203200455068467230) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908841) (lf 1008906380411404342) (lf 1908841) (lf 1908841))) (node (node (lf 237595) (lf 3309929) (lf 6493920523659648335884) (lf 237595)) (node (lf 105015777091735) (lf 6346391613663047041048) (lf 8560081973902582349860) (lf 105015777091735)) (node (lf 134704470204565) (lf 95665833492520) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 123153624596558) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4764917767) (lf 7852597337) (lf 1130512368053829652) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 774708756708950046) (lf 6493992582353198022670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 8265105198911463276568) (lf 7674728341350577111096) (lf 1564735)) (node (lf 1827019) (lf 94566322077740) (lf 1827019) (lf 1827019))) (node (node (lf 401423) (lf 3490073) (lf 1130517866820010022) (lf 401423)) (node (lf 26941189316623) (lf 95668451377198) (lf 8707691946493453205524) (lf 26941189316623)) (node (lf 57729796874311) (lf 918820090991411228) (lf 9076843038133824847960) (lf 57729796874311)) (node (lf 1892515) (lf 819754096684089396) (lf 1892515) (lf 1892515))) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 1130522267685158992) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 131954482479182) (lf 936849882931986464) (lf 33538930286629)) (node (lf 5436465229) (lf 864777995108745246) (lf 5436465229) (lf 5436465229)) (node (lf 15906726059) (lf 7896161332227578953792) (lf 15906726059) (lf 15906726059))) (node (node (lf 846763051944411276) (lf 3441021) (lf 6493992581253686394892) (lf 846763051944411276)) (node (lf 31339772813337) (lf 954846689523728408) (lf 9076734923155465437220) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 105558351282216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 1080987064193646688) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 598057) (lf 8523800687) (lf 91269867290656) (lf 598057)) (node (lf 57728186064937) (lf 89620801880094) (lf 7305703364793423233038) (lf 57728186064937)) (node (lf 12819226783) (lf 8855148809891132719132) (lf 7674737355146901635140) (lf 12819226783)) (node (lf 6241820701) (lf 1008900882987483180) (lf 6241820701) (lf 6241820701))) (node (node (lf 1204243) (lf 3260709) (lf 1130517867491098672) (lf 1204243)) (node (lf 131403519221927) (lf 107214598111286) (lf 972859988789952534) (lf 131403519221927)) (node (lf 5302214667) (lf 8265096193911231774748) (lf 5302214667) (lf 5302214667)) (node (lf 7852564517) (lf 8265096207105371308084) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985488007) (lf 3539279) (lf 1062977065811017832) (lf 100615985488007)) (node (lf 101716973625493) (lf 117656200593475) (lf 1062958370958917664) (lf 101716973625493)) (node (lf 131956429430988) (lf 1008893184392675358) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057823917) (lf 112158508154952) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 999903581552459926) (lf 878288798956634136) (lf 7969786150348663422988) (lf 999903581552459926)) (node (lf 106115288719513) (lf 6641611576436974796824) (lf 8560118003799113007142) (lf 106115288719513)) (node (lf 9076798002144061571270) (lf 1008918473160097832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 792718755963994124) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597579) (lf 2023543) (lf 698140415144149006) (lf 1597579)) (node (lf 1368227) (lf 711654507528044572) (lf 9002983962463372509196) (lf 1368227)) (node (lf 1564851) (lf 864774696171208728) (lf 9076626843361478115376) (lf 1564851)) (node (lf 5973385241) (lf 131949717749800) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552835717) (lf 794689) (lf 134150821412896) (lf 112711552835717)) (node (lf 59926672416805) (lf 131952334995496) (lf 8781587005880947834894) (lf 59926672416805)) (node (lf 1728707) (lf 8855211860285916020764) (lf 8560226107782356140102) (lf 1728707)) (node (lf 15101321431) (lf 918829986596061230) (lf 15101321431) (lf 15101321431))) (node (node (lf 83418980840614172431630340) (lf 3244337) (lf 1130537659237564472) (lf 83418980840614172431630340)) (node (lf 3288703017) (lf 105561572532288) (lf 747687700647411744) (lf 3288703017)) (node (lf 114912724033677) (lf 86869874638878) (lf 114912724033677) (lf 114912724033677)) (node (lf 6912794663) (lf 7896125297933001785398) (lf 6912794663) (lf 6912794663))) (node (node (lf 5973155865) (lf 3375457) (lf 1130538762775740532) (lf 5973155865)) (node (lf 34638307581975) (lf 6420169582758764707864) (lf 6494001601647080685604) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 1008900880973791272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436268774) (lf 112158642389068) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 13221601413) (lf 7986913385) (lf 1130531059349127182) (lf 13221601413)) (node (lf 56628540153895) (lf 85767142006812) (lf 792711602964267022) (lf 56628540153895)) (node (lf 4094074925) (lf 918817895189413912) (lf 8560262124484747264048) (lf 4094074925)) (node (lf 761931) (lf 819749698637578284) (lf 761931) (lf 761931))) (node (node (lf 96217938911367) (lf 3408145) (lf 1044925283906158628) (lf 96217938911367)) (node (lf 130304007577741) (lf 94566322036780) (lf 9002686729286012026900) (lf 130304007577741)) (node (lf 98531217785703672605851654) (lf 810733703289798684) (lf 8707836094666878156880) (lf 98531217785703672605851654)) (node (lf 123709823844560) (lf 954858786970566702) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 936857584546742342) (lf 6641530511650192507012)) (node (lf 1466419) (lf 112155421147203) (lf 1098969576328445984) (lf 1466419)) (node (lf 44535523106831) (lf 783713204902936606) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129453998121) (lf 100064014860342) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302683) (lf 3342701) (lf 6493929530858903093260) (lf 1302683)) (node (lf 135802102669463) (lf 7526983234382605828120) (lf 8560118002699601379364) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 918833285130780712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 8456732750) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355835527) (lf 860217) (lf 1130533258775068692) (lf 13355835527)) (node (lf 57727112241189) (lf 810734798842003486) (lf 8560027918612425900046) (lf 57727112241189)) (node (lf 8523358271) (lf 1008889887736987672) (lf 8560226100085774745656) (lf 8523358271)) (node (lf 2056403) (lf 8265060173910305767468) (lf 2056403) (lf 2056403))) (node (node (lf 5436219407) (lf 3473693) (lf 1062940781927301158) (lf 5436219407)) (node (lf 34637770711055) (lf 819754099167117364) (lf 8560226080294565445652) (lf 34637770711055)) (node (lf 7047028807) (lf 1080949679992668188) (lf 8781713156148537688168) (lf 7047028807)) (node (lf 1990851) (lf 864790092957876276) (lf 1990851) (lf 1990851))) (node (node (lf 87421443301523) (lf 3375433) (lf 1130533262801600592) (lf 87421443301523)) (node (lf 64324987297813) (lf 8456355907) (lf 1098979471933243424) (lf 64324987297813)) (node (lf 7583965263) (lf 864777998195752990) (lf 7583965263) (lf 7583965263)) (node (lf 59930564993069) (lf 954868682575216704) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 8707601870102859120652) (lf 8117414155484147122316)) (node (lf 31339772715033) (lf 83571205537816) (lf 8707908128071660404772) (lf 31339772715033)) (node (lf 119311441748119) (lf 105561438289960) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 85221681618958) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 80396297311661228071944203) (lf 8523849825) (lf 96765278027808) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 86869874860062) (lf 9002803819577788989454) (lf 1400875)) (node (lf 96716463925156082222497824) (lf 810733698323644444) (lf 9002902928456405270596) (lf 96716463925156082222497824)) (node (lf 15101305045) (lf 7527082325669036064814) (lf 15101305045) (lf 15101305045))) (node (node (lf 12013707411) (lf 3211559) (lf 1062946279485440048) (lf 12013707411)) (node (lf 96218744414351) (lf 100064014393398) (lf 7674584207470803320854) (lf 96218744414351)) (node (lf 1679437) (lf 963856090620674076) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 1008905280899776564) (lf 15638241477) (lf 15638241477))) (node (node (lf 6715326495144419672198) (lf 3473749) (lf 1099005862830047336) (lf 6715326495144419672198)) (node (lf 134702859460773) (lf 123153624596547) (lf 1044949469739221024) (lf 134702859460773)) (node (lf 16309199059) (lf 8265096195010743402526) (lf 16309199059) (lf 16309199059)) (node (lf 1080994218402152620) (lf 8456355912) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2214846493) (lf 819744752580083736) (lf 9076590794773249785868) (lf 2214846493)) (node (lf 864792845495992472) (lf 783709903281045528) (lf 8707745999584586399782) (lf 864792845495992472)) (node (lf 9076798002144061472918) (lf 123151745400872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 882790748511567884) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 1106053) (lf 8389566549) (lf 972862741059141644) (lf 1106053)) (node (lf 2214830105) (lf 918823944382414872) (lf 7969876222341210996748) (lf 2214830105)) (node (lf 499763) (lf 783709906502271000) (lf 8707836071577133973542) (lf 499763)) (node (lf 5973401685) (lf 1008922871206674472) (lf 5973401685) (lf 5973401685))) (node (node (lf 13624270987) (lf 8523751521) (lf 107762541953056) (lf 13624270987)) (node (lf 11611234443) (lf 107214061027368) (lf 7674728318260832927758) (lf 11611234443)) (node (lf 106115624304824) (lf 954848888546983964) (lf 9002947964452679057476) (lf 106115624304824)) (node (lf 14832738461) (lf 7527091332868290822190) (lf 14832738461) (lf 14832738461))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 1130537658700693552) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 918841539252813888) (lf 9002803823975835500566) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 85770363699228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547845) (lf 864791188845625398) (lf 16443547845) (lf 16443547845))) (node (node (lf 7896026205551422750854) (lf 3473751) (lf 1099008061853302892) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 131952335093872) (lf 1044953867785797664) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1008893186271871006) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1008923970718318664) (lf 1957999) (lf 1957999)))) (node (node (node (lf 106501) (lf 69826975260759) (lf 747682759824424974) (lf 106501)) (node (lf 88255274378863047984037892) (lf 774704902311346204) (lf 9003074034455920082956) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 864774699795087384) (lf 8707746005082144538672) (lf 1466523)) (node (lf 119311441764505) (lf 7527055302971760164908) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 918828892453707914) (lf 3350935) (lf 138005219033120) (lf 918828892453707914)) (node (lf 90673421184014633310388236) (lf 783720904101576748) (lf 8781623034677966864398) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 7527055294175667142684) (lf 8707836089169320017990) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 95665833705518) (lf 6510288977) (lf 6510288977))) (node (node (lf 99516339626131) (lf 3522869) (lf 1130517868833275972) (lf 99516339626131)) (node (lf 7583834161) (lf 5235081283) (lf 1044925280483049504) (lf 7583834161)) (node (lf 130305886822541) (lf 8855211861385427648542) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577847527) (lf 100063880265782) (lf 16577847527) (lf 16577847527))) (node (node (lf 119309428007061) (lf 3195235) (lf 7231763265011608305676) (lf 119309428007061)) (node (lf 93696104703966975552176150) (lf 7526974227183351070744) (lf 8707610890496253411364) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 95662343831592) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 1080976069211586636) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 122887) (lf 974905) (lf 1130534357884059662) (lf 122887)) (node (lf 100617059360903) (lf 89620667662364) (lf 972855590743441422) (lf 100617059360903)) (node (lf 8389107741) (lf 1080947480969461784) (lf 8707908134668730171440) (lf 8389107741)) (node (lf 104576584825608356753915930) (lf 864785694911365164) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95668115988614) (lf 3227925) (lf 792724804284579878) (lf 95668115988614)) (node (lf 8707709976289488486564) (lf 864786790463569966) (lf 1098959680723746836) (lf 8707709976289488486564)) (node (lf 126457193447558) (lf 7527136358968959959068) (lf 8781713142954398154832) (lf 126457193447558)) (node (lf 1925349) (lf 1008901982499110958) (lf 1925349) (lf 1925349))) (node (node (lf 7822230220957885309060) (lf 3178821) (lf 1062958374113345606) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 112158508154947) (lf 936845484885409824) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 810734802667208734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957033582820) (lf 918839885421969472) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 85835946946058649289785356) (lf 3473779) (lf 891789696731185164) (lf 85835946946058649289785356)) (node (lf 9076653869361651925158) (lf 711652312464211992) (lf 7674737337554715590692) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 864791188308672552) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 1080980467258097748) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 204807) (lf 1040507) (lf 1130504671606538262) (lf 204807)) (node (lf 7046766631) (lf 107212987498526) (lf 7674593210272011567118) (lf 7046766631)) (node (lf 8523341871) (lf 711654505716105244) (lf 8781695115361749106744) (lf 8523341871)) (node (lf 1810525) (lf 94566322126892) (lf 1810525) (lf 1810525))) (node (node (lf 5436088333) (lf 3440927) (lf 828759098861748272) (lf 5436088333)) (node (lf 91277957943850287122169870) (lf 1008905283517022260) (lf 8707908119275567382548) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 8265060165114212745244) (lf 9076897090125446414440) (lf 7047028805)) (node (lf 7852597349) (lf 1008905279020531764) (lf 7852597349) (lf 7852597349))) (node (node (lf 118208171548823) (lf 3490125) (lf 1044953871208480856) (lf 118208171548823)) (node (lf 101716973740197) (lf 116561319788628) (lf 1044942872669356064) (lf 101716973740197)) (node (lf 7583965257) (lf 86869740683294) (lf 7583965257) (lf 7583965257)) (node (lf 110016824881924623630630988) (lf 1080969472007602240) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 7674593209172499939340) (lf 86441664369572614550798358)) (node (lf 3825639465) (lf 7527046284777389129752) (lf 6789194543922755797030) (lf 3825639465)) (node (lf 119311441649815) (lf 117653516124200) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 698139315498287116) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 1597573) (lf 68727329169461) (lf 1130533258238197772) (lf 1597573)) (node (lf 4362346521) (lf 89620399226904) (lf 8707754992490189996044) (lf 4362346521)) (node (lf 417835) (lf 810731504132325400) (lf 9076843010646034153510) (lf 417835)) (node (lf 53332287348761) (lf 1008923970718318632) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 5167620109) (lf 1024097) (lf 114359611818016) (lf 5167620109)) (node (lf 8633859947400709554314) (lf 4832165923) (lf 7674737325460087685134) (lf 8633859947400709554314)) (node (lf 565315) (lf 85770228793372) (lf 9002983993249698086980) (lf 565315)) (node (lf 6510338079) (lf 819750798149206062) (lf 6510338079) (lf 6510338079))) (node (node (lf 46731190542357) (lf 3506477) (lf 1130512370469748792) (lf 46731190542357)) (node (lf 26941189365801) (lf 963875879145463872) (lf 8707800033984021921814) (lf 26941189365801)) (node (lf 114912724082885) (lf 86866250760222) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944167) (lf 8265006136212335362102) (lf 7449944167) (lf 7449944167))) (node (node (lf 3825410071) (lf 3359067) (lf 1108015258960576620) (lf 3825410071)) (node (lf 31339772796967) (lf 131954482593904) (lf 1062977062656868384) (lf 31339772796967)) (node (lf 64327403610181) (lf 86869875327006) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438324271) (lf 123153624596552) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 2483134469) (lf 135805928259798) (lf 1130511268139532302) (lf 2483134469)) (node (lf 810742502000967812) (lf 864776894858919964) (lf 6493929531958414721038) (lf 810742502000967812)) (node (lf 2056347) (lf 963853888912949272) (lf 7969885249331675054128) (lf 2056347)) (node (lf 1008925627905638552) (lf 783720901484331052) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 2080497675) (lf 3547567) (lf 1130500274499485732) (lf 2080497675)) (node (lf 97318390292621) (lf 94562832187427) (lf 8781713106670514438158) (lf 97318390292621)) (node (lf 954875284410613892) (lf 783712105391308828) (lf 9003056051943247773766) (lf 954875284410613892)) (node (lf 123710025179345) (lf 963865983540903982) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108525703317) (lf 3473719) (lf 1130531062973005892) (lf 117108525703317)) (node (lf 132504104607919) (lf 117660831105096) (lf 1107975676205760544) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 783713201413275678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781927) (lf 8265105215404137693238) (lf 16577781927) (lf 16577781927))) (node (node (lf 118759605084310) (lf 3178857) (lf 8559928838321111941132) (lf 118759605084310)) (node (lf 101717107957911) (lf 702645113075236888) (lf 7305703376888051138596) (lf 101717107957911)) (node (lf 134704738771093) (lf 963865983540641832) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1080981565829988430) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2617368583) (lf 958569) (lf 1130494775867523092) (lf 2617368583)) (node (lf 1035927981531652258) (lf 85770363232284) (lf 1098956382188863502) (lf 1035927981531652258)) (node (lf 12685058221) (lf 8265096191712208519192) (lf 9076870037741356564528) (lf 12685058221)) (node (lf 2056413) (lf 963864884029227052) (lf 2056413) (lf 2056413))) (node (node (lf 3288457229) (lf 3277079) (lf 891803996086911014) (lf 3288457229)) (node (lf 8707709976289488437388) (lf 1008901984982138926) (lf 7674584206371291693076) (lf 8707709976289488437388)) (node (lf 48933166964805) (lf 8855301932278463594524) (lf 9076897076931306881104) (lf 48933166964805)) (node (lf 1925351) (lf 819754093060210740) (lf 1925351) (lf 1925351))) (node (node (lf 47832447000599) (lf 3293509) (lf 1098987171132375110) (lf 47832447000599)) (node (lf 1482805) (lf 117653516173347) (lf 1098975073886666784) (lf 1482805)) (node (lf 1712209) (lf 819742001921966110) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 1080969471202017344) (lf 7449976939) (lf 7449976939))) (node (node (lf 85837127663780156267462668) (lf 3187075) (lf 1062926485121400844) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 819738698689347608) (lf 8707800041680603316260) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 100064014286888) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 1080981566635507798) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4899282949) (lf 2056427) (lf 1130534358420930582) (lf 4899282949)) (node (lf 57728185999397) (lf 107212987547678) (lf 9076545759876487626766) (lf 57728185999397)) (node (lf 12953575583) (lf 711654508266242076) (lf 9003083065844430651448) (lf 12953575583)) (node (lf 6510321693) (lf 963864886579478572) (lf 6510321693) (lf 6510321693))) (node (node (lf 663601) (lf 3178789) (lf 891809493645049904) (lf 663601)) (node (lf 131403519221931) (lf 864791188510081078) (lf 828744798566613014) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 1080949679992717340) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 8265060178308352278580) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985488019) (lf 3440975) (lf 1130534362850115672) (lf 100615985488019)) (node (lf 103916265447589) (lf 117656066375747) (lf 936857579513495584) (lf 103916265447589)) (node (lf 16107839692) (lf 918821193724297246) (lf 16107839692) (lf 16107839692)) (node (lf 132507057873069) (lf 954875276826345544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122606218043535) (lf 878287699444989976) (lf 7231916387398939181068) (lf 122606218043535)) (node (lf 3825541145) (lf 8855211858086892765208) (lf 8560081975002093977638) (lf 3825541145)) (node (lf 135804116164759) (lf 8456306728) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 137998104789004) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1597575) (lf 1103514964915290292) (lf 1130537656284774412) (lf 1597575)) (node (lf 319523) (lf 83571339976728) (lf 9002947933666353479692) (lf 319523)) (node (lf 1548459) (lf 8264961083723387158552) (lf 7969822198936891752496) (lf 1548459)) (node (lf 6510288981) (lf 1080987063388209192) (lf 6510288981) (lf 6510288981))) (node (node (lf 112710479093899) (lf 8389402689) (lf 129752774836256) (lf 112710479093899)) (node (lf 59926403964965) (lf 112161125400616) (lf 9076689875064563744782) (lf 59926403964965)) (node (lf 1614019) (lf 7527046286976412385308) (lf 9076843027138708570180) (lf 1614019)) (node (lf 8523604047) (lf 8855301942174068244526) (lf 8523604047) (lf 8523604047))) (node (node (lf 83417800140907063963435012) (lf 3457327) (lf 1130531062167699512) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 105561438314560) (lf 8707908120375079010326) (lf 3288719401)) (node (lf 112713566560397) (lf 1008893184392364062) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927719) (lf 1080963973643829302) (lf 7449927719) (lf 7449927719))) (node (node (lf 5972893717) (lf 3490139) (lf 1108019656671526939) (lf 5972893717)) (node (lf 65424767508503) (lf 5829873772398985314328) (lf 1108015258624950304) (lf 65424767508503)) (node (lf 64327135043605) (lf 94562832187432) (lf 64327135043605) (lf 64327135043605)) (node (lf 110620845065368920025317422) (lf 8456732744) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 4630814725) (lf 135805122822326) (lf 1130517865209397262) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 918823944650850332) (lf 9076473702282449567758) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 83571340017688) (lf 9076689893756261417008) (lf 4362575917)) (node (lf 123159866671256) (lf 7896026213243641315372) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 43433863536651) (lf 3326217) (lf 1130512369127571492) (lf 43433863536651)) (node (lf 97318390243469) (lf 1008900885470511148) (lf 9076897040647423164430) (lf 97318390243469)) (node (lf 1630279) (lf 7822230220953321111580) (lf 9076870049835984470086) (lf 1630279)) (node (lf 123709958095064) (lf 95665967972398) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 99516339626117) (lf 3440955) (lf 1130537660042870852) (lf 99516339626117)) (node (lf 1080969475564880044) (lf 10939777096) (lf 936839987327189024) (lf 1080969475564880044)) (node (lf 61028331806795) (lf 7895990176750040891422) (lf 61028331806795) (lf 61028331806795)) (node (lf 7047274537) (lf 1008906380545622070) (lf 7047274537) (lf 7047274537))) (node (node (lf 253979) (lf 3195245) (lf 7305577262904345001996) (lf 253979)) (node (lf 135802505339063) (lf 6420178589958019465240) (lf 9002803831672416895012) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 95665967710248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 123153758814286) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4765048839) (lf 7852597305) (lf 1130517865612050452) (lf 4765048839)) (node (lf 26940786663461) (lf 783715955963707422) (lf 6789140487533087719438) (lf 26940786663461)) (node (lf 4362592311) (lf 963853891463200792) (lf 7674737348549831868472) (lf 4362592311)) (node (lf 2056415) (lf 94566456295468) (lf 2056415) (lf 2056415))) (node (node (lf 663567) (lf 3375389) (lf 1130522264866586662) (lf 663567)) (node (lf 61026184060967) (lf 95665833664558) (lf 7674737328758622568468) (lf 61026184060967)) (node (lf 5436416071) (lf 85767142047772) (lf 9003074076237361938520) (lf 5436416071)) (node (lf 1990891) (lf 7822284277342989189172) (lf 1990891) (lf 1990891))) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 1044949473161969744) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 10939760718) (lf 972878680487821344) (lf 31339638464533)) (node (lf 62127843434569) (lf 7822284265248361283614) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 8265096213702441074752) (lf 16040943819) (lf 16040943819))) (node (node (lf 990878240020267148) (lf 3473789) (lf 7231862344203410636812) (lf 990878240020267148)) (node (lf 3825655861) (lf 963853888912687128) (lf 8560262117887677497380) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 954868679756480552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856689) (lf 1080987064327864416) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 9740205152083657146372) (lf 115457101795695841518534718) (lf 137999849668640) (lf 9740205152083657146372)) (node (lf 7046832169) (lf 86869740642334) (lf 7674638246268285353998) (lf 7046832169)) (node (lf 1581121) (lf 711654511487467548) (lf 7969885260326791331908) (lf 1581121)) (node (lf 8389369933) (lf 1080958477025542188) (lf 8389369933) (lf 8389369933))) (node (node (lf 1543675923) (lf 3309861) (lf 1130522265537675312) (lf 1543675923)) (node (lf 105015240155279) (lf 963877534855512118) (lf 1062931982679539734) (lf 105015240155279)) (node (lf 15772262603) (lf 954848891231698972) (lf 15772262603) (lf 15772262603)) (node (lf 6778560549) (lf 954862085371232308) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171532423) (lf 3375445) (lf 1130533264412213352) (lf 118208171532423)) (node (lf 134702591025317) (lf 117660831432790) (lf 1071965570347876384) (lf 134702591025317)) (node (lf 5839167571) (lf 1080950779504345118) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 112158642372680) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 999903581552459918) (lf 89620398538776) (lf 8560081960708442816524) (lf 999903581552459918)) (node (lf 106115288703129) (lf 6715398552731947221016) (lf 8707691956389057855526) (lf 106115288703129)) (node (lf 8191327264458147414166) (lf 112158508154920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1130500272888872972) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335443) (lf 7986896983) (lf 85221680873486) (lf 1335443)) (node (lf 1400995) (lf 878288799225069596) (lf 8707908114877520871436) (lf 1400995)) (node (lf 1564843) (lf 864774696573861912) (lf 7305793455477668479024) (lf 1564843)) (node (lf 6510288921) (lf 131949851967528) (lf 6510288921) (lf 6510288921))) (node (node (lf 112711552966797) (lf 3187075) (lf 138005084799008) (lf 112711552966797)) (node (lf 59926672416781) (lf 10939760680) (lf 9002947934765865107470) (lf 59926672416781)) (node (lf 1613893) (lf 774704906136551452) (lf 8707800060372300988486) (lf 1613893)) (node (lf 15101321375) (lf 95662746697774) (lf 15101321375) (lf 15101321375))) (node (node (lf 83418980840616371656237060) (lf 3375413) (lf 1130538758749208632) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 107215269642304) (lf 792723697592205344) (lf 4362477613)) (node (lf 130306960662733) (lf 7084324430306089467934) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040927463) (lf 8265060179407863906358) (lf 16040927463) (lf 16040927463))) (node (node (lf 84628054252200188107210772) (lf 3408225) (lf 639588115048153100) (lf 84628054252200188107210772)) (node (lf 65424633159703) (lf 6641530511643681980440) (lf 6789149506826970382372) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 1080958476085461032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796782) (lf 963882478899740748) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 11074183301) (lf 7986913369) (lf 1062934733740933134) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 963856087936163868) (lf 828740400520101902) (lf 88858040197222780681601030)) (node (lf 4094074909) (lf 918817895323631640) (lf 8707836077074692112432) (lf 4094074909)) (node (lf 1007709) (lf 7822284272944942678060) (lf 1007709) (lf 1007709))) (node (node (lf 783713206178758790) (lf 3457297) (lf 1130531060825522212) (lf 783713206178758790)) (node (lf 103915460010125) (lf 107213927448620) (lf 792714901499150356) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 819740898920677404) (lf 9002983999846767853648) (lf 98531217821732469624815622)) (node (lf 843877) (lf 8855401021365870575662) (lf 843877) (lf 843877))) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 1130517868967493702) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 112163272900684) (lf 1107976775717404704) (lf 3691421747)) (node (lf 61028331806735) (lf 783713205037154334) (lf 61028331806735) (lf 61028331806735)) (node (lf 7047028777) (lf 1080969471201968192) (lf 7047028777) (lf 7047028777))) (node (node (lf 1269907) (lf 3162479) (lf 738667307118886924) (lf 1269907)) (node (lf 100617327796375) (lf 711652309242986520) (lf 9002839860469435924516) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 954862082686615592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194641) (lf 8265105231896812109908) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 11208417415) (lf 729145) (lf 1130534358286712852) (lf 11208417415)) (node (lf 31339370061863) (lf 819744752982736926) (lf 8781388847497343172622) (lf 31339370061863)) (node (lf 4228309039) (lf 1008889887871205400) (lf 9076734934150581715000) (lf 4228309039)) (node (lf 1728667) (lf 918828890305691692) (lf 1728667) (lf 1728667))) (node (node (lf 270349) (lf 3490077) (lf 1130533259983028262) (lf 270349)) (node (lf 61027123585063) (lf 864790095440904244) (lf 8707800032884510294036) (lf 61027123585063)) (node (lf 57729796874309) (lf 85770229055516) (lf 9003074085033454960744) (lf 57729796874309)) (node (lf 1990819) (lf 918833285130944564) (lf 1990819) (lf 1990819))) (node (node (lf 100615582834835) (lf 3375437) (lf 1071971070926241872) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 13087260750) (lf 1107986671322202144) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 864777998329970718) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930637) (lf 963875881695756352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302559) (lf 3408255) (lf 8781388846397831544844) (lf 1302559)) (node (lf 3825655849) (lf 83571339755544) (lf 9003056033251550101540) (lf 3825655849)) (node (lf 122610110881991) (lf 105561572507688) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 96767426125872) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 9597722763) (lf 8523849793) (lf 138000520839200) (lf 9597722763)) (node (lf 3154485291) (lf 107212987940894) (lf 9076590795872761413646) (lf 3154485291)) (node (lf 106115691389105) (lf 864776894657396764) (lf 9076689904751377694788) (lf 106115691389105)) (node (lf 15101305037) (lf 810743598760230958) (lf 15101305037) (lf 15101305037))) (node (node (lf 14161191059) (lf 3260711) (lf 1130533260654116912) (lf 14161191059)) (node (lf 131403384938639) (lf 107214598553654) (lf 9076536757075279380502) (lf 131403384938639)) (node (lf 59928551710789) (lf 1008892086760243228) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241445) (lf 1008905281033994292) (lf 15638241445) (lf 15638241445))) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 1130537662458789992) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 123158389555296) (lf 1062963868517138464) (lf 134702322458773)) (node (lf 14295916691) (lf 954849990743326750) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 1008922871206674504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 53328528793629) (lf 864774695835664408) (lf 7674674273965792755724) (lf 53328528793629)) (node (lf 101717040857240) (lf 7822203197156533583896) (lf 7674737338654227218470) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 131948912164904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 1130511268005314572) (lf 8389566579) (lf 8389566579)))))))
set_option maxRecDepth 524288 in
private def p35345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x583e03f80c2ac1b01fc05f560b80fe0292b04d53908621fe41a648378fe2205a419c8330da220dab03c46f091154fea9f8207175a07f45e155a188da5682b02cf652c0721e47b14c27984a1af643c8c268d771af432486baac03279c49ec411128a24f2affc9e1125b273449655fd904a208460d4bb9abfa57fc1098205177157feafe8bc104063082afec2010422083c6ac55fb906220bc1e185f697470ef42fb41db8376076a246c48d042608441068ba2abf31a7c35a55f7abee083c101820b172d57deafb8ba303fa2ee2afbc201040e31aaafac0d9019a47caaf9c07f014557c60e081bb014557be03f80c0a66b036c07380f123494bae9759334abdb0e5412155eb88da120aaf4c0150dc1579e0719382abcb1c74af1c491097948660769218abc3124402b84beabbf0d1421855dd808204faaedc21d0e561b82aecc7a51161575e08185dd0b0923c647889cb93a222ca48ec9cb123957563a082412ba71e944d755d192a6273c45855cfa2c620f48b2497b939a25eaae6c6e110da1fdc33255cb891e1292ae4c9cf12a5571eae395c92676095c99355c984d6098c98e55c7a63e4d2c12e9330ab8b085411355c381be03b407591f2a573064c0c681992571547638f8742983b547460e47f390da1fcaae0c48f0dd2137c25247f38fe61992adfc3570dd600cc11440ab815603a406792448157467c06e91c8814f029c00480aaab7b158410280f2aa2f11cca8b55b9836e11840a581e6ab6f06dc23280b903d107d60de81f4ab430a141958306aad722a4473553f975a080463a4fd7911a21e47eb4c5b98b6317443d8c5e891b12345d5820b18411236103820f1999051e19787de82830504005814689171234209848aa893010425754458032004c35080c09147001445188a0a8331d5c27d54178106144c05244cb80c2132a99cc32b2a7d234e4e688d2899712642f9872d09954cd6a1e9419109a5122975d2eb282e212ca2252eb90c22124a0e40c78dfa12b2033c04900960134023804501be0384033924325e24d1499a82f3043a56bc9b980c70e5e4dec425935307720932063d5af26e60874ada825526a60f0c425937a80d71bac113406781c2037c024804b008e011424c806720c248b497592ed05e61cc406384cb2ad61a8423981f480cf038406f806900ce01ac0258047008a56e499c87312b7656d4ad095b72b5e56f492455a18e6256d4add82f32b4256f69238861247d56d610e95b4ab771264ac555b9aaf64cc2ad0c21d0e620bcc92495a12b5156deab587310932031c0bc84caab6b0ee412955a1ab42094aad9c7d30f4556c63ed874a8b63179426445a58b4a16c433255af843a1c9412855ad87865642ad5c34b086156a624c87230991569e0208142ab4b00640bf55a381f6060aad0c16d17a54ce6022958f2b424ce2ac7c4992b1d5686022958d26761264ad184cb0e5a5682ad1c0452b1a4cec2f995a190924cfaacfc4970436010c011559d8af61992acdc9d1118926fe4e789bea08f411c8228664ab33564c4d855978e16010c25855959336253a19cc7db0671564e4e888f0ab231fc441a558f8bce1312ac6c7232b09562e2f384c8ab1303f421848f9807e0dfc0a148a78bca20d2178c8a711f102260e0808885d70bc41758430ab0f126426255858932131aac1c7292b031cc4181557b893255ea471d551205504e609c88e2aaff1524a87c8ab11d125c6a878970aafb1d4c3ce557b8e62131aabcc72f04a555de10e8254a9ef1a04a7b557588a6076209cc9dd133904a609c8129004555ce09281330045076634281d8aae31264265556f893255b639884caaabf06ecaaf556b843a1cc412a5569889a1222aaec1bb2ab925ae4ee896a919327044644989894a26243b349b9939626e2ab3c7f1102155967ea87771ce5249e33f852a915f22bc493556393a22522ab0c73104a526264dc89cb129526064ee8980915722ac4b8490993a62422454c8a9130924c64c489a31261557e343955d889a076aaadc94f133623daaacc44b2a6d53e634394f8aaaf248c4e688daaaab059c0d75553929227444d85551837a0704060554f924627344ea554d850a0c0aaa5c6c510611d363a6885510ae4d5a3a6d35910b24e1a3a5c74b0d8a1d32aa4d35d271621849c955478d8a1b1c3ce55458e4e20c2aa1c1fd1ac555060fe8d68aa7f112c241553d87ee53f2a9dc09b03b554e610f8221086154de14282caaa6b23ec4e78946aa6706ac1b481ae91b322ac45f80f29183274c46c48ad915a23020fbc0bd03ed24864e98920aa63126c24e8664aa5f0cfc1b1552d8fe22052a95c6070aee1672a94c5770ba9549e7bd80b31acd54961a29523850a113c2185521836a19ec0e5551f88a204b4a78551d841e082c5d2551b83b6075c2288142aa330cfc1d25517837a05940fa55158df61d0aa89c7070965544647787a5939e23ea3d1c7a30d9e1e924d2c0b1247903160628011018d246e457891a913f227c4d286c2aa1f27144f1550d85ce542e4f18917938a245a488c9dd1221542607d8022aa0f06f40fb55058af616eaa81c9412a03277447154ff93ca23ae4d188ea93b727744ed54fd8892120aa7dc44f058d53e60dd809f29ef114c0ed54f5915a237aa79c1b5011a073445ec0f311b2274c45e41d9837604bc0ec54f183760762a77c4f70a51) (ReplayFast.packedGroup 6 0x42e41c683b1076e0abcb4b848108620bb406156978e421c7424882172d2d5bae07b8158adcf09949dd8401071a100c1a2871d092209849d88217217642e439096c9076e4f3c157969786660b4412288fd1206274449f89a712b659bcb4b84beadc716c4b1f96bcad4f476406f93228007000cb5356618e4656eaad2c2f32b5d1c6636986d50045000e026800327aa5b849d096e325fa598400193d5009a5b849d096e325fa085c38c90bb21725b6c9d8932301a6037c92d91d900fe5ba403b81890332064c9dd92cf0072597407d95a52dce2562ad2c491097e56942e181ed0186060c17683af08615ba610b88b52dcf266c48082412dcb0b4406155a5892212fc2e195a501815b8e248839f2c865a44b38d67112b15b86b6e95af2dbf0bccb68d25b01a64c8a001c72100061be4b6896dcad77149c258400380065a9eac693c6ad03149428b86648bd717ac332400380064e8402593cf0e421c74b5393cb2db64ec4b40932301a6037c0cd925b23b201dc000802d2cbe4f0c97e86fd0b8e591cb57c74503be080c102960d0d760cbc6ec56a780064e8402593cf2d165b6c9d8968100ee06249918199032606349dd92cf25fa5aecb535681916a5a044cd838d2d5d5a562cb93d280071c8410e8003278e16c49e582532d8a0eec1e193c327764bf4247802d033a012403b88b313a225242fe84a727a6161c37d95668b63126439085b0800708749e78721092201341288253071a0eec1e193bb25fa063c001807700025a2c9e585c702b2233c4e0895727fe12fc9d8871501aa4f4417f925a800701342488721116622dc45889d1127e273c4d3895b11964ffc9d880d501c2496c8ec82ff27a21d3c38a84bf0b8657bc41781df0fd2055400186c2a7ff4ffcb4a93d10e2a578ab6ed3b12db703ac99142b185da0ac4042828eadb316ac40856d78de64f4ab6ac04d2c6d5b4eb5193caada31f5c3a256cf8caa1ae2b66c84527955b2e4e889a70d855b2637c87210e8a1f5c9d8827304c24eec9d083bb2d8f087412956c58e465b0e37e8748ad375a6c9dd5663acc64f2ab60c83b27a55afe2da8379102d5af69e9883b27a95aee1de964d25f959be36487e90e8a1b0c3e8966ead734f543e893d10e9e207c36155ed842e012c38dc71b2bd95ade3a9877ead6b0b5c3cb56b38776094ab58c48f005a129ab57c9012d215ab60d095a2ad571f2438f87a0aafb1f24abe5693892e5a4ab54d6570ef55a9e2f495a2ad3b123c01684a70bfa1644b4e93d306f24b3ab52c7d10e955a8e42293d4ad43230447249cb93962522b4fc02d0bf95a7601684a70bfa161c9e986fb106d5a6e42f93caad33085c38d839f04855a5e2e1882ead2b4ffc17993d10a8a496ab49c04109655a4610b871d04855a3e39295b4ad1b161c2d684a727855a2e012802d00524b3c9e185ad2d13125c37e84b2ad0b066499156818e421c7410b8491116622dc45a968113a224fc4cd87d1134e256c48093d12d0a1d3c3f486c2ad0f0b5412056858922085c38e8243097e0e342e18834ad031c7410b8491116622dc45a89d1127e266c4d3895b120212fc12085c305a25a02b41c9592ce20902b40c8350dae1fa43d086c32cdf1d3c9e8563789221c642e284bea7ff0bd4ad748fba64623ec06984dd24b601749e348fba6464f3c02280d324b6016c02e805927424ffc9e3826711f6273c4d7966e91f7124410b92fd11f6254cb1b964b097e0e349ea967f8b8620cab12c2172c4959f600380170e0e16ac259567b8b5a04fa157c2bb055e10c2b3cd56312a959de42793d2aceb16bc1bc8142ace7210c9ea567193362402b37c7b90e8159b636b879eacd70af405284fd0a4e4f0c01684a4acd3001c00886e52cd1599e15e9666acd34f3c37482bd2786599e29380a48bc71b5c3d345dd8bc617743325665ab9226bab31c19b26455986991965f80524b3c07d802d2786125cb248025217642e407580d32762496c03f80230442087cb2e843103da0bdcb06565d8576596e0e8961eacb30b5c12056578dae20422fec48f0de6163c25345fb8bf6194c2fe565580c655eab29c6272ca315ec2fc564f8b22129ab22d64502b1544e24b9512ac9b0634991564b873e58f2b24c02b004e4762b23c491097e055cb22c4c712ad590e38c85cf097d590603b83cd933622d21e5c3cb083a0f32b1fc6fb0e9156fe10a95beac7b085cb1b563b800e05fab1cc21704ca0904aec8076ac6f1c4c0298242ac6b1264261563382b223fc263c9c1119d0e2e02e84c6870f0e2c20a8386ac6319f434e86b4aac3018cab0562f82ce1a842fc562d825e1a142dd53578bca130a44bc6fd0e85222e9ab8897111638829abce1910fe386a961c1852582065c9ab4185832a06749614181830a004c0c0562bac564c9c1369358ac5709c413c93209813086c01d822e90370fbc1f58c08902b03ec09e478590361b2440a47818f0a1b1c3c0562993ae24364e2890cac4f20244068f5aac4b23ec4a98241016a5792b11c27f05cd588638582368b4f169c332561f80fe0282b0ec7f11025586e3f88707102558661db83b108610956239847504a9585e23883c4ac2b03ec0bf561392c2274c4b65611ac2208041088d38ac2330041028bb6abeb11bc24353ff8e221c4c9ff4227842a00bc1518226a66b03ec0a15277a66a57d48d580e524ed)) (q (ReplayFast.packedGroup 6 0x4f5285cc4490911307696796770fe21c1cb5f49b78e5e5aca45cc54b00fa25b44e988b8934f4f544218002931b208c61b4933ab2259da465c7bd0e8117c64e580768bd717c42f5436980c25982001c00306d2000cac693cc918b1f443a3483793a226da001d3c7000620dc26d93ca906f000c41b84d3278520de9e686fd0e921b4439096d92d791c6e14f86ef0a0e01b22f9c04d031603dc2f946a9803203222f9c39f0b9e58ccb4845e18b5618ca1dbc6fd076316b4b49411793ba24cc20840038006045c1b4c05d2da105563918896822f4f3400196a7022d046610b82612d0d045e97e964d2d2e4bf408c93c727421c7438d8491008a0da49e585c7097e254c4e7898d2646045c0aa92ce822f00a408b4369ad2e019497e93c727421c7410b8491008a0da49ea85cf2c860e7c4ac89571336270448088cf048a5a340ad4369a64603ac9d880df23b25a2cb4b806525fa04649e393a10e3a1c6c2488045000e004c85d90b90762170c2f084bf12aa25644e8899b1292240408b92cf2cba30740a18369076e100423f843103ea0bb406243b7842e0e342f983f1048a0b441994117892212fc4ab89c1119e25544e888c501ee591c0ac81fd071a045c1a783fe87631c8408c871b000e42ec85c86a92cba0ec400a801107fe100441a836908fe1b5c157843105da0a3a1d8c01500220edc1d885f308620bb414786d7105d1aa685d90b9119617ccb0f960b0d0e53c424084510805188e3f8882e82335a9c0c493c72d2e4e8438e871b0922011400392fd00ca04649e585c7097e254c4e7898d264606ac0aad6a327961aa431188510b0e4f4c37d8379106d046697e818909225a2c0d39323259e03dc0aa807704c2037c9d891d902324f542e79643073e591208cc1a7259e03dc99181890e3a1c8408c88cb0b86189c31496470e920814b1c8f7e91971c84b4a41198e424b3c0c4871d042e124485d90b9071a0fd41f985f32c3e0cec19981c30fae0b449e7824511fa240c4e8893f134e23144ad8119097e161c2e1952d105e4f4c376966e82ab069c96792fd03121c7424888b7116a22c449f899b139e256c48088cb2c8612fc9ea85c30e4205541c69695906a1b243a4415581ee1c7410b824502aa5a36168968583be0312b1cc6fd0df65a549e1471ba78e5a6c9dd80452d1a017c02c93a124b65a2cb42871d04ca1244b1c807705a20b5417088b7116a4ec49e8893f13361f4438f895b120212fc38d96910b864f541c687a10dae20d2b46d68b2776011497e968d2d2e4e82b46c18f2d39307660e968c815f02bc00256af8e2a1514af156a780b25b42b4ec26500ee5764b3f569780b65b42b3fc3932d21170610e95608b7b16f432585c0acc71a7c35c565f892e12cab12c68503ad5836b06925aaa6711ac1e2841509054ffe4e788ca80074f34ac6800286d7125c01e96ba80070dacb31818900061b8cb4293bb2646037c0c6819323b24bf496780fb183a00e4b49814327860de4b6b4c1d8b5a16bcb6b93c28d7f0de42d7881686d7000c35f96db27625b849d0932301a6037c92d91d906d64f2c9ff96a286d709949dd93c7009a42ec85c93ff27aa5a5c97e81a52a661c7c9e88c1d08020ffc23f844910ea306c41d823b27a6301c1b595af85da10c260ed60f08e20ebc17684310902100c2288c1caa671b8c3a453ff8dc6253e39087488d7f4f1c02680030dc61afcb6e894f00025924b45898927964e8499180d32cbe496c97e96970b8e4f54b2387212d5d26ae1b88369086126263928748929f013400186bf00ee253c45b93a1127e56bc4ad93fe929f013403b88b1139e589492d96e900fe5a9a38dc2170e3516c606591d886e70b5c6db400380065a9a036c74f0ed5000eb3f80032da61c8cb714003800659fcb6293c32dc24e8413093b104ca4eec03680692d9216c49e793cb2d3a253c4cd89ab12020dccb6845f387620edc15743738e4642ec85c8373090211fcb0782ed08620ec44c4437380fe16c4b6293c3091e1c8c10b960f05a20bdc17d82ed27a21c5c3a7966f048a0e341fd8401106a0dcc2f99532acff000cb7093a104c24ec413293bb00da01c4034932301a6496cb3f93d52d9a4f1c9ea969725fa42ec85c81a52d7210041ff848108fe583c176843106d65b02b5cd3c727aa5a5c97e871d0922085c85d90b9071a0ebc1da82af2c1e0b441768245086223f4481848113a224fc19d89a712b61f5c25f96b9279d5a5e38e8491042e0e7c2e7964312b2255c4cd89c11202233c122815b05a2077cb06567f80fe4f1c13093b104ca4eecb6493cf2cfe4f2cb4b874b0fa25b9c19780c2adcf5b249e793d10e9e09949dd83bd0e4201fc248826127625b9c1fd96ed05ee0bb44c48373a17642e4157843106761ea41b956edac1a059c41956978e421c74248821725fa5a5c2e384bf12aa27444d3966f106159fe3908261276209949dd967f077a17a40d288352b2210040c183ff0ff2120407d8388acff5b249e7872104c24ec413293bb217642e497e96972cfe120423f960f05da5bbab3fd6c9279e1c8403f871d092209849d88265277642ec85c96e707f6069c96780f72cfe0bdc17d82ed27a21d3cb76833b0f520dccb77c43113131fe4418437388a20dcc05380a127a613f401e887113124f0ab76c32d0e9559feb0681df2cfe591ab4bc07f2176) (q (ReplayFast.packedGroup 6 0x6d40e341c9836a07220f5c1b703d5079e0db81e683cb06dc0f24245842e091211fc217047d12fe24884be8483085c12041f788ea07da43bc86710ed12ee24884ba928b138c4d340f9928a03e2476c94511d923864a288e092e7268c4d04967934625ca49fc9a312cd23564d188d4800b24fc00248b7927e22da4acc99b12b101f64e2807c92cb27144b24905938a241245fc9c5117d248e4e68922926b274c49a48a593a622924b0c9d312c124de4ee89369253277449447ef93921fba4c8c9c70fdd1b0e4d686c2931f26a436146479332191a49dc9930c8d24e64ca8646926f263c32349359322191a208c93b0821230e49b8410917724e420848a5926a104207cc8c301f101f645d807c800b229400254498e3a015c29e95e2a83306ecb1253d58e5258d2028c0512d5d4f4e3129630a7a3015cb4853cb89b65b521c5c4990715095610e8254a78f086cb1042278de2089a9e1c49d2bad4eee02b95e4a763126ca0c53a18d3256da9abc26f2b7d4ce624b9448a5fb11b499c52cf80c2563a063c497018d496e02f95b4a1770184add4c2f837653da083c1bf020d0a3e10f828e84a30874128424f843a093a27dc49b09f507560dd81d483af06ec0eb41dd8376077211bc21b046d08d610d82348463086c1184233843608ca126c21d049912be24b84ae896b125c25a434d84420d322c2c49d0b0908be10d822e83e706f40f941f9837a07e20f8c1bd03e112c624b84b0895b125c256415b80be056a5a7c05f2d1d0ac610f82b093a3016cad249cf892e565a4e0c51d096126de01186d304a1265e2bd85f4859f057401142c98592105c16749038c8e10444818996934f00d44d34985827a255e00c80a08b27098c2c949538e5256121b5c70306d52526238952491bf237c2088903934624ea47dc34f0285232e49f890284eb09d446548cf8c9617d2450c4f90a5d16c61d684308b27085c16b87b72ba9162eae98740897b021c06144a5806a124447e890313a224fc4a4895b0949129e01a8491136226bc4e889cf1292254c252c4a5094e12fc25e85930b161a4427884c98c8e26142ea44b38012030a0adc21d078655e2057d6650e81000e00184b304f24eec057804d2a5a4f1a057c0030966099c9d080af2db64ec410e80630e625b7c12840af800612cc13393a1043a09e49dd96db27621324b268003278e1c4424884dd015e170c25f895513a225242d8800309664f1c388849109ba02bc2e184bf12ae2704467826727425b6c9d896d10b860874179824d071a5a140ad45b1800612cc13385b12741132697e83b900be1322057c0af2db64ec400184b304ce4e8402f821d04f24eec1dc84c9adbe0932262c21d07761cbc12740af800612cc13393a12d2e4bf400184b304ce4e8413c93bb09864f540578849279502beb2680ae84a708741298251075a0baa057c003096609e49dd80af259e069c9e384dd04ce4e8426193d50b9e30ba057c0030966099c9d09697031603dc0148003278e137438884910966099c9d0821d04f24eecb6d93b109864f54b2185cf12aa255cb2389d1138222844678159071a094c126872b05e64f4492d8545169e02ba261c21d136d12ce00183bd09ce137427693c3278e4f2c24b84b3008a012c02493a125fa1cc4ac544b380060ef427393c3092e13b49e584dd278e13142d6804109661b1438393d30986179485d44c580060ef427393c309da4f2c26e93c7098a179c24b9644898b4b3c00183bd09da4f2c26e93c725fa03dc0c584c50b8617949ea84c902b2233c4e088ff2c7a59549d044c580060ef427693cb09ba4f1c27393c3098a0174b3e925b27a61b9c47d44c580060ef426e93c709ce4f0c24b84c4a3b31cb49ab48fb91f6032c381836b23b125e64e98978934f123c374964e877b0ef4b3b93ca92671244b3047f38fe619940818584916b0bccb0745b3acda20ba2d3c5b30b4d13261c6839f0b824e821dec003099255841de44c9877a5a1ca9683bd09924bf426589a68eab165c35fc48f094d132645a93d52d0e1324001883d27a6593403b875500521b4436286bf259d22d626483bd0e5a59343aa44c9877a126400188b513362404b0693a1042e1c4cb2582412c7a4f541c6872d12664f44170925b00ba1322b06c3bd2adb1264031956c983b1ecc3a04755877a1264b6d93b1000601dc01680292c924f0c96785ad28921324293966911f5090e10b8242877b000c1de87550bd259ca3aac0032ce64bf49e3804d2d0e000c3888491077a170c25f8959133624044aa89d1129230749d0821704825934b0642b18eaa0ac2b06c2d100061c44248804d097e254c4e788b112aa27444a48077004a0004b2496472cd6077c058960c983b4f1c248821d07761cbc12985b1800e016c92d966b0b610ef64d38c1d2d0e0ef44195683842e5abc1709682983b4f1cb43968b27424bf4b2692fd2d1a5a1c026800300ee00b40148c1d27855a3600188b513362404b1e838d106524ce001872712655a2e1dd8832acd75b6c9d88003002259a4b3588faad0f000c42e93baacef216c00153cf843a4f3ab37c029032e01dab30c5c7097d596610b9658ac8b0184262552d809654b410e93a0ac731744b19c647130b26144e68992aac31794b39552d809601249d092fd279f0ee4ab053cd80ba55c2991c6e90e1e1edc3a050bb907a) (ReplayFast.packedGroup 6 0x4b3c98c41579332129ca5a8253007656bc97481572562011c15f80772cde062ca6c80d52632513485d82b72d1d0afe0ab92b129d25b8ca70870f04a622c41e682bf137e26d4a2687b727921d04a4c86c10dc61e5c4cd853f2995055ead792e90076086c4cc84a7296a1264b7194e104a601fc02e802301ea57bc0ef96db2cc201dc45887a527fe54942e1817102ae4c62b30c04900964c64a0881712add56be25394b52d7a56bc958552580ba030cab882d10e625492ad7c03b0932086c02e807f004603f48c8918d2bde030c23a939701d65134b2e95ae857f011c01d96e329c253a445887a5057e5044b26c2e12c912666015802d27c65264385899b2d7d129e02694e92dc6538438782532316463c4cc8025007a00e4a4c92e90dd259343a094f7136a16441e684a7031601dab26d6e32c9a5382a92d649282126664cc96c0857f5b8ca709191231a0adc11982bf0e125984a364999a72e03b4a65970729d20134b7194e10e1e4e5c4cc95e30a86150425f80ed2996022c129918b231e5494974819300ee22ccab195932dfa526428e95f32c160a44229806b29e24f8c342870b09695496a7496e329c21c3c0269397133212fcaf185430a8203b404582532316463cb84952529325bf4ab189b12e1b1ecc9e456fd8dd25bf2b84d4e9009a5b8ca70870f272e2664af185430a8212fc07694eb2e122154a6c5709adc65384a7586e72996022c8c5918f2e1226c4ab196fd29321474b85c5ad26715c26b7194e129d61b9ca74870f04a630724ccc0ed29960134a7496e329c21c3c129895b12b222dc4da970700ee06640c68193033651b498c92e929b203ec4cc94eb0dce3072b83c02b005a4f8ca4c97058e16266a057c70f0f6a14ec05756e3adc651340759396ae071bf44cd5701808659fab7fc0412a49266e01e899aadfb1afcae586710aee5bee28696f992ca24e2b2cc7172cb15bde37f96f586ea08d2b79c0632b195ba61ac96e8ade30184ac656ef8dee572ab76c72307155ba637a8228adaf5b5c91456e7868a0f2247ac8f502395b9638b8240adc756c4b5f56e185a2271ab64c23928da4c641e583931b915afea6596bb81da4e5a15dc6fd2931094e8c8918d2d76001cb6494e12dae48a401d93e304b609a41369411289a51b439289d104a64ac424082bb2d7e5b7e3ed833aadbb1bfc3a456db83264e5ab6bc0df272d5b563918748ad93001c004826704ee09c4a08944d27c600ec91480cb25620bcc06147558eaa53aab5dd6bb2d9248a2175c36f04a61b1411a823306ce0ab41758431076609321b7c2b506de08bab69c73104a15b268c8918d01c6532c06592b12d925384133827904ee09c4a08946d289a4f8c02d82f3049a09441d683b30d8a08d4119836f2da30ab421856c9a3224634b64944d13a2504412d826527c651b437f823504660ad4156836708620ce617b847f06715b268c8918d04c209a4a0893e300b659fab5dd6bb27c6096ca088269289a09c4b6494e0ad9b06349cb56c993a25b06b5e92b0ad7f035ca6556bd81a64e5ab5dd6bf28da5aeca08826704c25af2b5fc27304f25af6a2694e1056e5a2ab5dd191231a0afca26827729c21bfc4c442bf857e0adc1198c090d8a1b1c1b3825305d60044127828f076610c215fc36f057d1f1e3e384d50e815ae638f96b38f9e1d0a057c0af2bc55abeae595530e815a9e017829b2b890d5e01a835704515a8e029839304855a762ce897b12755a6e3848234ad2f1c94b1f5695868a11c41e456938c9217e2b48c6c52b095a3e3628232ad1b113ca9b568b8dfe08cab43d59313621d02b42c5910d7d0afe15f822ead071bdcae2955b0d7d59fe39286ff2d8e094411a8949046559de3858234aceb107c16556738fb61d1ab38c70b046559b615b8232acd7213ca75566989fa15ba47ac8c911e9599642e946cacc3215ca75564f825a114434394f0ac9b1ecca7448fb806e1afc114858711f5592638982670481591e49583a48a67012c133966e8a5b14b43268532ab4b1e94b2193d100325692b22c71d00ae0b5c29d89c6ac871c7402b87a52dca0902b1ec7770fc158c617f872b2aed270617f89c0ac4b1c444d889af2ac65724ae085552bc524ce02a8932ab5b1cbcad6448387ea120ab10c0fb2b4d58361a28380abf71cbc12855e5851a1b823cbc2d90f2d575e38f957cabab1a1cabc55d38a025702adfc3af030556ee2368486ab6f19f42dc55b58cfe14a2ad2c38d0305565e37986beab1f053c25f558b8dfa12c2abcc44d29e1558623781f0aa930d1c083553bacf212faa96c69f03e554962da9512aa3713e404450b7a16a42dc33254f7a7921ba401a89b129e7558c35f404f809e0b543898240a7931ba43a0525face24f424e3c9c72775496638184b0939b273492c853f27912776aa3951c93a71a7ca8341d78d02075a4e6c53d0a76497a4e4c67f0d71271e4ad88cb0481271617a89c18e5609424d6c7010ef51fcea9887f293531cbcafd49a78376546a4d1c44329e5164e389859284eb1b9413a45b38e4e16ca4d0c7152d051d363a695489337125c4e04999834e59d23d8c71f11891c6e3d8871a8233012c08c499580ae59fa035c21500d506160cc8184839706d40e541e3836e078a0f4c1b703d1264e343953a90e721944394229842a08a20e6c1b50399073e0da81ce838f)))) (q (q (ReplayFast.packedGroup 6 0x5c24b7b844b2a823aa467080b103b21a04a78812d1dda3e147cb880f2dee3aa43c2888d1f2a0cc40628def062e49f2b84c2051f215c1e0968384adef112c19595bcadaf15ec2fb4c2998525b5ab71c4f10b955b6e11d83a2adaf081443c8f8ead9b0424a784c29985207f443c8cdead831e1443c96c0ad93208c78a56c19e323bac7c48f831046054c406931aaa4f1a7431486b6a8d304d41c24c29931a30a4340844b29e20764244848b08da069c35b869d10f203147538f831bda3e24a9383170c0e49e2614c681089653c409694f903b20cc4a3481a70e96596c43d8c28a8d315bc35d4c298f0a3bac7c18ded07ce203439d9468982b201c4048ee2931b08044c68c33110230da4c6c44b04020cc461b84690d3607f45d294f918521224615846d08d602cc278855517f230543ca854b1156278c4c68876ad7f0de43c2550faa1e152ab5ec69f2a2d5aee19f823b05cb22ec48b82e4ac03219c415833f2c0125d639696348b9702e434c88670f2a152c4b68975115624d447689e303d6172c43b56b3904621dab53c69902a612e4abf81eaaccb59942a3568f821a072ab3ccdff0f2a36cab35c425058d59964b88876acc304eca784d038eca340ab2dc8791f2558c64bd8598ac03580443b55bd88da1222ad7c6112955566e43c8fa6ab2f1a04abc551d8ca61adaa84c33f022d536634e94d8a9fb5be428454f3a96a142aa75c43d0ce2024ca70c115039d536631286b6a9971c94127491b923625d2a5ac96511b95266384823097b732345ed81fb1a3151366c5941190f236329f1c4fb0cc94e5e4eb89650a194d5e23583f129f94c666f583e71dd14ba601f822ea403480490d8859244d48a64558548a3231bfc118518f8d0255728c5c231045e1b140038250917f1a040ed44f580c2561a1cec46b07ea121a14cc09101620c4c0f495bd117e23a20a8c04b09b61c7403b95d1097d01f610a8491116622c4ac987a52b9257149e895e3097e0a64149839d0732054445d88a309ea01f22f8c05b0be123e602c950891731c7412040fd81fa0d323e3c05b2c611d1e2d788f88d53016435481868be30bfc061406780ce01da29ac71300965924121833f08be0aee17389171175094e02e960e808b0114b608539296a01142f894e12b5e17c4a7087c72996011438f96c11382504415d853527c600ac12987471bd61b8c37e94990ac715742b193568f8f011438f87cf2a8e1d1a2f8c25305760114b6089c128221c74b5d94cb0be21d566f588811bdd17c629a93e30dd60aec01580452d822704a08804b04a61ea43e98741289a26c44d795930f4a5714189964885775b040228539296a137415d94e08a7301744a942bb808a1c7c26b9191057514d602285350a72254ca5a84dd09ae5384a65871f0dfe5aca29cc535008a14e44a994b48b9b00b40ce85958be217f229cc0450a72538438f96dc8b1b165cacb4539808a5b044e094110096094c29c96650b1a4ba401f89bf06ea53ac11a86e70e165264016807711662154ab194d90d7e069c4068bcc8b1b599429c80452d822704a08871d0096094c0148077116622c43d2824105a216341bb966a8b1b00a4ab187550a6a5b0425982348a7314e4b6d92e88a7326fcb354535ad82016498c96cd2d82016402e94b52a3a538426e965b008a2704a08871d2632012c12985cd299616541ba92e9005201dc45887a5048203dc9e8845f09ba094c025837525d200a403b88b12b924eec29c88b32b360ddca75834f023a163429a4595ad820174a5a951d29c213740038045138250440258253046a1b8c3858709293253ac0168dbb00ee22cc40694f28a6b137438e84910096085c12996c1015a01143c3918b231e0d3c1ba837725d253ac01486e700ee22cc45883cd2b36228c3d295c9136a047412093bb0f8e1654140853505ce246c32345cd808a5b044e0941100ba52d438e804b04a6016498c951d29c21374b30890104824f442a78491042e02b43c3918b1bc648a403b88b31162572425f85cd02a2228c9cb84f50502037c45c566184a60f3403b9229805a009ca4c97052451596e02296c11382504412996c8aa3b1bfc022951d2b5f1f3c3e894cb01de51324e0c05b138154961a78228a9d31b5c40b4525807a1494258546d80521394b4253ff807608ca9abd5cb256359e49dd44a78e16129a498c3a5126217528c8c7cf299523c64788228a31b00fcb7b48fb8dee23ea60ec6a12a0d1d56371870b0e121d54a4c49bf807e1c241bf82349333260c2e848f5807a12ba3e2c7c527911d6637596a6896b1c2c02184b4855b0ab43ac828e8577134c15d8746916b00b403b479785e60cd2360c3770469129e021965e808b0114b6b43bf8a1e146415fc5df0bb61992022d6e329c2094c02284eb09ba13b427394cb296a5364a4c803d0a3a266c4e784af0dc61b1438393e30b0e16b485d94eb00564ba498c835d031603dc0abc8f50451011625394b5057e0124025931928224f3c25394b5057e012ca088731008e4ac40249319008a5b8ca70815727c61bac4cc94e90e1e094c8c8918d28da1b04a2687b70b8209443a08471077e0bf44d884312b2601ac9ab829125d200e4b2d46c1857e011c958804b2822011445a42bf857e5b8ca70815727c61bac4cc94e90e1e094c03b83cd136a307215fc4a7296a4e5c0cd818d29b2) (ReplayFast.packedGroup 6 0x5dfe17f80c8937726ecaca95caaee306fc0de8189032a062c8589063077205f2bb7c5c3071a5bae024818b2dd531ae0708c6aaed317941e45765838206f4064576384d20984854575384d65a1eb43806aae2f015c268859298d707040de80d501823f8a0f2c14d03c9084e1098c6aadc70ddc11856c181260732b5bc21f043a0c02aa0c66f2d1d54360b881770045506624b849b0a5105e623986a102f207d29e0c6d10d8a205a9dfc66f041a3c4a9d3c47302ca07c29cbc6a102ce07ca98cc821097217447c0c5491e2f22ac4c34f158d42059c0fa42ab81360772153c2ab08120a9a789c443011a0732635c20d040a31aa774d48309a65272742c7cb2d6d389633b93972e79335e21b831119ad0c269ee8267274d0c16184841f0609378e097941899bb1144bb14cd784fe0aa2219c43319ae5c7266dc6810d71335e101972e997f22447cb4af590425ce2578c6812a3d263605c89318f2a0b9a35ac1532635195634e86290d6910ceb97898d2ea65dccbbc8655086611342248af515e20f441fa977119b6335c49888090d7615ac0fe8c95197e3354112833f2a9e5cf2498ccd707a207f44984ca5901220347c14af1ae5e5d4cbb98655089a2bd4bbc848b19b6112466b8de3065e0f9c652862b1c4a2bc266dc1fd1901335e0fe8cb2994b195422487852e5e1134bb98af509165dc460a8de3065e335c06280b925052bd62268e848cab5cbc0fe975315ea0fdc32a898d2e5e5dccbbc8c9519ba3204ba0848b073a5db4652830d197e115413f823b15e202c4171869b123223ac0f5815319b618a4bb7879519ad2bd632a97732e5e2bd4742c1fd19b92bd632a898d2e5e5d4c0db9741073a2bc4433846915ea335c3ca81fd192a32046598cbf04fe0c4c21e96ba9c4b5cbc35d87d30fb6335c06280b90f2a4a9c42d92ac926324c465f4de3865e2bd60fe8ca495e3550467049db8f2a543443b4655931a5cbcba997732ef20764340918f29e204b432a89db0342069c1fa810901161adc35d869d15ea2bc47ca4af58212022cb2d8af18ad65e024edd753131a5cbcbb997790d0253c432a81a707ea0f44096810903b2070c0db89db2e82122435b86bb08aa1a742a7856b15e25da46d38de11bde379c6f186712dc52bc64c6972f2ea65dccbbc81d90d0253c4084812d0caa0f441fa89db2e82069c35d812b231e15ac0528011049a1adc34e88330342070c5788f1b1f16054c7124af1931a5cbcba997732ef2076434094f1025a19541fa81a70d6e1a7441981a12d81276e0db8e531bd63e047ca8ee91e2e219c234869b087a2034bb28823067e247c49188c313b624a413e827f10ee0e8c7528787047211b4181465589161a04a78812d025608bc0ec86551ca637ac98c8f811dd220341128785277d1956186868129e204b4095822f024204248c7808b065e0e740628f130ad6025c35d86b90c52068c32a883315e22bd459b87dd0eb63a1259bc7d7076e14a257ad71f27aa0192578cb3715ea008c36686d515223c545784af58d961b4c54a8af51e2b1d249e04b3796762cdc0114f13873a1a04a78812d02560484084918f0116076405280111e26068cb8b81869e270e7418681af0c525dfa742ce851cae3bb46f797131e353a167428dbb1b4e379c6e48ecf867e0f5c05897249d0b4f047678f151d0a3c4c1f388210f2a51c29e0c3df104651ac13893c0aeff20ccbbf578190660c34bbfd6c11dda37bc7bb8f1b1f2e395c3b29712aefb241c48882e2aef70fd42455779aeee3e3c43c8f90aeef220c4478f96aeeb1cbc127577391025d7abb8c1fd19bd550e226839c99af550c66b576f8d3a1a6c23482e71232245c47589e303d621dc0a4881d0d6e192c2fc57598d3611a44159758aedb11241fb8486aed7016c1265769990207646f2556f899655bc1e357678c561aeabb2c43d044a0f9c1b25763825a0752bb0c7050465246e173891b0a9553a622194eb101e23844ec973c8eff1c04a74877eaebf22347cb429385260d7abaec7f901f95d6e2248486aeb3054ca7fc87729fe07aaba9d7532eaf30dcbaac87918695d4e100972eaea35d3c173573b80be0932b89c43d067e0f4c112835f2e760aaa751c705046122ee11d8461036e230c45d892d122e5c4a712cea31cae3894727823b10564c0a751d751047632947548e7b1d46463c112882b18124bfaba8d30326020c3c754882b1d455d3e4758918ae9b08ec171574b8f2a4ababa4c4490739553eaa78360ae5f5cbc6b354d98cfa5362ba3c40f06c15d1619f83d706c15d0e2268486ae8311b41978488ae7f153cb9b573d8eca19dc439573b9246242a286c4f10a195ce62bb86070ba95cde34e86b8ae6b091cb0b57338eea1dbc370448388d6120a4c6c98d1ace2634b97573187ee122ab97c8791ad15cb6198848aae571c943a157298caa14bab93c10906c924c619f893092ff1c0cb2f48af915e25fa4c6c203131924c623086010c5218ac66d8cd90d2a054c4128577126130be3408c2f29e200e404a8121004526364c6971cae4b118434a8153104a07ac1d29723925a239ab90c6290d755c7e395824eae3b3d0c43c8f40ae37016c1835719818a49f2083c57f020d4fbe12d93eeae2f1a7435b571591c225fab89c3a103c20b8ab88c88d1f295c3e34c80b903d55c261628c298e0a08d24c6c98d1852)) (q (ReplayFast.packedGroup 6 0xa4480d959300d603ac838501ba16a06fc0de88b312aa01dc06a80eb0312422c38884bf0b8655440bf901b0316407285ac1c1037a01340258047219d3f7e0dd80a6836706cc8774fdd89fa148429390f32b8243aa3dac4c50e320a44161806b215906ce02687190376070487e84c50e3206ec0e081b3014641ac05084fd0a4e43cc14882c321d6570485689510a870bc403541b38e223f7c04584c5036606ec01e803b2f3e43ac8568543014e0a4403588ef11ee5724aca95e3097e572c27886910aaa5bf22a1c03d21d65e7c38884c50e3213f429095cb21e6251cb1295c927921574af14541af861c647ee90ef220201342a180250a81150e88081bb0382028c83580a12f9a43cc3bb87b48a831c447ef808b098a1c640d981bb007a00ecbcf90eb215a02bc8798521014e0a4403588ef11ee5724aca95e3097e150c2a096fc9fbb1c6433186590ca2197c06a80ef216a3f74823915f218a41aa7eec711098a1c640dd87b71fba4414af880a7004a00f401d829121661bacb434fdd8e22013404584c5036606f401693230dd226c44d795632b92572caf184bf09fa150c2a095f12dfa001caf78fdca16b131438c81bb229644f4290906b2fa6029c012803b22420a4485a93232b3201aa882c5210a4e449287ec025005a00ac87590ad0a4e436616180a8a18b001caa850c389fa430637495ca82331c7408c50bda1f2139c87550b785c240aa831c7530e521f2c3d047cd8a36273a262c7190f9a131483190b1a16243e413890aca16309dc13490bc898b1314831d7c3207f00ec86044c5a07e42c485697b50e4a2d3c37c87452bae1f5426290c3218a21d4b6a90c50006430c83186630cb2194432f85ff216e173c29d8fb2a16309b413490e72bae4204262c42b08421314b8d84c2a1034424b4b883b220940febb190c704b642b2811c04320191f363e68718a007436485847cda1021f3481f90028f9b198c328900d057200ec021852b0f9a1e02801d0a92006408c88a80db21f94456001827122ad40ee020967a8f6b1ed47bc5023a07609c48115081a2861f6488a870505724204ad896e32126213c84e50818e96420413c9092a22b450cad890fda0e209c484950b1a22a09c485850d984f243f27f1c0d301be3f8a854d0a921b2096c85e50a984ce09c48545143837a01d42195131a286134c89650fd84da42f286ed06b21e5430638282c3046541ae29095f0a0b706fc0e097c0a07f1f5c3a5500d85725d824e5c9cb2cdd1b0638486c0953b251c16897888e331c648ad8a9d000e43f4898978b2fae43748c1903f00ba01648a3906b09ba136c8ba916b2e061bf41db967d201a597c82d91872fb2009c2c380f70316430412d81578dea0d740ab57d9ae0610ac20c96712b620b2a8c1d0fd22621c648ad97d323055f5ebc590fd22622a7438c915b00b6018c81f914709ba45d4b819182af131e9412050fd837a5e2438c915b09ce134c8ba91472b622a7402e903f01aa43f2bc3c6ff2ce52a7654e9786afab28a40468aa6af4f1c1cbd34a9d953a45d438c915b037a5f4c89884e72f115446a8895c4afa700f428e95f0af6710ac20c81bb0382028c053803b058d2a7638c915b037a56348a38a9d2f0f4034aa89786adc3134caf151838196403284bc5ab102d2a76b81913109a65e2238cc719207e036c84b4897837e070410e806300451c66be990c101c640342a781c1037a5f5c87e97d50522225c02e8719017e44c416882fb05e600dc37b918321ba1c5c12d804b2f66571244bd7d32182554402d90dd04b65f5c87e81bd112e0bec0624897a28e1c7402b84d7037a460c29d96e101891c66071900d007a125c2a797d721fa5f54be990c1037e07040de805d017e008c38c82fb05e60cb48c190dd112e45d412e87b515395f5ebe980e3201a153c2158419061a0b1cbeac663037619440e080a7014200f429457d381c6403401d81bb038203bc87e82b70141400e1799002afa30ee412657cf8c5258d2be5c69b03d15f1e37282670e81400e0e081bd00b603223e6c7cd0fb25f1c80180df211d5f1e07180ed1fd91f36be587cd2f8d5f36879853b21dd5f1e215842118d6016c18197c6af975f2c3ec97c2ada7018cb6957cbaf96032c06b9002af973f8c07190348f9b1f34be1567b837e06ecb3d57c98a0e389abe3c1bd01895f160c885c702a15f0ebe180eb01be3fd2be1d07b01c23fb2be0c6cb0d9a008abdfc08f1b315aae3a996aaaecb10ac2109764af7b554482357bb8866421abdcc8791ca95d9618197649ffb009c0168ffcaf6f421c269908aaf6b09a413990b0af6754441204ff18056009c7f857b18e3e1e72bd7d55106015eae27384dd2f555eb627384eb224956062158421038206f40649581071540e60238049207242ec80e57ab92a64482bd4c51b2f4f16ac25657a580ae164a3acc26b0eb120560208814af47013425f55db8ea6576abd0d0eb2f3a43cabcfc6e90dd643ac02190acaf3b1c0c28d84b0af3301341369798af370994bccc19d00ed5e5e540808d14411c660df81c10e315e5643a8f76af271f543a557918df21d0e3ea8742af1f06f4219907aaeff5dfc1134c6b98d63fd406f907aaf1b32540478e48af1706f4bc4c433212d5e1e065903eaf0b554480d5783aaa240eabbfc8f7079a019a867d0312efe433abc0c1c1037a) (q (ReplayFast.packedGroup 6 0x439e22890e6a2d7054c34a81e6a2bf113c09d809f03b9456e33d8f12884b1094166493f81220aa23cdc93f121d1e663cc879b0dc12cde3ed8b36a2af1184b53429988ca0a622b1c5670ac50ea626883a8938f13544e3514b8e265f1a8a3c04b2f35450e26d9798805f00bcbbf40af89aa02ba7f3c6f51fcd44f602696e084130824aa041e58d2a0792892c4512e0d448621f968e80cf009c033453389da14ca88ac6fd2ce54416025964ca20300dcb4150fd806a5a124c8c1012b7d06e601e966681f306e407c486990d226423f7c8690fdd42ce22190b2a05b111c81650f9806e5bba45cc057117143ce38496e2a1df1394b4f458d806a1632875c4452e79439e3429660a1bb17a4ad6404f84c6013a86cc49923b1434e01c965ca19f11bc4e949938376264a0fbc1bd03ed431e22681d8846f1c1411b50c5808659c285ec043278d42de2378f14a16b5d1c15250b38cf25b02840c69f0c561ada83dc9cf06d60b12094d4f103b601fc09450718ce6043c22381ca8d6719fc2b586b2a0d710dc18f847c8a4719e42914c2f88a630ba803d009200e1992828c695029a079a822c4f10ce2191a81cc16508e60f1281ad507086540c6227966b070540b633d81cca0571a1c0ed4523811e0732208c7870fc50c4622b831104fe11f42088515871e0b8a11bc03b058608da205c5150a4619921d4c02d0dd21c441d48077116622c4ab195c90d7e181cbd143a98e2200b4374861d0c2a54ec35f43a78752102c1d3425584aa07d2435c86910d6227a7c0c6910aee3e042e9501d8096592247dd5632b2623ea80dc0370dee1afa809d25504b649922a0c1bf038215027fec7290f393fe638096a89fc73f8c7f680cb203d3fc626e84e722413f9e1ae82289fbf1c0cbd449c780ae02ba2c5c58b0481268602b89c6912f015c4d047b5806e1bdcae245438eee028a0d9c7190366150c44b8fdf06d65f0a2a1d7c30f6a150c38c80ef01aa41ac81a83bd80ba55420d9c7b5036640e4be141b38366150c1de80ef22790ef61de95512036150a1dec54300ba406a0d9c7b5036606fc0dd83bd004e00a480e8ffd1fe23f9c1db918d200e3fe4815814506fe404a815c1b3203a0ef401380291fce3ff41db90071fe246347fc85b520272164809501d8e321ed41de901d0056150c81580ef000540ae38c87b50376070416180a0a03b00ac01681bb03825e747fe90b30a4243621dec7b50e325f0c83583bd2f86150c80e901b037a409e02d95eea03b10ac21081bd0606031480d43bdaf86150c38c81b30df213143a987c90ef61df429082c3077a1c64290871f0f921d4c3d082d1203a0bfc80dc0ef2035407638c852109fa013426280ef21a6441445c95352ddd0ef607783bc91c7005caf445438a861c6244bc7190f6a41acbe145438f6a150c877978f09a6135cbd045438a86017481587b50e32032c7fa80d721b91ed60d98719000e31ac01e87b521d6238c26984e121de225c87948e38f6a238c87780070a8706cc38c88970a8643ca471c00718d600e43da9051007642b401e90eb004a1c640d984c5009a0d5c87388e32bae431c8809765134240aa471c4c321011ed600381b3085610843da872511c64074183825086af0d5c0ca964111ed40760038c6b037a57ba471c1b30f6a1c94abe87188f6b1ed438c81b32bae001cbb280d5204d1ed63da87190366131480e88e32bae40b24e3c71d138d40b611c80072eca035481890352c8a4112471c00711c631aa80ec00718d600f44718fdf9fbe134c270913c9fbf448426b912491c71f54290856e86af1bdc1ab48978e465e423dac0072b1a06ce38c97c303660dac85e87b509ba139cbd691212072001cbd5958120591ed60d997c30e320dac85e912d09c2455c83580070f69150610d803b004506ce0d9854121f11ed606a97828a8303ac84941b3af86131438c81bb038215040d98025005a00ac7ef41b38a8206ccbe187b511c6407483888e30932225cbc0803d20f54076be181b30a821ed44718499203a225c01e90b4a03b5f0c2a087b511c61c640df81c1216a567c80e800322be43cc86986eb1fb942d6aa8907ba1d640b606a902ca03b1c0c4cd48e38e32441400395f08f6b15040d997c30e321ed4003805d20d640723dac7b50a8206cc4719071a0f641c4aa8901aa0e31c64215842120e141ee38c842b084243cc838d7af20c5238e3da86e90366131421584210606238c86391012b0242dc6d35039a0d61c62471d55101aa409c4718fdd8096164a3dac1b309325f0c031889700723f7406a87b52f093f7603195512056034c83d47b5a0e2126444b803b0e62018c37484c501aa238c7ee870f0f6e26c44da94f72b260f342c887b500ee554481c507180c6254a80ed0f32037035481a4fddaaa2238c991902a91c7198c32c86510cbe5ef23dad771022208a22a0c541000e03bc2a1c0d711c515062a097c30a861c640dd81c101de02843da955b1fb9150eaf897c28a835f0c38c802d00560dac81f90b283675f0c38c81bd0a8206cc2a18025005a00ac80d85272f75406e0dd81c101520b0c1b590b29fbf441405482c3077a5e748594543898a1c640dd81c11fbe03bc051906b0142406c14882c312a2150c1de501b89fa43048824fdf8e3213140038039203a3f7c27e901b2ac643040779104a03b00ec01c8007098a) (ReplayFast.packedGroup 6 0xd141cc827f088606d44338117114a235c472915b2f352c4e04684431eca0e0c1c282232fae39a21cccfd92ec636241cc88d68f1f5f6c762437f86fe1e3c66688851a01250e003961e8f273d94c02478f86fe3d94c0298071e9a460c0468443036a0d3c10c915b062322147b1421988ce219c13f831311ae237446094f51222045c486894305ce0b8c10c82a9054a1e4c3c7804b04b61bc4015822911de1e94121834306222c4c44f4f4d86fe601c05a8f4d1f6e21fc7da5807af3e3a52c02ce411ce621fc73a58039ec639048ad88d71222460c7208e95062609fc7a6893188ce02d449858018a0243e2bffc25b05c55d6e2379506adfb0d1479a56e3888a43acb14893eab5b21e462f437f9a9a0dfaa65c72d10613536237975a86ff1124243846b06fe145667f88791a010dfea65837f2c825f4c22181b51eca353413f83132dc608ecad696fd00e22f0462f88670a29532e2248f652996121abfec45f08ce3cdabfdc78d2d050e66a8083992bd23cdabfcc8250aee181c0a985d48a2b1454af457d7adde0a9228ac8e511d2229448b8514afa73d94739978b90f239d2a65c46b2995276647089d886ff1124afa837eaea35f5c1e456e3ac8238646ce8c8b1c36345cbc5915aac8311942338d8886ff1124bc1837ea6b339cc0468cfe86ff03141bf8f652b5a4d646a69641049a5dd491f97d32f7959068cf923b04765b8a1bfc4492bea0dfcbad54cb9d8a3a2c69c97511d621184b2053599d163b1c231935886ff3d941bf8449083a115423583810262587cad693591a9a5fa411d94caa6b33b147638d392ea25a84be5437f9eca1c241bf82330016001c9ac975aafef197432785b8adc736740468c8a9a9b3cd4b718f371a9a5fd646b84672a0257a2a85c8dd011a09fc48682a4a6b311ac237824d036206a40c3862710221b44b1f97e92a164ccc1339358afd35fa470c57f386260c5c6ce57f18292067a4bcc9790b3903ce05a80f2afdf19d4bf753efafe24fbc9da57f184ce09c49ce57ef821e072abf6c1692e695a9eb538dd907de3082ac0d5811bb20c5c74a57af8da61b643ce479f8e561e7a0bbc6a102ee07e28afc41d090d072604781c89ecb5e14bd7915f08da3d92b83c4470a455936062922cab7f02d47a65521888e54828afd7851eca5ebcb83846b08de457c23f97e92fb60c5cb26976b2b7d5936b83915f2f5e11acbf4847f2fda5934bed57ed90f23cda8afc48b22be5c1ab24c0b12c915fae4108f2eafd321e470d57c1868a0f12bd7d7af2f8127664ec8872afb721e476357afafb65eba2a1c54305895f9e0fa80592a0d0ba623382e8afcb43a413c90faafc720441c157e1a1d2099486457df84760f7c9f357dd93721daabedd70722be5f6643c9182a2bf0cc47eb46858d0a457abebc72f00b60942be9c39724a15f363908830af8f09b4132931caa17099413c933a85d31e5434b82e92a1621dabe0d7851ecb5c1c43c8f64af7b016c02f922cae0f5e147b1970707ee31740388e18af5f113c2444fd59faa22047ec5707af0a3d8c22797072f0711ac2435707af5e361cbc197851ec64bf4b835031845a40c2b83cf351c323b14bbf80b1062e0f7cb835783af5e3cd470c97851ec60cac1ef9782af77092418157afaf0a5ebc7b157b587be4ccabd7c46f089e121abd6d1f5019649e2a91c4752a4554a63049528af5723a4058891705c50ba63ca82e8af5322147ec57a182960e92aadc6852ab556e634d95b885d302d4174579f91223b12bcdd5e91b0d5e66171840f07415e4662e8ec51b0e476479a577faefe3cd2bc7c90d11d15e2eb5095e8af0b2214bc246438eee0b221ccd50101620e6432181e8af135a842915641ad4255f2734c109026a072c0e38675011a39a2a65d641299648eabc2c8911fb15e0e7628d872efe02c4b7e57818eee0b1abbfce1904763b12bb8c6270b79047e02c81aa823706940fa4001823e000408d576584460e1ab43c2212d0d5ca63249728873306dca8089110732045aaf4c69b2bd15d8e73a915b1a010b3e0b182ce91b3236447448ad915a243aba8ce2b22b632aab71d6e31c715d1e2ac84b90a915cf6062923cad2f11940f44347837e0d1ca9143ab85c6103c1d542ab817a5a5a09bc13705555c6e043852eae0f49c4bb593e6a78f02c423293c6adfb48fcbb5933299af02348ad8cd72ddf243446e56e3a2b6330ab70c22b2be55b46a83807f2b315b06093813700455aa64b2953aad4f0fac1f68bd8aa8319dc3b29540ad3f007406056978176008ab47c383070a00fc1195687868e008ab42d0e71ead5a0e9d084652ea10e66171839903c559ee460915a89f30c0cb30830689ef13dc27c828eace70a2c1855671a47648e412e9248abcb54e4af28430acdb0c6418f8e2aacd700ecb45566780b6130ab30c05b2d8d59760ed94f10072582ab26c23b062e4cc2b24c23b2475590691c8271249102ae05591c3268e034491e562581c6470aaf4c0b103d1570636486c5106910962128388ab7f48f4ad6d5ad1d6202cc69c55ad816202d46ba559983ea541c02c80c2aa07540c23e4367889e0d9cb68558186460c646d8557d81661a640f4555b82760772094c68502515506048953b8aaa143249fc765127d54d64488ed8a78f1a540f451d98162052c0f1518788e610c28c1cfd911223d928bac03b2cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x347ab6dc45f2db5619e18c83231795619618f831906463642712c765088a3892c31c013000e05120f5c69502a607aac30c44d30bf0f44243585d8d9220c2296d0c51d4630242965831901a60c2c2dc615029a44948285859867e60eac27c2031a89576660492e903a914ce80e95d90a65610e3848812ab231fc440986c52b2160a6c2198291df9610e404984286af00b41ab584d8f664932c16d82d309a1b82b7ed84f2df9615e95687b9255d61563d987ad25551fe604c812b03a90f061e087f885770cfc15d5853a386032c91e4f4d80123d32c28c009000e0302c27c019002602fac26c8e3003a02fac1bd3b310b64ed23fcc1010ff20d32b91c4612e4557fe34b80b5306d5676231882b2b3a57fcb6d54e1887e19d4a704c73836a06dc639584bac8623ba666cccd0416080c6394ccd999a07f46ac4cab9a7207f4655553384fe54cac24c12d19ba5db420e8e9483c7052c0f15847a9f23bbac22c4632b3957a623395e899eb043467a465ba5d2196ac21c8071de961068e28c0926410e86c0b87f12ffd0b4e16983a0ab9b1cb4ae657a1af4256e2c1fd83b11c95e86473892d10465e82c1ec46108d23cdac1dc27f087a2292c1cc44d2c0d5e8619f83d52f4160de3ca854a90e7110443958358da2178abc4d7892af958a600d80152c5160ce382877ab06310fcbec81cab05f5a849e3582d8036005405f49bd8032004c06148cb919626f21d2c3d5074960ae3638812b05320347e1550988be54223fac7f51025555eaab9120b04f1fec2c1834c9253609c4948ed8b04f0f8c1eb8f0eb04b0cfc1b058239e2a20cabf5c8232fd5276640489d8b043006400580a2ab3b1a4cace581f8f165d62c0ec085059533d60888cf48a9713c42aa854aafb30454bec581b88de3f5e22584889fab3f5c7ea57f18c025fc2c0cc417060d605e3f88830b02b200c40586c286c704544068362b0271c8c37058118f1a152ac07c415079124a61ed8ed083c7118449495010742078c11c80ad06013c9679288daafe71fe4bf9498580722612a99c45f0f161a4cb0041138072587a085c1652a650016085811300095d4643c8efea0734e9c0b29751207160361238300b0170a14a9b9809858e601e01d98058dfe08d2c01c6fb129d072e21f8675022a072a8b5c46122d55ffe3628812acef010cb3b572382a61a541d2972303cd5fce005834cafd30cbcaf557db8df6204abecd55706c5276633d844713b240b2be9c2cb058e5f2e01d969aaf5700ec01c8380af3f5e6cbf58f36af37208c4128fcca423473442d91caa04f4a640659210860f0c1c8138302af33004400380a48abb02342ae5791803a003c050431188d25f2a10cd7911faa5e4410c8fd906225e467eb82192fb15e2e22497408cb71a0c298865b0b7d5e16224978387e2121a310d7830c4218747bf5783989e186c618421988925d0410c57638df620443688744addf11b4bb6551b8516025ca8d56b78e021e0ab36c1752e695906b9183a0ac530304b5b4e418702390411956058e0a1df2acec82b10ed1576059855d11b25672b01c17502de008aadfd35900be0c02acec4612af94ffe01c803b070d4d6618383010e565b1a8ecc6832b393d3600380c29287250cb07421984323d3428a4fbf8c3a3efa3ffc7ff113d04de3438451026d461e3f8954b1021086610c83f723075e14b02512591ce3c96469819e9d2b39049ff83809c830e043848384854f11cc1e342198432460c10c8e4110fe0a9a720c2192c05335e23380b50f2a1a5c2aa84f112350aa622282a92c5221ca4edc345230d0a9ebd48f628433086422895f5054e390223bc69713b50a9e10c8451090e1e3c058821908a257d4b2097d304fe11dc792912519ae1074235838323b23a5411188e511d2239c2228909122e24b415382a526b256b6045955e854f02443b282a699af335c600512586261e3a7b2c9e510ed3c96892841d2ed913de27b843088ef086422895f508ee39068418d8688ef5f4c3c78e41043211dc22895f52f0602c413f964123b25fa447488e7122e24b47b28f3712623c929accdf51eca3c7a8ecd5e923b23cda7b2c14b04760f74bcc4e418f1e3d94bf944779eca11dc22895f517da0c4c72050d3854a245cbff508390f236227a6c0712fd13a566c397912efe5eaa720cf6517da335e62f8bc104fe02c462287952d051e4e13f96e28a2b56b462e447788a204b466e976d083a0e0438493fe8733029c8e7437fadde0aa210cc51506fe3d941cc9359043259b4bcf8fd91eca39cc13f8f4d122224c47da439990ca0864bcf84591eca59b421c81b506fe0e64046827f22b6335c7a6811711ba21fc438833d121a4d3c8e89763054a088c1c390d3249e02d47db4399843211dc3c94219836a3d941a783991ec63a547208447011a456cadf821923050e661cc9082adfb01640be50838f1e11240da837f1eca5e2c739935918ba110c189827f2ec60cf47a696fd1ce609fc22f83e12106045a7a6c44311ae241c0e38f4d05495d8e2218383070a088c0849762af171e3c22481b506fe2194223978b011a0c4c13f915b11ae237448682a504460e0c19e83452ffa045abc5cf652f155d9613f82a4aec75f5c0e34f4d82125d92734c03d2c3d0e667b2839930052c4e237976c873311243c795f506fe3d94b2097d308860c4c13f8b13067a) (ReplayFast.packedGroup 6 0x20bc41885c3071a497ac63d00b01be425292fd25f1375604e437886d0932604ac62c4fd318700ec15b960aac0b1f64b0258c190de198421786570c9e44ec89184992b9962fe42b9170b17b141cae5560590de0ae4b0248b589ce22d28edc04b093221bc436821b155e1b8438498bd23b620e42f2886d0cae197441885f8b17b62f44369069230244bc8bf818f107200b403b85e5116645a4ab190eeb17b21b4c5e9181225e20e427285e522d162f643684ed09ce44ec453912aad5b137427391229d133a244108e8eac6f454c269913aaa3b434426990cc95ef2bfc4108af6a9ef53dc8a084d3225553de27284db22454ec62fb8832a3b7215c8ce4ccda2ca212c8884213842633328dec85d1086447a7fec7290f4d3fd6436882e992b1b144174aaf90de21b410d84970e161b8213ac86f04ea432c886871326464f2488d87a91ff909d624c886f0cc221b421786570c9e086c13a95cd0dc21ca4557884b22752abe991886b90964652434d185264644ca13ac7050e1209d4389885721c509d613a8857231120de42e910c90534514269912e8f8f1ba437391368c8b0a74ae244f3aa3a16ea1a1c84f244d0b9e14e91da84ab15ac05387cf0f961f4c3d482550f8e47dc8f191f905ce137427384ed23e247bc8fa872912a658d43128007095d0b9e7fa8ff70f0e0b9c8f8872912a658d400893b1155e216c8fa42e784ce1c4c025914b135e1e9412195c913621b942c582170a9e12449dd89bb0d22117c41b86e5016a365c13f82e71236245c32284f109e61d9cb658871068620a443447c784aa15ac05387cf0f96153c3c387a90f8e12440268c95237a09dc38880d501d6473c8e086e52296162c4d783132b92392c43589baa37b15ac3e780a73179325626e98bc955f1ac415f496d8e0e54123e3c56b014e03ac06a87c70a72467a12ac56b014e1f4cb2a825523e21f1e07591c684ab15ac3e987cb0f9e029c3d496550f8e62fc38884dd12da47e43728741135e26d4ae483cd155e325412a91f4992b5e8c2e1804d2c6e24ccb3791fd237a46d41dd805f2d59095639586af238610cc069825523492abe42e91ec92db15ac05380eb01aa27048cf486b8d221d044d78aaf1c92325443584f10cf2152c0da896d1182258449a81c90a1615dca7b58bfa3ee62f607591cc8f8f1cac4e087c7235e03548fb47c784e209dc13c91ed23aa47c4879925b09ba47ec42a91f50d5e07cc21991c284ab1f1c02d83b904a962ee09f976d028962e622681d4b16f1bfc15c8230b16b0dd4604458b8e26162ac59c27104ce4c727b2c69b08ce4e843ca88eb1ec962c60878f252fdd62be2258331091162b63bb87e2b15707d421958a98d3e11bc0fa58a7805a1bbc35f57cb86ee5f2ac52c2b72189578615b966aa667170c4ddc71d2bc11c6e283803113761c6a990d32104b64ccaafad5f50916112c19a58a38d0616dac46c449311a121aa82c67d0c4a5412c50d5212d42079ac4fd1212d424142a34c34507e651a2c47c7232c69621605c950eaff702e4bfd45d79042175abfcd88f09ce1374a0f56bb845e08c400386c52d8d042e1fa810aa4ef1a54bfc41c98cf20722055d27701550ea602683a8a28700ac8a14439887262120f5c46103d5580622695f4a10319f48404fe780663f9a104c43f041110ae21581b30eb6106416555a58056000a03ec05700f914d61338534a6331a5c98c556f88be5aeaa20c0592b4942d621e90b4a7db118cb0045cb88d2172a953c0612add3a0e2318e82a0631bec818526987065bfc1c042d985b249a495382d724f10b6616c944127d9627622181ccb10b110cc4249b7843a26da9f5c25b27d5626e2d58384b133034c950569781625a5ac4bc0612ae1625600880070141624e39886e0b0a7614c06a80e1233d5eb6bd6989181aa03848d6587582b617d29a3d34730ea03bc922588fa84a134ca184425884a12bac46c41d08260e0ac45c01900160292c44c0ff027d619e10d9866adc3113c16396e10595620613390c8afcb6204bf253ffa7fe57caaf5c4492bd5621e0428430b10b111c7225883a5ba0714909555b88a2556a9a5d34b04ce4cc2a40c4e72901276e0de89dab10309cc13b9116a8ef51dca4584d32949619e10f82c6a8ef13742739476b0cb619c5e84d1f9a3e0c8cc32587f8e0a1e0ac3ec75b036561ce4e784ad26721c1c1c356578e02595c3c1442580861092660c82319815896ae198732c4961ee09f8e40a74709a413093a298d3023c63458798962003437058778d9a1b6c3c1587581aa4d1a335c66d0cde19ac675549ba9361374a5d47038e0612b2a02c41d08260e2221dc439086e10ec64f53f5a7ea035c06591c88c1b187c30653f5a48a038c8cf5347a47a035c9a34c4d81220234636460d8c1a185c62653bdab82559a9d2c1ab06ea06ba1edcbcf07b62f429cfd3a5277a09c49cf53bd84f24e929cfc267273d4e969d2826d04b64fd29d2d3bd04ca4e929ebd3d704e2099c9d153d7a7ae096ca024425889e00f40208424b0e703bc07091c8ac4b58949a35871aae261be3688584b0db1bfc4a757c180b2016cbe05865863e3422a04d86528120c5c1898d94a813388c18e8da485b30b6416a9408a8830b84a20586b8da21b1440857e384360884bf1564589ae5912bf1c6df0d9a5f8ac34d1f505464eca68fcd0d063a)) (q (ReplayFast.packedGroup 6 0x1e94ae4899527a226ec834838d0b86068cad1435ba22e44bc3fe886f10da106c32784290cba086c1c285bf20b208d41ad8597001e36fc370872f106d00d63e391bd0e8600d48b4911722fe46044df9059097e132441bc26521b51326384886d10220714437821b0e5e638c3708627032a281225fc0350e861f1c8bf8709099245dc89781c50cc2193c25f90fb22ea402c29885071bf221e46fb44bf861a445c20d8423097d132688b81c50836108cb0290fb2fca12fe24296dc806b1f1c01a86e9106d00d63e391bd038a218c25f89b1135e26d4ab195c9079a5fdc01a911d1fc244dc13c8711005a5ac4c7697a3227a572c2bb869109e219c42644035a37a071410d8709006a419c86e913ab1e70134014819500ed4376ae487a510de21b454a8def0dc21cbc39390cd226a4eec3ca88b8a0cf1c2443688110b0e636a803c6610cae193c32e9605200d12febfb87110f8e0714c7980350e82015644688811c4100d64df87090e221f1c8de81c510da09e488f910d20a600d440885870d7e251cae498ff21ba638c83385c300aa12fac7fc267219563ce42e911c8f8f46f43a181c5308663cc8bf919d0e221f1cc8190e331fe26bc133925f0e821c9c3d99192b1ff640c87180570e221e94ae484bf0b8620cc1c6826727a163ce8de874331e6213c8c058f3b1e6610c3a181c5109e1e44c7f9058b203098487d4791a25e1bccc8190db00ae1c7410b84910c9e197408485970b1a16fc4a387a52b9264044dd93bb0e4e170c8bd8833071a09143ca87910ffe3f22c81c86d0e5e0eec418590190da20bc41885c3077626ec86d58ff8e86071443696f506ea069c97486e30d8a1c141ff882f0776170c427912f22ee436c016925f137609844aa90fb2ac60adcae58507201563ce3a1984322e2213c8b458f19bda37944078dbaa00f45b48ba9006afef45c41b9c70906e55ae6b5c8ddeadbb11e46e856b99bb221f46ee4f3f838a106c2118f951f2621fc4388f3f22fe610c243479f90de0bd43cf51bdadba46f4b5c56f5807e5bd2bf0c27922315b763a19637308664028ded843103a46f2b5cc7432c6f210cc7855ed8ffe251a848c2652bd90dce43689bf06e5417e8c989bf20bd401e2839006a03344ec022850720311d0e3a19090aa3b21d402254f79bde37ac3c58da6a12307145dc96dd0e4a1c8484897e1221620ecc219106a1231c84392826104e64394865883b3086438a5dccdef10f237b23a1c7db31fe15ba1b9d7f7102107165dc89cf06e60714c7986ff129e58dc2698743107644da3a1cbb9139e0dcc0e298f30e861bfcb5c894f2c6e106c211874b30861f6c24299048e87135c269912686e72ee44e798f3038a1bfc4a7963710de21b410d912309c244fcb5c914d10ea0dcc39286e12c7e1d0c5ca915110e245221b9cbb9139e63cc0e286ff129e58dc89184e1227e5ae48a688752a3a56c48a6842d08460c0c878826106e52ee60e298f3177243143a59469056e5c0cc8184d721ea03ac8484bb9838a63ccc7f9089177203ac8784bb9838a635c5dc856b0e952ee60e298f329ee635c211841b31fe122484486ff2d72253cb1b864f1772641ca7c951f2bb1641e32b84230426046cc82c4d3226a43b4886887508f209cc6ef5089a11a134c8445903b1ce43c2c7fd8d70cc2193cb0295e10a61635e330864f0a5640fc29454698cc2193ca3490c50a561f542985469885a198420d864f0eee14bc3ed82ca838b0714c798829228a135c8a0d1592e0a631a342d17f0836189ca34883331f90716c79841b2d5a59dc25381c509ba13b48a085ab0c4e4544a34883331ad0716c7996ad218a273cb3b84a70d0a63fc28e87cd09ba13b48a49001228216ac2d6915120aa42340e2819310e22eba5dcc41b0cae108c327821b091a53c4a7c81db1326025caec8233024e1b2c01197e7177163fe27584dd227d63ee4e786610c9e408cc52852eb1e763ecc7a98f3225e195c24c821b0c9e21bc330842f0e1657348c0967731fe45a4c81883f22fd640e1bb9901908e445ac7fd8fb31ea63cc897870b0436195c24c864f10de198421795cd094e16ac8bf98fd90764602c7dd8f309da44ae89584a71086195c24c821b0c9e21bc330842f0e1657348b985ab31bb213c8ce512b90da44acc7c98dd227563e6425883d221a610c89b58f7907a464a3b5c74f0f561daac79c4e731e663d610d86ff302563ce2729169179f2f3cc709181308663c641d917eb19b21bc39498cd31df1f4c3ce565381a642525e7d2cf114f445c4368657084610a4834818f2ed2436c1e2826507262f3c6e788a723022104410917f1b961c24b298810914f21b439688a6aed31704bb4956cb1db01240c788b4b1d721bc3d487ab0f3a440ac74d8ab2129639e075908cb1cb00b4ae9589390de21b424c9892b137129c2d6989ab1c721b4397882eb1bf637c86b984321c6638441e90e4b1c321b4c6e58df893221bc330842f0cae193c10d884921ca5734384885521c5532e43694cab1bb1cb42f2882eb1b71ba427396b0b1b320f402258d7907a454ac6ac83d2329632e021842d0836632ac69c0eb213d3ff64378ffcb08721b4c2158d190da213cc219106ab470164ad158cf90da454c41e915130870ddcc2158cd90de10b421187290a720c043d358cbae0a5e7416558c980ee066484a525f90da) (q (ReplayFast.packedGroup 6 0x19c87f80e92aa60092033c067230a40fc070901080cf071499189b1136a558c1e6802d004a1ba40e286bf00ce08cc11786c50e1246242c685fd20ba45b41ba90bb223263b48364067838a106c327803f007641740ee900f00ce043c6404025838a5d8406880252185097e01a821b22661c14116d8f9318100c624c81c510de198421786570c9e086c01880e910d24c8c38298932b9a09d48ca984331ed03a60e291030e1e5c32018c49910de198421786570c9e086c01890ff0e0a5734421910a806326bc3d289b12ac612640e2886f0cc210bc32b864f043603a48c2903f0e0a4044c4995cd006243848ca964b20de4b3c8b789450bfa417a074c1c50f6e37ac4d895630dd212640e2886f0cc221b421786570c9e086c074872d2b9a5ccc384822d23125ac42c398f081d31edc4d9891d052210b42119655060603a487282d71b6e36d443f832881d310b4211830331ea37ec16b88751b6d033e01a913f31ea45640678035227e63d48ac849910de198421786570c9e086c38495cd30863332068c86f30fd033e8b1883d10aa4594c709154806b00d4c6b888b01a203a4067915904be213c8b1425f8dd20714437870904ee43d44d4917522ba401428387c7129626e412f82910ed64584833826721a9097e87982792221033e074888b006a635c37f8479135243d406798432222097c4c490d4819f00d407498d708f226a487a903f200a033c81b9163090a1e44b33883b22c91216074803522c6635c37f8479099245844d490f501a2222c0e2842d0846193c32e90d506060b5c12f9111231a415c2df85971d4111e637f80e901a2222c01a81c510de21b410d915d08f2458438a874f090a1b84390872522ca435426190052cd60adc13090f48987085c37784910f8e251cae4889f103e26ea242c0e9006a457423c91610e9e034437786ff31ae0714007968b052212148ba90050a0e1f1c5a68b3f12961e24bee4485801e5a2c074803522ba11e48b0874f0e2a0344377888b09220714216841b0c9e1974165848522224634be590570b7e458c2cb858d16ce27a4af6448584e643d223cc0e9006a457437f886f085a21b420d842304361c7c370800f2d16130c3e890f505961f04888848508f22c6658c8879163d1f0607480d1006a193c32e918d2f96415c2df91630b2e1e7e4388b66898721bcbd840e981a2222c01a98d710de21b410d80e909861bfc38f86e109921e743cf85011fc11e7e3e890ff0f3e270413090de8f3f410429e8df8899321bc3e4877a8987034426185010a0613248bb903f201513263cf80e901a2130c2819069099240fc7fb80dd1fc913263cf80d109861404264888a8f3f034426185010a0600d4c6b89a922ee403c8ba8709109e4622261c0e901a200d4c6b81c50986270c86e91770f3e1f0487d479f938645dc3cf82fb0f451e7e3cf90db0dde071481e9547289245d44aa900b2ac61f1a86ec4c3006a635c0e287c31ee541a644589c120d209dc864506984ce222a261c0e9111600d4c6b81c510de130c3f3906720d245dc86e984322fe21c47ba50dda1b6099488b506990de03a482c906785ea1cac3d350599116099c6fd44c3806a635c4d4870501d2222c2618dfb04ce64026fdd0db109e217487198432195130e4368fe12bb503a601a98d7098637ec8c2903f1352404407491029fc32d3443c8b489bf7130c01a80d11116635c0e286ef0a0200b4ae589472b9237ec7f080ef22053f8637f917501c640426fdd17b0e2209e41338f772f46446c8708821320646523e0c7c11ee5270e4379832898714ec0e28f7b10f23df2068c03531ae0714437886d0436449c261912f0dfe0344899877b0f9244d429d8df90dc21c8489d88751ef90346261912f006a449c43780d10f521ebcbd8913481a300d489380d1226a14ec06891350e2a07146fd89c312b20134af140d181a21d6c261912f0dfe00d489398d710de10b4436841b04361c7c370800f04663f847ff82cb0a0a1f445a24fe1898644bc37f89c1219a222c8ba826121d937ee261912f0dfe00d489398d7038a086c7b685051ffe45d48768dfb0e1a1c7c3929135219a1d3cb5a4dfb90de21b43708df996b621e45af40d1898644bc37f8035224e40bc06e80d121da45d47ff44c3806a449c44584c3205e09dc87698f9227603447ff91750e1244dc42b910d3206099c86649a990de1c1415c87828987222c26182792219130e4458267219a016c26189a89bef1e9c89a49a9b1f244ea445c1c51771218e55088791549212670188211bf520de4038dec8f8f00c4c5e479190a644423a1d8d7038a378201ac03510b61d0a1adc85506b51d0e3c880350c021d0c0e2864f0cba44bc3e385b722fe163c6f247c7806a18041b947918e861f1c89780350c020714327865d06e616dc8bf8ca510b2163c41f8ee3222e46041ba879120b11f1e01a8601096e21b432b865d10aa21241b9919d04ce26a487144c984ee43fa1adc861223900d61ad884f006912fe44596b886b746f43a1918122d20714436865708460d6c362882f0bd263a21add1bd0e8646043e39169225e00d40e2886f0cc221b4327821b06b600fc11984bf0e5e1b844718251152a5f94b029175138a0cb48bb8531201645ec3d68507168912fe88b81c521b6015c016826524be1c9c8bd8897207a12fc45898c8897f) (ReplayFast.packedGroup 6 0x63d401a822d225d011e01898f5004a153cc6b81c51bc2011c4d4917704ce595486f4047808e00c4c7a821b21f643fc133870531264322023c03131ea1264012854f31ae21b410d827704c245dc86d89c301a21cc4b994031804a153cc6b8035038a448c0189145008e452481f89a9200243c428182771bc1011e01a91230062451437480250a9e123cc6b81c510de1404c728f75164237844a3827704f2099c878910f21a2610c8339151229a1d3c38787fe806300d4891802d004a153cc6b81c504361bfc01891490dde1404ae5894b1372019c14880cf008e4532067c7af00d9019e01a9123004a00c48a48501005a071437795cb128e1e9437f848f10de21b410d91912d16003c37087210e4a03a48a990d122a242441bb910e808f21bc436871f1fc21b82018c03531ea448c37f80250a9e635c0e2886f10da086c81f84c9200245342818fe10dc21c84bca9152804b00c40678025006a0714437886d0c9e197410d80472246451424786ef0dfe019c8c6984320aa16fc8a8858d0b2e251c074879f0dc103a6386871f0e421c948a6915321a21d3c3f58217113d019e01a910f038a2ee437f803504e6099487890d113a245d481980cb2001011e01898f500ce011c074911704ca436cc7a96d305e6594c81e40e9b1ea00c4c21917f01d263d45e7404780ce00c4c7a912f019e0094023984322fe056cc7098fc82b745fc897864f0cba45a42db858f10e2382a023c02d0dde63d40e29117008e436c025815b22d2451c2e688b322fe558c38489bf0f8e43f48ba91b882b763d40e284230852229c6f785e70996379c953918110563722023d8f5222e071410d96d30e62624c1798709207a45fc02385cd22d242ec45340678062056cc7a90fb00ce45ec0e2842d0846595486d830305ae369a0add8f521f60984b2a90da80cf019c06740e990a245a2018c0cf006a03a4018912300ce44d2018c0350062056cc21884f22a1056e01a885d221d00c607480cf004a1b940e2815b308600c48c987b9056e4384133914b1362558c41b98a6856f17041dd98d484bf099c15b403190de1ca43d3879d04be0b443d4965500620714c6f82b78096162a0adc0e9019e056c0338735038a108c214911b04f20adc85d9769078a41bc8708dc9072e476a0adc0e9019e056c12f916f10c2446a15bc72d10d5097e437872931dd056e24c80e9019e21bc436821b02b61c34370870906b6444c42b97f682b71cd4bf280250dca07140ad956313621d043de98eb0e5a4baa0adc7352fca009437281c502b61ef43a089b5079a097c033916e84bf071401690ef128a0ca48a3825f31a5056e24c886f10da086c88190f70e5243bc3708709220d03a606780250dca1cd40e2874f0f561c3c074815b056e0c2c87690e92fca123c01683070e82558c4da83cd31da41941b990f710aa25148a3825f220d0dce2f38def151e132c6f396cb104e442a185c0cf01d20adc0ad870f004a1eac0e283072ac6213c1b98601061609e46f68def1bd644ac01690c10eca365c198887f1ba10dce01286e5006a071410d832904f21d044d789b50f4a0f341b991370e12624cc60909121990dce37281c5005a1f1c860837322e21c248034373838a00b486084fd04f206744a29147116a011c12f90173186412212fc21b0e1226fc12f4329a21a444c88e8945137e414a185c0250dca071432b8423221a00b43e390c11ff613f4c61903521090c1e38787ab0dca07144d88741229609e4b2a90ca856f056c01287ab060e26c44d787a531a25954c219563004a1b940e2830b220a433487187c70b1a3fcc82782b731690c2e01287872ac60c2c387874f0dca07141b9821704ce012c121838d06510dce86690290f8e0174b078ff286171b940e2842d08460b44185901d219a1f1c0168ff3318a4302194d563004a1b940e281dd3086532c89d919d091e629c40096ca860f610c01281c503ba213c8ce914b3206438a0eed8430e6a58da0adc0250f561b9401a81c5224643c40ad81dd2ac626c48a590d13206633a0eec1c50f8e400415b97cb181245441ba858d20a9056e016870f0f561b940e2910f04f24f244d889b52ac60f343e390c1200213f4c619033008e42340cc88b481d3033c074870f004a1eac37281c502b609dc3a089af0f4a0774b2a90cc83bb0b5c80e415b819e00940ad81c50dca1c6c186875b04ee4c8c4d89563314e161c0ee97cb01d6427c0e2858d209a07141ba98f083bb0714216841b059643cc80b858d1fd20dd4974415b819e00940e286e50e3603a418687352fca4c8c4d889af136a558c3d283cd03ba3fec01698ed21823fac0ad82d105ae5b4c7f9415b804a1d6c10d901d1fe6624c0ad92cf0e124064804883f202d077618687352fca07146f780cf004a1eac3c380e9061a1cd43ad842d0846077419496d30e621704031830702f255c2194c30d0f0e10b421183032cf1097ec49904e83bb0c343c387de81d300d4c734025806a00948a4903f2002581407090f0804b63d40129177207e581480580e121f500960128067acaa6332012c1c5004a58148c2806701d237bc0ee9189107a638402241ddac0a12644378661085e195c327821b0e125734a8e40e9a2da21541b9918880cf58140e297e104ce437c398925b0cae108cc559098804b0094b2a803184ee6202012c25f0062)))) (q (q (ReplayFast.packedGroup 6 0x15545af4aaf9692023c52543bb8a3e472435886af1fda0eea2cbc59716052a5613987a6951f18a41ce883294e73fc48984a01840e2802533caf7104620945bb4a41804a0b1a51ac499092e5eda414d6ad1051281623289e991b207a225fc4bf0932125c9b1936f09a24df24e1c3451c81268e337820d134526fe12d80028a9702d42a5413982721ab22dfc6830b7d26ce232989e935304340cf498981622b324a2c675101a54aa2cec1cb2e2a16722a9c27f01725a0a286c5530a190e162248384923b0cfc1eb88252e45238e1ef823b27f1229e9db826127510e161a283f107090f161a283f108d60f12445ca35164a024c558486b93de29040a68a1e90d30e240d3838290c3152c4b588d6909b22144488b94904f082c528451f8d96147c3698748903f196435b4819845a10ca400c017001e57c463547ff8ffe151429d92668fff500c29e926c8b9713c42aa85ca8fd7037c07591f88f8f037c8d847c1aaa23f8a3a1c32b2ab11cc6398874317151cc6440874317291cbea6394b30a7a4aba322c6d90d96130c2c5d4f90ef9147e28f858b1606162c59a858b10fe2cea28fc58b0da61b2c00b800f0c8a147c2458331065e08cc128939f1529147e32286cb001e1b7435d872f0e62433c34f846f2c0257cc35b84870cfa147c225844910321d0c5c58b4914962afc047876324011e7e0fe919e8f2329cc0588ad28eab29fc0588ada8e63007400b872f01825ebc36c86cb0ef61cc43a1c88d10f22e3a398cb9514f22e2c5ad87890166615a397c67f0d6e1cc434f87048c8b191423f84810b161cbc399cb31167621ec59a47318b16433c53384330b162cc459480b324925ebcc26472f8da61b2c00b800f003a5d04c578b29152a2b2412880c3046602d486784332ce11c6e06892f48c8b162c36986cb002e003c38d83f707ea2a5411a96c72b8e10cc85b98a9165e06849eb86070c8a2cb238dc58b140a01c454a470988de307228fc6d90d96147c3bd4705802e5a7a35fc69f0d0b1a0435b4645892e1274adb45fd8de219122e6c29d0f6916c623a8f148b2f2c1c2508b0c85370a6c90d458b8932125c26f85058da61b2c3a444dfa8ee136c27684e528f113565bf88791709133644788831729132623a9506898719fca0c44bf8932125c25f936109aa4d9a25fc4cd09be4dca242c32d2d1911e60598310885f11d40fa43d9900e2d0a1ddcfef2a610dd647180c286e70ecc2d8435b8222043464343299b7e31f40878bcc856f012415b430b8f4a5724ac78242860f1bac3a042b78056063c136807684eb4c94134934884e71134ba0422d8d3e1ada0eec1dd01d6035492341dda4f2034c9a441c5889a04a20ced6bd304503a637787c681a3034497885c926f503462e385c525f5019e26692b1300100d601a8e170e7237a201ac73b0e7e3e32012c067006a03448aa8025155e59dc0ce911106ee458c42a883f01d10676426886101d34594390915881a30094b3b870b01a20ddc07489cf13360674a34874a833b217c42d911681d30344012967700ce0ddc8898aaf108e21748b9872122d1034603380250e16193c32e80d12dea16ec25340d1804a129c0129677083610a41c2813500ce034407481dd00ce071413c8bd3033a62fa0eec0e9109e4472068c0252cee106c2148385026a43143e6842d0e16266c1658067155e1c340e298f50e3e1c8439287db01a2443c88c91132236447c86584910e9e4f2c10b8955223a1bb43f596ca81a310a421187210e4a0f1c06881dd1b922f4ca7b83d9065637420eec7250e42099486b884d21c903a68bf911710b245a2033c0252cee106c214989b004a03a455780670e5e59dc1bb98dd03ba03a60128aaf00ce1c9401a914080cf00d40128aaf218a03a4c65806722b21c7c4e798ad0e95019e0338035004a431407498cb22ca59dc1bb883d22c5056e2e1944081d30094033815b01d21804557849f045a44ac399422d804a59dc1bb806702b603a41169023038a1f4c13990df04ce1d52139c0252cee0ddc033815b01d208b43e981c504e6438c43887b91f2509ce0ad80e90fa6071413387b91bd508b601a95ce82b70094ad898fa81d30094c5298c680cf0094b3b8377006a2abc86287210e4e03a4c52902302b645648bb917b139e129c34287ad1e7e15ac033415b804a2abc390905881d3009455787270e421cb401a90c5038a632c87a913f22c643548ac91610dce5e92068c71f0e4246548b7884d2235033e32b864f0d71019e216841b0596556c198848d20ee425413384be808f56642194035804a153cc7d80ed01de41fa018c0592bdd00960189655006a00c4c7a8025038a011c03387bb0dca033c87690cd0096097c2c982d11ffa44d2067c025006a071401898f5008e019c3dd98e52ac626c48a590c904ee637c13a406781de43ea023c047006263d4012854f31ae035c071903d3186402a023c035004a153cc6b81c510de1eec3728047219a099c8a5825f135e0b443d280670a0a3ffc8ba98c30d8a40bc8828df680cf00942a78742808f071401a80250f766394ab189b1229600c4c7a8dfa806b00942a798d7008e00d48998503201e03bc87f98c301ae410201ac047006263d424c80250a9e635c0e2886d043640fc38289a913860344b9998930e5200d4281900b20223fdc7f986e91fb900d610d80310e0a) (ReplayFast.packedGroup 6 0x1efe00797328f33003c3cc4791801e54323c1c00f2ae51b8600786e08047003c011477b89c260023aac2bd2c151cceac286cf09f51cc64e5946c8e5f0694bd385e10a32143c2ee47058b5a068cb1046dd92fe14bc25746d98b5a569a369d5fb07920932365c02b009201da35ac02520e5191632b865d29964ec22dcc7852c3616e2131c02504d6098c855461985e65f42307c86d0e0e5b62301c26b04ae436a2cbca5314ae0c3c52a458b8e220c1a2a2c7bd0dde00dc14e97528a832034114453f804a432412d90ae8a6f14dc29f8ebf0f123b0a29fc7950f1a3f4229bcfb31d5e1e2c7d7452b994a3054775451f8af618942db4505801e11c4142834512920d1c0e0842b2f56008cbe0980c89ab4ae4977818b25810d6e1ad8bd107c62f321adc3e907da36e2194c35b0651133626684d51c0e183c70244d58c32182470744cd97aa2f643018bd68987003c2a08c6a897f002cb1d449da69609dc130933a89370fccb4a43578b9e4dc2154c26d06ad003e00782a88933173c9a240c988d6032224bc46d06565532216d33f27320b8492843d9a9da504c16b9450877711bcc5742c388d662ba007c00f099a135206ec4432fdd03261f896e6815311a4828404785e6603c2414021889a120a00ec4d12d5d005e2168a40801f003c00b83310e61005e054851f00421ac433f86d90da61b2c3c187310e921f72007c0210cfe1a0400e800f0146147c3588047002e0074b7b80c30155011e05486d90d961e0c3f187308043032428f800f003a1cc4010854f0d5e15ac0518a4b01ba1cc428f802101920074007856b01461abc00b80470f8254c2023c01d0846106c1619741008d03761dd80dd111500866fc86b90d3a1a2439896630192147c30086d30d96008400b86dd07b218ac4178811146212640c38a67092e2e5453f8b7716d62bfc40386b489331b4c00b846b073a0fd420a848b078e0cbc128449790ce06d4054849910f22d9c5b88b350cea12e42bb94a3296e174429b963287b31ae434e96630192126c1ec849d092e27bc1008a1e893b02a424c936f248614fc9bb449bacc61c121ecc021002e05fc05483d90a7a14ec919849b24990f66010801702fe0f649189245093721ac24bc20703fa27d21ecc021002e05fc054854526224e0443581e1040e27d2161c499092e108c20d88292b62122206ec499092e422451a953081931b6436580c901ba162c3bd40dd8192463c0dd851f0932003c24b801d01ba5bdc05284c30e961abca9888290e65037606e80c90152147c00b849b093a007406190cf05862e3c5aa8ad30f221e5482386af0c8a4a742aa8b448587007400b80c3219e0b0c56d8b5f0eaa1e341ec42c3802e007406190cf0a0a0b0c1ec80b5016629621ecc51f0152126c24e90470d5e1efc94e42c390f62d6a06ec0c90376005c00e82c307b2030c86784bf01ba14163c587891599037628f80a9230a21eca988b5b0d5e037225fc01d002e030c0548b5515a61e44ba543d98192463c0dd851f015212640078497003a5bdc05284c30e961abca98918522ee20a43d98b3085871134a7880c90a3e2e3c161846d2e86069c2958aa485872b6c0548017003a2d7c061878d016a4aba06ec0a909321cbc3c4879515a5032600b801d04e606ec1ec95310d3e032428f86af0d3a463c05486d30dba12fc19898af0fc611ac16195771072299c06e87ff0b2e37e206ec499286e4a5c06e94a2897f06ec1ec95310a3e1abc05484bf0a0a1f923ffc017003a032405487ff289e4ad406e94cc8fff005c00e80c90ffe49fc950964524dd1ffe2a2898914dd165e00b86d32aee165c0548499139a02a424c825b04d21ffc9f44597800609a49f544bf8a3e06ec1ec95310d5e463c007801d014a130c13980170d3e1134a7880210936403459b89b7097e11fc9cf8862897f147cba181a7097e165c43144bf942629e459a8201097d165e43c852b80e228621ecd18f001e00742118657315e1ae42b580a481531b6436997af01522a54154c84d163102a626684d501525ebc2b584c30eee125c24d867f2f2214aa054c4cd09aa5ebc2cb82a9015228ec40087d106622acc04683d90cfa2a821ecca99003a003c0518b490d961b7440883d9164a1cfc91148018b2e0aa400e800f01465892154d7af099a135428f86b10d5e1f4c4009531084608ce20d84888153165c36c86d3140228c441397af0b2e1b2c00b800f092e00740549625061a1f4419789c50466023c1548ab10a022a0c55742a9801e1b2c11986d90f0600740548497242a288c1544aa1af5e133426a85970db21b4c007801d2cc61e9c19796f70152005c00e8a51818202aa525c331154128c6528887914952806b7b87a6904f209c33b86791495209e51d867b1691165e26684d5001e00744138b071462028c047859714020eec2af8b028b2f2c7c28f86d30dba125c314862b162220bc2cb882124152afeb1995289543005c6359531083610b4543c02505892a0e90491e504ba475a511ca23150609749e2850323b92a0ea498503243d288e9fe850323d50aa6007801d01522a645438a2315422a0c049827f0552213c90f4ab1801e1b2c1198003092e2abc55882a31566141c9fd825d29052ac68f3825d24252abe54c8aa10eca2a0a413c4cd09aa003c00e80a3110a209c55883bb11222aba558c885169a)) (q (ReplayFast.packedGroup 6 0x21c43558aeb101a20ec427835d16c6189c3a4883527c11df64388aeb148e04345074375801a007c1a98375027a069c355c21d043621c45758a9f10a208949d193b286eb087410d887115d62a7c11292cd04c24b2a1a1ca41101228ea10fc8a704d2096c9f840e790f22a8a066c26927dd00de43c8aec803b06cca9c844d0892007401b800d0036028410e821f04360334192831d062e2ae455383032c4a1f3cae340cdaf2e288454489d9153d00de36d86d50d9a00549a6877d30ee00dc3ea851b2b0a087410d93ef2ff22a4201bc44d001a006c0509624803b06cca9c844d001a006c050844901ce0d0c3f59539089a003400d80a10db61b343be9877003a0334ae184fd0f521b5410e821f002a086c00d87d50f96146c1819585018649d4939925524ca49ec38e84d10dee00dc12e96ae803b13f43d486d5043a005410d91d523c60dd43ea851b23ee47bcac286eb0e26097401b801d23e10dd636d86d50d9a087410f86df003602ac8f986ab06060dd2355c21d23c6086c8ea87c923ee1aac12e8a9a868706cca9c8449089a039c006801b01421b6c36680e501b20d0c3be98772b861b5410e821f002a086c00d87d50f96146c18195850186468c8d791a92342469c8d986eb2e2d0d0e07880e5242a28dc1a18572946f087407291eb043e0c0c91282d7159e083451443438f9e487c36686df10260d0a073c00d00360284366821d043e005436f8813149628dc07380e501e2036491392152362250412a8303018528de36d86cd002a006c3be98770cfe15acb318a5081cf292c36686df1026003400d80a123f2512c073894106a650e4048808d0ad628da525c6cd0dbe204c006801b01421b6c3d4877d149647e4a258353011a28ac52cc809148d292e36d86cd0f521df436f881301ca0c841a99226940f087c110844b30ce61f4218494195d220245c3419b95ce20245bd4185833606140c992d28a87112c006821f0436006c198854330cd0a9e10e8015003e08840bf82a70305232ec59933b04b64c9a3e3c0d30f8d20be33885ca88fb29ac52b80b3159510de58a888517210d4e554880915750cce503821d001a086c00d833315020d4c05091bf04b647021a9c33306a60f445408437155a0c8c537882f08fa29521a9ca81043a086c9908a5915010cce503821f0442232c1998fef1fda2504546846b086211241a9494191962a5a199c8cb0666003400d80a1153211acba148cb8666087410d97c71495200610e821b237e470412c91c48667281c10e821b066646fc8e0825b153e20041f88aa49003281c199835395122a7c36686df102620248e84333801a006c05084371532003400d80a10666114421b80a509fa0d4c1c6831d14de0cec400821b043a4c743d486cd0dbe01a413393270fae1f44409932926564cb437688710e2e1d3c12288cb0ecd2006006801b014210dc1998451044a2b7c4488aea8667003400d80a1086e06ec36a86cd043a1b7c110821b12820c74537833308e220048398a6784b641da4a0ca99086f06ec366821d043e1b7c110821b086d0d4e50386cd043a003410f86df0442086c00d82d10626299c05081bb06a610de235844d07e210c483990771026096c84f8a8910122a7a1a9c00d0036281c168831314ce02840dd827f07a2087c110833314de41e483f907d151a10dc22c906b1282540408b8353086211cc55195e914a50d4e10d931f03a2114495f83531511299e7f78fed23862a0c1994a07940e2a54048979714ce113454c4aa591222a32535c0b1016a29aa4d2c31313492a86347869b0d323eda54cca8d152f2a8c43f8a9e952b281c5404a7985460a7c98f4a6781165e5c8158a9694832bac4068b629477201c5724a0794b2299c18e8a6f14ce292c10e821b140e0fd419d80e314761f6c3ec98b3271e0a8c9934a3b843a086c4dfc9bf266d281e0488a41080601c40458a3b2abe281a533c08b14ce20bc52a8a4b08fb11f453c4a8388d629fe240953888fb0c341f983f515522ab422d843508fa2504a80957d156920be23981790daa087436f822114f2059441783ce94f301c44fc4a67843a087c10d95c714de0c5c1928a67154e2ae423983030f9e5892537c21d2662086c12d931e94cf0c8c18b8aad154e11b4b144a5984360874be34a4b843a086c9904a418116087410d80712f8e4c841f98a3b13f211440ed80910d0e281a51dc9eb011a27e21d2c33f074928d62e084968147004400380a294633c94a904a2382a60f5c41284612a31287e1a29734943312e4ad74a1390ca19cc49a4a0188ea274a430c8610a4527d634885590a9b12e42a648bf917e3ce22e5c1b70b9522fe43c8f3a902b113434088bf102a53c24f7d5072fce04a240ad8a91312433a2ddc5bb102a16da0fbc69f03ed273634f89d3001e07d20f3d12503cd2256c4293a08b3b19d408a859c858300ac12d804b2a22090a159c2b3058210c2444c89510f622246ee48959c4222546ef49cb9bb6387c4dbc87f1c390e5e1cb839327e50e5698483952601265e1309658931301fc01c800e8d97062c365494980ba561a47cd3851117035c928486b81da6262431c1fd2e0d213634e8996801f003c47c41c5801e071241cc00f30f120a60079686904f003cb604811801e580a167c00f059d0aae00782aa9003003caf24129801e04a23ffc00f185d) (q (ReplayFast.packedGroup 6 0x1dc45887a5132e4e64130804b00ee22c43d293d1071a22e416886a903de07b4b55830d00861e9445c82d12d16601422796432da2607212bc257267e27449a8825f054329e49c2425f84ae4cfc4e880ef26a1095e027935100fa094ead8938482af096c01586fd000e016402e92fb26f65f149c683b72cfa597c964939b0b0e062c07b815680fb015c9ca825b00fa00ac02586fd2146429c54880e323a600f403f85252cbe12c401185170afe1994a2295a926f6590c45888ef00ee29449c683b70b564b240dccfe7273501f637e84d72daa4dea02bc0e323a6013c9a8807f037201143dd825d0dd602b485090a5005613ac8a5825f136226bc16895930f4a01ac11482a1052e14d44e3825326f5013e0278a812729013e027936d0dee012c02b937b0e26139c2a2807d0b2603bc02282d12732418c9c2404f8096015c9bd825715024e545429659009e4e6429c9250950b00ac47e95930eb217f48e9836b00892a0e06a92509503015c9bd80d52dda494203ec2570e26139c80e87a51501015e03e805709ae134c9c2936d14f35c0c08c405781de4e1402b811981c2474a02bc02b00fa095cb81936d0dee015c47789470bfa571487c8045052213f453c40578e3a015c3d2965904824e6416887cf0f4501f69ca811901c201f208cc4dd272901f68e986eb0e3a015c12b90a1214a00ac54087a50232407492882d100fe030c02c92fb061601f403b4a8180561bac47789af2b8a0c843a04a798faa1e02537d35113a223e2535c0e30552474c4c492c894a7016402e80d094a3065c0c892c913124bea525c0072b0d2906196953694770fd44194a378962597c28c850f0b461992317c665057e1abc3174595805a13942ca4a2d8016001c0c148c58e3e1bfc4624a23911a376a510c891191d281e5038ddf11223882503c879110a37722ebc6930bad1f2e2ad87ca856700941594945822a25123b5c1bd2a451b96372876a85331a3c14c49fd804a5c024fcc0252cfd265e0258996909b1894426451f8cfa147a4fbc6fb2c39005e20d801693cf0094857407d84ae01f21d5c45f075527663089318928310f4a99493f8d264fb2212c7030849237e23097a0914f1a44ba34839888a24fa1b3c02506cd11de23384768533081414c42eb804a0baa40fc6f92061205e44c88831c3d102e189840a86bb0d745c3887917190d76446835c8fd72b54568887b15b11f8e503801c81e7156c07947cb862602d44d1477d945a023455546ab887e148a1a9c80d06a5180e2c293e28b2f11fc91f440b84c602c446c42338896087424b832b08da619c50395d7046508861fb822087b360bc8ad43978ca2207a1bac5770b390886110821b06e90e56442889117210dd61c081352fc50b5653c91bf053a470a0bec1490ba502fe30e98b0806f02340e3401f8bd218d200ec0bf006e0074236846b08de1b5400a801f0dbe20c416a8ac114f62b6418983752e6205f21bac21d06ea0fdc55183d914290b5636f801d08d61b5441880bf006e11b42378455043a005400f848b07ee05f41ca85970d360e5c54289f71046052c98182d505ae53fa1cbc21d0436208c1cb89fb02964bfc12b9302872f0874187823b13f2052c9814395872a208c1cb43d98476052c9804397843a4fcc984823b14ae052c4fd439594a627dc411814b26110dd61ba8397072a4c121cbc39f072e4f9a1bad41d072e4c2205fc01d08d62bec43c8af8806f0074236846b0d9a1b7c10d8037102602fc5558add158a2a2c1878225276d02fe00e846d017e2bb41ba8ac0817f21e405f435390460f6205fc01d08da11ac23780bf14aa296c52f8a5706a6294a05fc01d08da11ac05f8aed15822bec1bacad915460d4e10e821b061e08ec112939c817f00742368ad506a6007c00e846b002a11bc0be846d003602fc22a86d50dbe20c41ba8aab13fa0c4c058820124790dd610e80b106ea0c4c55489f904025e821bad26524fe0e7c917435386a600742368015003611bc05f803708d61b3436f837515560c4c058923d24fa07f440b90c714590dd636f801d08d61b54418835308da005400d846f017e02c41ba8313062e2a021bac82324fd0d4e00e846d002a006c23780bf154e2b0c235846d158a1b5436f821b1062208c1a9822515090d4e93193b901b24cba1a1c79501725d62131c68f040a5a5a0cdc8df29d500de3fe801d08da11ac237845506a60d0c1319877006e2e445758a7515f22b54433833f036e60ec49588831446066c1ba8b6c806f202401b43758d06108c210857b0a3e1a7420542638dbe11ac36a883104c625041ae876106e90d764408b9084c711bc235846d08aa0d7413186030336220c4048aec8c071b6c36a856b0f4e1f8a208c80914b5098e5c882630ad6220c0cd435d8c060d0c3fe86db0daa1b3436f88390822066c28f835d17222bac53a8af915aa2db421e81b70d3609fc9f6879516ad180e1a186830cfa066c208c41106bb1b7c36a883106b910464418b9086bb0d743b28375808a2024576882315b90d764048ae284c72e445758a7515f22b54433843d036e1a6c19f882304fe24f44f3841110ed08ce10e821b046643ec857825d219108ce10e821b04c6180c85f401d84660074244848b089a11241ae86cd043a1b7c10d8813043e039e0738a9e86bb0dd43be83f506a61b5436686df0436) (ReplayFast.packedGroup 6 0x15dc49e87ee81f315e407c904482a34cfc9cc842d2dc90476014936d21f213f4015933f009e4d44071877b23a6011401c8755111501f6015933f009600a49b6805705524b2413283d1005a451c15b8077271a4bec0c480fb06d24dec03e938511f229ac00682a711f6170c4aa89ba80fb00ac99f804f26a200a49b686f70fb601f411496e9069e4e6ca8a85af278101f647b95952cd243e202bc02b267e013c9a8802926da134c270937b270a1c8c3ed951510a64e6a017c4d331e500ae017805700564cba02bd0a300ae4d4407080d523a6494401d805b13f1015e4e88150805f4e140778a6e805700a49b686f70e4a5e4c3a580450f521f3c3ed939926a21d3c134829d0b9a23cc4dc876910e258fc9cd40298052015c9ca83b700564cbc8c6938d26be5bfc42c939a8057015c9ca802b26f65bcc99f802f02ae5632017d25100ae0a849ca402b80ae4e54015826904b64d4499f89d104ad00ae0148057272a0edc9c684db009a12dc015802f267e01f497d80d1032201dc45988b12b26572449984bb0e2a4e640f792510a7a04749c241ef93a20bfc9a896ab0bfa011203ec02f267e00a402b9395076e4e345a7935f042a5bfc9cd402f8052015c9ca83b7271a136c12e802b0dfa010485190a72f8a1c7497d807d270a5c0cbce850f23a6597c02285a70de2089c151802f11de0b040c487a5071a032c45c925105a207bcb7e407d805600a402b9395076e01f49c6425d8052015c9ca86fd04730104258407daf8a4bec06b925100b201f210ac6f50056450c1ac826d11e104fe13b89c526a1015e01496ff2736215c01496ff2736015c99784a70b5a04fa02bd35f00ae4cfc10a84dd0569085610a80292dfe4e6c11c85ad106e379211cc0292dfe04fc9cd405780525bfc9cd8057034e04fa02bc0292dfe4e6c02b813f90aa4e3202bc2390052010485190a70b5a4ce4b2f86c500ae1374275937b270a0efcab84057805201042d6897f008a4ce40258713042a428c8538bd300ae04fc28e850f0a3203fc8e9862f044e4dec477830b01f64bea02bd38500ae23e211cc2150052004c11c937b00ba018497d825d271a04fc47c425d89da06445e9413f808216b436c9339027e0dc428e851903b508e6009804b0e2600ac10a80292dfe4e6c37384dd17a608e49c2825d24a2016497d819106164e3447795250db109760279351112e4e643e980cb23a614742b74215805209e49af803304e24cba019c70b2de900a6019935f005221749ca403384d64d440149395006601ae388853526f500ce1359351214601ac99f8033265e010c38582eb22ea016c8e981b981964942019c06b267e00a49ca82710afe474c0198029272a149413892c904ba13ac46693852b2614747f397a7273500ce135935100d64cfc29281b9138a4e64014939504e215fc8e9836b008a1d3c3d586eb259200cc10a8a93060e26c4ac996cb1fce08a43f4939b069e1c1c84b41b980524e5413892c90a4a018c02f937b25f6137436588b32b2659f40dc457f84d64d44035933f259215fc2d486cb01964bec92897bd0c3115fe01493952592097427588cd270a564c2c9425d89ba4dec9e785c12ada5dbc97d406b80524e54964858b265e0974025857f0012001c01e91d300d64e6c7f388ef0f4a090406582d101864942035c57f007a474c2c5932f00524e5412e806b0a4a4b2485190a70b52038c36593850e5e4bea2d4c029272a1bac45983cd2b2626d42c987410f864e122bfc5250afe4e6c38385ab2cbd08e602b888a80d7162c9978029272a097411c804b09ba13ac9bd938500d60024003803d12a6474c2c988ef0f4a090416880c30859164e29292c91fce089c9cd8fdf008901ae29290a3214e5e74022806b05220a8c8e9899b0a3a1b1447a9799282e16a415f957080d75e740228029272a097496480330472149413593512146429c03588ef11e61e944dc824105a2164c9cc842d0dca0e2c27e86c50961164e3e987290f4258d436385df146d162e02186c1273615fe0148545909e4e5229ac7130e1e4cfc9cc8063138914969c6802910b64e520f6c0c303da621a135c26b265e03bc07093852e0a474a16bc85d26bd09ae06a925100524e54964803304d614d402282d71362564c3ac806b23a60a4401e85272c150b5e027933f272a09ac16b937b0a4a03843db91d3273201fc2f842d7809e0b5c99f4535809e4cfc9ca826b00661ef42fe95931362149416b937a8a4b13742c542d780b655ea15ad65526f50476b81811c805300a492882a18196474cb8188f884af1c9488a88f882a34944af0811d8196474a014d2c902a2001c02c805d00b64bec9bd933f031603dc0148157265e095c9a8968b300a04749c68a5309b6097cae889ba823b001cc02834f2d160a4480680452cfa129c4e788c52736161c27e93990dda1eb408e806d1372231a12bc0ef0541054612b932f008605449c684a7139e16a415a9351214627f4ac6937b2d16601429282d70541149638f96c285af4d4499f939905ae553423a874b0eee57bcb4642d785ae14ec26b8e9e856b4034af0968b056a1d2c3ed8a412e36030a0a8c257265e56349bd815126a20ce6af091d32b62038c9c2425fabc2474c851914726be038c1b383392709054612b932f214627f499f82612592065c014804b2f8a054426d92fb0b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d444d888fd00524db40009395009e4f243e187b3270a4e64ad9806780024e5416882f5203a4cfa027c00100d64e52017c9b100524db4000939504ee4c8c06a939924a214e49bd87110f8900aeab1959321f2406c3da84fd0b0e0a44b2b400180564cfc014936d0002134c270937b270a56c49a8804f265e1bfcb6a400180564cfc014936d00ce000401792c900da4cbc37f807704c21ec49a8407780524db4015933f00ce00bc964800100961cc437780b680db012c37b825b0e6100be0008067005e4d7c015933f231a4cbc02793510fa201dc03680b7abae011203bc6fb0f6101b6027935104b600a49b686f70c02012c01690a3214e4e6c2c790ef0b2a44044a389510312064414882a30f4a0bc497d91d3045203ec01c834f027a050c19a81d103a60b4417c82ef0b6e08fc218857d071a03f2000c067005e4d7c015933f009600a49b68077008a1bbc05b9351000201b48c686cd0df64cbc9cd825b0b1e43bc2ca9101128e064415187a525f6474c4c48150816f019c017935f00564cfc025802926da09840278731265e4634964406da73201dc022874f00524db4377802b267e1c5c033802f26be012c0168217091e42848528001231a4cbc12d806d2736163c87785952202251c4a881910f4a227c178824104861fb411482df307601f649583a480db00ac99f802f26be00048c6932f273201dc022874f00524db43778717042e123c03686d10fd21d1444f87db128e1dec9c2406d86f25f6a000c02f26be4e6403b80450e9e00a49b686ef00564cfc38b80670096085c24792c90e6251b412d8947265e227c3f4800127360ddcbed400180564cfc033802926da01dc02286ef259251b44a395c900961cc412d932f2bc2474c4a888b701964944b76937b2776141c4a688c9129626e49cc874f0e2e123c10b889f0b2218043fe85bd00024644148876d00da20143c48ef8800357848e9802b267e00a49b6802d00ce065c07193850fb6032c9288591005e4d7c1a7825f000101de0338601005e4d7c015933f00524db403b825b04c24cbc9a8918d207e1f5cc5b82b92592474c1a783770b22065c9cd85bd0b1a25344648001800202345f583f7067501de9cc8067005e4d7c015933f009600a49b68077265e463496487312cde1bcc458939b0f4a0ddc4cb98b726a101de015933f27321c5c033802f26be012c014936d005a428c853804f0dee4d4439887d7259201dc9c280b723a6032c92896ed05624decbe292fb034203e414895c511de572403e40f980b20cd419d82d105ee12041208431120226444ac9332816f1f5c15e80392dbe148419a960b08da59cc052407780ce00ac99f804b00524db437b87312592013c9a887d70e2e038c8e982bd023a2a7419a406780564cfc014936d00ee4cbc027825b26a256c49c280e323a602dc9cc80f92daa4dec29d89a100ce0b4402287d7057a0cd207cc02b267e1c5c12d802926da1bdc0168217091e1be437d804527361dec28087af0e9e251c4a58951113e26e41788767100a08a205bc02b267e01dc997804f2d4a4d4203bc0b725f600bc9af802b267e012c014936d005a4634964818b06724d4413080771166558c2c6939b2f96046205bd38d00564cfc05b80f9265e1bfc19c9351132e4e6438f874881f300ac99f836926f600bc9af81a500524db4016804f0dee096c9a893d12b620e349c283ff01c6035c1a791d324a208a403f8059309502de9c6836926f600ac99f802926da23f4480956312b24eec05b932f009e43e49a8855504a502de47e956300564cfc9c6836926f61c740a4802f26be012c014936d214242948c692c90b1a12949cd86ef2f9643cc02291d30572015e0709350805f00ac99f804b00524db401690a1214a099402b932f016e00bc47e89012ac60f344ac914700ee4e340c48195031e4b2497d80fb06d21d1c9bd939b13764eec37986912b965ac427886710b122afa05bc057265e00a49b684d309c24dec9c287232dda5e1c03c402f80564cfc132804b00524db4016802f128e2544ae488b7228e01dc9c68189031e02dc97d836926f601f60ad89ba805f00bc9bd807d2de24bea03ec02f26f6015c997802b267e0994025802926da0e4cb51823f0e2e0b449cc96ab008a03a48e995e12dda01e65419350805f015c997802b267e0994025802926da00b485190a7132a22e49e892fb05a20e3403c895b116e451c0178077271a4b240c4803f01f61d1c9cd86f32d62161c0a1836d06f601f405bc057265e00ac99f8265009649440a880d5118a4d4203ec05903da5bf203cc02b267e09949e8838f11720b444ca8057265e26ec9dd8079008a5aac9cc89970f2a1e349a887d71c3d01e6348804b00524db401682172142429437798a72b9615dc33884f100f224ec45988a9228e175203cc4f10d224bec10d802926da123c85090a50aee128c338893b1152175487e92c901f200fc4518079016e003c928405780564cfc132804b00524db401690a1214a1bdc02b82a9259201f445988b12ac6564c3d295c921f2406c3da82292dd219c41a88355023a4e140ab96ed26f622e49e889bb277609fc1c885770d2213c44814157a7361bec148802926da43e427e901b2b921e94015933f0dee085c24790a1214a49440a88e85008a03a414b875d23a65e64ac6937b0e3a22e44dd889f05ba) (ReplayFast.packedGroup 6 0x174a12cc67b091e125412c42b58cf6123c24a88070b310966403820704b241c2158c69714d90abe53e8157149d0ab61038a168557124424986992afe55f2154c495092220842ec42a791022d4a150d6f90a1509b634a81b7092a124c3048a1304d90a7624a84911056176214bc1b7092a124c34a8615126a09b64c1824084d7199c35b425f8cf619dc51c425da45224e212cd63111b5095e12186991415090e339824284a7201c33985988487123c24a849310ca201cb18893a84831254248814d0ba508fe2a786ba84671a84b6b42278b3e18ec2d04221844202d40588d7684433acc0598d3a843b460c44e9183111e220c7b5421b81f207e210ac285082a0d241638a410076008a0f7c45f04760c5c17141ed8926125449a41e98c7618e441085d083a713c40f488e511d22584455850b09a615220e8c27f0626335a0e2c31304fe55043cd883883730864773419788a6076a088c19702222e9408a8c2c822304340888cd8832f32cc605810f1dc5064644489ca801b00344c4418f801a27320adc00d13dd055e006881482a30034282400f801a003a09fc00d038904f6006981282530034413411d801a204208cc00d059d03e600682aa81d3003409440e7801a1efa05bc00d0f3102be0068790814b00343c14079801a1ffa036c00d0dc1008e006802280a7014cb4c404380861b02035c4f1114d015e32481f4803b1e542a9400d80d6003402b801d01ce1b6c36a86cd043a1b7c10d823300da60e4c16847d04c209a4929406d801a015c00e80e700d608cc2a180e7062e1faa035c00d01ce087410d93ef0daa1b343a2800d00ae007422580e730ce1b6c36a86cd043a1b7c10d87c9092e14fc3f1846f305a11f480940518d3e336a027c6810ca90136412800080370c24138825b281500561128364801b0d7402b8331065e1b6c36a86cd043a003436f801b002a60b4073805106660134050806b009e1df4b2497d4809f3fb4027847f100101ae199821d14aa295c50d806b14bd01361ae805700a2005436f86cd0db60cbc36a982d01ce113423e821d043648ec91c804d04b2165a028c05700a211341ae80150dbe1b3436d832f0daa60b40738331043601b456c8ac114f6081410080b1170228543408af1073a549c576883115f62dcc112882524c501461ae8057002a1b7c36680e70662003410d801b014201e453a8a551436081c04689f100a2296c208822510264782028c05100ad01e61ae8057065e005403c86df0d9a1b6c36a982d01ce0cc410081fd016227ac51280510d9a1b7c10d8a2b044a2964409926080f328a40fe8a5680db0d7402b80150dbe1b3436d832f0daa60b40738331043611340368aa714ae08141008acf13f62bc41ce847d158620c456282251046498a036c057089a219c1ae801501ce0cc41868879157629d413f81b7040a08045bd8a0f15e20e745ab8aeb15f21e5421e956e802b0d7402b83310daa1b7c00a833300da2a8c545883100ef208c000406d86ba015c1988015066611bc0de832f043a003400d806d0142013c3be97d5047641dca9c84812f6901b623781bd043a1134a9c8a670d6901ae046823b2381005602b835d06620cbc23781bd0db61b5400680150436006c06195990f4e274c32b953908921134050806b159e2a6c55b8b5117022b9c5218795044a02348ef406b841a291c43e8a4c80af015c21b40678ad61ae202bc39510f22c6a028c4490441013e7f78a7f1001013680f90212a7100fe2bd86250bf100be862803f0b7900ae2e09874805308ac414400180024e54014936d09ce00aa016c7a911323f52015c02d005600049ca885d00d64d7a016c04f273600ac02691d3005a1f6402b402d809e4e6c000939500524db4016802f2ac6430427e98db0b0e3fe2027c0010a8901360278001272a0134997805105ad0136014936d00024e54374804d26f600ac016802f2ac6430427e98db0b0e564c3da822905220d3c3bf93c10fb20e2c03c402b80024e54014936d005a00bcab190c1270a140cae991d3008a013c42e884f26be4e6c028802b265d01461bb8236809f00040279394809b00049ca802926da00b40179563218213f4c6d85872b261ba4388806726a2014499f826707524e3402693c900da4e1442787b90f664e6c02293990e0201dc742406d805a158a033c001272a1c44014936d005e558cc6d858704ee0ea49c687c5009b1c4402689af136a57241e697a3116a170c0c4863280a300049ca82d7009a00049ca802926da00b4017956321821ba4033939900da4e1405785032ba60142036c001272a00a49b6802d005e558c86084fd2b2601ac3ec806d23a601dc3cb81b880ef00049ca802926da0a4415c932f04e21ed2036c7d9057a1e02035c54f00024e54014936d005a00bcab190c12b26011427f80e923a6213c9cd97cb265e09c43da8e251bd9019e000939500524db4016802f2ac6430427e98db2b26428c853872b1382271417a824f24a2004400383ad0766035c9c287d300ce011407491d3055e0292033c02926da00b400093950dd21d4c80689ad265e4e6c138854080a3474c022804f84e240fc997402f80024e5485190a711fa25540179351009e09e4133827126be4cfc997965526f601449cc813f00ce0044003971f06de0ab41b94051a146014492882f300b612cc175404f805e)) (q (ReplayFast.packedGroup 6 0xa84349886704860a5c247849305520ab44af85090a161d6c3b2808b231e2914513844b066259d4c574253852e123c2498b471492463c0ab808b14ee142c0db82a912bd07a612086730ce22d1c14b82410ce607a45ac866705421a4c12184930ad62924b3194f904e629dc55e8ad708d202cc189879504fe246a0f4c2a70542094c12086730d26090c248849303d2261c45585470f122e22129c2410ce6181459941e9854212440f442438482090c3398b330ab22d62121c24306ca2ce2121c54f0d76180412082590d721a2434f825314fa06dc1218b9284a7153c12c86b90d3e1a2435d86010482161c0e482530c660ae417581b505690bae50e82cf836e0ad215cc2970482123c24a84912af21134084839d0b3625dc4c082a90ba206dc4158a6084a7219c12081c9092a124c53881b7127625ec1298b6e84b3072416782590cfe153c35d8601059e1a0415c82b4859f19fc167855116950b76432881d05dd0b3e33f855f16790ae60da8a390aa20cea14bc24103920bac24a849109262c045878605052e27fc58e88670d260ae4531869f2d7a2bbc41585d113060b742a780510d7228bc33382ce85bb0bac58482eb163a0724587829713fe0ae453196bd15de09045808605092a1244349882b0ba222a44f09845130e22ac24985490f2a02b45008ac685730b741758b0903922c3c58e8b01092a124c05989d88553125424988670d2624da14bc2eb00e62c02120c24105d62c7412082a90572293c5c9867d060e1aec3158a1703922dd4432867b052e0bc2183cb93060e285c2a781b510ca19ec184908114f90c260e48b751672184424784950922124c34a82ef126e257442184ee85df125424882ee857309045b442a984822da4863830884bf07245ba424185420ae41ac835504be0aa4120887916c9090643c90c7039229dc5088333104222042348241171222a413989e116b22b5c3ca887686b3097c1ac435584be0ae40ab835885730bac1aa42a983921a4c34d8a3f02ae29c212fc1b505d6097c15c867b162d097e15081c3036a0d9430882b504be0aa443c835c86cb21e4599435d85422084349849509222ccc5b28a770c2211a42e8898b110223b45c4856b0d7618ac50882ab83f64142154c2a1036a62a40a482a90cf60d74155867b0c562d921aec667219e02b424a84932bf2153c59989d916b10d462359784857307241758b01161e184415a42a990ce125424986932c660aa215ac867092a12442498693104258e2158c8670d260ada150c1c904b321e45b7425788d65e0a11fc69d19b507260e4862904ae096411f8073141108fe12c81c90c52189411f8073141908fe15081c90c02123c24a8671047e25f42cd81092b2e0d4415a82b0847f096411f82a1039218a4247849312ca01cc285808b011e463c4f64259847e095c15081c90c521894300848f09262c8c5018b2b0ce22ccc12c8253146625f415c918e847f095c1ae823f16450d7612b855f0ab22cf212bc1c90c4a095c19c8b6111022da219cc67f00cf1a740334257839218a430082570672096443c8a16856319d40e486290c02123c24a859b021e284212bc257039218a415843519492094e247849504a5095e12b8339839218a4155cb3300e6284212bc2a10cfe055c0e486290c025cfc155826b00e606dc12b42ab8ce610cc53281b704bb097459342a185d62c0415582a085bb0bac58082ab8ab22c22150c2eb16120724175869d0542298c16e833902f22bbc58e82ab104607d42f4800086730bac19c42dd85d60a8453181c90c5227fc3128b0b0c0205e457782dd06731a5c58e42dd85d6124424982ab13a602b42a4896f05d62c5c33982dc85571244249845508ea2c7456388230f2a5992150c1c90c520bac4ff820105d60ce458e425d892a124424982ab01661a64206825c83930724175835505410ab62478495092619dc1a842a185d6072458e426b80e627ca11fc555164d072634e8685047e0d94156869d091e124c15090b729b209ac158808f0a1625a4470902d03920d7450842b1946601cc4f642a184d60da443382b10542287423482ab06d50a862478495092606d404782a086d329f4527836917250dae27e825f147a2d645368369891e124c04794f310c50d9634e86b70cfe2d2c34e86b70cfe2d1c4328681147206d4a6c8b410cce0ab424a8493167a1a5c0f6864711ca238423c907106c90d760398a33021e2caa19cc46905550ab634e868505590ae64b2808b0a150ab619c869d05d6123c24a849304d60ab443382b9145e2c0458281b50abe023c285895f126e1a5c58442b9855a1a7419c826b06ba06d410381fd06ca023c433848f092a124c15c89390d7625942a7850a85731a5c15c82b086cb29a485b8a0886bb0ab41acc87914910ab61758b1d149e0ab40fe90b714f90d5643c8b1686a31d7ca7e433b836a28f212fc25f149219e45a343398d3a0cd2156c2ad149d0ade24a8491056d0cd633f86b6807f1a7401f433396de184c599430b807a544a184ca17060f01cc59c42ffac6a561c362800709610be6258851e85631a6c15842f78bee1cb41c542f5895e12b40039690855702cc15542f1acc629f2177c1ed13310bae442889117250b7e36384fa85bb123c24a897b0326166a16bca4b095d0b3e0da8934858320342ce42b9a16e282a15bc1ed1306) (q (ReplayFast.packedGroup 6 0x20cc150846d315e0aa4167c0eb00010aa6199832505750a8603b830d06f20ad4225848310660aa41dd82a1059e00040fe82d306f201dc186848b07ee431c23e878506110cce7e888231e610c4619f83d730610c2607580d5018a493a183ce6d063a383a16ec4111ce10b4e654831719110a861508d36859f0ecc18b82bb9b96208c70a42a9855236bc1928ebe85530c6c18b8e1080ef0de415483091cde0b4c18382dd0666360c15d8cfb03fa0b3c760832f09160fd403b42cf83fa0c447e942bb9b0606dc5788273089a3bec7608fd3073a3ec4167843d04fe11944338f330f2a0aea199c2d3060e0b741bc82a9061239bc0ab846f31525af412e908119f65db479980a707523f0477d811529c20cfc46b83331d820cbc24581a123690cce22181b504fe117c08b88671fa50c4600e8fb086130aa41bc82dd08963f4c18383312dee0eec1ce8ec11b063ccc41980b11046031493f430785520e9216ec2a90729073621f81cc85a70aa4153c2a71f950aa61bc82a9056a0c1c0e1830908da0c44169832f315e122ca9e83f514760ccc31586bb0ad6029c1d482dd03fa470a199c78506650cee05195ee866711f4248833328a10c4615482d304ba0eb2184c30705520de415a830905a6097406282cf06760b740fe831111ca59ec1ae433b88960cc41ce833a896707f4000433b906648f493f833383fa0a72184c307056a0b4c1d682dd03fa0c24198835d06660cea184c2d3075a0c1c16e8309016207f4b9e43ad85520ad418381c306f211bcb5e83bb21025db405383a908fa1e148fd84a50fb2489c0ce835d24561d941d644a5a42e03b48e84307860e0ad4252827305a5129615482b5094a12dc1838379218e2bc423e8785018a0b3c92784b30ad603b494f44b782ae097467c888119f9129615482b5094a0c1c1548379056a431c578844d08fa1e14169830905ba0e740588833018a4adc93e83ad06621e4c1ae44b38f4614dc95944a582ae0c1a15ac8910569128e0ec8de3092b104cb6844938942142a248c78508fa4d3a247c133035911f640488071de510de22987f8885b026caaf42a9911e0aa2208c8231c6d10366608cfc879b59dc29842cf859e34dc05a8d7287935a5c1dfd6a1277d0ece76188231d110a7614e8d84875b3e7c4118f1c87530ea4048808f19310ea672d808d19c90266095809931710e9e1928e12874b3f3c4408fd2872b3d7c4428fd287230c5c709438f9cde0c74709437b8aaa02cc15c437985d6315c0388e1280ef01dc7e94377811e0bba1b8c86d2b550dbe4dc836e82fb05f4c0a400582fa00121b7c17d131d0db60be86c286d705f4451436990463c8a175c2eb10f231621b2c95702fd0d7643c8e7086b35b247c5431186223b0c9d08fb286ab0cbc3ad81b30df2112c97e82852b42125c3b787252cc201b44368372867721e47cf4333ae0e237448682f1061321e4761430790f233f2178c31304fe20e2177c8bd20590bae43c80711c290b7643c8d8485a7223443c8fd0859f02c40598eae8573236418842b791ea4ce40eb42b590f23d82158c67b22410abe045955a855b3cbc419979b00010aae3c2938a81d302f4074407780ee3cca154c8791f990a9e4418fd285430c5c68a425f84be48ba14ec8231a950a5ebb5824d00be5582136c475140207d40ae80f884d7039c10a425f91ca239c452892d05a502e627893a101721e54a87425d8cfe15acb31402f845e52640174077906601da12cc7070959094e1fa81650351090e08683e92a5d090623786a104821c220fcc6a1015e07e204dc0970136008a120c00d03e907b62c18171024e55220f4c47501f207c20bec1e902fa2e0c0be887916f9056e226846f02b507a644181e880af11bc02b957883d305f45c9888f1705072611d83a682fb07240be8b7503da07a40be8243052e090424884931672293c157844d16ba02cc8ab8f8115fa05341ce8a1683db05f412081ed0c0a2ce20f4c1e903db05f412f41e982fa07a434a81ed04a609640a68a1684b30a5c0be81e903da1a54129815315fa11ac0a482410cea06d41fa839d082a2e4c16e83c884a7090433a81b5056e21945c941ed8c0e09020f4c24103da299430381e883db09040be860514fa07a60be8243052e09042488493219e62a405681491f022d720bec2970482123c24a886705421a4c0be81b50cea0aa44bb81e903da181415882ef0b3616640a4882b021204543fe98a914c20e1452e41ed8d26219c0f68983052e090453298a902920ac414e860915e65af450141e985421a4c433824102fa19d40da81ed11ca0aa446b829703be11a415581e90866280c8b581cb15e65d2457041e982fa0a841208675036a181415a417d85421a4c12081e904a628cc51e8605059e28cc14b8493143a05f48678987015a22ac453425384a619fc0f482a10d260a5c120815704b2299430282b904d5096614b82530cfe55e408481e90542090c120848f092a06dc15489770b361804302881904b9094e0f482a10d26090c14b824104a609645918a390c0a1a040ab82b914d209b4504425983d20a8434982970482123c24a8259036e0a9c4af8963130225ec0be868102ae55e453281090c0a166a0bec297048212542488a33143a18140be98a8854f090c14b848f09261424285875f0eca022c8c78a45144e0eec50e425983d2) (ReplayFast.packedGroup 6 0x1a6c36d86df90f2301236dd69711ca230448490b305e22eba36ac6c302ae1b545da8bb703a22efa36ac1570d861a6c36a80b997c22fa42aa80b88dab21e4365cc0503a23122361c6d503be1b0c8c78c4b050e022c3658bf3180e155434c8455062627a230ccb9b173a18645d746d58d9a1b0e5f98c071762319422187650d851b360ab8bc68d97077c8c7844d18960a1c0458489180e155434c830d14091b0e13f831306fd1b0643c8bc48d6b21e45f8466790f22eba32fc82118ad19765f98c6518222ec4a748c528c2f185c613465598ca2ec462590b3296a5502304c6092c6918ee38180c70fcd185e44886168c3307145d44617910a319225ad5e92f1e0bc2049c0932fae42ca166c4b505991836a4184e5297518264a487292caa0c121cccc5b0c1a186430486170f0218344468bef0eca02441cc8bc30c761a04226965d2496191e0598c468c77029c8e7862f8122023c5cd46178c2e183430cc88d1875185e309861702ae5bdc5e18c63180657a447488ab2bfe311a30bc60d0c26112c5d6808f0c2e2f0c23790cf015a122418682ef0abe30ca30bc6130c1a2eb4b8388d72a025bdc60193a1188d184e446860c8733055c1cc460d98ca220463046098c1222444468c228c13318444d8c248393245449681c88b1f220c2c745c19e1212e47834371861e5d92181c22504764c7200bc32d08e6114c0de8285002d0a2e44185c084930fc4b06421585160c0a05bc44f050a2a1c3b54095881e0d7a00bc01706e21dd407380b72f75005e196828508e6114c0dd8a41058e005c04a824908620c0405e82148c0b20946a845018ada1f92146c501051a13ea00ac3e9087a00522fec31d0a85173644185cc8be3349c3b28d8a860711c4aef428d851a0c0a1adc35b07ca206a2cac3f10b290f7644183dc8bc7223c4418ecc8bbf1d8c68145d98eca3f6a2eac0710a850a664418197053217320f3c14b07c2079a1bfd0b301260dfa2e9c68d0d5917464478f3c8b9b223c73c45c1911e3c121eec88f1a0d02e65f480b9176907261ee81c88b7b119c43398588b5f024463445a9911e3ef22d0c75f0ec634a22cfcc370942314a2cec3e91351166e0478091192516666258c0727422f1a2b1ccef195a1e5468245259a661e2469f445b800e158a09cc205027109ae1358524830b06149614243887e090a22bc45b08ad165e0cb80768b2b0cacaf5440b840a102a2c9c1fd2f110ca60c4832882a3113c0a8458b83f626ca0cdc443036a0cfc0cd457f9cee1d7c73c45258a4a3a5c1908e228a4b0c6c1898e4284d70c9c18c831f1c5909261428248836706cc135842a857b273c83d82c6832f0b4cb7b81970afe0b4c22596070189065e2bf82bd05a6112c0cb85250eee1644241858b09161224c29854307ee107c04e849d300a0b1a2c8c54300e21622292c57f0a49162e127971f0e4a1f7a2bfc2d306620e9e44c8883111e3f6a15ec2d30896065c35182bd091211bc06283a70ada491444182868ad3187c2bf45439106223c710447d986e01d45ef43678a8617ea15ec2d3032e1a8c19882bd0ae211f485b80c50b16491215ec2d3066211f435185710ad2112c0cb908f27020af4062846f02f2121cbb583ff06ce26fc40b42bd8662491438493f504420af43d6937e8b17088444382868ad30b4c2c580c50ad2606a2c7c88f1f51163636387488b1715a40cb86a30ada4d1a2c4c88f110631922c0d5450e4e178a2bfc883189515f661e8879187d0e4644183908af349ec06591f68ad30b4c19887a28493091c12484c30861158e00584b6869706ccbe1826b8eb65eca124c34b049209aa2b0c80d1afd154e05a8d128a8f1b24aa54545a5020354a0a45438b0220c22a0d24f01aa4d3a298c0b10a610a1e2a080b1050d15066bd80b51a7d14fec0482ca8a7b5bc42fa453b86560a1422597090e85142e32f850a8a6b14e451a453181663ad20dfc1bf2b1114960cb86a30ae64d1a290c0b51ae1146605880b5177d04e6347813904c501b61b8806c8a171974c138430850f02cc75b4089850e0222284d54f10e5121624285091aa9121605980b51a590ad61968285089e121416396e10fbe028c11582b4884b12b4383842480c315ec2fa80612ca111761938319064636ca22bc45d08ae3542284c0b11d21141e25382c885ef059c35082f72c5d14164e786fd273d140e05880b31d5914063ab808709f513fe0bd8173004513f675a80b31a7913beb138edb100e3b5a25dc3e11b8d12de1a686d12d8d12463259692879f0d141e7406d8ef21dc403643cd98520f3223ec5690ab615847cd44119dd2139c26e9474875b11742338e82843711d410d43a9acee5a6c2db43a78aca156c2b08f6c874b595429c954c872b02540b0c16b02c10e4630b861f18a50e3e142832d058905c635084752a0e07d40b880f886f30f7cb6d416182c2008a0cbc197040a0d76441888f1b1d065e169846f216e0844c57819718c6224c632419790fa221c6304089812a022432681968613017401142d38d4608720a1c013000e050a167c60d1f7e315215ac9f906090a863c6962282071fdc081858480ef01dc150838f056a0a8403b82cf08da62bc1d38fce859f0e4476042b5872a0a8603b830d06f20a8415a848b07ea28ec16782dd063a0aea154cf6110463c32150c077061a0de415a844b0906)))) (q (q (ReplayFast.packedGroup 6 0x15fc730468f900e332a346c323063e366a336c323063e31e22d7c5af189a348a10ac3452fda048c0e0c1c1042919a622497e8830f3374b27988b2f32061a1e7c00125e6173c9b7424788e2091c1e745f788da42e22e8c8211b9d164626b94a48b1f0c7c6cf436780be5b1a157c8210dcd07e61a782af05a61124ba083a683db0d9c2fb413788ea07b409b80f92a3607e22b4c34317510abe1578588879361ac31180c880cb436403242af85a6112412b82990bc616441ae85c30302053406280b124590a6603b8197832e178c2c8829906b9065e37f8205055e1bfc2f1858f032e593c34783dd07921732157c2af0dfd102e44185d0855f08142f18669032e102c385866f0d4a0abc2e6440b832e1a9c2e685690f960abe20582af07b919a60cb83910e1619b433486d31cd61a347e4470b8d1e5a5ca80899d0ba616a2380c3132c451bfe2c8835c8def1bdc3ca878d1b191bde37b8d7a8df700340d7468d88ce1e5434646f78f1635da37ac27f061e5d3209cc56502711b4e33686691f550c5636983c485430c5415046f38da25ffa378c825289d1bbe3fd834c8b23164414546ed900e32da346c31304fe1a3405a855b2c46246c48c863d12e6174a154c821055116462c88b1305a51ba613f83130dd119864128f2884831a1cabc824103b513de33084f68dd320ac23b45a9910616a21d9c83300023a2441283b28dcf0b744128e3c8dcb3ef43c68fda8ba7156c2e946e1982e317c4158c548dbf0cfc22f983b2c8d1b36232970e8d97098413b91e88ccf3a8c8c887de8cbf0f9c92b465d84ce494a32ac1532c8207aa317c33f047645ac0a996408aaf155c9ef8267275118660058007030d167e9ad819325a9166636282308aaf09c412d940c84f3155c13c8265281515f627484ed0c19155ea32826727ed0db6692836d1a89153607d95dc859f062416742cd8e060b32171c43d04fe0b8a28ac27f0693208423b4107869204940834473914a24ac1bc4293887a248414988a4880f119c4c642ad9d8e3cdc11d8e1a809b0ab42038833009a3cda203c8332fd6000205fc14b07c202fa167c615059d0e66009800730f50db61128d1686c7155c2a64295928a22bc14a409387c6024a1b0c4072e450d0693b956b03d50bde17b939685d70cfc433956f118621d449696da85c71e5449f42c1844a37320bec47320710016002836d02fa0d041b04295887e0d8a113c43f29c22034bec419ba9c25c544a2413191ca07aa091c1230262008a0a3c5770c0e0b02049c3eb1b8101ae04985150c2e15f40a381570c260eec053806b29b205e4113887910ce18bc6248baf18322fc4628867908c61b2c197974108920504607811529c2066c8da88dd052a5aa2113c157077653645f9865d189631940e284492e82301a0a3c57d028e199c43c86c2828f01ac17194d90d3a463c139868501161804219814710f2312462883991809051eacb8109231e022c6258c530b3e051c4b1897b044e201c63242e385c654fc440866705c71a04035825f8d3a15bc35c406b8afa184c03582eb04be433c1dd80ad10f2312c5f98c3709e2229cb09954084bf097c333887900d7186433e85990d3e433cc5486b7015a052403b8c49186a180403584b905c631922ccc6c304bf097c43c85988a3314645fe80b3176d166612f81570c2609cc32a98af08d6166232ac25f0c2609cc3658bf084bf184c30c827302ae031487380770d9a0a1c6258c07182206dc2328c6510ca07142208bf3066262bc245846b07a2060460d8153067e097c0f546198afa184c32f88790dbe199c1dd86550c5e0bac30c81b50dc231045ff81c517d51b8633b88650aee312c27885550d225bec3b28bf28dbf0bac43c815704e61b346258287180e314c0db869509e207142bb8a1317e62394c5781eb08d6306a32fc6df18ca01dc6288baf0d8662a40a481b50ce215dc34988670cbe5ce44c1893509e2312236fc61304e6055c03b8c6518a23124602882f17891b6e3c497588dab2e5c0a98ba08d872f140fe8bae8c27184c35ac55118c51aae5cc81fd1765199e5d881fd178d1956bc5865c8baf1a4c34b8c428b33312462b8bc5180a0d0c60c455190f23182249c88d18c90e660a396132bfd0b8e78b85d685ab1e1490b41ef8456008a0a3c67109e2154424940938732145430b80932dee051c2be41d3888e164a0a3c3310776051c0f786c110f2074a0f7c3bb178e0cc40e98bb103be218c46b95010b31074e6248699175e3014b4b80b111ca23a446089170a461aac2048c0f26ae07bc60c41478662112c0ab98af083e11540a386c1018a0dfc34d84f10aaa11e405988e911560af4aff85492482134c5fc4147a31e022c0ab86cd18ca0a1c62586770aaa1a640e98c36812715f404986b517e5024e30b85150732024c139862f014e0b8c32a86670d82433c0568879065e42cc46e8965088619e4624869710c254ec3c388750eb60b54000986d028d1956049827308d2199c221859306ff21e462442e38c2e14541cc809304e6195205ccc3500ea2f72049c09317ce2fec13f831301722e9c61f82e3122624c461c42e39182456c61e40b982ae30e45de801d187d024e36186d50d6a02e404941ef83de2f72049c6670dbe42cc46b89110886119c13f831306fe024c3b28bc5219e02b4171825b17b902e60ef869b0172) (ReplayFast.packedGroup 6 0xa860988107218e07ac1a4844d073a0d3c3c280c52b2e463c2e1880f05420cc4aec83bf0d7615ac3ed9799056e561c12684df0aae369c1318dc8877f203c2e1839d106603140d3820d256e0eae42392828543122c0d3860703b9083643c8286820f04c408388791abd041e0f5834902620d3c10683ab018a041c15083be820f18ac340812f0ad61acc329962d0b72041c0f9848e820f378c0978107013605a40d543ab82620eac1dfc8791d350eae1a481eb026208341a784ef0f0a02c4150856b018a493c94f84330ab20d8e43c8f52854321e47a48e47038a3d4a106c1312aea083443c8f5c841b04c40f588790ce615dc340845329e20424a7c8695036e3d2430386f709e23d4a0f5c349043a03cc098908301e6431c1a781310f0a60a41b185c32a8608340f580eb009908360798eb91d9e3caa0f5c3ab01e607ac1a08e8a83d711341a785c310660b6caec820d27ca07ac07982a0875703cc05980b11d610d8e07990c70b860cc4c148785004220cc02682db01d6514216dc0f32f3d07ae23281b7088221940a9833f105607acbac88e511d2239c4528917125a0b6c1d54349869204c41df88791d950d260988349077e50421a4c34906c604c21dfc88d02610d8e863888d06c621e47e34363816211341a0839d117d0d260988299911a21e47b4413182620a64181c8851d990a66098843507c622146c781f9863211641019503278d04c6181844d218e04c475d8d3d0a620e741a08e8c82630a6418181f9089a04c4062839d0692353c6bc8795077d0d26226839d08ce219c0db853106920d8c1a1833f03d660fc73343639e4e0f7471d4349889a0e74acb90c70b8653e41988833091606841608f211e4e20bc796413181e611346c380b1036e0d24739839d1e6a16f4098434981e6431c7e1833100420d0479a42c182a620ac91b42a1858238e20fcc303089a0a64206829906060d24a7c844d073a03143d1840b0542362c69481f91a9e410c4a042a18816119c29897591e4e38ec79c82a112323c644b38362891f21ac00043498606113414c8349081b3b2469e839d1d1a14c436d8eb486930a64181844d0692362c3c5839d1a9e0efe1df8d1a86930a6418190c7089a02c41ce834908165d64790882f1e4d102e3c587951f710d267e2981f1e590c0e14c830329f2357474c8e4501620c4c13f83491ea10c0e14c8d5d1d323d1c18195751c8a07447a843dd90420e9e189835d84fe11da181cf471eb619c42e58f5085a73eec2b38f7c85333dac22690c7073a363c7668fc904c63cf2145cf3504c702c41a0423b81e63eda108c0f31fa908360798d891d8e0ab470d8f3701621bd205bc3f72e5900a6142844f016e00a416241ad891e06b2104c3271c3d07beac687e08383113c1f981c1042a0d14b0697ed03dd07e60fc8d3c80db0a14195844b0e8610ac036420587d20424c2d41ff89fa07e605a80b11af1065e1ff848a81e70b4c1d380f30dfe065c104820503f20fdcb9685cc832f03cc1048449040a07e41fb97e90bc6065c14c81df052207fc1ee818787ee1124096839d030e06a2104c28b01e70e9c16980f3042216240798209089a0e741028273069e0d742f1840b216e0eec03b88332bb217342a1829704750826079820d07b903ce351821d01e609cc10482d32dee03ca104c6a3043a098c18183dd0b1216a410488c1133e19bc30f85d286070f7403b90b70b9a0d742d4855b016617f44d1426387ba19bc2e68f131182267c2b2977681e703cc16941398cc61032079c5e30baa16241a780f3089a04e41dd95d9073a150c2e6840b052e0c0a079c139077603cc335854307ba173418b8225087e542c78941398baa150c1ae858904c602c447288e91182245c09c85cd277e196c1ee9543081504e622583310b2e120c317840a81e704e407985e2827353e409c40f38272182cc1c955f061a022c2e685430b5210f41128371115a03ca305c60b02711a2e00e8e008c1717342a1835d087a089413188e5121256b41b842098cde3c4c104870e8acb1a2c2b2860b0d5904e61ee85e302720d741ee83bb0b9a1f2c2d441398cde098c47288c11e2617342cb866f2eee182c09c4717a54248c42e7928e8a43148469a471586360c841928d90839b22f40e6426fa53609bc9404713a78258fa388c10d022a2f5211dc225047620949d5462f87a618ba2b4cbb1172e2e842b48b9c8e1f2fcc43e8bf08c5f11943174655847619520f9c821104a3c420f8d58709ea01740f84119823207ca37bc865101e5a720f4c1e919410a7e37b829f1a750eb61d68e9b08be3c420a8c3f302a11bd619f83d30ca91a9e9d294fa877f0cfc35341ff83fe0efa10ac3f3042919562308654859b23d416643638d220d8a377c6991129196e22f86f48c431a4c57a457d8c0215f222dc22b08b50d563e4835487230e443104241889a090214cc34f0531041608286ee8a4b42f48798ea31812196a173c6872d990a7e37b852485370a6cc34829f05cd0a6e9ec829b287d1bee37d81b0854b0f9c112831d2169025604a82a48e171d847d446e7882660620afc33f07a622ea083c15f020d1b4e19f83d72e4907a665e8225192106b60f4812503591a9e1e9959c8d4b2034a67404787ea011c1e54663904220946624295867e0f5c14a46059042181227bc66309ed0efe1df93c68aff)) (q (ReplayFast.packedGroup 6 0x43ea1c9cc770416357a1b6c885197d0d8610081fd184a086466843578c3a079a1a9c35318f202446414353811a5efa1a4d34101c2471219bc0870b4d0c0e0798d8903fa3402055c0c501550bae0798caa85d313d4ac3986303550346068835700010b8e0798fa11f6a3f640e88ec4856f0adc6a188071a8d0ade404856085434e4c9c5853326790a66340829780a20a2ea9380768513147447a426d8afa09b430684e1291509b6275948084d7505407191ec83f303cc1b6409381e6024a073c0f301263b641f38dd8813303bc2a2406384325bdc028807703f2018a044c0891c1620246df4089900e20346e14063843253e40318211066200842a3894f0b021402031c2190132014403b90b7011209ac090828b01e608648638785011260a404c94f900a201dc85b845302d612442fd84af04da076c03184c100ba0cc42b68021052e07749a398350f4e10cc07382890a7e15f2044c0f30432431cc148785013253e40288077216e114c136833100420a64062856d0112058401181210b0602aca788649049a17fc4a98296853303cc10c90c70f0a60a4028807704da0cc401094f9216e114c0b580c50ada02acb9681a729e2192c32485ff00c6130414b98350f4e039c144853f0fcd0a5e14b821f046e601c3f0429781e6386c6e68db11b820d4c703426d813253e40288077216e431c136428b80460314044426d81e612bc2ba80350e964e4ca61949509c210ca06dd271282a036c9a0426b886e114ca7881d5072a1242131c0f31d8a3f647da977f05d108660288077043a07e6314869d0d09058e075944280a3058c02896ef02c62bc410e41d98d3e09b20b1c16300a2170c0c3815704e61134863846d2b2e0e7424387851066069c3a581f9104220940ec41f9800210cc30894db03d7213ca6a41d9917e223479e41d783ae224414c4187830e21e44488ddf00ea3d0a0c3c187110a377403a8f40830f061c7b541d783ae22044428f6683af3dac44d8fda830f221471080751f2d058e028821d04e60842098c4410cee1d94b71840f0a1102de0798fd880a3014405b8af1025e3a0443c8e7e825f02dc028812f02c6431c0ab8af12a8621e4098416380a202dc0979543218e055c5788d471da6098c77b41319a923be41318ed4825f04bc448812f016e014457888791db904be05b8af100a204bc4428f04825f2bc476d40b7816e041e079878e816f014405b8107043a11bcbb6811981e65d42083c0f300a202dc08c85c32ffa0b6c419821d020e04b41fb80571e6a5cec4718e18820f03cc77f86931de202d4083411981e64e9ca8b80ad0c921a24a8f8eff1de2208423381078f2a21dc4f1891711561c04aff98471c6902de07980510262041c86381190b863f5405b8186823303cc0b18ef4820f041c09788910231041e07981070516361a098d543043904be07981d7020f03cc08390c71f85041e098810701e604ba083c0f31da235144948107104a0d840fc41d783ae11440f58219040607646be41eb81e65a120ebc0f32a69058e0798ed104c63512098c0f31ec504be03c82031b0d04660798d5904c63c3a083c0f3309d01e6079821880a301440b181eb020e055c0eb812f1d7a2214749405180f204c4407858702c607ac340810702ae5af434f834f0b861e141d981d705d61afc02881a3034e54b40fa84132cba15ac13582a108f6506a03cc58703d61a0408381572d7a1a7c098834f08a6046403c4163852e170c08381eb2d7a055c0b1834f106607cc15b81d7025e1e142778f5d1e1638fc7a5919705c50ade08381eb2d7a055c2e1813103e620cc0b186810d3e0d3c2c3880f0f0a075c1759451056e09aa175c68102ae1a7c19b82b78d7e068ca9681f5082601442b5965c83af1a0434f81d7092a53c20b1c107026207ac34081572d7a1a7c1a7845300f255d408cc43729e200440b1811900b6017444885c310661e1427781f328264c6ca5c85c729b6069c2e0839328e50a5e448813083d703cc0988107069e170c10e9601218e28ec1fa878530520b6c14b941310f20ab2098c10703d6055c09883031d310a8674d88811d2d07ae0798ec50263041c09896bd0d3e07ac15082b70ad61acc3158885069e1e142e188331e7a3ef47cb8fc9104a156435242b783d62214083813103d60adc22c84352d7a170c419869f1cf23cf47d4882504fe0cfc7de869109e2128c1a787851f9215dc4068671232e466c48142b78d025af4229957529e222141a787850b8620cc79e8fc907c62094303880d29b6069ca3942a1826207ac18c810702ae5af402882a1066e1e8c44285c310663cf437286f0854353e42b741eb8262041c0ab96bd03e60eb47b586931ea202d43ca887713c6245c45587010a963914a7c8f46826303ccbd480f3020e0d3c2e182111ec63f6422690c707765804c1c839d104260a423387851ce60f4451d830d1e6a10f413f919705d63862083c1311122041c226839d018a431c098834f0b861e1441981eb05423604290880910424ada150c131020e431c0f585c3089a0e74419834f0f0a0314407820d0c0a4ada0f5c1eb020e170c2268349073a20cc863834f02621e140629597231e0a8428182b71012170c95b83ab0d764aa42b585c52f32561c94a43ab834e0eaa15bc107218e0d2409882a10a060d3c3c280c50662202492780eb2e31) (q (ReplayFast.packedGroup 6 0x5c72208c8cf0d6d1036a2a84d328ad0f06312884d07825b5a1f6c3bf101210da1dec4a501be579a1dcc10f0bc50e06047809102f900e6189803886d31afc10385b886b7219c43280b685fb1a9410385cc85f7152c10385ca8393072432d425b85f649ac12d925c85f709c432e42f185e213ac274859085e3526c27684db29390b3e20182ce85df0fb425d42cf86b6135215dc5ad0a990ab69e9965e85470a8c275841083174bdc0c592c485570aec154c8250ba10a8e20884e109ae51e2120c64d2d9d087e08681fb314107ceacd8fa483b71e2c3c68f2883ab0aa40f98f60837f20841b44197a172065a0ccc7030a0d065617b864b045905f664f8879194105be0b7810682eb16240fe855a82df0cbc108415b8cf6142204ac8dd11b62434491809482af1134aec90c70f0a1d04996413f873a0fd420a817c823b166c08e4127811a07f4177411d811a329a080c7c7239e032c92540f98afe03e43b1870a81f317647d340f3992e1d8467540e98b42348c3b08d6e81c717c46b640ad993a177c6744017802e03ca01ac56b0fcd005e197832b05f60bcc00b8035098a06ec32c8651037a084435c95b1015a54fc39d87ad22f102b683a8267212500d6108830d0376196432881bd015a1ae42a795b101c6426c84987b31c3e367c64680351a31038e0dd81bd0d562f6c440805b8402347201ac08d0571005e0de80e307ee0fd402d80f3061a0bcc195832f0e9600d400b95510866017407440f388da106424440358e9600d4849405b883211b4244805b077a422c07184192e821d2c84986590ca20bcc83a86b7034a18a40d390611476412c00082670be5016e1de81bd0866016c07184192e821d2c1fa83f70cb2194453995510d6e001c314862b2cfa597cae0808900ee46648a784b91091016e20c97410e9603cc02d82f3098642c2079c0e308325d043a583f507ee0e5c31490a901d214d402e85992ae103a6854967714e5038e20c95ba802f06ec0de84950a42159428085770aea07f42ae400f885200941c0400d82ae005c007800d0e1202b4120817908de055c226821109125d04186840f0d0a102c05b840d055a117c13f977d05e1003e00780f880730c5c2bb400f85a20034384846f0d4207d40ad90b7089a06ec7a695992da202140ea81db266a193c4d58486801b055c03b8051001a003c01c80e30de2119c2e580f30e0202d41d340e381c603a40ab80f9016a21e426040f9801e055c43c86e481d311342378489061a055c03b8039001e0474071c157027d015e03884948073055c00bc3bb0421003ec1c832f01c5003603b805108de055c226800d2ac2015c0fa86492aba00e403f80e302de005c07480f9065e18c4007812718120bf43a08785043e16042668163020105be071846f315e055c03b8051001a558423780ad089a1224186811d0b9604fe0388532823b21e441084c10dca0d742cb40e382ae0842006c07700a211bc22681bb02ea0034bad86490cae5574abc8039023a02042188991090d003603b805102de05d4216806b02ae04fc00680e2830b167c0ca81992589038e31882cf030a0fc408087410f0a064c972400d82ea04fc03b805102de10b40358157089a00340ed864f0546038c0df874f0251038e1f88631059e1d043c2921d01c652fa0dfc2cf0c6204043a08785037d0a8e0ba816f085a055c2b882ab001a05d409f807700a205bc216806b08de055c2268631059e12241a896010fb61f64aec87410f0a0ee49eb93db243a535c1518576855711bcc57817502de10b40ab8570837f0664a3141018c620b3c3a082aa801f11bc22681bb037e5d6c0fa8101001e10c43279578837f11bc22686490cae06fcabc412d88960cc4bc040e7908e0002049c0e70126039c23d807881cf1c9c1e8860b01ce5ae403c83df0d261d4c1098051025a01dc0b681a88ea70d140be8165274e59b405d812303511c9e0c487268e9f02144ed4747b0d658fa370c157043103ce07986e08e8b03cc67a42ad81e60ab2035c0f300d50c1e0798306809b03cc02641b981e606e201ac0f300691d0607998288e6303cc639472f81e660f2395c0f32b011c9e07996a68e4b03ccbbf471d81e65592387c0f317811c060798bec8dff03cc5bc46f781e638aa37ac0f31a711bc60798c008dcb03cc76246db81e63e8235fc0f319fd1ab60798f988d4b03cc66146a381e63c7a349c0f31e1d1a260798f348d0b03cc79b467781e63dfa338c0f3189d19be0798f568cd703cc7e1462f81e63e1a30fc0f31ad518360798d448c1703cc61045ff81e63bba2fec0f31819178e0798ef48bab03cc77e45d381e63bfa2e6c0f3182d172e0798c5e8b8303cc5d545b981e631722d4c0f31861165e0798e728b1303cc692458781e6398a2c1c0f31cb916060798bd88afb03cc6e0457781e636722bac0f31a2d15960798dcc8ac303cc70c455b81e6326a2a5c0f31a0115160798ce68a8703cc65c453381e6386a290c0f31915140e0798df48a0303cc70b44fd81e637a2260c0f31f69128e0798cec892b03cc6fe446781e6311222cc0f31ae9114e0798ef0888303cc6c3443781e63e3a21ac0f31b11103e0798fa2881b03cc763440b81e639d21f1c0f31f210f760798f70877f03cc77343ad81e639421d5c3ab1e0500de2218036875721e4780439583fa3c4a134c27104d2) (ReplayFast.packedGroup 6 0x348c7808b005a5d0418a830d06620a0400e8e9d1d520dec74f401d805a0c54198801d1eee3e5c72b81c51ef90076006844d005a5d0418a833105020c341a1801d2f710d0e7b68f7b096a392a18ac00d2e5e0de42269779091211ac12684552b2e04243408315020a3df4a9394d90d3201ac25281e6862b0c5443c8f74862b0c5427883430f2a1bbcb9f807686f300b422697411d5221e4753402d801a5de42268681005a35941bc838f052259744d295bd1d490e3e0168e53071e5bdc752438f805a00346b28f731f2a57a447488ab2bfe3de21bcc02d001a35947b997791f2a463c045830d06f63de212fc46b048500b612f802c86df01c46f6425f91021ea4340825f020900d63bb803486b335042c98ede869b56e412641eb869a214441d81ea869b0d34a73884529a50d36421885b29b50c5643c8f7a85b353647c441118212565c0884105862a0b641318f8b069a30dc30a835906de3bb408683e9020a35a40a68a311f2d04161a68c3706de3bb41f482d904c604347c5861506b20f8cc5481051f2d0dbe1ac836d86a2090a1acc34d186e0b641038262869b0c541ac843306990d661f1800d08de098c7cb8355315e097472b90812eda3ddc7c294e91dd90d56baf8f94869b0b641318f8b04860f8c7cb846b07ea5af46b49711091662bc1978e5707b23aa218acf9711223d0a16ccf8b00a230dc18a82d904850c56219820f001a3d0a16cc36d1e86550c61b80711bdd0a9eb1a86d10d9e0a9a14dd42305b20a6cbe4943e85970e04671808d1cb10a9eac380110026180a147c3b5075e05fc2188019051d0a0e14185c10bfa045433842838e8a0ee42a142819ac634bc6b08d6903a2348213ec5cf293909ee23d978c84c7098c66f42778b8e4de2134c4a724d1098e43c8ce0849b3c6443c8f1a849312c44b684ae848720cc00083591042209478d423d8ac20f9c2ea42378656112cc0595d70df2125a11ac0eb01da50ea096c34508d60c5208cc211066208d4225833109060eec08c812d060504661dd844b0662120c08c4235ae62018a113c079023204b410885d30a961a143d480050cf6202410e82430b9606ce85b804c82330464096854a82330464096843482330464342812d90f2220400241198e5e1cc403c82110f520014432844710f2046410e833f10121644abe859311ca103c4608921114a456cba2827d0816088c0964105829228c207ec4490491033629a83aa811f18a40d5407d903a0b6c0b386a1023617ea034c843249100ee35f81fd088100162b0868900fa16e4108821d000a0fdc33480b70dca208c18b8262800b084403e85b9043a158434483df0baa0cfc05b8823054e0a44198844b00c61afc002846d050a023c113866b00d2033401d82c7071e04b41aa877501464d6403f95f3014a00f407e88332c3a5dc207ec27727c100ee108807d0b7208742ea8689016e208c1538063000a0a4435f833108960a14047833f0ac20f7c113866b00d20334236843f036a118c1ad86ff01fa08dc01d82350dc61b142a384f9008a1e1c260869710ee277c4f08921114a24b4c1287510746200c3b4823d06dd03f6236833108561d0c29d82b306aa116c36540cd850a11b4225833113ce033407e842b0e8614ec8fe97f3056503f6b3b823700765f4c11a86c90a8e4424218810501fa0d342df9820819b0cc44f3828508da112c1c790ad025a4ee4c10960880d30a14236844b0662088c163838f025a0d54c1080a3036609a421884b7019900162ea82a700c61afc21f81b5043a112c1988689016e208c231835b067e158437f86e50e4a0c5c1bc8473125624bc13e8281050623044908905000a088c09682c50db6028c291824d03fa5f7c9f98441216e28ea002c43f067e0f7cc12835f04f6202c39b806900090a9e34485d5016e208c231835b067e08742b08597087a089415386e504fe0b2c239808d036e1afc0068440854f15842ea8597044a0c7405b821d0d120cbc1ea82a709761afc22690c72bb21e143a093b6897715842ea8597044a0c74411833f07be0234113866b0c4e00bc9d99837277221444fb93b687ab15842ea8597044a0c7434480b71046170c02888330d7e4ee40468c0923f90b2e1bc8371121a24ba149c3810976160a0f1c6a1099101f610e81e3042201f4220408f8b2e022c04782cb0e3a1b6a03ec689031216842ea800d0d7e06d41dd8597016e01f437285bd098101f61dd85d1031216841978689016e118c1ad85970baa0f5419f800d0d7e04340da846f0312013441186a103ea16640a4829300f917460c4800d06d116f634b84630f2a16f44ef96b28b4300341b480788487555c121459f8b1200340be459b89760244006861e83c702dc344820100f2237c2ea411788c206dc08b827d03c51666086808d257e26148e1459190f208ea109c48d2a2e084a24bd72b092d0b7615782dc8aff383443c8e0a8afb560cac24571910222346c74565856e07ec404855d901a33da2adc18d257915363648c948a8b1bcc3114535901220347e245218a420fa41f385808a4315f41f785fc8a1321e45e3450190f2172a26ac83b00011336379963e898b21e42a544c38b2e073e43c840a812b10f404a81ce89770244046854488f70a441c0808d19a90be623d82f8894b18747c244959e8e21e47a4447b8a3e0104a82445f86da))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc2c4860d0aea07e4220830f087a11ac226806d06e2242c4918487073a0f44387880902620054173861e817f1134ba086f480db022caaf859a806f01e40b795eb05d500b61a381c0803b117c00e8263005a00dc0368037003a098c1038037086600b403581e7186901b610385a8806f5de401b806d04ba0522036c02d00d60dbc01b80bf003a098c816827b0776223400e82632e0e3dca01bc10501ba5cbc05f9779003a098c087843f056244840e5810d07d218fc33c8f83038e3dd404580371caa112c0888ea708da0cac14287432f860b1411182b3067a0d7c48f8925022e235412681d300da1a74ac183c08223041405f801d04c6043c15891210cf23dd40e58f830c7218f41f4810d2e5e5de423280b12d2e616c4748f891156189434e93d30d66153c7c998111ef5043e06e8eeb10f23bb2082c02d186e00b4baa40dd820a5cbc06e8879005a30dc00e8263017e03748388f8481bb02fc016801d04c630d47c197ef021e037420484051caa044412683570d323dea088c5951d4e4d5c18683311f265fec7bd410586a2056c12140bf82c602fc0a59778817f04140da8111003a098c0b18d691f2e3bb47c2844706a202fc1264163820a06d408888d72a0221e47758d6706a20d320a4c16306a904160da88db11a65de434f81050d721aec33e8148820b5de408881b511b6234c129814929b20414121835110f23baa0a4c6012ef262a40a4802d003a098c31981790bd2093400083e11046067c0878f8484a75de446b81113152052434f89810d6e19f41298105048601dc31083511dc5094ebbc869f0d6e19f4867825308225bb41c58281b0d607aa129d77902f21a7c35b867d066a461c12983bb0add094e00e827b014e472c42891d0836b5de4016806b186a06d40f3c25d111a30ca0dac02d11ae54040da41d3aef200b400e8263186a3e2430a859d02920534c548d66836b2eec0da8c3682b75364bbc4111aef20444a6c815a836b11e4615415b83ce056a088d779069e00b400e81410222056c3c28809258d056ebbc834f005a00740ad811102821e1429592c682b75de433e801d04c6236c46988d72a0200b461a810d07d2056c34f98a92fe21ada0adcf971ace00b461a977901520b62016c02d02b606d4a6c8629216e10cc0e9824d04a60fdc14091870002208c1aa42818e961d32129c1b5216e10cc016862929b2056c3c2852b2716216c3a5939283a70fd40b681ae836b056c0828163aee6596a0adc15b02c606d40e9843308de0eecbb68e32836b42dc0da41d382c6056c129836d1c6506d6016801d04c6549c33f81b51c663bac77098af088e11541ac41b5805a549c33f801d04c65db41fb845509160cc46908e551c92074c725416382b600b41a78163086606d4a6c8629194a1e149c5884510be216c000935d27260fd412fc72130ba1d220dac15b02c610cc016801d04c606d41298d211c9e393448e862b049a1aec1fa8e4b0a9e15ac2458e5501663924186837684a7097cc5741b5803a098c1888147049a0b0c7274163805a007413190b707765af48408e4f049a0a54726415b805a007413181b50522056c1978163069e094c21990b704ba5af4c54908100ee11ec053824d029232943c2829507ae209480a86df1d41094e0b1815b065e0c34016801d04c60a041528de704a6051c8408de4854b0074131808d02c60f9c112802d02b60a041a7829130820fd41214253803a098c6d38d0f1bce023423280b10d2a051c4f48de50a9e5d9a0b1c15b065e0c34016816308660a04129836d1b750a06148801d0d3a18a435986bb08f6029c3ed921084a710cc1b68433003a098c2218e7b1a823b9404693c708ca09fc05888e511d224248694163805a11bc12e90812eda3bac76f852b0f2639ea0adc01d04c6110c016848b07ea0fdc126815b04a6090c772843308de1a7c840811b1dc61e14295860702c5094e016801d04c61a7431490b70d66350476f8ee1037311842c9415b805a122c1fa824d07ee0f4400e826308860cfc0dc822504a610cc18882430d3a536431486b31f0614ac7b7876502b5094e016848b07ee0a4400e846f04ba1a7c84087850a56046c35d847b014e095433391e083730fd4126802d003a098c0dc8de506220a5421990b71bcd06e633e862b2102536440c8d0f123a379a016c01d04c600b4129843300f206e4046843722b6237446d890d12460fb41404253805a0074131808d08de5db41df8443036a10dc432867b054a0c340b7827f09fa0f9c112809506e2042448382532a120932152c46f2eda0efc21b83ed054a0f7485b862f003a098c016808d033619dc08c848b07ea149427e824d063a089441293b92b224eda152c02d003a098c04690eb13aa275c491890d05030a9427e402d82320eb200ec45f089a00b41ce975708be00341408d6705023e5c22f802d08d65de4acb8109001a10cc2268469003a01dcc2f985a803b3e5cbbc801d0d0e019c4408f9285035de400e868703ce019c43c835483cf21e4082414ba9b20412016c45f001a5cbc00e845f2ef2003421982430d3a0cd431286290c020934acb810908c200b47cb8c371f0a201c33983e10296079c0cf864112f22342016c24d08c2007422f9779001a10cc121869d066a18a4300959702121a6c0f39754803b0074219800d08bd007622f9779089a) (ReplayFast.packedGroup 6 0x21e46bc405b801a02541988075022a04bc03582011a12074402d412f866204742bb81d10a650456006832f02de342c100829900d5005600681c30f52167c00a81c50009025618881150d5a0cc408a8583006e17fc21e8503044a025413f832f061a02d4097800d089a5764062861f204a48e40af86a307ea197a097c095066204542c180370bfe10f4281822504fe0c341498371120e2444498840e822b0254198832f023a029c03a8c8306a637c405a8115018a1e7c68841159be2320c19880a7065e420486798a9216e057423781f11be63d3403b976d317604dc6de8115236d0476340812f05150256197816f1b520254653868100e20a5c0334095838602541aa806a812b0cbc1988e27011a070c0b78da9061a04740fe8d312d7a42042378e871d565db433a8e7d044a04541e9809486ab081c08e831180e601aa0e6cda90aaa36aa08ec331065e0474053816f061a0d348e283f707ea01d463d8da91b46368433c82dd062207346d6908103c50d3642e884710a64734000980323a102a605488e511820d1c198832f00e236d463d915b1b210d1e197805100ce565c0848469076611acba183d130b502e609780b886870cbc062402d88e200b2172c729312d0a96225839c85231ff4a82808884ef4e2c13b92f8851b0a449b99387051a4d9a148c291054a0b949b04291a6e20a449b24335866a319a17dc1fd05f5089e10582268683089c1018c6c867b332c1018c7086370c6c13681fd066b080c63f431b84da34341058c66862b07f4101868f06c10c3e24895268613080c0fe8233064a31fa181cd55041631ba17ec26d038e346217dc20b1aad072e17d81cb0636369217dc1cb1bb50bc62a6894e85df052c2b0401d89ca0072175c73d00390b9e273801c85cb138c00e407580ea0072037c06f00390b762af801c85b7186c00e42d98ace0072161c4e100390b06274801c8577184400e42b389ba0072158c4db00390a9626c801c8547135c00e429589a60072148c4d100390a36267801c850713b400e427b89d60072136c73f0039056eac1815a825b0fc4096419991ea0662135c1a3057504be168812e820717bc081400f8836003a023c471008d021e043828c84c722144488fa884a72214126c8911f79090eb28857b0a7908fe429924e846b08d49be80d7249108d607680d3253508ce66781fd1ab5089e6a981fd198d0346068871a844701ac31580c683f30a14225846d086107be0f781f90f5a6154065921e83f34ab4065922083df1ecc3dc92af019648920f1c1e30aa6342a0f1c0b1016636aa09dc69d0821019e035813b00ce15ac2a888810275019e09d888103de04ec0f1838d001a019c5e1823f00ee0604415815310664c4a033c1ef0276078c1c6806b29f20034340827300ce031428c8077030248c44158153177e2ed41d38bb683df003422681ef0a325d043238bc283df04ec0f1806b29f2003434081ef17862efc5da827300ce2edc374807683df04ec0f1838d00d60034340801d0ab2311c1398067018a01dc0c08833058104ee09d8c4b03cf156400e413b98ca2f7c03594f917e6463c0f1808b2b2e0424226831d02763044aec9713044a1d84001856b18c504eeacb813b18a601ac0068bc703c61a044468c6304e6019c28c834100ed078e05c8493110202e605c817586fe312a05cc6b500d653e4006868104e6019c28c80770172306c5f28bf704fe0c4cafe847681d327d400e40b980d653e422683512bb200341398519018a15ac05c8bf317be3044112800301da48e205cc8790171038e07480e2823b04741c08e26806f00dc10e83f708a2612201bc21d07ee05d4589803705a20fdc0f182e282eb01e46a6817483c701e46a688790605036e07593468133026406d416382c609aa0e5c323064a0c5c74b41c78e720072087c10f003907063a58104836b09b400e41b3804a273c253850f23b105debfc801c82b755b49e6830082930e7c1cd82e4826f12e400e413188ea560c2be8609071605da08bc95303dd024e419815b03aa0c7c16e401f803a097400f407d8d3e046cafc401f8126052400f860900fa42dc2fb83fe80fb007c0a4860908ea024c78a8136803f08743d480050126052423a85f7003e01f40d990b71476078c03b401f801a071c341801f1066045a00fc00d038e1a840e581f5036a007c098413787fa01e409b848c836b089c17d882305f904c6000887905f5045e03b82db0261024e0a487a908ea045c0e081b51e2a09740028093036601dc41982db03c7164425c80eb286d074e11a8000836b045c0a481b4839715ec35082330bea0e842dd41c7872218dc3c281410e820a0c97241c1822e052423a86091e2a06d6088825d2bd614820b1c0ef01c247fa0adc0ef28bd045e0ad8149022e02f40da8163021e14e4ac687e482c7058c97e821c836b056c34f89c882c75894734800d0439056e2b58149091608720a5c8790a65052612e8148822f11d44e9811702930cbc10e4117843a078c30481170f52433c0d9800500ee0b6c419859109724a5c06c9436822f078c3d48117219e0cbc00280770c120b6c41981318b2218d450c411788ea274c10e411182220fbc1f583df1825044617783da821f103427084d728a50436178801c80e701cc00e41058546007206ec4df003902fe250801c80db021c184401586a2)) (q (ReplayFast.packedGroup 6 0x6405980b1006e0cbc34e8eb7015201da02dc01900b6005401b825d065e146200cc015006e0ce4050809500b6006400a803704ba0cc41978077010208040fe809106a215a2040c01500ee028404a805b003200dc2b5825d06620cbc097813f08d602441a2844907e213dc06480b9010204541cc80fd070616d449340c981420cc4197812d312a0cbc09683c5049603241f8844908d600dc00a8331068a15ac33f84f70a5e0d143b986232d1d02466078bf5173e02445f1413f825e025400a80770142016c01b825d06620cbc0c0964d02a61b5460c8bf701222f92097c01500ee02540a6803704ba0cbcb2680150142016c01b856b04ba0cc41978115018a4fd208ac4bf312a0d92050c09500b6005401b856b04ba019cacb820102120d0c19c86bb00ee18040a680a103ca48b4473818111a611acc30819e8143005401b833900ee025402d80670402097419780b1068e0a1a04ac095002a00dc12e832f03fe21e404a8015006e09741978286812b005401b8095067201dc02d806700320974198832f061a02840978879022904be6958d3f1a920d446a88825029e0722050c13f1a35025600a8037012a005401b825d065e016c19880a08173060425f961513850286186811502ba142405c80a1027d02e643c8c768143081c8ad807111ae2edc5df8bc7122209fc498405b8032005401b856b04ba19fc198832f061a549c35d824100ee03143158081025e016c08e811510f234746bd8d4903ce0fdcc46874704dd016e01b801504ba0cbc02d820d0a61016e1978015006e09742b5867f2a4e0cc41208081025e031403b829900320c3402d81fd248a09ec924988f0546490a040d0c52b6a40fc493405b80b60d444198663091d016e0be8ca3196a14540f44019802a00dc2b5825d06620cbc1a7852d0172055c00c82990d7604bc06281c50c561e1402d81fd02fa2024112929f03ce321202dc809249d00660ab8015066200dc2b5834f0a5a0974197805b07a20ce435d8077025e0714300801900ce565c100814d03ca04248924019802a00dc33f856b00b61ae432c832f066209740ab834f0a5a0ce409781c5018a01dc12086bb019e0ffc240863302be14a429784ab312a028400c808102de561c0bf961906e6123c38b825b03ce21220b7c1c5069e0ffc37e988f2d86253c367828f091e1c5c0f380751091057e1988015006e15ac19c86bb01721f5c0b781050bc2149c0af416f869e58d4ac386f3312a057e40483bc80b7005401b825d065e03141978331002a00dc12e8157038607140af8077017215ac369805b039a05bc5e58dab07d2073a0b7c09108ca05bc0339597040208120b7c16f190a073e0f39280839b1a546c88d9317921194235814d2e86087c0be405b81720cbc19881570386057c03b822510f238c402d846b2e8605f433d858b17e5071605881e30166089471441c3802a00dc2b58331069e14b40e1412f818a04ba0e1c015006e15ac12e8343025d05be1f483e717962f240488b9882bf005419c803682af02e400a8331006e15ac1a7852d04ba0cbc062812f02ae057643c8d2a82af089409fc8791a3904be00180ed01ae48e205cc015006e097405c80751a3502e61978015006e09740ff80c501720cc42b5834f0a5a0c3419c923900ee04bc1128db50d163882097ce2f1cf2399c4108f64817301cc00a803704ba0cc4197830d0f520ce403b81ff022a07f4369813f017204bc0be413f9d1a32bcaa18c04825f1b4c09780b91a0d04be369882101720d7467841159a7a34a46c785151af1025619c8076812319ec0fe982f0729016e02d83e507a62f9202dc0b100b601c45f2405b867e195201bc075029600da01dc07500e6160201bc015006e016c2ea80792c9e00ea02dc331002a00dc2cb856102de0d3c112843d00ae0dc4485892300b600ec86395d5047a1d04b93403b865e00dc3d48005027e00ea02dc331002a165c21e8561044a05bc1978037069e015c1b8890f29ea241ca8087a9000a016c35f989d0c725a5c22093a71286024202dc5610662165c112834f02ad015e045808d2abe1afa01bc56100e216e200ac05702de005404a833100b601e401b806b06d2081c0be81c50945016e02b80950662016c0b7830d039e1e4c0e2880908a5016e02b8331065e0b8c2cb405780ae11bc1988095002a0e0405381152cc619f403a82dd00e601acbb6805a822b01d402b8095066200541c0807300d611bcbb690810f0a433c1978f4d137a4204237976d028a42dc3ed8115036228ec0f54115a10211bcbb687db0d3e0cc4053811b0112480c42e922280af01d41988095002a0cbc02b4091a37e462c8c891c104ce473202dc08905a9015e0f180c50702029c02d91ab0fb6015c8d7405b870203b40e68555190a380c6898d9b0cf25fd4c4e405780e615b414182b305ce01ac8d691a9234e18ac31482d6802b016c08a807902de1134006809506620cbc18695d900ae155405a8015018a119434c9239248a27a43ed8091249209c42bb4057889a015c035839d022a05bc02b806b218e04ba02bc11500ad0476143887903fd045614c831080b70034197805b022a05bc14c8bfd040234ca08ac44d022a047403590c700b60e74097c331006e025418687a9000a1d043c98586823b045402d800d0402116208ac05b023a01ac100800d1af6) (q (ReplayFast.packedGroup 6 0x3c017844b050a62bc11b813f0d3a142c01f8785002e06ac015849d01120a84963401788960a14236850b0342618c2fc93592eba191400b81f8807f00bc2258285061a0014236953d315e04fc2858063001e19f49e9806d034204cc01f83a9028d01b614281ab2b6e56fcb3b8069058900be186800508da54f4007806d0356034401781130de6496ca6c830d2a7a1bccc0b800100ee0aa426695c6822719f427940d180da0c34236953d0f0a034409580892d76464424e40d1801e00a4186854101c2047caf791d080db018c186846d2a7a06849748147007e1e142a080e10226474201fc1a1061a0014236953d001e049409980d1027e1a7401f85470c8a587484e806d0a81051e186800508da003c3fe812b01a204fc34e93d3007e147cb6b85470e5a266c1c59852827f01dc4198001017a0c9415440d188da5d04a6c841700ee20cc0ad80d082570c34a9e800f0112214413a4063861a0014236953d001e431cacb918f00a209cc09580630f0a013c09f8089064a033209fd38b0a82582c28e801d26d50016108830d043a5dec3d48005043a04fc18e814a827f0464261400f827e0844007830d2ef61ea409f800500ea052a09fc00f061a122c31480eb001e0fd403b8a3b000201d4154405180a201da097d8af0896107c29f412d85fa09b40e3812383fa323205cd489052a528a041c083017101fe9be82e726c501a601e851d2be5013692182b32491003e075800e806321e46ae400f80d20874314812d00ea01a410e8629001e03540778219061a00c41a4923f26aa4ffc2b58190806303540708029047e0d34018807f0352048c0628a1f009904b61f9804c80d3087410c86290c56180403a80691b8621e46e24069825a01dc034857f06ea2882034cdd706ea31fa007c00f043900b69ea8104801f18a403b862b00520c340079409009a1e141a283f32fda61acb1f812f0c4655c40d18001005a0df4b158849026e4d4c4259372805b0d1474a89c300476144c29400f8c561e1410c86290c5600a4007986b2c7e00b41f98623089e0d14134963f061a58d4062813f020a614c1a586b10d5e028cc1097ab04a2008c1e583c70106108c3f9402db0d60c3412793bd093a00040f180c500d1003e314862b061a61ac01681a50346003c0a8804c805b18a4026802d1fea126a09fc67f061a03c42b587772c7a53bc3d3412fa8120134311849a825b022419184ee821704dc05240c985f60cf2052c30304060292061c1e7026e4dba052c1fd199100e60648f4a8053030c05280392d7a1a7c0148629023611bc08540c380721a7c06186b32d7a1b84014822d0c960bdc03b810b0776029c09740a580720c34245812d014904be15d8106825b18a4aaa410b81d620cc1d9800106320752083c0eb01c2472a036c67d0af65b5c036866481e311740e540c383ae00a4061871501e238b418e8db281e30c4c18b8d9e818711bc1868fd6808f0ecc0008317055100e6014803902321caa01cc02900720c4c0834039805200e437b4029808e00a410840bd904a208479d40bb81760c8c192831d1c8502ee05d8321064e365205dc58f1bb500a623a8f152d7a011c05d8029009902ee07584751e2a0c3403b953d03b21a7c370804703e21d2c05d828525fa112c08d828d021a0af401e84ab0a36141a05dc74b017a02ec19083ab1bfe32340a3813705763824315937081771d2c6cf8d9b038e02ea05ec325063a399413680bb826e4dca023c475061a03ac02396bd1e2a02ec24583bb147601dc00082a9063a0aba05dc04708ea3c54052d6bd01d6013603b88330002075419182a8808f16c4075804d043a4e9c0b280a50b6203ac03c830d02320fd4023810b060e06b42a2956d0e8209da052c0c3274e02ec05e81650b6218b405281a907ea0872061c0eb018503960729367052a4dca072c2b305ce4d8206cd1c705664732061c5b1009902760ea820b027100a60148219025d00a610c81cb01e2039406c830d025a08440fb8a010b6202ec0ec80770186054c6ed8ccf1e9e0c743488e43050a00a4227822b013a0b1c0f9875b0cf213c409f953a82a716c403b81d9140202ec0fb80f101ca03641868321064a375463f8d950d220a14014844f045602741638dd30eb619e428684f1027f257c4b581370a91030e09682112d7a04fc1928c7f1b720fec0e585b100ee084450080bb03ee0394061413f839604b42d8807704225af450080bb03ee03941d58ccf07f6030e0cd80c30c5602940d8412f864e0c8c1058c8c825b0c240968327041631d2096c30904660c9468640c9817e3d12061c0c3064e0c8c70440c39eb20c946eb40b98a2613ea058c0b9016258fc39082b1108a50da058c0b10dfa253c1589435107e50da05cc7232d8a58fc058c01d10a250a2048c09127660a0c16082b1003a4ed400193af275a5c0cb7691d501964952054c69d23b1025606280c300b262a2048c091276a025413d8002812b02c49d680a9012902c604882e72769025604893b505660b9c9d793ad2f4e4edc04893b5107a0252054c51d01610246054800301224ebc14a93ad2e0602c68ea80df263d02a6076931e8143001cb2f4091adda024492a4095a1b24ee2048c0d3263d0206a6182a3295d016e42e9470806f21e45ee401984fe1b34ba78406802b005401b856b0cfe016c35c80950402) (ReplayFast.packedGroup 6 0x224155919c8043108c0108186806b036c039806b0ad6184a012c0db004a10a408e811b0ad600d443483108237108c08d411d8e96108c3ed8489030d046e0eb976d00e6184a01ac423006a62bc0c3403581b615ac307811b014e047401a8015012e0e0480582e71ffd00d606d856b0236108c24487df006a025a08ec86f2d6d00c60188d5e8237036c14c80db00e6019c30b40cf819e036a038c07102360ac4a0f411b803a01c208cc283286103862b8944c81b701d417740b7844207fc43d82868167086406440938cde1a7cb5e8f0b1e9602cc7aa8137104a02dc7ae883301263a4c23a811b03e2516c1ef8dd6816f3d7433796bd1e1602cc7aa882505763d2c09b809310663a4ca558949140102ce33786290329025e1318494812302fc045c227068101e604482eb0199015e02b94d9033e087202bc05702da022c31482992a4e0c3c04781af01c201e441698632b09022e0cd857280af5c8410e9721033d00ee1fb80d0804300542444005800a15ac1888019800a0a642b58019004201d41a940218032022c00a800509160fd41fb856b03be62bc22596f70056107c15e80c50042005c2bc82e724e500ae3ea812e80330054002848b07ea0a642b580170032008405380d3238500860ef96f70239006600a800509160fd400b82990ad6077c00c98af08965bdc20f82bd018a49cc0ba91a505ce028cac6927a80330054002848b07ea005c1fb82990ad609540538667238602440fe8075005607a2002c0150a9e15b455080190076001408c8057012e08ec20580b3016e049c4f480db00421cba05bc08b011a557c06d40978a9e15b400c803b10f2015e08c8005098202dc2cb80b300ae0ae200cc56d002a077c10081fd01b653e404b870102aa048400c83132c210066100856d012e16e40fe80db29f21c04222847d08d2119c059835b036e077c2e681212c221e5413f801902920d72090c1fd04e6036a04bc56d03fa036caaf851d012e11344c995d5002a001486380512c9e04843c2874102c210b4a14930703c249f402e817c83430a141d28300833f0644108419b843a064600a977a82bf18acc39415782ae057a031c0630c2d062e33f88a082ff0b6416e81f281c702b40fe80e282bb05749b1416382c650820bec295286905d6939829524e905be0ff88910909057e0af948480e301c4a1741658bd625d2058c0b1053647d20b1c2952859057e14a949e82bb0a549b7415b85464d820abc2a3058651ea0aac46b2ad1054e11c85a701e71b1407980112b0905461619366822f045ca508295290d052e238956d254e585a0a3c2c3298104fe2ae8cba826704cc1598283294d04cea6882b1295904ae9b4829526e90496092948d0506524a092c2e7003a534208fc2c30582523208bc2c3054651f2089c8330002232c15540b58d3e04140869873016a046a05ec0bd066503ce36384a909f502b6056817d0ec603ca074c18b0326063495d40b5939e12b4b858707280901e603c862902da0fcc0d7407981d2192403c8213016a4d5a070c6490c960382078d58d05025612074c68108a2095c10e40e1974617d206dc4c50d7d034600a848a8177620c9be409f80d6184c04f801504ba15ac033847d0bae05d405d846900ee20840688baf0d8602cc23c88eb13ca21dc3c398ad17e202345ee831d03ce27a2068c87908f902ee23e806b0c26027c12e86c0816b0054108409f8a0216e2049c795016a61144b880e880e30a54a11403f807e281c19180290d7a018e0388a06807f281c191802900e23092011c3631ea1007e011801f062100d61c08254803f008c01d81d7003e15ac33f806300461004b9b8092803f0c34031856b004600d41fc8163013e1ddc01f80db0176007c06840db80ba045a068c07500e6619205dd5f700db4d4c1519354806b15ac011830d006a62b438f87490802207a031c023022100fe18680da805721e4647402381d600ac011830d2c49008e014800f000a005c10c802b004600fc07080d500c6007403696ed234d018e0709891240e5bb4031406d81c20074158920480c70a54906403f8046041c141801d01c24822011c06300da15ac0118075007d008e031806d0ad60c34164802324b101b618680bb0ade146c1644063861a43144e796770f9a15acb4680f080b3035418697ad056203848d4403f9a3e00fc6ea8c7f1b8e374c21c81b8807f0c7c22b868d0cda10ec2c98d988057005c10c802900560cec015802930a2005c002803f0ad601d402c8327136e082202cca231bb900fe015800f0df600ac014800f2bde0174062830d002e0864b0f8285021a01643a583fb0eee1a9a015c0d5005500be700887f1c0500ae00280170432003c077802b005e15ac051803f008f011c00e82b105064a14ac6928a808f4a24173829525465634948403fae06266c3629585007e4a8c1599290807f0ac41419292805f4a6400e82b105064a1c94796c5253500ae077830d017603c40159299003a0ac41419287251e055494d402b805600bc94482e70e964a8a017c01d05061d2c945402b850a147415e80a308264d6200bc0eb000a00ac0008017061a003c014848b07ee03140ee802f29b2011c03b402f8f0a20fc2a0402b802e001418680292eea122c1fb80c51066151ca6c894f2c3a12740448540802f0c342458063061a0014236953d05a2)))) (q (q (ReplayFast.packedGroup 6 0x623c4ba811a80ff01fc13d8150810f00543f240638372070c0318073013d018e0dc80628087010c0b1407b8586056a025c83b022d01160b0819480870b0c151941e8007012c001804502ae010c06381612d12014e01e80528087011403d82a3056252f40dc8073038601dc09b8121008501ee0018045293e03b49ba4053ae520652025c0450006012c13d82a32959012ea6082b3293d01160018719008a04cc129804b00f6014c035407b80f6147404380df241d021e15980df243d006e0108175038a5c2c02085ad0a3a143c51b825d0d92006c07f81b70b09012e03d8175038a1c640c4819300965c2c2d6851d0a1e006c12e407ba6ea0acc9c7406f8336014e0ba81c5036e06e425684af0d921b1c004800b09f6161412e404ba5ce0acc96d4049833606dc0dc828904c50116001804502561d2c3ed80eb284e0a54a1940458006012402280df26ea0ac49c4404580960624022404b80420edc0e286fd0e3228dc00580070502088c06380e9030a09d40e181832b622d3c25f83b503a2021c7a64049ae06483c158921b076e473c8dd8193008b0a04111404380ee027c0934033826e008a013c4fb04b9006e02080ff134e6222001c003093e006c0928027259e0b9c9c7917702ea071406980df2556487c02e82572bdd009e00d800305ce051a00dd88f03921c8c1c5958d0e32040400d817d0bb606543a5801b002209740cd858d09f5006e0b681610145000e024800301ea595406a80a92816085c025802704c201bc00d8279288e129c0218033314a07dc973921f2c6a13d44a493d512ea1c3498b92ab047e01141cf80f700f608e2013d65528161c640508297259e436498b8045073e014c47e88ff2b26131c06b85c30392176c0e196eb2d02129c973921f27ba0ec401386e30d8a08a4ac2834f0285035e0508719052253044a480d725550286b2a940b02c21c64a6882c12982143c050804501e613d403b85c9262d03ce38c85c3039219942f69317073e014c47f84c72dd620fc97396ff29bd02a606a8049000603d438c988f2b1a001cb4480a90a1e072a06ac00329260124140800329261c8c1c5928d01ae5212024c00301ea1c6402494930e46623cb78838b251a0354a4280f3023d03562b787db01aa509a024c2ff0392012410f8009000e561439986c5095a169410e40f5a2ee44cc37e813c81e706dc0c6806a814305842878164800709bc03980028093054c99c400384f60a0c00194bd00920bfc4a4851d254a032c90d4049850609ec00194bd22da1c640e481b327b209c402481ad0af6199428780f309620024003873280930bd4b2a94070512486c0e485c322da1c640b0850f0cca17ac2f68045262a0e7c02988ff098e5bac06592e3254a010408e838a800709ec38c829305220a5c05085c3038617942f384a7008a4c3c00195a52caa0124375827128020e7c02988fd11fe564c26382292dd605641a792df01ea1b62050c71905260a4405085ab29924364c6c40a1ab0e0284b1a4297836e06e40ec958701431b14050429380d606e40db82d6852305d40e2850f04ea09742ed828fab0e58d4009986e84df09ec39a8125290a09bc147806b0336184a147c735024a4da40db894901a64a32137d2cf0319094e1299493056651ea129c2e704dd0636985818d26d1008e1298022851b0acc13d94a285170ac414194b08503066c3a5427fa8560a54a1b40b981720b0c151947e84ef52e415994e684ab06b40b088f48233046412a4275835a07142d1825c84df0a54a5642679f3a02fc7d641a1acaa068208cc2b10231098e25684af0d921b1c0058585038a05d4004800709f631ac12e424f849e0b9c141936484bb19940be8021883600820dfc1bf0cc1096e6a788791aa10926028809d039e092212bc1bd039a07d402e894908ea12f415f4255a87a0acca174251a9aa0acca5541498292509400e943c84830cd41058240849f4e1c00e93668497092c9c385c526e5092e14182b326e109264108202848b07f414f424183fa343211ec1b7047a0552101c393040607f4669423fa8164aac17094dc815b07f405640918122032211ec20902c215ba11dc31b01a204b211cc36b11fa0912108c6fd042108ae2bd822a846f0b6c06440dbae42036a0c5c18b01b5023e04780da816b02d406d415f82be036a119c29901b508b618780da845756dc06d40a98152036a113c29101b5025604a80da8447088c06d406780ce036a03ec07d01b508961cb80da827704ec06d421f8492036a027c04f01b5087617c80da84275cdc06d4211855a036a106c24101b50826a9380da840b097406d418f831e036a0fcca0101b506760ce80da83ef541406d41f1ab2e036a0f4d8a901b5079686780da83c31acc06d41dfa102036a0eed66301b50766be780da83ab2bc406d41d193a6036a0e7d6bd01b50736a9680da83974f4c06d41c98d3a036a0e2c6af01b5070e31280da837318ac06d41b78c52036a0d6c67d01b5067e34f80da833715ac06d41958d72036a0bec6b701b505d635880da82db1a0406d41618cfe036a0aac6bb01b5052614182e7284504be391965507160c12093c137183d04864488c488237046c17382c329890476362965e8237525c13d9488806b536406d402581b6193c32b86b70043036c012864f006a549c315802103ae2a3c1ce80750f0a) (ReplayFast.packedGroup 6 0x623c3ed8051033601c401480c500b205bc0518046806b4d141589348805f5ecc0538285056a1b9c29f4019806a0074010801912ea066c17f824f005e092415d94d505ce5242017c01d004200640cd82ff005d00d600e8076805f00540c8802d802e052200cc019005a00a408c402d803a006403b81cf002a20cc01382490495006600e801900ed00ae00b81188033007415d8019026e5294421885d109e009ca2c94a910660fcc2a24019804201d46898019005e3752013c28b04a100860028154803b07240db81e1003a00d42568259018e015c0db854703d5007600e802730d61e140108057036e0724127802b02ce4e5c1c581ec805700ec01080db033600740db81d5046e024418d948a804f008406d819b003a06dc0138149002a086412782090c960bdc11b80912916213ca474027804206dc06e801d004e05ac26580f0804f06dc1198057045a023c0d7872d2b0a618c1fb801e804306dc010805704be04ea010c1b701b608cc3ed87cf0faa066c00e96552dda5634b78812f014608b404781af30da618c1fb82c9281202c200ec1b7035a15ec2db80570392007412187f12f9900760db80dd036e08ac09a81ad0af616dc37980570392561400e81b5002205ac030819b0c8a587416f85ea801f409c3ed97ac800b013c01381b9036e00140078077004200ac25784ad11ea001c124854d01d21f04037402b836e06e403b80510492008c04b8137005602fc0598093112222141058d06805751e4a3f884f0a9a559ca3e4021836e01dc02881b9259e076414b958712ea252414786cf0022073412484fb0116032405080bf038a05d489c825c801f00140db80150092003c01687e4801f00540db81b9038a05d4010800f06960a9c0bb4005804e06dc02881b90072005406883f70e2606940f4802b014e570c00282b70b5e003c8fd4039836e01dc0138249311e062411182f101721f6c007827e806703d40794027837206dc01981d9052e561cc47828f01761b3c00880d5038a05d40cd8026806700e40db804900ee02740378033211501260dc80150092013c31d4039836e039403687db00ee00e40c880d104be0694000800f01d900e6072806d0fb600e40079342807301b40cd81b700ee03943ed81b9007204dc029403980722214133406d80f60572029c00f2689013e0db819b009e01dc04e8053049220844128205032235440fe8cc480a7066c036809d036e01dc02781b90142014c4198191039e080c05280c9026e079c44294a1062a201c6ae40538336058405c80e903a65a243eb8052814306dc14b80a0813b06dc05d809d000220cc0c881b700ee030c011409d817606dc03b81010322027205dc1b7052e623c03f409d836e01dc410810280db06e40db819b0f0a61ac0ea96350c4601b41fb83f3034e1d1c0748105055604e4185826d0176027407a406d833603440db81b930d6188cb1a816100ee01b412480b92a260774c28848e80db06dc0dc986b0c4658d4073806c8207030c1268f528203030c0df40fd82da084a027c04f00a103d6151827b26e503ce9b782b326f903b624c92ec81ab424c1739086816b0bcc0fc40ad88de060200ec0ad22ce007489640ad85060b9c894404b8ac6012c4408cf280971e243c68cb0805700ac00a874a8057112c2458489083e11ac05683ff0a7e062437c802b02aa036c03182232daa20cc389804b017100ae056802b0e9502b624583f70621026e15b856503f632dc4038cba80bf035405685e700c6017c0bd8173013603b403a80f281375c2c1358705008204a404d80b481e70354056805f036e018c08484a700e611f40798b990e2222145e680fd17a103ce0f8861681db03cc96c82a325b902b60318633010302b403180d500be03d40d2810100ee05a40e7805105ca129c08180fd0f0a589407689c504764e7c0448080820705a40e7805105ca129c0818249048203a41e1939e820703fc9fa4101834a02b4172806301aa03d4253803d061601dcb2f83870d8a1b1c2a6879d01d2034412480ec81ff03fcc2884ae81ff6144af780c1016b25fc0c540ad80be03dc0b481a5039e014403180d5259e03d425380b50e0609640af80030fba075c07080ed054a02b205ac1cf00a2129c0b0819501fe0e1c080897f2e5257bc05a4101839e01442539851016b02d407640ff8f0a129c07e818681ef018c31940f5834618ca079c2b304f64b5a076d62b01120204075c2b326f103a614694c5054652c202fc05f036e084c06bc161062102d611d823480bf02d4106805e816b0354031816105ae12bc2568259000e28b430c86c90d8a069405a88352d8e1414075405f819e035c06a806301d2017c51686dc81d3544c30c81bd033e1fca02fc1a500c6035425381a3070e033c02f80e90d8a570485d80ea81d3033cb2f800b000e18640de819f0cca040cc3880ea80bf018c2539003273e017cb6386d10d8a4f0cb2f8665033e186206bc0d500c6129c12a803d11ea0c2c28b965f0d921b149e190bb019e03a406b9681033e57040c081a503460e1c0758367273d03ae04482ab04ed035e031965f094e06f421381bb0832416c0c0886900be06949cf808901ad03a6031965f094e06dc2ee81bd084e06ec20c903b20b60e2402f83ff273e089c06bd09d047645f206ad2cf0209034e03a81cf055502a603a80888143)) (q (ReplayFast.packedGroup 6 0x44006832d000600840d096550bce017420e801b0032026200dc003001a0014200840309fe01941234019801a00141e897350221005e010816d032a072400b400d830e00340028021002a11bc0cb81790006055200bc0030049003600f800d002a03140109346801b007c00a848b004a018c0108005001a07c403380fd089a01dcb5f848908d6005c4198019018a008c1439237107648d2006c00501ae007c00a8021000a084c03b801d003600349ab88330302008e41080c510f200640ff9236801b007c0108213003a009400a848b00c600140a083ff0f0a11acc578023022a0032011c021002a02aa00fc005003e008c0188885041e11f2011c2010c2d007e01080c5004605bc0f39244801f008402f8063001e0014035970b084a0b3a00ec001013d006e103820118ed005e1da80ad0801003e01080868007000c07b400d8136064c2ad4003800a075c000c005003e000c013800d038a05d4001801f002e06e4023800500920394ab689490ade035496790d927aa076414783cb00021b3c12e800f017a020c0f74003800a1d2c00681b9002e007401a8785003e000c0f4846f259e067426a802a800700340dc802d002e0a2400f80030072106400d81a9259e03140174039801a06e401680170512007c0018047090e0e74210801b03521aa4967802e806b1124134402f81b2032c026402d801a007c14b80050e9600ca013c74b00fd007e0028003003e005cafa401f800a1d2c006802d002e009c0dc823306a200ec3c28003000a1e8c025801f10ba51ba016c0270466000c00681b9008e00142d9854d2ace03140258351007602dc95940278466011c017802d008e005c1198003000a009a016c003018a011c4198233005e000c002802d13ba00d405b92b4805b011c119801700060014016402f827207f4302829c805b20cc3d18035003d009e41987a3006a016a00fd467108e539200bc3f7001a06e4002800304660fd40d281e9008e1e143a587a3006a009c09680a929c5000e02380510005003e0e2851104b9000e024846d001a06e402380050006003cbb68017039e0fd400e814b003d005e007846d2eda5bdc0018049002e07a400681b90f0a011c002801f03b24364ab686c50462044c054812d0aae0aaca73401f8f0a007c28e80a9005604b406f9222805703ac9c9401f8f0a039401d80e5025a52bc14a9494802f00340d292cf037211b4bb687852dee011c03b8049000a20cc00b801f0c3208bc0158001047602a4a73402b82720aacb1581fd0c09007e00681a5091611b4bb68049008e02d406981b90f0a071ca3594e7281e0994044401790661e1405e80cd04ed003e007800503ce0b4c16c88791f71003e0078049001a06e40238081002e0f243c24017801e0fd40e7800d019e01240dc8005002e112410a8384802f005c03c823b2705005e9be803b2985003e0018161009211b400681b9000a003c00f801700fa02a49c1812d2985005e00f800f001a06e40238005010207a400b938300f24df200fc00f008e00344198077000a0fdc3a5808103d2005c05d83ce802f20cc11d94c3298a2104a2e400f808e00344198077037200143c2986b07ee545404081d903d20f3c11d930d04fa5312001d6f700060014006817f0372029c00b91c9003e0e0416581f3100e071c9c1976326f9000e236800d037200142b7800308960cac14282cd03420702001c0050ade011c03b846d0f02029c015819d000603e4410800e80571e040718002804f0314926939104421cec0f1401d882a457a00bc0050add00360068049003a00ac023802d004e00bcb3b8113000a014400b93ef00710036024801d0056011c0168027005e59dc0898833001a079400b93ef0556074c03480df23f900be00e9730805700ac016c01d2ef500ae00e8049008e55b40154027803a122c024801d07ea00b200ec049008e001401783f702aa15bc0b0817d0ca6010400e80dd31461bccb1a401d8082011c017800502aa15bc51d801d044a11fc24083f507ee012428d851d09520154b7f86f300a61fd40d598970f3a10c4013804f03de02f202ac02f008e28ec02481ea8083011c0178a3b07ea0fdc028804905d2009c03a82aa805f011c0288049000a06c40d780fb09ea043406e856f0a1e1474b7f8041005e0154c46814480ab012402381af09ea043400e80dd0362015c0cf846f00a9015e0248047035e13d406e81b100ee5bfc028874d057608eca30885329a500be0b084a7005e0f3202ac041037a079419b818e80a71b5cc15404f810a0bb404a404b848a012a024c0050e95011e002823c807700ec0fe82b6807704fc40486ec8073038402a8122806b20cc025829f096614dc4128821017a076c747402f800a00bc1fb81d6805f06e409a81b08053018c012402380420014039806b02c2084c0028073013e008a012c155004300140cd8310803f007c1c0808d19d5007e1c08e5e803b106c0124019829a053c12d400f81be4862002c005003a01dc01080190336007cac58009018e077c00380c12e06153c15d800e803f00740108019311e1f6c02882bb0072007c0e78029285e042c01a4029803e073c01c82bb004200643ed87cf0faa0074028819b005200bc083401f807200740108019311e1f6c00f8070807300740108019311e1f6c0c8801700e100a600e80210032) (q (ReplayFast.packedGroup 3 0x1c00181c900c60014006802108ea07d40bc805f080204440878009808a031a003c003039200342f3842f00c6001400b80212bee001cac2958d0d8a01fcb2f80ff007a4fd2003c017000a57dc0038021312a01749fa4007800a005c0068021065a0a1400380090262254cac695f700fe58f40074009800e0034196800300c6001400b8021002257dc00d806d0012002cacf801903310046009800b0012001c006832d00c60084008959f0c76006601e86428023003419680210021004e00681710005004601f8042800f000c0e48017001a004400980070032006c057821a8037008400295f7006608440364019800e) (ReplayFast.packedGroup 2 0xe6061c00086130006001400a8007001a11b40cb4007800600549ab800700ea000c014800d04e60014194803708f9001e001801526ae00a43c2800d04e600140a080a90006005401092d101de4b82001c025000a005c010806300060724003800b2bee01b400480328017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35345 : (runProg 6 (evenMask 217) (s35345,get4 s35345 0) p35345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h60 h64 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35345 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z2949 60),Z6068,(R u1 Z5 1)⟩,⟨(R u8 Z782 8),Z4080,Z6987,(R u8 Z782 8)⟩,⟨(R (R Z1464 u84 84) u124 124),Z4974,Z7607,(R (R Z1464 u84 84) u124 124)⟩,⟨Z2242,(R (R (R Z5395 u84 84) u103 103) u126 126),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z226 65),(R u64 (R u60 Z3269 60) 64),(R Z6306 u80 80),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),(R Z4254 u84 84),Z7120,(R u29 Z1056 29)⟩,⟨Z1643,(R (R Z5078 u84 84) u100 100),Z7741,Z1643⟩,⟨(R u109 Z2359 109),(R Z5520 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3505,Z6478,(R u65 Z446 65)⟩,⟨Z1195,(R Z4515 u100 100),Z7320,Z1195⟩,⟨Z1936,(R Z5186 u127 127),Z1936,Z1936⟩,⟨(R u113 Z2553 113),(R Z5648 u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z561,Z3716,Z6668,Z561⟩,⟨Z1354,(R Z4706 u127 127),(R Z7464 u80 80),Z1354⟩,⟨(R u109 Z2121 109),(R Z5297 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2784 u126 126),(R Z5770 u100 100),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z3005 60),(R Z6112 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4126 u84 84),Z7023,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5007,Z7644,(R u93 Z1491 93)⟩,⟨(R u60 Z2262 60),(R (R (R Z5417 u84 84) u126 126) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3319,(R Z6341 u80 80),(R Z294 u72 72)⟩,⟨Z1113,(R (R Z4308 u84 84) u126 126),Z7150,Z1113⟩,⟨Z1723,(R Z5101 u127 127),Z7773,Z1723⟩,⟨(R u109 Z2421 109),(R Z5544 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z486,Z3564,Z6534,Z486⟩,⟨(R u8 Z1217 8),(R Z4553 u100 100),(R Z7400 u80 80),(R u8 Z1217 8)⟩,⟨Z1966,(R Z5212 u100 100),Z1966,Z1966⟩,⟨(R u113 Z2603 113),(R Z5678 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z594,Z3762,Z6887,Z594⟩,⟨Z1381,Z4909,Z7493,Z1381⟩,⟨Z2162,(R Z5327 u84 84),Z2162,Z2162⟩,⟨(R Z2836 u103 103),(R Z5809 u126 126),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z3056 60),Z6152,(R u65 Z70 65)⟩,⟨Z959,Z4168,(R Z7072 u80 80),Z959⟩,⟨(R u29 Z1507 29),(R Z5029 u103 103),Z7669,(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),Z5459,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3397,Z6382,(R (R Z348 u72 72) u103 103)⟩,⟨Z1139,(R Z4366 u127 127),(R Z7191 u80 80),Z1139⟩,⟨Z1811,Z5132,Z7803,Z1811⟩,⟨(R u49 Z2491 49),(R Z5575 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z508,Z3614,Z6576,Z508⟩,⟨(R u29 Z1261 29),Z4595,(R Z7423 u80 80),(R u29 Z1261 29)⟩,⟨Z1989,(R Z5237 u100 100),Z1989,Z1989⟩,⟨Z2651,(R (R Z5715 u100 100) u126 126),Z2651,Z2651⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3823,(R Z6933 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1402,Z4932,Z7520,Z1402⟩,⟨Z2188,(R Z5347 u84 84),Z2188,Z2188⟩,⟨Z2856,(R Z5841 u126 126),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z3072 60),(R Z6234 u80 80),(R u65 Z129 65)⟩,⟨(R u4 Z995 4),Z4207,Z7092,(R u4 Z995 4)⟩,⟨(R u29 Z1565 29),(R Z5052 u126 126),Z7712,(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),(R Z5480 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3458,Z6436,(R u8 (R u4 Z365 4) 8)⟩,⟨Z1167,(R Z4431 u100 100),Z7269,Z1167⟩,⟨(R u4 Z1831 4),(R (R Z5156 u100 100) u127 127),Z7835,(R u4 Z1831 4)⟩,⟨(R u113 Z2521 113),(R (R Z5609 u100 100) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z542,Z3672,Z6616,Z542⟩,⟨Z1329,Z4659,(R Z7444 u80 80),Z1329⟩,⟨(R u8 Z2045 8),(R Z5268 u100 100),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2749,(R Z5742 u127 127),Z2749,Z2749⟩⟩,⟨⟨Z729,Z3883,Z6956,Z729⟩,⟨(R u60 Z1423 60),Z4952,Z7555,(R u60 Z1423 60)⟩,⟨Z2221,(R (R Z5373 u84 84) u100 100),Z2221,Z2221⟩,⟨Z2889,Z5942,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z2959 60),Z6076,(R u65 Z20 65)⟩,⟨Z790,Z4087,Z6995,Z790⟩,⟨(R u29 Z1470 29),Z4980,Z7614,(R u29 Z1470 29)⟩,⟨Z2246,(R Z5399 u84 84),Z2246,Z2246⟩⟩,⟨⟨Z244,(R u64 Z3273 64),(R Z6312 u80 80),Z244⟩,⟨(R u93 Z1077 93),(R Z4262 u84 84),Z7130,(R u93 Z1077 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5082 u84 84),Z7746,(R (R Z1656 u80 80) u128 128)⟩,⟨Z2382,Z5526,Z2382,Z2382⟩⟩,⟨⟨Z459,Z3528,Z6486,Z459⟩,⟨Z1199,(R Z4523 u103 103),Z7341,Z1199⟩,⟨Z1945,(R Z5193 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2557 113),(R Z5655 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z565,Z3722,Z6680,Z565⟩,⟨Z1358,(R Z4715 u126 126),(R Z7469 u80 80),Z1358⟩,⟨Z2144,(R Z5306 u127 127),Z2144,Z2144⟩,⟨Z2795,(R (R Z5777 u100 100) u126 126),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3015,Z6120,(R u4 (R u1 Z37 1) 4)⟩,⟨Z907,Z4134,Z7029,Z907⟩,⟨(R u93 Z1495 93),(R Z5012 u100 100),Z7649,(R u93 Z1495 93)⟩,⟨Z2275,(R Z5423 u103 103),Z2275,Z2275⟩⟩,⟨⟨Z298,Z3333,Z6350,Z298⟩,⟨Z1119,Z4318,Z7155,Z1119⟩,⟨Z1755,Z5109,Z7779,Z1755⟩,⟨(R u64 Z2454 64),(R (R Z5550 u100 100) u127 127),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z492,Z3572,Z6542,Z492⟩,⟨Z1223,(R (R Z4560 u100 100) u103 103),(R Z7406 u80 80),Z1223⟩,⟨Z1971,(R Z5220 u126 126),Z1971,Z1971⟩,⟨(R u113 Z2613 113),(R (R Z5686 u103 103) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3769,Z6892,(R (R Z612 u68 68) u80 80)⟩,⟨Z1385,(R Z4913 u103 103),Z7498,Z1385⟩,⟨Z2173,(R Z5331 u84 84),Z2173,Z2173⟩,⟨Z2840,(R (R Z5816 u126 126) u127 127),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u60 Z3060 60),Z6160,(R u4 (R u1 Z90 1) 4)⟩,⟨Z980,(R Z4183 u126 126),(R Z7076 u80 80),Z980⟩,⟨(R u93 Z1527 93),(R (R Z5034 u103 103) u126 126),Z7676,(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),(R Z5464 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3417,Z6404,(R Z352 u103 103)⟩,⟨Z1144,(R Z4384 u100 100),(R Z7200 u80 80),Z1144⟩,⟨(R Z1815 u100 100),(R Z5140 u103 103),Z7809,(R Z1815 u100 100)⟩,⟨(R u113 Z2508 113),(R Z5582 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z512,Z3633,Z6584,Z512⟩,⟨(R u93 Z1292 93),(R Z4616 u126 126),(R Z7427 u80 80),(R u93 Z1292 93)⟩,⟨Z1999,(R Z5246 u127 127),Z1999,Z1999⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z5724 u127 127),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z693,Z3841,(R Z6938 u80 80),Z693⟩,⟨Z1409,(R Z4937 u84 84),Z7535,Z1409⟩,⟨Z2199,(R (R Z5353 u84 84) u100 100),Z2199,Z2199⟩,⟨Z2867,(R (R Z5852 u126 126) u127 127),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),(R u45 (R u29 Z3124 29) 45),Z6272,(R u8 (R u4 Z147 4) 8)⟩,⟨(R u4 Z1001 4),Z4219,Z7100,(R u4 Z1001 4)⟩,⟨(R u29 Z1569 29),Z5058,Z7720,(R u29 Z1569 29)⟩,⟨(R u45 Z2330 45),Z5489,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3464,Z6452,(R u8 Z369 8)⟩,⟨Z1173,Z4454,Z7285,Z1173⟩,⟨(R u4 Z1836 4),Z5161,Z7844,(R u4 Z1836 4)⟩,⟨(R u49 Z2525 49),(R Z5613 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z546,Z3679,Z6632,Z546⟩,⟨Z1336,(R Z4671 u127 127),(R Z7448 u80 80),Z1336⟩,⟨(R u8 Z2050 8),(R (R Z5276 u100 100) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2756,(R Z5749 u127 127),Z2756,Z2756⟩⟩,⟨⟨Z748,Z3946,Z6965,Z748⟩,⟨(R u60 Z1429 60),(R Z4958 u103 103),Z7569,(R u60 Z1429 60)⟩,⟨Z2225,(R (R Z5377 u84 84) u100 100),Z2225,Z2225⟩,⟨Z2893,Z6036,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2993 u124 124) u126 126),Z6088,(R u65 Z24 65)⟩,⟨(R u8 Z795 8),(R Z4115 u126 126),Z7009,(R u8 Z795 8)⟩,⟨(R u29 Z1483 29),(R Z4990 u127 127),Z7625,(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),(R Z5404 u84 84),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u8 Z263 8),(R u64 (R u60 Z3277 60) 64),(R Z6320 u80 80),(R u8 Z263 8)⟩,⟨Z1095,(R (R Z4274 u84 84) u100 100),Z7138,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5087 u84 84) u127 127),Z7752,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),(R Z5534 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z475,Z3536,Z6504,Z475⟩,⟨Z1203,Z4532,Z7373,Z1203⟩,⟨Z1953,(R Z5199 u84 84),Z1953,Z1953⟩,⟨(R u49 Z2578 49),(R Z5662 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u4 Z574 4),Z3735,Z6684,(R u4 Z574 4)⟩,⟨Z1365,(R (R Z4730 u126 126) u127 127),(R Z7475 u80 80),Z1365⟩,⟨Z2151,(R Z5313 u84 84),Z2151,Z2151⟩,⟨Z2803,(R (R Z5782 u100 100) u127 127),Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3047 u124 124) u127 127),Z6134,(R u1 Z42 1)⟩,⟨(R Z931 u84 84),Z4148,Z7060,(R Z931 u84 84)⟩,⟨(R u93 Z1499 93),(R Z5016 u100 100),Z7654,(R u93 Z1499 93)⟩,⟨(R Z2291 u124 124),(R Z5430 u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z3351,Z6358,(R u8 Z308 8)⟩,⟨Z1125,(R Z4332 u100 100),Z7165,Z1125⟩,⟨(R Z1761 u100 100),(R Z5114 u127 127),Z7785,(R Z1761 u100 100)⟩,⟨Z2472,(R Z5561 u103 103),Z2472,Z2472⟩⟩,⟨⟨Z499,Z3578,Z6550,Z499⟩,⟨Z1242,(R Z4576 u100 100),(R Z7411 u80 80),Z1242⟩,⟨Z1975,Z5226,Z1975,Z1975⟩,⟨(R u113 Z2617 113),Z5694,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z3794,Z6896,(R (R Z617 u68 68) u80 80)⟩,⟨Z1390,(R Z4920 u127 127),Z7504,Z1390⟩,⟨Z2179,(R Z5335 u84 84),Z2179,Z2179⟩,⟨Z2844,(R (R Z5826 u103 103) u126 126),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 (R u60 Z3064 60) 64),Z6186,(R u1 Z101 1)⟩,⟨(R Z985 u84 84),(R Z4188 u127 127),(R Z7080 u80 80),(R Z985 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5040 u126 126),Z7685,(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),(R Z5468 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3433,Z6416,(R u8 Z357 8)⟩,⟨Z1148,Z4406,Z7235,Z1148⟩,⟨Z1821,(R Z5146 u126 126),Z7818,Z1821⟩,⟨(R u113 Z2512 113),Z5593,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z528,Z3641,Z6592,Z528⟩,⟨Z1309,(R Z4630 u103 103),(R Z7432 u80 80),Z1309⟩,⟨Z2031,(R Z5257 u127 127),Z2031,Z2031⟩,⟨(R u49 Z2688 49),(R (R Z5730 u103 103) u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z714,Z3868,(R Z6943 u80 80),Z714⟩,⟨Z1413,(R Z4941 u84 84),Z7542,Z1413⟩,⟨Z2210,(R (R Z5363 u84 84) u100 100),Z2210,Z2210⟩,⟨Z2873,(R Z5859 u127 127),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R u64 Z3169 64),(R Z6294 u80 80),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u4 Z1005 4),Z4231,Z7107,(R u4 Z1005 4)⟩,⟨(R u93 Z1590 93),Z5066,Z7728,(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R Z5498 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z373 8),Z3489,Z6460,(R u8 Z373 8)⟩,⟨Z1179,(R Z4474 u100 100),(R Z7298 u80 80),Z1179⟩,⟨(R u45 Z1873 45),(R (R Z5170 u103 103) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2529 49),(R Z5627 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z551,Z3684,Z6644,Z551⟩,⟨Z1345,(R Z4688 u126 126),(R Z7454 u80 80),Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5285 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2770,(R Z5756 u100 100),Z2770,Z2770⟩⟩,⟨⟨(R Z771 u80 80),Z4054,Z6973,(R Z771 u80 80)⟩,⟨Z1440,(R Z4964 u126 126),Z7575,Z1440⟩,⟨Z2232,(R (R Z5382 u84 84) u103 103),Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6046,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2997 u126 126),Z6096,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4120 u127 127),Z7014,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5000 u126 126),Z7637,(R u93 Z1487 93)⟩,⟨Z2255,(R (R Z5410 u84 84) u126 126),Z2255,Z2255⟩⟩,⟨⟨Z290,(R u64 (R u60 Z3281 60) 64),(R Z6332 u80 80),Z290⟩,⟨Z1106,(R Z4280 u84 84),Z7145,Z1106⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5096,Z7761,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2397 45),(R Z5540 u126 126),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z481,Z3542,Z6516,Z481⟩,⟨(R u8 Z1209 8),(R Z4548 u126 126),Z7390,(R u8 Z1209 8)⟩,⟨Z1961,(R Z5204 u84 84),Z1961,Z1961⟩,⟨(R u49 Z2589 49),(R (R Z5670 u100 100) u126 126),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u4 Z582 4),Z3741,Z6702,(R u4 Z582 4)⟩,⟨Z1374,(R Z4905 u84 84),(R Z7484 u80 80),Z1374⟩,⟨Z2157,(R Z5318 u84 84),Z2157,Z2157⟩,⟨Z2817,(R Z5791 u103 103),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3051 u127 127),Z6142,(R u65 Z66 65)⟩,⟨Z936,Z4155,(R Z7068 u80 80),Z936⟩,⟨(R u29 Z1503 29),(R Z5021 u103 103),Z7662,(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),Z5449,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z320,Z3363,Z6370,Z320⟩,⟨Z1134,Z4354,Z7177,Z1134⟩,⟨Z1770,Z5122,Z7794,Z1770⟩,⟨(R (R Z2485 u80 80) u128 128),Z5567,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z503,Z3594,Z6562,Z503⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4587 u100 100) u127 127),(R Z7416 u80 80),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1982,Z5230,Z1982,Z1982⟩,⟨(R u60 Z2645 60),(R Z5703 u126 126),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3813,Z6911,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1394,Z4926,Z7510,Z1394⟩,⟨Z2184,(R Z5341 u84 84),Z2184,Z2184⟩,⟨(R u64 Z2851 64),(R (R Z5833 u103 103) u126 126),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z3068 60),Z6212,(R u65 Z125 65)⟩,⟨Z991,Z4200,Z7086,Z991⟩,⟨(R u29 Z1555 29),(R Z5046 u127 127),Z7698,(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z5474,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z361 8),Z3452,Z6426,(R u8 Z361 8)⟩,⟨Z1158,(R Z4418 u127 127),Z7259,Z1158⟩,⟨Z1826,(R Z5150 u100 100),Z7825,Z1826⟩,⟨(R u113 Z2516 113),Z5603,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z536,Z3649,Z6608,Z536⟩,⟨Z1322,(R (R Z4643 u103 103) u126 126),(R Z7438 u80 80),Z1322⟩,⟨(R u8 Z2037 8),Z5263,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2720 113),Z5734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3879,Z6951,(R Z720 u80 80)⟩,⟨Z1419,(R Z4947 u84 84),Z7547,Z1419⟩,⟨Z2215,(R Z5368 u84 84),Z2215,Z2215⟩,⟨Z2882,(R (R Z5868 u126 126) u127 127),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z194,(R u64 (R u60 Z3265 60) 64),(R Z6301 u80 80),Z194⟩,⟨(R u4 Z1009 4),(R Z4248 u126 126),Z7111,(R u4 Z1009 4)⟩,⟨(R u64 Z1624 64),(R Z5073 u84 84),Z7735,(R u64 Z1624 64)⟩,⟨(R u45 Z2338 45),(R (R Z5508 u126 126) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z429,Z3496,Z6470,Z429⟩,⟨Z1183,(R Z4506 u126 126),(R Z7304 u80 80),Z1183⟩,⟨(R u109 Z1906 109),Z5179,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2549 113),(R Z5637 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z557,Z3708,Z6658,Z557⟩,⟨Z1349,(R Z4701 u126 126),(R Z7458 u80 80),Z1349⟩,⟨(R u45 Z2090 45),(R (R Z5290 u103 103) u126 126),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2779,(R (R Z5764 u100 100) u103 103),Z2779,Z2779⟩⟩,⟨⟨Z776,Z4062,Z6977,Z776⟩,⟨(R Z1460 u84 84),(R Z4969 u100 100),Z7586,(R Z1460 u84 84)⟩,⟨Z2238,(R (R Z5389 u84 84) u127 127),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6058,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z2950 60),Z6070,(R u1 Z15 1)⟩,⟨(R u8 Z785 8),(R Z4083 u100 100),Z6989,(R u8 Z785 8)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4975,Z7608,(R (R Z1465 u84 84) u124 124)⟩,⟨Z2243,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u60 Z3270 60) 64),(R Z6307 u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),(R Z4256 u84 84),Z7125,(R u29 Z1057 29)⟩,⟨(R Z1653 u80 80),(R Z5079 u84 84),Z7742,(R Z1653 u80 80)⟩,⟨(R u109 Z2360 109),Z5521,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3506,Z6480,(R u65 Z447 65)⟩,⟨Z1196,(R Z4516 u100 100),Z7330,Z1196⟩,⟨Z1937,(R Z5188 u126 126),Z1937,Z1937⟩,⟨(R u113 Z2554 113),(R Z5649 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z562,Z3718,Z6674,Z562⟩,⟨Z1355,(R Z4707 u127 127),(R Z7465 u80 80),Z1355⟩,⟨(R u109 Z2122 109),(R Z5301 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2785 u126 126),(R (R Z5772 u100 100) u126 126),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3006 60),Z6114,(R u65 Z34 65)⟩,⟨Z883,(R Z4128 u84 84),Z7024,Z883⟩,⟨(R u93 Z1492 93),Z5008,Z7645,(R u93 Z1492 93)⟩,⟨Z2264,Z5420,Z2264,Z2264⟩⟩,⟨⟨(R Z295 u72 72),Z3320,(R Z6342 u80 80),(R Z295 u72 72)⟩,⟨Z1114,(R (R Z4310 u84 84) u127 127),Z7152,Z1114⟩,⟨Z1729,Z5102,Z7774,Z1729⟩,⟨Z2435,(R Z5545 u100 100),Z2435,Z2435⟩⟩,⟨⟨Z488,Z3566,Z6536,Z488⟩,⟨(R u8 Z1218 8),(R Z4555 u100 100),(R Z7403 u80 80),(R u8 Z1218 8)⟩,⟨Z1967,Z5213,Z1967,Z1967⟩,⟨(R u113 Z2604 113),(R Z5681 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z595,Z3763,Z6888,Z595⟩,⟨Z1382,Z4910,Z7494,Z1382⟩,⟨Z2164,(R Z5328 u84 84),Z2164,Z2164⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z5810 u127 127),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3057 60) 64),Z6153,(R u65 Z71 65)⟩,⟨Z960,Z4170,(R Z7073 u80 80),Z960⟩,⟨(R u29 Z1508 29),(R Z5030 u103 103),Z7670,(R u29 Z1508 29)⟩,⟨(R u45 Z2304 45),Z5460,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3410,Z6386,(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,Z4370,(R Z7195 u80 80),Z1140⟩,⟨(R (R Z1812 u100 100) u103 103),Z5133,Z7805,(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2505 49),(R Z5576 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z509,Z3615,Z6578,Z509⟩,⟨(R u29 Z1267 29),Z4596,(R Z7424 u80 80),(R u29 Z1267 29)⟩,⟨Z1994,Z5240,Z1994,Z1994⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z5716 u100 100) u127 127),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z671,Z3824,(R Z6934 u80 80),Z671⟩,⟨Z1406,Z4933,Z7523,Z1406⟩,⟨Z2189,(R (R Z5350 u84 84) u126 126),Z2189,Z2189⟩,⟨(R u64 Z2857 64),(R Z5845 u126 126),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3105,Z6238,(R u65 Z130 65)⟩,⟨Z996,Z4211,Z7093,Z996⟩,⟨(R u29 Z1566 29),(R Z5053 u127 127),Z7715,(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),(R Z5483 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3460,Z6440,(R u8 (R u4 Z366 4) 8)⟩,⟨Z1169,Z4434,Z7273,Z1169⟩,⟨Z1832,Z5158,Z7837,Z1832⟩,⟨Z2522,(R Z5610 u100 100),Z2522,Z2522⟩⟩,⟨⟨Z543,Z3674,Z6620,Z543⟩,⟨Z1330,(R Z4666 u126 126),(R Z7445 u80 80),Z1330⟩,⟨(R u8 Z2046 8),(R (R Z5269 u100 100) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2750,(R Z5745 u126 126),Z2750,Z2750⟩⟩,⟨⟨Z745,Z3884,Z6959,Z745⟩,⟨(R u60 Z1426 60),Z4953,Z7559,(R u60 Z1426 60)⟩,⟨Z2222,(R (R (R Z5374 u84 84) u100 100) u103 103),Z2222,Z2222⟩,⟨(R Z2890 u128 128),Z6030,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z2961 60),Z6080,(R u65 Z21 65)⟩,⟨(R u8 Z791 8),(R Z4091 u103 103),Z6999,(R u8 Z791 8)⟩,⟨(R u29 Z1473 29),(R Z4981 u100 100),Z7618,(R u29 Z1473 29)⟩,⟨Z2247,(R (R Z5401 u84 84) u126 126),Z2247,Z2247⟩⟩,⟨⟨Z247,(R u64 Z3274 64),(R Z6314 u80 80),Z247⟩,⟨(R u93 Z1082 93),(R Z4266 u84 84),Z7131,(R u93 Z1082 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5083 u84 84),Z7748,(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z5527,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z465,Z3530,Z6488,Z465⟩,⟨Z1200,Z4527,Z7357,Z1200⟩,⟨Z1946,(R Z5194 u84 84),Z1946,Z1946⟩,⟨(R u113 Z2558 113),Z5656,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u4 Z567 4),Z3724,Z6681,(R u4 Z567 4)⟩,⟨Z1359,(R Z4716 u126 126),(R Z7471 u80 80),Z1359⟩,⟨Z2145,(R Z5308 u126 126),Z2145,Z2145⟩,⟨Z2796,(R (R Z5778 u100 100) u127 127),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3018,Z6122,(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,Z4138,Z7034,Z926⟩,⟨(R u93 Z1496 93),(R (R Z5013 u100 100) u103 103),Z7650,(R u93 Z1496 93)⟩,⟨Z2281,Z5426,Z2281,Z2281⟩⟩,⟨⟨(R Z299 u72 72),Z3335,Z6352,(R Z299 u72 72)⟩,⟨Z1121,Z4322,Z7158,Z1121⟩,⟨Z1756,Z5110,Z7780,Z1756⟩,⟨(R u64 Z2455 64),Z5552,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z496,Z3574,Z6544,Z496⟩,⟨Z1229,(R Z4563 u100 100),(R Z7407 u80 80),Z1229⟩,⟨Z1972,(R Z5221 u127 127),Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z5688,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3773,Z6893,(R (R Z613 u68 68) u80 80)⟩,⟨Z1386,Z4916,Z7499,Z1386⟩,⟨Z2176,(R (R Z5332 u84 84) u103 103),Z2176,Z2176⟩,⟨Z2841,(R (R Z5821 u103 103) u126 126),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u60 Z3061 60),(R Z6174 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z982,(R Z4184 u126 126),(R Z7077 u80 80),Z982⟩,⟨(R u93 Z1528 93),(R (R Z5035 u103 103) u127 127),Z7679,(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3422,Z6408,(R u8 (R u4 Z354 4) 8)⟩,⟨Z1145,(R Z4390 u103 103),Z7202,Z1145⟩,⟨(R Z1817 u103 103),Z5141,Z7810,(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),(R Z5583 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z518,Z3635,Z6586,Z518⟩,⟨(R u93 Z1293 93),(R Z4619 u127 127),(R Z7428 u80 80),(R u93 Z1293 93)⟩,⟨Z2001,Z5252,Z2001,Z2001⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z5725 u103 103),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z694,Z3854,(R Z6939 u80 80),Z694⟩,⟨Z1410,(R Z4938 u84 84),Z7539,Z1410⟩,⟨Z2205,(R Z5357 u84 84),Z2205,Z2205⟩,⟨Z2869,(R Z5855 u126 126),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),(R u45 (R u29 Z3125 29) 45),Z6274,(R u8 (R u4 Z148 4) 8)⟩,⟨Z1002,(R Z4222 u103 103),Z7101,Z1002⟩,⟨(R u93 Z1580 93),Z5062,Z7721,(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),(R Z5492 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3465,Z6454,(R u8 (R u4 Z370 4) 8)⟩,⟨Z1175,(R Z4462 u126 126),(R Z7294 u80 80),Z1175⟩,⟨(R u4 Z1837 4),(R Z5163 u126 126),Z7846,(R u4 Z1837 4)⟩,⟨(R u49 Z2526 49),(R (R Z5615 u100 100) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z547,Z3680,Z6634,Z547⟩,⟨Z1337,(R Z4672 u127 127),(R Z7450 u80 80),Z1337⟩,⟨Z2070,Z5280,Z2070,Z2070⟩,⟨Z2757,(R (R Z5752 u126 126) u127 127),Z2757,Z2757⟩⟩,⟨⟨Z750,Z4050,Z6966,Z750⟩,⟨(R u60 Z1431 60),Z4959,Z7570,(R u60 Z1431 60)⟩,⟨Z2229,(R (R Z5378 u84 84) u100 100),Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z6040,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2994 u124 124) u126 126),Z6090,(R u65 Z25 65)⟩,⟨(R u8 Z797 8),(R Z4116 u126 126),Z7010,(R u8 Z797 8)⟩,⟨(R u93 Z1484 93),Z4991,Z7630,(R u93 Z1484 93)⟩,⟨Z2251,(R (R Z5406 u84 84) u126 126),Z2251,Z2251⟩⟩,⟨⟨Z267,(R u64 Z3278 64),(R Z6326 u80 80),Z267⟩,⟨Z1096,(R (R Z4275 u84 84) u100 100),Z7139,Z1096⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5088,Z7754,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z5535,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z476,Z3538,Z6508,Z476⟩,⟨(R u8 Z1204 8),Z4535,Z7375,(R u8 Z1204 8)⟩,⟨Z1954,(R (R Z5200 u84 84) u103 103),Z1954,Z1954⟩,⟨(R u49 Z2579 49),(R (R Z5664 u100 100) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u4 Z576 4),Z3737,Z6692,(R u4 Z576 4)⟩,⟨Z1368,(R (R Z4731 u126 126) u127 127),(R Z7476 u80 80),Z1368⟩,⟨Z2154,(R Z5315 u84 84),Z2154,Z2154⟩,⟨Z2805,(R (R Z5784 u100 100) u126 126),Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3048 u124 124) u127 127),Z6136,(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R Z4151 u100 100),Z7064,(R Z932 u84 84)⟩,⟨Z1500,(R Z5017 u100 100),Z7655,Z1500⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5433 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3352,Z6362,(R u8 Z309 8)⟩,⟨Z1128,Z4336,Z7167,Z1128⟩,⟨(R Z1762 u100 100),(R Z5117 u100 100),Z7787,(R Z1762 u100 100)⟩,⟨(R Z2482 u128 128),(R Z5562 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z500,Z3589,Z6552,Z500⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4583 u100 100) u126 126),(R Z7412 u80 80),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1976,(R Z5227 u103 103),Z1976,Z1976⟩,⟨Z2626,(R Z5696 u126 126),Z2626,Z2626⟩⟩,⟨⟨Z618,Z3795,Z6897,Z618⟩,⟨Z1391,(R Z4921 u84 84),Z7505,Z1391⟩,⟨Z2180,(R Z5336 u84 84),Z2180,Z2180⟩,⟨(R u64 Z2845 64),(R (R Z5827 u103 103) u127 127),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3065 60) 64),Z6192,(R u1 Z102 1)⟩,⟨(R Z986 u84 84),(R Z4190 u84 84),Z7082,(R Z986 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5041 u127 127),Z7688,(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),(R Z5469 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3434,Z6418,(R u8 (R u4 Z358 4) 8)⟩,⟨Z1149,Z4408,Z7241,Z1149⟩,⟨(R u4 Z1822 4),(R Z5147 u127 127),Z7820,(R u4 Z1822 4)⟩,⟨(R u113 Z2513 113),(R Z5596 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z531,Z3642,Z6596,Z531⟩,⟨Z1315,(R Z4635 u103 103),(R Z7435 u80 80),Z1315⟩,⟨Z2033,Z5259,Z2033,Z2033⟩,⟨(R u113 Z2708 113),(R (R Z5731 u103 103) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z715,Z3875,(R Z6944 u80 80),Z715⟩,⟨Z1415,(R (R Z4942 u84 84) u100 100),Z7543,Z1415⟩,⟨Z2211,(R Z5364 u84 84),Z2211,Z2211⟩,⟨Z2876,(R (R Z5862 u126 126) u127 127),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3183,(R Z6296 u80 80),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u4 Z1006 4),Z4240,Z7108,(R u4 Z1006 4)⟩,⟨(R u93 Z1591 93),Z5068,Z7730,(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),(R Z5501 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z377 8),Z3491,Z6462,(R u8 Z377 8)⟩,⟨Z1180,(R Z4475 u100 100),(R Z7299 u80 80),Z1180⟩,⟨(R u45 Z1885 45),(R (R Z5171 u103 103) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2530 49),Z5632,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z554,Z3686,Z6648,Z554⟩,⟨Z1346,(R Z4690 u127 127),(R Z7455 u80 80),Z1346⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5286 u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2772,(R Z5757 u100 100),Z2772,Z2772⟩⟩,⟨⟨(R Z772 u80 80),Z4055,Z6974,(R Z772 u80 80)⟩,⟨Z1442,(R Z4965 u127 127),Z7576,Z1442⟩,⟨Z2235,(R Z5383 u84 84),Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6052,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2998 u124 124) u126 126),Z6102,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4122,Z7017,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5001 u127 127),Z7640,(R u93 Z1488 93)⟩,⟨(R u60 Z2256 60),(R (R Z5411 u84 84) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z291,(R u64 (R u60 Z3282 60) 64),(R Z6334 u80 80),Z291⟩,⟨Z1107,(R Z4294 u84 84),Z7146,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5097,Z7769,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),(R Z5541 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z482,Z3543,Z6520,Z482⟩,⟨(R u8 Z1211 8),(R Z4550 u127 127),Z7395,(R u8 Z1211 8)⟩,⟨Z1962,(R (R Z5206 u84 84) u126 126),Z1962,Z1962⟩,⟨(R u49 Z2590 49),(R (R Z5671 u100 100) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u4 Z583 4),Z3756,Z6703,(R u4 Z583 4)⟩,⟨Z1376,Z4906,(R Z7486 u80 80),Z1376⟩,⟨Z2158,(R (R Z5319 u84 84) u103 103),Z2158,Z2158⟩,⟨Z2820,(R Z5792 u103 103),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3053 60) 64),Z6146,(R u65 Z67 65)⟩,⟨Z941,Z4156,(R Z7069 u80 80),Z941⟩,⟨(R u29 Z1504 29),Z5025,Z7665,(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),(R Z5452 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z340,Z3366,Z6372,Z340⟩,⟨Z1135,(R Z4362 u126 126),Z7183,Z1135⟩,⟨Z1787,(R Z5125 u126 126),Z7797,Z1787⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5570 u126 126),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z504,Z3595,Z6564,Z504⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4588 u100 100) u127 127),(R Z7417 u80 80),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1983,Z5231,Z1983,Z1983⟩,⟨(R u60 Z2646 60),(R Z5704 u127 127),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3816,Z6912,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1395,(R Z4927 u100 100),Z7514,Z1395⟩,⟨Z2185,(R (R Z5342 u84 84) u100 100),Z2185,Z2185⟩,⟨Z2852,(R (R Z5834 u103 103) u127 127),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u60 Z3069 60) 64),Z6214,(R u65 Z126 65)⟩,⟨(R u4 Z992 4),Z4202,Z7087,(R u4 Z992 4)⟩,⟨(R u29 Z1556 29),Z5047,Z7703,(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z5475,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z362 8),Z3454,Z6428,(R u8 Z362 8)⟩,⟨Z1161,(R Z4420 u127 127),Z7260,Z1161⟩,⟨(R u4 Z1827 4),(R Z5151 u100 100),Z7830,(R u4 Z1827 4)⟩,⟨(R u113 Z2517 113),(R Z5606 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z537,Z3651,Z6610,Z537⟩,⟨Z1323,(R (R Z4644 u103 103) u126 126),(R Z7439 u80 80),Z1323⟩,⟨(R u8 Z2039 8),Z5264,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2734,(R Z5736 u126 126),Z2734,Z2734⟩⟩,⟨⟨(R Z721 u80 80),Z3880,Z6952,(R Z721 u80 80)⟩,⟨(R u60 Z1420 60),(R Z4948 u84 84),Z7549,(R u60 Z1420 60)⟩,⟨Z2217,(R Z5369 u84 84),Z2217,Z2217⟩,⟨Z2885,(R (R Z5871 u126 126) u127 127),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u64 Z3266 64),(R Z6302 u80 80),(R u1 Z195 1)⟩,⟨Z1011,(R Z4250 u127 127),Z7112,Z1011⟩,⟨(R u64 Z1625 64),(R Z5074 u84 84),Z7736,(R u64 Z1625 64)⟩,⟨(R u45 Z2339 45),(R Z5511 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3498,Z6472,(R u65 Z434 65)⟩,⟨Z1184,(R Z4510 u127 127),(R Z7305 u80 80),Z1184⟩,⟨(R Z1920 u103 103),(R Z5181 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5641 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z558,Z3710,Z6660,Z558⟩,⟨Z1350,(R Z4702 u126 126),(R Z7459 u80 80),Z1350⟩,⟨(R u109 Z2110 109),(R (R Z5291 u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2781 u126 126),(R (R (R Z5766 u100 100) u103 103) u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z778,Z4066,Z6979,Z778⟩,⟨(R (R Z1461 u84 84) u124 124),Z4970,Z7589,(R (R Z1461 u84 84) u124 124)⟩,⟨Z2239,(R (R Z5391 u84 84) u103 103),Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6060,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2953,Z6072,(R u1 Z18 1)⟩,⟨(R u8 Z786 8),(R Z4084 u100 100),Z6992,(R u8 Z786 8)⟩,⟨(R u29 Z1468 29),(R Z4977 u126 126),Z7612,(R u29 Z1468 29)⟩,⟨Z2244,(R Z5397 u84 84),Z2244,Z2244⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u60 Z3271 60) 64),(R Z6308 u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z4258 u84 84),Z7128,(R u93 Z1070 93)⟩,⟨(R Z1654 u128 128),(R (R Z5080 u84 84) u103 103),Z7743,(R Z1654 u128 128)⟩,⟨(R u109 Z2362 109),(R Z5522 u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3512,Z6482,(R u65 Z452 65)⟩,⟨Z1197,Z4519,Z7332,Z1197⟩,⟨Z1940,(R Z5189 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2555 113),(R (R Z5652 u126 126) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z563,Z3719,Z6676,Z563⟩,⟨Z1356,(R Z4708 u127 127),(R Z7466 u80 80),Z1356⟩,⟨Z2133,(R Z5302 u127 127),Z2133,Z2133⟩,⟨(R Z2786 u126 126),(R (R Z5773 u100 100) u127 127),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3009 60),Z6115,Z35⟩,⟨Z894,Z4130,Z7027,Z894⟩,⟨(R u93 Z1493 93),(R Z5010 u126 126),Z7646,(R u93 Z1493 93)⟩,⟨Z2269,(R Z5421 u100 100),Z2269,Z2269⟩⟩,⟨⟨(R Z296 u72 72),Z3327,(R Z6343 u80 80),(R Z296 u72 72)⟩,⟨Z1116,(R (R Z4312 u84 84) u127 127),Z7153,Z1116⟩,⟨Z1735,(R Z5105 u100 100),Z7776,Z1735⟩,⟨(R u64 Z2449 64),(R Z5547 u100 100),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z489,Z3569,Z6538,Z489⟩,⟨(R u8 Z1220 8),(R Z4556 u100 100),(R Z7404 u80 80),(R u8 Z1220 8)⟩,⟨Z1968,Z5217,Z1968,Z1968⟩,⟨(R u113 Z2605 113),(R Z5682 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z601,Z3765,Z6889,Z601⟩,⟨Z1383,(R Z4911 u100 100),Z7495,Z1383⟩,⟨Z2170,(R Z5329 u84 84),Z2170,Z2170⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z5812 u126 126),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3058 60) 64),Z6154,Z88⟩,⟨Z962,Z4175,(R Z7074 u80 80),Z962⟩,⟨(R u29 Z1509 29),(R Z5031 u103 103),Z7671,(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),(R Z5462 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3413,Z6394,(R (R Z350 u72 72) u103 103)⟩,⟨Z1142,Z4374,(R Z7197 u80 80),Z1142⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5137 u127 127),Z7806,(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2506 113),(R Z5579 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z510,Z3620,Z6580,Z510⟩,⟨(R u93 Z1281 93),Z4608,(R Z7425 u80 80),(R u93 Z1281 93)⟩,⟨Z1996,Z5242,Z1996,Z1996⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5717 u103 103),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z682,Z3830,(R Z6935 u80 80),Z682⟩,⟨Z1407,(R Z4935 u126 126),Z7526,Z1407⟩,⟨Z2197,(R (R Z5351 u84 84) u127 127),Z2197,Z2197⟩,⟨(R u64 Z2858 64),(R Z5848 u126 126),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u45 (R u29 Z3115 29) 45),Z6248,(R Z139 u68 68)⟩,⟨(R u4 Z997 4),(R Z4215 u100 100),Z7095,(R u4 Z997 4)⟩,⟨(R u29 Z1567 29),(R (R Z5056 u126 126) u127 127),Z7718,(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),(R Z5484 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z367 8),Z3462,Z6444,(R u8 Z367 8)⟩,⟨Z1170,Z4442,Z7275,Z1170⟩,⟨(R u4 Z1833 4),Z5159,Z7838,(R u4 Z1833 4)⟩,⟨(R u49 Z2523 49),(R Z5611 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z544,Z3675,Z6624,Z544⟩,⟨Z1333,(R Z4667 u126 126),(R Z7446 u80 80),Z1333⟩,⟨(R u8 Z2048 8),(R Z5273 u100 100),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2754,(R Z5746 u127 127),Z2754,Z2754⟩⟩,⟨⟨Z746,Z3885,Z6961,Z746⟩,⟨Z1427,Z4954,Z7564,Z1427⟩,⟨Z2223,(R (R Z5375 u84 84) u100 100),Z2223,Z2223⟩,⟨(R Z2891 u128 128),Z6032,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z2962 60),Z6082,(R u65 Z22 65)⟩,⟨(R u8 Z792 8),Z4095,Z7002,(R u8 Z792 8)⟩,⟨(R u29 Z1476 29),Z4986,Z7620,(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),(R (R Z5402 u84 84) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z261 8),(R u64 (R u60 Z3275 60) 64),(R Z6316 u80 80),(R u8 Z261 8)⟩,⟨(R u93 Z1083 93),(R Z4270 u84 84),Z7132,(R u93 Z1083 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5084 u84 84),Z7749,(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2384 45),(R Z5530 u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z471,Z3531,Z6496,Z471⟩,⟨Z1201,Z4528,Z7371,Z1201⟩,⟨Z1948,(R Z5197 u84 84),Z1948,Z1948⟩,⟨Z2575,Z5657,Z2575,Z2575⟩⟩,⟨⟨(R u4 Z570 4),Z3725,Z6682,(R u4 Z570 4)⟩,⟨Z1360,(R Z4718 u127 127),(R Z7472 u80 80),Z1360⟩,⟨Z2146,(R Z5309 u127 127),Z2146,Z2146⟩,⟨Z2797,(R Z5779 u100 100),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3045,Z6130,(R u4 (R u1 Z39 1) 4)⟩,⟨Z927,Z4142,(R Z7053 u80 80),Z927⟩,⟨(R u93 Z1497 93),(R Z5014 u100 100),Z7652,(R u93 Z1497 93)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5427,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨Z300,Z3337,Z6354,Z300⟩,⟨Z1122,Z4326,Z7159,Z1122⟩,⟨(R Z1759 u100 100),Z5111,Z7782,(R Z1759 u100 100)⟩,⟨Z2457,(R Z5559 u103 103),Z2457,Z2457⟩⟩,⟨⟨Z497,Z3575,Z6546,Z497⟩,⟨Z1231,(R Z4564 u100 100),(R Z7408 u80 80),Z1231⟩,⟨Z1973,Z5224,Z1973,Z1973⟩,⟨(R u113 Z2615 113),(R Z5691 u126 126),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3774,Z6894,(R Z614 u80 80)⟩,⟨Z1388,Z4917,Z7502,Z1388⟩,⟨Z2177,(R Z5333 u84 84),Z2177,Z2177⟩,⟨(R u64 Z2842 64),(R (R Z5822 u103 103) u127 127),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u60 Z3062 60),(R Z6176 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z983 u84 84),(R Z4186 u127 127),(R Z7078 u80 80),(R Z983 u84 84)⟩,⟨(R u93 Z1529 93),Z5036,Z7680,(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),(R Z5466 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z355 8),Z3424,Z6412,(R u8 Z355 8)⟩,⟨Z1146,(R Z4392 u103 103),Z7203,Z1146⟩,⟨Z1819,Z5143,Z7813,Z1819⟩,⟨(R u113 Z2510 113),(R (R Z5586 u126 126) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z519,Z3637,Z6588,Z519⟩,⟨Z1304,(R Z4620 u127 127),(R Z7429 u80 80),Z1304⟩,⟨Z2002,Z5253,Z2002,Z2002⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R Z5727 u103 103),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z695,Z3861,(R Z6940 u80 80),Z695⟩,⟨Z1411,(R Z4939 u84 84),Z7540,Z1411⟩,⟨Z2207,(R Z5358 u84 84),Z2207,Z2207⟩,⟨Z2870,(R Z5856 u127 127),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),(R u109 (R u93 Z3150 93) 109),Z6276,(R u8 (R u4 Z153 4) 8)⟩,⟨(R u4 Z1003 4),(R Z4223 u103 103),Z7103,(R u4 Z1003 4)⟩,⟨(R u93 Z1581 93),Z5064,Z7725,(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z5494,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3467,Z6456,(R u8 (R u4 Z371 4) 8)⟩,⟨Z1177,(R Z4466 u127 127),(R Z7295 u80 80),Z1177⟩,⟨(R u4 Z1838 4),(R Z5167 u103 103),Z7849,(R u4 Z1838 4)⟩,⟨(R u49 Z2527 49),(R (R Z5616 u100 100) u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z548,Z3682,Z6636,Z548⟩,⟨Z1341,(R Z4686 u126 126),(R Z7451 u80 80),Z1341⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5281,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2759,(R (R Z5753 u100 100) u103 103),Z2759,Z2759⟩⟩,⟨⟨Z767,Z4051,Z6971,Z767⟩,⟨(R u60 Z1432 60),Z4961,Z7571,(R u60 Z1432 60)⟩,⟨Z2230,(R (R (R Z5380 u84 84) u100 100) u126 126),Z2230,Z2230⟩,⟨(R u49 Z2902 49),(R Z6042 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2995 u124 124) u126 126),Z6091,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4118 u127 127),Z7011,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),(R Z4992 u100 100),Z7635,(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R (R Z5407 u84 84) u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z281,(R u64 Z3279 64),(R Z6328 u80 80),Z281⟩,⟨Z1099,(R (R Z4276 u84 84) u100 100),Z7142,Z1099⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5092 u100 100),Z7756,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z5537,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z478,Z3539,Z6510,Z478⟩,⟨Z1205,(R Z4546 u126 126),Z7378,Z1205⟩,⟨Z1956,(R Z5202 u84 84),Z1956,Z1956⟩,⟨(R u49 Z2587 49),(R Z5666 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u4 Z579 4),Z3738,Z6696,(R u4 Z579 4)⟩,⟨Z1369,(R (R Z4732 u126 126) u127 127),(R Z7477 u80 80),Z1369⟩,⟨Z2155,(R Z5316 u84 84),Z2155,Z2155⟩,⟨Z2807,(R (R Z5785 u100 100) u127 127),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3049 u124 124),Z6138,(R u1 Z44 1)⟩,⟨(R Z933 u84 84),(R Z4152 u100 100),Z7065,(R Z933 u84 84)⟩,⟨(R u29 Z1501 29),(R (R Z5019 u100 100) u126 126),Z7657,(R u29 Z1501 29)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5438,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z310 8),Z3357,Z6366,(R u8 Z310 8)⟩,⟨Z1132,(R Z4338 u103 103),Z7168,Z1132⟩,⟨Z1763,(R Z5119 u103 103),Z7789,Z1763⟩,⟨(R Z2483 u80 80),(R (R Z5564 u103 103) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z501,Z3591,Z6556,Z501⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4584 u100 100) u126 126),(R Z7414 u80 80),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1978,Z5228,Z1978,Z1978⟩,⟨Z2628,(R Z5700 u126 126),Z2628,Z2628⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3799,Z6905,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1392,Z4922,Z7506,Z1392⟩,⟨Z2182,(R (R Z5338 u84 84) u126 126),Z2182,Z2182⟩,⟨Z2846,(R (R Z5830 u103 103) u126 126),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3066 60),Z6200,(R u1 Z103 1)⟩,⟨Z988,Z4194,Z7083,Z988⟩,⟨Z1553,Z5042,Z7689,Z1553⟩,⟨(R u109 Z2319 109),(R (R Z5471 u100 100) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3437,Z6420,(R u8 (R u4 Z359 4) 8)⟩,⟨Z1154,(R Z4414 u126 126),Z7243,Z1154⟩,⟨Z1824,(R Z5148 u100 100),Z7821,Z1824⟩,⟨(R u113 Z2514 113),(R Z5597 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z533,Z3644,Z6604,Z533⟩,⟨Z1318,(R Z4636 u103 103),(R Z7436 u80 80),Z1318⟩,⟨(R u8 Z2034 8),(R Z5260 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2714 113),Z5732,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3876,Z6947,(R Z718 u80 80)⟩,⟨Z1416,(R Z4945 u84 84),Z7544,Z1416⟩,⟨Z2212,(R (R Z5365 u84 84) u103 103),Z2212,Z2212⟩,⟨Z2878,(R Z5864 u126 126),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R u64 Z3216 64),(R Z6298 u80 80),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1007,(R Z4246 u126 126),Z7109,Z1007⟩,⟨(R u93 Z1593 93),Z5069,Z7733,(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),(R Z5502 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z406,Z3493,Z6464,Z406⟩,⟨Z1181,(R Z4476 u100 100),(R Z7300 u80 80),Z1181⟩,⟨(R u45 Z1886 45),Z5173,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2531 49),Z5633,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z555,Z3688,Z6654,Z555⟩,⟨Z1347,(R Z4691 u127 127),(R Z7456 u80 80),Z1347⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5287 u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2773,(R (R Z5759 u100 100) u126 126),Z2773,Z2773⟩⟩,⟨⟨(R Z773 u80 80),Z4056,Z6975,(R Z773 u80 80)⟩,⟨Z1445,Z4966,Z7582,Z1445⟩,⟨Z2236,(R Z5385 u84 84),Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6054,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z2999,Z6106,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4123,Z7019,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5002 u100 100),Z7641,(R u93 Z1489 93)⟩,⟨(R u60 Z2258 60),(R (R Z5413 u84 84) u126 126),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z292,(R u64 (R u60 Z3283 60) 64),(R Z6338 u80 80),Z292⟩,⟨Z1108,(R Z4298 u84 84),Z7148,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5098,Z7770,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),(R Z5542 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z483,Z3547,Z6524,Z483⟩,⟨(R u8 Z1213 8),(R Z4551 u127 127),(R Z7398 u80 80),(R u8 Z1213 8)⟩,⟨Z1963,(R (R Z5207 u84 84) u127 127),Z1963,Z1963⟩,⟨(R u49 Z2591 49),Z5674,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u4 Z585 4),Z3758,Z6704,(R u4 Z585 4)⟩,⟨Z1377,Z4907,Z7489,Z1377⟩,⟨Z2159,(R Z5322 u84 84),Z2159,Z2159⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z5795 u103 103) u127 127),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3054 60),Z6148,(R u65 Z68 65)⟩,⟨Z945,(R Z4159 u103 103),(R Z7070 u80 80),Z945⟩,⟨(R u29 Z1505 29),(R Z5027 u126 126),Z7667,(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),(R Z5453 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z343,Z3393,Z6378,Z343⟩,⟨Z1137,(R Z4363 u126 126),Z7185,Z1137⟩,⟨Z1788,(R Z5126 u127 127),Z7798,Z1788⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5571 u127 127),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z506,Z3596,Z6570,Z506⟩,⟨Z1254,(R Z4591 u103 103),(R Z7420 u80 80),Z1254⟩,⟨Z1984,(R Z5233 u126 126),Z1984,Z1984⟩,⟨Z2647,(R (R Z5707 u126 126) u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3817,Z6920,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1396,Z4928,Z7516,Z1396⟩,⟨Z2186,(R Z5343 u84 84),Z2186,Z2186⟩,⟨Z2853,(R (R (R Z5837 u103 103) u126 126) u127 127),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u60 Z3070 60) 64),Z6216,(R u65 Z127 65)⟩,⟨Z993,Z4203,Z7089,Z993⟩,⟨(R u29 Z1557 29),(R Z5049 u126 126),Z7706,(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z5476,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3455,Z6430,(R u8 Z363 8)⟩,⟨Z1165,Z4422,Z7266,Z1165⟩,⟨(R u4 Z1828 4),(R Z5153 u100 100),Z7833,(R u4 Z1828 4)⟩,⟨(R u113 Z2518 113),(R Z5607 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z539,Z3652,Z6612,Z539⟩,⟨Z1327,(R (R Z4647 u103 103) u127 127),(R Z7441 u80 80),Z1327⟩,⟨(R u8 Z2040 8),(R Z5266 u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2744,(R Z5737 u127 127),Z2744,Z2744⟩⟩,⟨⟨Z722,Z3881,Z6954,Z722⟩,⟨Z1421,(R (R Z4950 u84 84) u126 126),Z7552,Z1421⟩,⟨Z2219,(R (R Z5371 u84 84) u126 126),Z2219,Z2219⟩,⟨(R Z2887 u128 128),Z5883,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨Z218,(R u64 Z3267 64),(R Z6303 u80 80),Z218⟩,⟨Z1042,(R Z4251 u127 127),Z7115,Z1042⟩,⟨Z1627,(R Z5075 u84 84),Z7738,Z1627⟩,⟨(R u109 Z2356 109),Z5512,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3500,Z6474,(R u65 Z440 65)⟩,⟨Z1186,(R Z4511 u127 127),Z7312,Z1186⟩,⟨Z1924,(R Z5182 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2551 113),(R Z5645 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z559,Z3712,Z6662,Z559⟩,⟨Z1351,(R Z4703 u126 126),(R Z7462 u80 80),Z1351⟩,⟨(R u109 Z2115 109),Z5293,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2782 u126 126),(R (R (R Z5767 u100 100) u103 103) u127 127),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z779 8),Z4074,Z6980,(R u8 Z779 8)⟩,⟨(R Z1462 u124 124),(R Z4971 u103 103),Z7592,(R Z1462 u124 124)⟩,⟨Z2240,(R (R Z5392 u84 84) u103 103),Z2240,Z2240⟩,⟨Z2946,Z6062,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z2958 60),Z6074,(R u65 Z19 65)⟩,⟨(R u8 Z788 8),Z4086,Z6994,(R u8 Z788 8)⟩,⟨(R u29 Z1469 29),(R Z4978 u127 127),Z7613,(R u29 Z1469 29)⟩,⟨(R u60 Z2245 60),(R Z5398 u84 84),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3272 64),(R Z6310 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R Z4260 u84 84),Z7129,(R u93 Z1076 93)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5081 u84 84),Z7745,(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2364 109),Z5523,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z455,Z3527,Z6484,Z455⟩,⟨Z1198,Z4520,Z7340,Z1198⟩,⟨Z1943,(R (R Z5192 u126 126) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2556 113),(R Z5653 u100 100),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z564,Z3721,Z6678,Z564⟩,⟨Z1357,(R Z4714 u126 126),(R Z7468 u80 80),Z1357⟩,⟨Z2136,(R Z5305 u126 126),Z2136,Z2136⟩,⟨Z2787,(R Z5774 u100 100),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3011,Z6118,(R u4 (R u1 Z36 1) 4)⟩,⟨Z906,Z4131,Z7028,Z906⟩,⟨(R u93 Z1494 93),(R Z5011 u127 127),Z7647,(R u93 Z1494 93)⟩,⟨Z2272,Z5422,Z2272,Z2272⟩⟩,⟨⟨(R Z297 u72 72),Z3328,(R Z6344 u80 80),(R Z297 u72 72)⟩,⟨Z1118,Z4314,Z7154,Z1118⟩,⟨Z1736,Z5106,Z7777,Z1736⟩,⟨(R u64 Z2452 64),(R (R Z5549 u100 100) u126 126),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z491,Z3570,Z6540,Z491⟩,⟨(R u8 Z1221 8),(R (R Z4559 u100 100) u103 103),(R Z7405 u80 80),(R u8 Z1221 8)⟩,⟨Z1969,Z5218,Z1969,Z1969⟩,⟨(R u113 Z2612 113),(R (R Z5685 u103 103) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z607,Z3767,Z6891,Z607⟩,⟨Z1384,Z4912,Z7496,Z1384⟩,⟨Z2171,(R (R Z5330 u84 84) u100 100),Z2171,Z2171⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z5813 u127 127),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 (R u60 Z3059 60) 64),Z6156,(R u4 (R u1 Z89 1) 4)⟩,⟨Z979,(R Z4182 u126 126),(R Z7075 u80 80),Z979⟩,⟨(R u29 Z1510 29),(R Z5032 u103 103),Z7673,(R u29 Z1510 29)⟩,⟨(R u45 Z2312 45),(R Z5463 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3415,Z6402,(R (R Z351 u72 72) u103 103)⟩,⟨Z1143,Z4379,(R Z7199 u80 80),Z1143⟩,⟨(R (R Z1814 u100 100) u103 103),Z5139,Z7808,(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2507 113),(R Z5580 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z511,Z3632,Z6582,Z511⟩,⟨(R u93 Z1286 93),(R Z4615 u126 126),(R Z7426 u80 80),(R u93 Z1286 93)⟩,⟨Z1998,(R Z5245 u126 126),Z1998,Z1998⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z5723 u126 126),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z692,Z3839,(R Z6937 u80 80),Z692⟩,⟨Z1408,(R Z4936 u127 127),Z7531,Z1408⟩,⟨Z2198,(R Z5352 u84 84),Z2198,Z2198⟩,⟨Z2859,(R Z5849 u127 127),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R u45 (R u29 Z3121 29) 45),Z6252,(R u8 (R u4 Z146 4) 8)⟩,⟨(R u4 Z999 4),(R Z4216 u100 100),Z7099,(R u4 Z999 4)⟩,⟨(R u29 Z1568 29),(R Z5057 u84 84),Z7719,(R u29 Z1568 29)⟩,⟨Z2329,(R (R Z5486 u103 103) u126 126),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z368 8),Z3463,Z6450,(R u8 Z368 8)⟩,⟨Z1172,Z4450,Z7278,Z1172⟩,⟨(R u4 Z1834 4),Z5160,Z7840,(R u4 Z1834 4)⟩,⟨(R u49 Z2524 49),(R Z5612 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z545,Z3677,Z6630,Z545⟩,⟨Z1335,(R Z4668 u126 126),(R Z7447 u80 80),Z1335⟩,⟨(R u8 Z2049 8),(R (R Z5275 u100 100) u126 126),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2755,(R Z5748 u126 126),Z2755,Z2755⟩⟩,⟨⟨Z747,Z3886,Z6963,Z747⟩,⟨(R u60 Z1428 60),Z4957,Z7567,(R u60 Z1428 60)⟩,⟨Z2224,(R (R Z5376 u84 84) u100 100),Z2224,Z2224⟩,⟨(R Z2892 u128 128),Z6034,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2965,Z6084,(R u65 Z23 65)⟩,⟨(R u8 Z794 8),(R Z4114 u126 126),Z7004,(R u8 Z794 8)⟩,⟨(R u29 Z1477 29),(R Z4989 u126 126),Z7621,(R u29 Z1477 29)⟩,⟨Z2249,(R Z5403 u84 84),Z2249,Z2249⟩⟩,⟨⟨(R u8 Z262 8),(R u64 (R u60 Z3276 60) 64),(R Z6318 u80 80),(R u8 Z262 8)⟩,⟨Z1091,(R (R Z4273 u84 84) u100 100),Z7137,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5086 u84 84) u126 126),Z7751,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R Z5531 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z472,Z3533,Z6500,Z472⟩,⟨Z1202,Z4531,Z7372,Z1202⟩,⟨Z1951,(R (R Z5198 u84 84) u100 100),Z1951,Z1951⟩,⟨(R u49 Z2576 49),Z5658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u4 Z573 4),Z3733,Z6683,(R u4 Z573 4)⟩,⟨Z1362,(R Z4720 u127 127),(R Z7474 u80 80),Z1362⟩,⟨Z2150,(R (R Z5312 u126 126) u127 127),Z2150,Z2150⟩,⟨Z2802,(R (R Z5781 u100 100) u126 126),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3046 u124 124) u127 127),Z6132,(R u1 Z41 1)⟩,⟨(R Z930 u84 84),Z4147,Z7056,(R Z930 u84 84)⟩,⟨(R u93 Z1498 93),(R Z5015 u100 100),Z7653,(R u93 Z1498 93)⟩,⟨(R Z2290 u100 100),(R Z5429 u126 126),(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨(R u8 Z302 8),Z3339,Z6356,(R u8 Z302 8)⟩,⟨Z1124,(R Z4329 u100 100),Z7163,Z1124⟩,⟨(R Z1760 u100 100),(R Z5113 u126 126),Z7784,(R Z1760 u100 100)⟩,⟨Z2466,(R Z5560 u103 103),Z2466,Z2466⟩⟩,⟨⟨Z498,Z3577,Z6548,Z498⟩,⟨Z1236,(R Z4568 u100 100),(R Z7409 u80 80),Z1236⟩,⟨Z1974,(R Z5225 u100 100),Z1974,Z1974⟩,⟨(R u113 Z2616 113),Z5693,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z3793,Z6895,(R (R Z616 u68 68) u80 80)⟩,⟨Z1389,(R Z4919 u126 126),Z7503,Z1389⟩,⟨Z2178,(R Z5334 u84 84),Z2178,Z2178⟩,⟨Z2843,(R Z5824 u103 103),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3063 60) 64),Z6184,(R u1 Z100 1)⟩,⟨(R Z984 u84 84),(R Z4187 u127 127),(R Z7079 u80 80),(R Z984 u84 84)⟩,⟨(R u93 Z1531 93),Z5037,Z7683,(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),(R Z5467 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3427,Z6414,(R u8 Z356 8)⟩,⟨Z1147,Z4402,Z7207,Z1147⟩,⟨Z1820,Z5144,Z7815,Z1820⟩,⟨(R u113 Z2511 113),(R Z5588 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z522,Z3639,Z6590,Z522⟩,⟨Z1307,(R Z4625 u103 103),(R Z7431 u80 80),Z1307⟩,⟨Z2030,(R Z5256 u126 126),Z2030,Z2030⟩,⟨(R u49 Z2682 49),(R Z5728 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z696,Z3866,(R Z6941 u80 80),Z696⟩,⟨Z1412,(R Z4940 u84 84),Z7541,Z1412⟩,⟨Z2209,(R (R Z5362 u84 84) u127 127),Z2209,Z2209⟩,⟨Z2872,(R Z5858 u126 126),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u109 (R u93 Z3151 93) 109),Z6280,(R u4 Z157 4)⟩,⟨Z1004,(R Z4224 u103 103),Z7105,Z1004⟩,⟨(R u93 Z1582 93),(R Z5065 u103 103),Z7727,(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),(R Z5497 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3488,Z6458,(R u8 (R u4 Z372 4) 8)⟩,⟨Z1178,Z4471,(R Z7296 u80 80),Z1178⟩,⟨Z1839,(R Z5168 u103 103),Z1839,Z1839⟩,⟨(R u49 Z2528 49),Z5620,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z550,Z3683,Z6640,Z550⟩,⟨Z1344,(R Z4687 u126 126),(R Z7453 u80 80),Z1344⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5283 u126 126),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2764,(R Z5754 u100 100),Z2764,Z2764⟩⟩,⟨⟨Z768,Z4052,Z6972,Z768⟩,⟨(R u60 Z1433 60),Z4962,Z7572,(R u60 Z1433 60)⟩,⟨Z2231,(R (R (R Z5381 u84 84) u100 100) u127 127),Z2231,Z2231⟩,⟨Z2916,(R Z6044 u80 80),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2996 u124 124),Z6092,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4119 u127 127),Z7013,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z4997,Z7636,(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),(R Z5408 u84 84),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z282,(R u64 Z3280 64),(R Z6330 u80 80),Z282⟩,⟨Z1102,(R Z4278 u84 84),Z7143,Z1102⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5093,Z7757,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2396 45),Z5538,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z480,Z3540,Z6512,Z480⟩,⟨(R u8 Z1207 8),(R Z4547 u126 126),Z7383,(R u8 Z1207 8)⟩,⟨Z1957,(R Z5203 u84 84),Z1957,Z1957⟩,⟨(R u49 Z2588 49),(R Z5668 u100 100),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u4 Z580 4),Z3739,Z6701,(R u4 Z580 4)⟩,⟨Z1370,Z4904,(R Z7481 u80 80),Z1370⟩,⟨Z2156,(R (R Z5317 u84 84) u100 100),Z2156,Z2156⟩,⟨Z2810,(R (R (R Z5788 u100 100) u126 126) u127 127),Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3050 u124 124) u127 127),Z6140,(R u1 Z45 1)⟩,⟨Z934,Z4154,Z7066,Z934⟩,⟨(R u29 Z1502 29),(R (R Z5020 u100 100) u127 127),Z7658,(R u29 Z1502 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5448,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨Z316,Z3359,Z6368,Z316⟩,⟨Z1133,Z4350,Z7170,Z1133⟩,⟨Z1765,Z5120,Z7792,Z1765⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5565 u103 103) u127 127),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z502,Z3593,Z6560,Z502⟩,⟨(R Z1251 u72 72),(R (R Z4586 u100 100) u127 127),(R Z7415 u80 80),(R Z1251 u72 72)⟩,⟨Z1980,Z5229,Z1980,Z1980⟩,⟨(R u60 Z2637 60),(R Z5701 u127 127),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3811,Z6908,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1393,Z4923,Z7509,Z1393⟩,⟨Z2183,(R (R Z5339 u84 84) u127 127),Z2183,Z2183⟩,⟨Z2847,(R (R Z5831 u103 103) u127 127),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 Z3067 60),Z6204,(R u1 Z104 1)⟩,⟨Z990,Z4198,Z7084,Z990⟩,⟨(R u29 Z1554 29),(R Z5045 u126 126),Z7697,(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),(R (R Z5472 u100 100) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3451,Z6424,(R u8 (R u4 Z360 4) 8)⟩,⟨Z1155,(R Z4415 u126 126),Z7257,Z1155⟩,⟨(R u4 Z1825 4),(R (R Z5149 u100 100) u103 103),Z7824,(R u4 Z1825 4)⟩,⟨(R u113 Z2515 113),Z5601,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z534,Z3647,Z6606,Z534⟩,⟨Z1321,(R (R Z4642 u103 103) u126 126),(R Z7437 u80 80),Z1321⟩,⟨Z2036,Z5261,Z2036,Z2036⟩,⟨(R u113 Z2719 113),Z5733,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z719 u80 80),Z3877,Z6949,(R Z719 u80 80)⟩,⟨(R u60 Z1417 60),(R Z4946 u84 84),Z7546,(R u60 Z1417 60)⟩,⟨Z2214,(R Z5366 u84 84),Z2214,Z2214⟩,⟨Z2879,(R Z5865 u127 127),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3237,(R Z6300 u80 80),(R u4 Z165 4)⟩,⟨(R u4 Z1008 4),(R Z4247 u126 126),Z7110,(R u4 Z1008 4)⟩,⟨Z1606,(R Z5072 u127 127),Z7734,Z1606⟩,⟨(R u45 Z2337 45),(R Z5505 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3495,Z6468,(R u1 Z408 1)⟩,⟨Z1182,Z4492,(R Z7302 u80 80),Z1182⟩,⟨(R u109 Z1905 109),(R Z5176 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2532 49),(R Z5636 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z556,Z3707,Z6656,Z556⟩,⟨Z1348,(R Z4692 u127 127),(R Z7457 u80 80),Z1348⟩,⟨(R u45 Z2084 45),(R Z5288 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,(R (R Z5760 u100 100) u127 127),Z2776,Z2776⟩⟩,⟨⟨(R Z774 u80 80),(R Z4058 u84 84),Z6976,(R Z774 u80 80)⟩,⟨Z1451,Z4967,Z7583,Z1451⟩,⟨Z2237,(R (R Z5388 u84 84) u126 126),Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6056,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z3002 60),(R Z6110 u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4124,Z7022,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5004 u103 103),Z7643,(R u93 Z1490 93)⟩,⟨(R u60 Z2261 60),(R (R Z5414 u84 84) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z293,Z3318,(R Z6340 u80 80),Z293⟩,⟨Z1111,(R (R Z4306 u84 84) u126 126),Z7149,Z1111⟩,⟨Z1712,(R Z5100 u126 126),Z7771,Z1712⟩,⟨(R u109 Z2412 109),(R (R Z5543 u100 100) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z485,Z3563,Z6528,Z485⟩,⟨(R u8 Z1215 8),(R Z4552 u127 127),(R Z7399 u80 80),(R u8 Z1215 8)⟩,⟨Z1964,Z5211,Z1964,Z1964⟩,⟨(R u113 Z2602 113),Z5675,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z588,Z3759,(R Z6886 u80 80),Z588⟩,⟨Z1380,Z4908,Z7490,Z1380⟩,⟨Z2160,(R Z5323 u84 84),Z2160,Z2160⟩,⟨(R Z2835 u127 127),(R Z5806 u127 127),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z3055 60),Z6150,(R u65 Z69 65)⟩,⟨Z957,Z4167,(R Z7071 u80 80),Z957⟩,⟨(R u29 Z1506 29),(R Z5028 u127 127),Z7668,(R u29 Z1506 29)⟩,⟨(R u45 Z2300 45),Z5457,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3395,Z6380,(R Z347 u72 72)⟩,⟨Z1138,(R Z4364 u126 126),(R Z7190 u80 80),Z1138⟩,⟨Z1789,(R Z5128 u100 100),Z7800,Z1789⟩,⟨(R u49 Z2490 49),Z5573,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z507,Z3613,Z6572,Z507⟩,⟨(R u29 Z1255 29),(R Z4592 u103 103),(R Z7421 u80 80),(R u29 Z1255 29)⟩,⟨Z1987,(R Z5234 u127 127),Z1987,Z1987⟩,⟨(R u60 Z2648 60),(R Z5713 u100 100),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3818,(R Z6932 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1400,(R Z4929 u103 103),Z7519,Z1400⟩,⟨Z2187,(R Z5345 u84 84),Z2187,Z2187⟩,⟨(R u64 Z2854 64),Z5838,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u60 Z3071 60) 64),Z6220,(R u65 Z128 65)⟩,⟨Z994,Z4206,Z7091,Z994⟩,⟨(R u29 Z1564 29),(R Z5050 u127 127),Z7710,(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R Z5479 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3456,Z6432,(R u8 (R u4 Z364 4) 8)⟩,⟨Z1166,Z4426,Z7267,Z1166⟩,⟨Z1830,(R (R Z5155 u100 100) u126 126),Z7834,Z1830⟩,⟨(R u113 Z2519 113),(R Z5608 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z541,Z3671,Z6614,Z541⟩,⟨Z1328,(R (R Z4648 u103 103) u127 127),(R Z7442 u80 80),Z1328⟩,⟨(R u8 Z2043 8),(R Z5267 u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2748,(R Z5741 u126 126),Z2748,Z2748⟩⟩,⟨⟨Z724,Z3882,Z6955,Z724⟩,⟨(R u60 Z1422 60),(R (R Z4951 u84 84) u127 127),Z7554,(R u60 Z1422 60)⟩,⟨Z2220,(R (R Z5372 u84 84) u127 127),Z2220,Z2220⟩,⟨(R Z2888 u128 128),Z5907,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u64 Z3268 64),(R Z6304 u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R Z4252 u127 127),Z7116,(R u29 Z1044 29)⟩,⟨Z1637,(R Z5077 u84 84),Z7739,Z1637⟩,⟨(R u109 Z2357 109),(R Z5519 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3503,Z6476,(R u65 Z441 65)⟩,⟨Z1193,(R Z4512 u127 127),Z7318,Z1193⟩,⟨Z1930,(R Z5185 u126 126),Z1930,Z1930⟩,⟨(R u113 Z2552 113),(R Z5646 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z560,Z3715,Z6664,Z560⟩,⟨Z1353,(R Z4704 u126 126),(R Z7463 u80 80),Z1353⟩,⟨(R u109 Z2116 109),(R Z5296 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2783,(R Z5769 u100 100),Z2783,Z2783⟩⟩,⟨⟨Z781,Z4079,Z6984,Z781⟩,⟨(R (R Z1463 u84 84) u124 124),Z4972,Z7597,(R (R Z1463 u84 84) u124 124)⟩,⟨Z2241,(R (R Z5393 u84 84) u103 103),Z2241,Z2241⟩,⟨(R u60 Z2947 60),Z6064,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35345 ok35345)
